module

public import Lean.Replay

/-!
Replay every local and vendored module through the Lean kernel in topological
dependency order inside a single shared external environment. Only external
libraries (`Init`, `Std`, `Lean`, `Mathlib`) are imported as precompiled base
modules; every declaration in `CriticalNS.*` and `PDE.*` is re-checked from scratch.
-/

@[expose] public section

open Lean

def projectName (n : Name) := (`CriticalNS).isPrefixOf n || (`PDE).isPrefixOf n

def loadParts (n : Name) : IO ModuleData := do
  let file ← findOLean n
  let mut paths := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let p := level.adjustFileName file
    if ← p.pathExists then paths := paths.push p
  let some (d, _) := (← readModuleDataParts paths).back? | throw <| IO.userError s!"empty {n}"
  if d.isModule && paths.size != 3 then
    throw <| IO.userError s!"incomplete object {n}"
  return d

partial def verifyDependencies (env : Kernel.Environment) (used : NameSet)
    (n : Name) : IO NameSet := do
  if used.contains n then return used
  let some ci := env.find? n | throw <| IO.userError s!"missing dependency {n}"
  if ci matches .axiomInfo .. then
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throw <| IO.userError s!"nonstandard axiom {n}"
  let mut seen := used.insert n
  if let .inductInfo i := ci then
    for ctor in i.ctors do seen ← verifyDependencies env seen ctor
  for k in ci.getUsedConstantsAsSet do
    seen ← verifyDependencies env seen k
  return seen

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  if mods.isEmpty || mods.eraseDups.length != mods.length || !mods.all projectName then
    throw <| IO.userError "unrecognized or duplicated module"
  let mut pending := #[]
  let mut ext : Array Import := #[]
  for n in mods do
    let d ← loadParts n
    pending := pending.push (n, d)
    for i in d.imports do
      if !projectName i.module then
        unless [`Init,`Mathlib,`Lean,`Std].any (·.isPrefixOf i.module) do
          throw <| IO.userError s!"bad dependency {i.module}"
        let imp : Import := { module := i.module }
        if !ext.contains imp then ext := ext.push imp
  let base ← importModules ext {} 0
  if base.header.moduleNames.any projectName then
    throw <| IO.userError "project module loaded as external assumption"
  let mut env := base.toKernelEnv
  let mut added : NameSet := {}
  let mut count := 0
  let mut checked : Array Name := #[]
  let mut skipped := 0
  for _ in [0:mods.length] do
    if pending.isEmpty then break
    let mut next := #[]
    for (n,d) in pending do
      if d.imports.any (fun i => projectName i.module && !added.contains i.module) then
        next := next.push (n,d)
      else
        let mut constants : Std.HashMap Name ConstantInfo := {}
        for ci in d.constants do
          if ci matches .axiomInfo .. then
            throw <| IO.userError s!"extra axiom {ci.name} in {n}"
          if ci.isUnsafe || ci.isPartial then
            unless ci.name.getString! == "_unsafe_rec" || ci.name.getString! == "_impl" do
              throw <| IO.userError s!"unexpected non-kernel declaration {ci.name} in {n}"
            IO.println s!"compiler auxiliary {ci.name} in {n}"
            skipped := skipped + 1
          else
            count := count + 1
            checked := checked.push ci.name
          if constants.contains ci.name then
            throw <| IO.userError s!"duplicate declaration {ci.name} in {n}"
          constants := constants.insert ci.name ci
        IO.println s!"replaying {n}"
        (← IO.getStdout).flush
        let start ← IO.monoMsNow
        env ← env.replay constants
        let elapsed := (← IO.monoMsNow) - start
        if elapsed > 2000 then
          IO.println s!"kernel replay {n} took {elapsed} ms"
        for ci in d.constants do
          if !ci.isUnsafe && !ci.isPartial && (env.find? ci.name).isNone then
            throw <| IO.userError s!"missing checked declaration {ci.name}"
        added := added.insert n
    if next.size == pending.size then
      throw <| IO.userError s!"unresolved or cyclic dependencies {next.map Prod.fst}"
    pending := next
  unless pending.isEmpty && mods.all added.contains do
    throw <| IO.userError "incomplete replay"
  let mut seen : NameSet := {}
  for n in checked do seen ← verifyDependencies env seen n
  IO.println s!"verified dependencies of {count} constants across {seen.toList.length} declarations"
  IO.println s!"checked {mods.length} modules, {count} constants, {skipped} compiler auxiliaries skipped"
