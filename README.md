# Sharp Spatial Integrability for Navier-Stokes Nonuniqueness

Lean 4 formalization in progress · [Hexagon 2612.03896v1](https://hexagonmath.org/2612.03896v1)

Only preliminary lemmas are included. No main theorem has been verified.

## Local build

Use elan with the repository toolchain. Lake pins dependencies in `lake-manifest.json`.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get Mathlib.Basic.Real.Basic
lake build
lake env lean Audit.lean
```

The audit reports axioms for the listed declarations. It does not check
agreement with the manuscript or replay the full dependency graph.

## Scope

* `Hexagon/Preliminary.lean` contains six algebraic or counting checks.
* `Hexagon/Tail.lean` proves the scalar implication at the end of (4.12).
  Its hypotheses leave the PDE and measure estimates open.
* `Audit.lean` lists the checked declarations individually.
