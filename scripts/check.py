"""Dynamic kernel verification, axiom audit, source hygiene, and 8-layer DAG check.

Run after `lake build` via `lake env python3 scripts/check.py`.
"""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

LAYERS = [
    "Statement",
    "Foundation",
    "Uniqueness",
    "Scales",
    "Transport",
    "Vortex",
    "Correction",
    "Iteration",
    "Results",
    "Overview",
]
LAYER_RANK = {name: idx for idx, name in enumerate(LAYERS)}

parser = argparse.ArgumentParser(
    description="Verify source hygiene, strict 8-layer DAG acyclicity, upstream SHA-1 manifests, and Lean kernel replay + axiom audit."
)
parser.add_argument(
    "--per-module",
    action="store_true",
    help="Additionally run native `leanchecker -v` module-by-module for independent cross-replay.",
)
parser.add_argument(
    "--require-english",
    action="store_true",
    help="Enforce zero CJK draft characters across all Lean source files.",
)
parser.add_argument(
    "--skip-replay",
    action="store_true",
    help="Run fast DAG, aggregation, hygiene, and upstream SHA-1 checks without full kernel replay.",
)
args = parser.parse_args()


def classify_module(mod: str) -> str:
    parts = mod.split(".")
    if len(parts) == 2 and parts[0] == "CriticalNS" and parts[1] in LAYER_RANK:
        return parts[1]
    if len(parts) >= 3 and parts[0] == "CriticalNS" and parts[1] in LAYER_RANK:
        return parts[1]
    raise SystemExit(f"Unclassified CriticalNS module: {mod}")


# 1. Source hygiene & strict layer-DAG verification across CriticalNS/*.lean
lean_files = sorted((ROOT / "CriticalNS").rglob("*.lean"))
if not lean_files:
    raise SystemExit("No CriticalNS/*.lean files found.")

modules = sorted(".".join(p.relative_to(ROOT).with_suffix("").parts) for p in lean_files)
import_graph: dict[str, list[str]] = {}

for path in lean_files:
    text = path.read_text(encoding="utf-8")
    lines = text.splitlines()
    stripped = re.sub(r"^\s*(?:(?:/-[\s\S]*?-/|--[^\n]*\n)\s*)*", "", text)
    if not re.match(r"^module\b", stripped):
        raise SystemExit(f"{path.relative_to(ROOT)} must begin with `module` (after optional license comment).")
    if len(lines) > 2500:
        raise SystemExit(f"{path.relative_to(ROOT)} exceeds 2,500 lines ({len(lines)}).")
    if re.search(r"^(?:section|end)\s+Shard_", text, flags=re.M):
        raise SystemExit(f"{path.relative_to(ROOT)} still contains a legacy Shard_* section.")
    if "/Users/" in text or "/home/" in text:
        raise SystemExit(f"{path.relative_to(ROOT)} contains a hardcoded local machine path.")
    if args.require_english and re.search(r"[\u4e00-\u9fff]", text):
        raise SystemExit(f"{path.relative_to(ROOT)} still contains CJK draft text.")

    src_mod = ".".join(path.relative_to(ROOT).with_suffix("").parts)
    src_layer = classify_module(src_mod)
    is_barrel = path.parent == (ROOT / "CriticalNS") and src_layer not in {"Statement", "Overview"}
    imps = re.findall(r"^(?:public\s+)?import\s+(CriticalNS\.[A-Za-z0-9_.]+)", text, flags=re.M)
    import_graph[src_mod] = imps

    for dst_mod in imps:
        dst_layer = classify_module(dst_mod)
        # Physical isolation of Uniqueness: may only depend on Statement, Foundation, or Uniqueness.
        if src_layer == "Uniqueness" and dst_layer not in {"Statement", "Foundation", "Uniqueness"}:
            raise SystemExit(f"Uniqueness isolation violated: {src_mod} imports {dst_mod}.")
        # Convex-integration engine layers (Scales..Iteration) must never depend on Uniqueness.
        if src_layer in {"Scales", "Transport", "Vortex", "Correction", "Iteration"} and dst_layer == "Uniqueness":
            raise SystemExit(f"Cross-branch coupling: {src_mod} imports {dst_mod}.")
        if LAYER_RANK[dst_layer] > LAYER_RANK[src_layer]:
            raise SystemExit(
                f"Backward cross-layer edge: {src_mod} ({src_layer}) -> {dst_mod} ({dst_layer})."
            )
        if not is_barrel and dst_mod == f"CriticalNS.{src_layer}":
            raise SystemExit(f"Leaf module {src_mod} imports its own layer barrel {dst_mod}.")

# Topological cycle check across all CriticalNS modules
rem = set(import_graph.keys())
resolved: set[str] = set()
while rem:
    ready = {m for m in rem if all(d not in rem for d in import_graph[m])}
    if not ready:
        raise SystemExit(f"Import cycle detected among CriticalNS modules: {sorted(rem)[:10]}")
    resolved |= ready
    rem -= ready

print(f"Verified strict layer-DAG acyclicity and hygiene across {len(modules)} CriticalNS modules.", flush=True)

# 2. Verify root `CriticalNS.lean` strictly aggregates all `CriticalNS/**` submodules.
root_lines = [s.strip() for s in (ROOT / "CriticalNS.lean").read_text().splitlines() if s.strip()]
if sorted(root_lines) != sorted(["module"] + ["public import " + m for m in modules]):
    raise SystemExit("CriticalNS.lean must strictly aggregate all CriticalNS/* submodules.")

# 3. Verify vendored upstream files by Git blob SHA-1 and include them in kernel replay.
upstream = []
for manifest in sorted((ROOT / "vendor").glob("*/UPSTREAM.json")):
    base = manifest.parent
    data = json.loads(manifest.read_text())
    actual = sorted(str(p.relative_to(base)) for p in base.rglob("*.lean"))
    if actual != sorted(data["files"]) or actual != sorted(data["sha"]):
        raise SystemExit(f"Vendored source list mismatch in {base.relative_to(ROOT)}.")
    for file in actual:
        content = (base / file).read_bytes()
        digest = hashlib.sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()
        if digest != data["sha"][file]:
            raise SystemExit(f"Git blob SHA-1 mismatch for vendored file {file}.")
        upstream.append(".".join(Path(file).with_suffix("").parts))
    print(
        f"Verified {len(actual)} vendored files from {data['repository']}@{data['commit']}.",
        flush=True,
    )

# 4. Full independent Lean kernel replay + transitive standard-axiom whitelist verification.
if not args.skip_replay:
    replay_targets = upstream + modules
    subprocess.run(
        ["lean", "-j", "1", "--run", "scripts/Replay.lean", *replay_targets], cwd=ROOT, check=True
    )
    if args.per_module:
        for module in replay_targets:
            subprocess.run(["leanchecker", "-v", module], cwd=ROOT, check=True)
        print("Completed per-module native `leanchecker` cross-replay.", flush=True)
    print(
        f"Replayed and axiom-verified {len(modules)} CriticalNS modules and {len(upstream)} vendored upstream modules."
    )
