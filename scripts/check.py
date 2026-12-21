"""Run after `lake build` via `lake env python3 scripts/check.py`."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

parser = argparse.ArgumentParser(
    description="Verify axiom whitelist, upstream SHA-1 manifests, and independent Lean kernel replay."
)
parser.add_argument(
    "--per-module",
    action="store_true",
    help="Additionally run native `leanchecker -v` module-by-module for independent cross-replay.",
)
args = parser.parse_args()

allowed = {"propext", "Classical.choice", "Quot.sound"}
audit = ROOT / "Audit.lean"
targets = re.findall(r"^#print axioms (\S+)$", audit.read_text(), re.M)
if not targets or len(targets) != len(set(targets)):
    raise SystemExit("Audit.lean target list is empty or contains duplicate declarations.")

result = subprocess.run(["lean", str(audit)], cwd=ROOT, stdout=subprocess.PIPE, text=True)
if result.returncode:
    print(result.stdout)
    raise SystemExit(result.returncode)

checked = []
# Long declaration names cause Lean to wrap axiom lists after commas; join wrapped continuation lines.
output = re.sub(r",\n +(?=[A-Za-z])", ", ", result.stdout)
for line in output.splitlines():
    m = re.fullmatch(
        r"'([^']+)' (?:depends on axioms: \[([^]]+)\]|does not depend on any axioms)", line
    )
    if not m or (m[2] and set(m[2].split(", ")) - allowed):
        raise SystemExit("Unexpected axiom output: " + line)
    checked.append(m[1])

if sorted(targets) != sorted(checked):
    raise SystemExit("Audit.lean targets do not match actual `#print axioms` output.")
print(f"Verified {len(checked)} `#print axioms` outputs against standard Lean axioms.", flush=True)

# Verify that root `Hexagon.lean` strictly aggregates all `Hexagon/*.lean` submodules.
modules = sorted(
    ".".join(p.relative_to(ROOT).with_suffix("").parts) for p in (ROOT / "Hexagon").rglob("*.lean")
)
root_lines = [s.strip() for s in (ROOT / "Hexagon.lean").read_text().splitlines() if s.strip()]
if sorted(root_lines) != sorted(["module"] + ["public import " + m for m in modules]):
    raise SystemExit("Hexagon.lean must strictly aggregate all Hexagon/* submodules.")

# Verify vendored upstream files by Git blob SHA-1 and include them in kernel replay.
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

replay_targets = upstream + modules
subprocess.run(
    ["lean", "-j", "1", "--run", "scripts/Replay.lean", *replay_targets], cwd=ROOT, check=True
)
if args.per_module:
    for module in replay_targets:
        subprocess.run(["leanchecker", "-v", module], cwd=ROOT, check=True)
    print("Completed per-module native `leanchecker` cross-replay.", flush=True)
print(
    f"Replayed {len(modules)} local modules and {len(upstream)} vendored upstream modules."
)
