"""在 lake build 后由 lake env python3 scripts/check.py 运行。"""
from pathlib import Path
import re
import subprocess

allowed = {"propext", "Classical.choice", "Quot.sound"}
audit = Path("Audit.lean")
targets = re.findall(r"^#print axioms (\S+)$", audit.read_text(), re.M)
if not targets or len(targets) != len(set(targets)):
    raise SystemExit("公理清单为空或有重复条目")
result = subprocess.run(["lean", str(audit)], stdout=subprocess.PIPE, text=True)
if result.returncode:
    print(result.stdout)
    raise SystemExit(result.returncode)
checked = []
for line in result.stdout.splitlines():
    m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^]]+)\]|does not depend on any axioms)", line)
    if not m or (m[2] and set(m[2].split(", ")) - allowed):
        raise SystemExit("请核对公理输出 " + line)
    checked.append(m[1])
if sorted(targets) != sorted(checked):
    raise SystemExit("公理清单与实际输出不一致")
print(f"核对 {len(checked)} 条公理输出", flush=True)

# leanchecker 以模块前缀为目标。将各叶模块分开运行，避免同时加载多份 Mathlib。
modules = sorted(".".join(p.with_suffix("").parts) for p in Path("Hexagon").rglob("*.lean"))
root = [s.strip() for s in Path("Hexagon.lean").read_text().splitlines() if s.strip()]
if sorted(root) != sorted(["module"] + ["public import " + m for m in modules]):
    raise SystemExit("根模块须只汇集全部子模块，若增加声明须另行重放")
for module in modules:
    subprocess.run(["leanchecker", "-v", module], check=True)
print(f"已重放 {len(modules)} 个实现模块")
