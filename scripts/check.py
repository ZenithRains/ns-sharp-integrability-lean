"""在 lake build 后由 lake env python3 scripts/check.py 运行。"""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import argparse

parser = argparse.ArgumentParser()
parser.add_argument("--per-module", action="store_true", help="额外调用原生 leanchecker 逐模块交叉重放")
args = parser.parse_args()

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
# 长声明名会让 Lean 在公理清单的逗号处换行。仅合并清单项的缩进。
output = re.sub(r",\n +(?=[A-Za-z])", ", ", result.stdout)
for line in output.splitlines():
    m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^]]+)\]|does not depend on any axioms)", line)
    if not m or (m[2] and set(m[2].split(", ")) - allowed):
        raise SystemExit("请核对公理输出 " + line)
    checked.append(m[1])
if sorted(targets) != sorted(checked):
    raise SystemExit("公理清单与实际输出不一致")
print(f"核对 {len(checked)} 条公理输出", flush=True)

# 根模块仅汇总各叶模块，独立核查所有项目源码与上游清单。
modules = sorted(".".join(p.with_suffix("").parts) for p in Path("Hexagon").rglob("*.lean"))
root = [s.strip() for s in Path("Hexagon.lean").read_text().splitlines() if s.strip()]
if sorted(root) != sorted(["module"] + ["public import " + m for m in modules]):
    raise SystemExit("根模块须只汇集全部子模块，若增加声明须另行重放")
# 被直接复用的仓库按 Git blob 确认版本，并与本地证明一同重放。
upstream = []
for manifest in sorted(Path("vendor").glob("*/UPSTREAM.json")):
    base = manifest.parent
    data = json.loads(manifest.read_text())
    actual = sorted(str(p.relative_to(base)) for p in base.rglob("*.lean"))
    if actual != sorted(data["files"]) or actual != sorted(data["sha"]):
        raise SystemExit(f"{base} 的源码与版本清单不一致")
    for file in actual:
        content = (base / file).read_bytes()
        digest = hashlib.sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()
        if digest != data["sha"][file]:
            raise SystemExit(f"{file} 与上游快照不符")
        upstream.append(".".join(Path(file).with_suffix("").parts))
    print(f"核对 {data['repository']}@{data['commit']} 的 {len(actual)} 个文件", flush=True)
targets = upstream + modules
subprocess.run(["lean", "-j", "1", "--run", "scripts/Replay.lean", *targets], check=True)
if args.per_module:
    for module in targets:
        subprocess.run(["leanchecker", "-v", module], check=True)
    print("原生 leanchecker 逐模块交叉重放完成", flush=True)
print(f"已重放 {len(modules)} 个实现模块，另重放 {len(upstream)} 个上游模块")
