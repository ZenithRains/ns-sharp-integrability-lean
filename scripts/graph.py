"""Check the index of the pinned v1 and the hand-written dependency graph."""
import hashlib
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
def pinned(path, digest):
    data = (ROOT.parent / path).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f"版本不一致 {path}")
    return data

pinned("2612.03896v1.pdf", "106e32092343a45b10024138f28053d376b0903117474060c965eeb4fab62902")
src = pinned("Sharp_Spatial_Integrability_NS_V2.tex",
             "4c3c48add486a3ec33b60980e9ec5b794dba736c6f31f815960fe0d77476fc60").decode().splitlines()

nodes, lines = {}, {}
for row in (ROOT / "DEPENDENCIES.md").read_text().splitlines():
    if not re.match(r"^\|[A-Z]+\|", row):
        continue
    node, enspan, zhspan, detail, deps = row.strip("|").split("|")
    assert node not in nodes and detail
    a,b = map(int, enspan.split(":"))
    c,d = map(int, zhspan.split(":"))
    assert 85 <= a <= b <= 3336 and 113 <= c <= d <= 5827
    for i in range(a,b+1):
        lines.setdefault(i, []).append(node)
    nodes[node] = set() if deps == "0" else set(deps.split())
for i in range(85,3337):
    assert not src[i-1].strip() or i in lines, (i, src[i-1])
done = set()
while len(done) != len(nodes):
    step = {n for n,deps in nodes.items() if deps <= done} - done
    assert step, {n:deps-done for n,deps in nodes.items() if n not in done}
    done.update(step)

out = ["# 公开 v1 源码索引", "",
       "由 `python3 scripts/graph.py --write` 生成。编号按固定版本英文 TeX 的节内标签顺序，位置是标签行。"
       "节点对应 [证明依赖图](DEPENDENCIES.md)。覆盖检查不判断数学正误。", "",
       "|种类|编号|标签|英文行|节点|", "|---|---|---|---|---|"]
sec = count = equations = results = 0
totals = []
kinds = {"thm":"定理", "prop":"命题", "lem":"引理", "eq":"公式"}
seen = set()
for i,t in enumerate(src[:3336],1):
    if t.startswith(r"\section{"):
        sec += 1
        count = 0
        number = 0
        totals.append([0,0])
    for k,label in re.findall(r"\\label\{(eq|thm|prop|lem):([^}]+)\}", t):
        assert (k,label) not in seen
        seen.add((k,label))
        if k == "eq":
            number += 1
            index = number
            totals[-1][0] += 1
            equations += 1
        else:
            count += 1
            index = count
            totals[-1][1] += 1
            results += 1
        out.append(f"|{kinds[k]}|{sec}.{index}|`{k}:{label}`|{i}|{' '.join(lines[i])}|")
assert totals == [[10,3],[70,5],[43,4],[31,2],[50,2]], totals
data = "\n".join(out) + "\n"
dest = ROOT / "INDEX.md"
if "--write" in sys.argv:
    dest.write_text(data)
assert dest.read_text() == data, "请检查索引变化"
print(len(nodes), "个节点", sum(map(len,nodes.values())), "条有向边", results, "个编号结果", equations, "个编号公式，未见缺边引用或循环")
