"""Verify the dependency DAG (`DEPENDENCIES.md`) and manuscript label index (`INDEX.md`).

Runs completely standalone by default. Optionally cross-checks against local copies of the
Hexagon 2612.03896v1 TeX/PDF files when `--tex` and/or `--pdf` are passed explicitly.
"""
import argparse
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PDF_SHA256 = "106e32092343a45b10024138f28053d376b0903117474060c965eeb4fab62902"
TEX_SHA256 = "4c3c48add486a3ec33b60980e9ec5b794dba736c6f31f815960fe0d77476fc60"
EXPECTED_SECTION_TOTALS = [[10, 3], [70, 5], [43, 4], [31, 2], [50, 2]]
KINDS = {"thm": "Theorem", "prop": "Proposition", "lem": "Lemma", "eq": "Equation"}

parser = argparse.ArgumentParser(
    description="Standalone consistency check for DEPENDENCIES.md and INDEX.md."
)
parser.add_argument(
    "--tex",
    type=Path,
    help="Optional path to the pinned 2612.03896v1 TeX source for SHA-256 and label cross-checking.",
)
parser.add_argument(
    "--pdf",
    type=Path,
    help="Optional path to the pinned 2612.03896v1 PDF for SHA-256 verification.",
)
parser.add_argument(
    "--write",
    action="store_true",
    help="Regenerate INDEX.md from `--tex` (requires `--tex`).",
)
args = parser.parse_args()

if args.write and args.tex is None:
    raise SystemExit("`--write` requires `--tex <path-to-manuscript.tex>`.")

if args.pdf is not None:
    pdf_bytes = args.pdf.read_bytes()
    if hashlib.sha256(pdf_bytes).hexdigest() != PDF_SHA256:
        raise SystemExit(f"SHA-256 mismatch for PDF: {args.pdf}")

nodes: dict[str, set[str]] = {}
lines: dict[int, list[str]] = {}
for row in (ROOT / "DEPENDENCIES.md").read_text().splitlines():
    if not re.match(r"^\|\s*[A-Z]+\s*\|", row):
        continue
    parts = [cell.strip() for cell in row.strip().strip("|").split("|")]
    if len(parts) != 4:
        raise SystemExit(f"Malformed row in DEPENDENCIES.md: {row}")
    node, span, detail, deps = parts
    if node in nodes or not detail:
        raise SystemExit(f"Duplicate or empty dependency node: {node}")
    a, b = map(int, span.split(":"))
    if not (85 <= a <= b <= 3336):
        raise SystemExit(f"Invalid TeX line span {span} for node {node}")
    for i in range(a, b + 1):
        lines.setdefault(i, []).append(node)
    nodes[node] = set() if deps == "0" else set(deps.split())

# Every line of the body [85, 3336] is covered by at least one node.
missing_lines = [i for i in range(85, 3337) if i not in lines]
if missing_lines:
    raise SystemExit(f"Uncovered TeX line numbers in [85, 3336]: {missing_lines[:10]}")

# Verify all prerequisite references exist and the graph is a strict DAG.
unknown_refs = {n: sorted(deps - nodes.keys()) for n, deps in nodes.items() if deps - nodes.keys()}
if unknown_refs:
    raise SystemExit(f"Unknown prerequisite nodes referenced: {unknown_refs}")

done: set[str] = set()
while len(done) != len(nodes):
    step = {n for n, deps in nodes.items() if deps <= done} - done
    if not step:
        cycle = {n: sorted(deps - done) for n, deps in nodes.items() if n not in done}
        raise SystemExit(f"Dependency cycle detected: {cycle}")
    done.update(step)

dest = ROOT / "INDEX.md"

if args.tex is not None:
    tex_bytes = args.tex.read_bytes()
    if hashlib.sha256(tex_bytes).hexdigest() != TEX_SHA256:
        raise SystemExit(f"SHA-256 mismatch for TeX source: {args.tex}")
    src = tex_bytes.decode().splitlines()
    for i in range(85, 3337):
        assert not src[i - 1].strip() or i in lines, (i, src[i - 1])

    out = [
        "# Hexagon 2612.03896v1 Source Index",
        "",
        "Generated from the pinned `2612.03896v1` TeX source (`python3 scripts/graph.py --tex <path> --write`). "
        "Items are numbered in section order by their TeX label line and mapped to nodes in the "
        "[Dependency Graph](DEPENDENCIES.md).",
        "",
        "| Kind | Number | Label | TeX Line | Nodes |",
        "|---|---|---|---|---|",
    ]
    sec = count = number = equations = results = 0
    totals: list[list[int]] = []
    seen: set[tuple[str, str]] = set()
    for i, t in enumerate(src[:3336], 1):
        if t.startswith(r"\section{"):
            sec += 1
            count = 0
            number = 0
            totals.append([0, 0])
        for k, label in re.findall(r"\\label\{(eq|thm|prop|lem):([^}]+)\}", t):
            if (k, label) in seen:
                raise SystemExit(f"Duplicate TeX label {k}:{label}")
            seen.add((k, label))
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
            out.append(f"| {KINDS[k]} | {sec}.{index} | `{k}:{label}` | {i} | {' '.join(lines[i])} |")
    if totals != EXPECTED_SECTION_TOTALS:
        raise SystemExit(f"Unexpected section totals: {totals}")
    data = "\n".join(out) + "\n"
    if args.write:
        dest.write_text(data)
    if dest.read_text() != data:
        raise SystemExit("INDEX.md does not match the pinned TeX source.")
else:
    # Standalone verification of committed INDEX.md against DEPENDENCIES.md.
    totals_by_sec: dict[int, list[int]] = {}
    seen_labels: set[str] = set()
    equations = results = 0
    valid_kinds = set(KINDS.values())
    for row in dest.read_text().splitlines():
        if not row.startswith("|") or row.startswith("|---") or "TeX Line" in row:
            continue
        parts = [cell.strip() for cell in row.strip().strip("|").split("|")]
        if len(parts) != 5:
            raise SystemExit(f"Malformed row in INDEX.md: {row}")
        kind, num, label, line_str, row_nodes = parts
        if kind not in valid_kinds:
            raise SystemExit(f"Unexpected kind `{kind}` in INDEX.md")
        if label in seen_labels:
            raise SystemExit(f"Duplicate label {label} in INDEX.md")
        seen_labels.add(label)
        sec_str, idx_str = num.split(".")
        sec, idx = int(sec_str), int(idx_str)
        line_no = int(line_str)
        if row_nodes != " ".join(lines.get(line_no, [])):
            raise SystemExit(
                f"Node mismatch at TeX line {line_no} ({label}): expected `{' '.join(lines.get(line_no, []))}`, got `{row_nodes}`"
            )
        counts = totals_by_sec.setdefault(sec, [0, 0])
        if kind == "Equation":
            counts[0] += 1
            equations += 1
            if idx != counts[0]:
                raise SystemExit(f"Non-sequential equation number {num} in INDEX.md")
        else:
            counts[1] += 1
            results += 1
            if idx != counts[1]:
                raise SystemExit(f"Non-sequential result number {num} in INDEX.md")
    totals = [totals_by_sec.get(s, [0, 0]) for s in range(1, 6)]
    if totals != EXPECTED_SECTION_TOTALS:
        raise SystemExit(f"Unexpected section totals in INDEX.md: {totals}")

print(
    f"Verified {len(nodes)} dependency nodes, {sum(map(len, nodes.values()))} directed edges, "
    f"{results} numbered results, and {equations} numbered equations (acyclic DAG, no missing edges)."
)
