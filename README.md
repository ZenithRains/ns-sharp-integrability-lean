# Sharp Spatial Integrability for Navier-Stokes Nonuniqueness

[Hexagon 2612.03896v1](https://hexagonmath.org/2612.03896v1) 的 Lean 4 形式化。三个主要结论仍待证明。

* [独立数学陈述](Hexagon/Statement.lean) 仅导入 Mathlib。[作者核对稿](REVIEW.md) 给出定义和量词对照。
* [全文证明依赖图](DEPENDENCIES.md) 和 [公式索引](INDEX.md) 对应公开 v1。

## 本地检查

使用仓库指定的 elan 工具链和固定的 Lake 依赖。

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get Mathlib.Analysis.Fourier.AddCircleMulti Mathlib.Analysis.Calculus.ContDiff.Deriv Mathlib.Analysis.InnerProductSpace.PiL2 Mathlib.MeasureTheory.Integral.Prod Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity
lake build
lake env lean Audit.lean
lake env leanchecker -v Hexagon
python3 scripts/graph.py
```

独立编译无需稿件。公理清单包含目标定义，检查定义所用公理不代表已经证明目标。
