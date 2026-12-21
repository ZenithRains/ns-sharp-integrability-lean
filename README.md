# Sharp Spatial Integrability for Navier-Stokes Nonuniqueness

[Hexagon 2612.03896v1](https://hexagonmath.org/2612.03896v1) 的 Lean 4 形式化。[定理 1.2、1.1](Hexagon/Existence.lean)、[命题 1.3](Hexagon/EndpointUniqueness.lean)、[一般迭代命题 2.1](Hexagon/DampedSingleIteration.lean) 和 [命题 4.2](Hexagon/Quantitative.lean) 均已通过编译和内核重放。

```lean
import Hexagon.Quantitative
import Hexagon.DampedSingleIteration
import Hexagon.EndpointUniqueness

#check Hexagon.theorem12
#check Hexagon.theorem11
#check Hexagon.proposition13
#check Hexagon.proposition21
#check Hexagon.proposition42
#print axioms Hexagon.theorem12
#print axioms Hexagon.theorem11
#print axioms Hexagon.proposition13
#print axioms Hexagon.proposition21
#print axioms Hexagon.proposition42
```

三个第 1 节目标分别以 `Hexagon.Theorem12`、`Hexagon.Theorem11`、`Hexagon.Proposition13` 为完整类型。命题 4.2 的上下界采用同一个解，常数先于时间选定。上列证明的传递公理仅有 `propext`、`Classical.choice` 和 `Quot.sound`。请将陈述与作者核对稿一并审阅。

* [独立数学陈述](Hexagon/Statement.lean) 仅导入 Mathlib。[作者核对稿](REVIEW.md) 给出定义和量词对照。
* [全文证明依赖图](DEPENDENCIES.md) 和 [公式索引](INDEX.md) 对应公开 v1。

## 本地检查

使用仓库指定的 elan 工具链和固定的 Lake 依赖。直接复用的公开文件和改写来源见 [SOURCES.md](SOURCES.md)。

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get $(awk '/^(public )?import Mathlib[.]/{print $NF}' Hexagon/*.lean $(find vendor -name '*.lean') | sort -u)
lake build
lake env python3 scripts/check.py
python3 scripts/graph.py
```

第三个命令构建全部模块。检查脚本用 `lean Audit.lean` 核对公理白名单，校验上游文件，按依赖顺序用 [Lean.Replay](scripts/Replay.lean) 在共享的外部库环境重放本地与纳入的上游模块，再检查所有安全声明的传递公理。仅编译器生成的 `_unsafe_rec` 辅助实现不作证明重放，逐项列名。需要逐模块的独立交叉重放时加用 `lake env python3 scripts/check.py --per-module`，会额外串行调用原生 `leanchecker -v`。独立编译无需稿件。公理清单包含目标定义，检查定义所用公理不代表已经证明目标。
