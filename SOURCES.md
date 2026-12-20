# 已适配的公开代码

按具体声明记录实际移植，单纯通过 Mathlib 导入的结果沿用 lake-manifest.json 中的锁定版本。候选库与已纳入构建的文件分开记录。

## OpenAI NavierStokesAndEuler

* [原始代码](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/Euler/LinearEvolutionDeterminant.lean) 与 [Apache 2.0 许可](LICENSES/NavierStokesAndEuler.txt)。
* [FlowVolume.lean](Hexagon/FlowVolume.lean) 的 `matrix_det_deriv` 和 `det_deriv` 按该文件的行列式微分论证改写。使用 Lean 4.36.0，将系数取在单个时刻，允许任意凸时间集，把变分、迹为零和换元分开。未导入其余 Euler 工程。

## PDEAtlas

* [lean-dojo/PDEAtlas](https://github.com/lean-dojo/PDEAtlas/tree/c11d50e04cce483dad4da0d43d70e4bbec6150da) 的原版模块按需放在 [vendor/PDEAtlas](vendor/PDEAtlas)，与本仓库均使用 Lean 4.36.0 及 Mathlib v4.36.0。见 [逐文件版本清单](vendor/PDEAtlas/UPSTREAM.json)、[许可](vendor/PDEAtlas/LICENSE) 与 [署名及例外](vendor/PDEAtlas/NOTICE)。未采用 NOTICE 列出的 42 个另行授权模块。
* [AtlasFlow.lean](Hexagon/AtlasFlow.lean) 以非自治特征流和一阶变分方程为输入，证明由 s 至 t 的流与格点平移交换，欧氏和环面流均保测。空间导数联合连续且有统一界，时间只用连续性。实际的频带漂移仍需满足这些条件。沿路径高阶导数估计应保留局部积分权重，不能直接代入全局 Lipschitz 常数。
* [AtlasHigherEquation.lean](Hexagon/AtlasHigherEquation.lean) 摘取同一提交中 [HigherEstimates.lean 的第 55 至 214 行](https://github.com/lean-dojo/PDEAtlas/blob/c11d50e04cce483dad4da0d43d70e4bbec6150da/PDE/Analysis/ODE/Flow/HigherEstimates.lean#L55-L214)，调整导入并保留原署名。另加入六个同版本原版模块，包括 HigherVariation 与 IntegralEstimates。只用高阶变分方程与沿轨道系数的积分估计，避免引入 CAS 依赖。

## TauCeti

* [FrequencyLocalized.lean](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/PDE/HeatKernel/FrequencyLocalized.lean) 的频带热衰减结论为 [KernelHeat.lean](Hexagon/KernelHeat.lean) 的比较对象。使用 Mathlib 上的独立证明，允许复值符号。把时间 t 紧化到 u = (1+t)⁻¹，用光滑拼接得到紧参数 Schwartz 函数族，再用 Fourier 逆变换连续性。没有直接导入 TauCeti 模块或将其公理用作前提。

## 无奇异线段核

* [SegmentKernel.lean](Hexagon/SegmentKernel.lean) 的线段参数、支撑与散度证明改自 The PaperLib contributors 的 [BogovskiiKernel.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/EllipticBoundarySystems/BogovskiiKernel.lean)。对应 Git blob `4e082c4e09341b33d4725497c1182e4e7d95b7d8` 的 105 至 110、146 至 151、161 至 165、186 至 187、201 至 203、277 至 299、307 至 341、353 至 382、405 至 422、440 至 444、614 至 882 行。[Apache 2.0 许可](LICENSES/PaperLib.txt)。更换命名空间和导入，省去其余 Sobolev 理论，改用紧图和 Mathlib 的含参积分定理。
* 两个迹声明改自 The Tau Ceti contributors 的 [Trace.lean 第 33 至 50 行](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Topology/Algebra/Module/Trace.lean#L33-L50)，Git blob `aac0bba71bd9c4e33c54766659b2691ce3f24bcb`。[Apache 2.0 许可](LICENSES/TauCeti.txt)。两处均为 Lean 4.36.0、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。
* [SegmentUse.lean](Hexagon/SegmentUse.lean) 给出本稿所需的三维归一化、凸包支撑与非零均值形式。仅编译和重放改写后的局部声明及其传递依赖。没有调用含附加公理的 `megatheorem` 或其推论，未对原项目的其余部分作无公理依赖的断言。
