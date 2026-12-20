# 已适配的公开代码

按具体声明记录实际移植，单纯通过 Mathlib 导入的结果沿用 lake-manifest.json 中的锁定版本。候选库与已纳入构建的文件分开记录。

## OpenAI NavierStokesAndEuler

* [原始代码](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/Euler/LinearEvolutionDeterminant.lean) 与 [Apache 2.0 许可](LICENSES/NavierStokesAndEuler.txt)。
* [FlowVolume.lean](Hexagon/FlowVolume.lean) 的 `matrix_det_deriv` 和 `det_deriv` 按该文件的行列式微分论证改写。使用 Lean 4.36.0，将系数取在单个时刻，允许任意凸时间集，把变分、迹为零和换元分开。未导入其余 Euler 工程。

## PDEAtlas

* [lean-dojo/PDEAtlas](https://github.com/lean-dojo/PDEAtlas/tree/c11d50e04cce483dad4da0d43d70e4bbec6150da) 的原版模块按需放在 [vendor/PDEAtlas](vendor/PDEAtlas)，与本仓库均使用 Lean 4.36.0 及 Mathlib v4.36.0。见 [逐文件版本清单](vendor/PDEAtlas/UPSTREAM.json)、[许可](vendor/PDEAtlas/LICENSE) 与 [署名及例外](vendor/PDEAtlas/NOTICE)。未采用 NOTICE 列出的 42 个另行授权模块。
* [AtlasFlow.lean](Hexagon/AtlasFlow.lean) 以非自治特征流和一阶变分方程为输入，证明由 s 至 t 的流与格点平移交换，欧氏和环面流均保测。空间导数联合连续且有统一界，时间只用连续性。实际的频带漂移仍需满足这些条件。沿路径高阶导数估计应保留局部积分权重，不能直接代入全局 Lipschitz 常数。
