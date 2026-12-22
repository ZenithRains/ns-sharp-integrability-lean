module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# CriticalNS 2612.03896v1 第 1 节

本文件仅导入 Mathlib。末尾三个命题是待证目标。
速度用逐时给定的代表元表示。每个时刻的相等均按空间几乎处处理解。
-/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal NNReal

abbrev Axis := Fin 3
abbrev Torus := UnitAddTorus Axis
abbrev Vec := EuclideanSpace ℝ Axis
abbrev Slice := Torus → Vec
abbrev Velocity := ℝ → Slice

/-- 三个单位圆的归一化 Haar 乘积测度。 -/
def dx : Measure Torus := Measure.pi fun _ : Axis => AddCircle.haarAddCircle

/-- 平坦环面的欧氏商距离。各坐标分别取到最近整数的距离。 -/
def flatDist (x y : Torus) : ℝ := Real.sqrt (∑ j, dist (x j) (y j) ^ 2)

/-- 周期提升的商映射。 -/
def project (y : Axis → ℝ) : Torus := fun j => (y j : UnitAddCircle)

/-- 沿环面的第 j 条坐标线取导数。 -/
def partialX (j : Axis) (f : Torus → ℝ) (x : Torus) : ℝ :=
  deriv (fun h : ℝ => f (x + project (Pi.single j h))) 0

def laplacianX (f : Torus → ℝ) (x : Torus) : ℝ :=
  ∑ j, partialX j (partialX j f) x

def SmoothScalar (ψ : Torus → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun y => ψ (project y))

/-- 在开时间区间 I 内紧支撑的光滑周期测试函数，按零延拓到整条实线。 -/
def Test {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I : Set ℝ) (φ : ℝ → Torus → F) : Prop :=
  ContDiff ℝ ∞ (fun z : ℝ × (Axis → ℝ) => φ z.1 (project z.2)) ∧
  ∃ K : Set ℝ, IsCompact K ∧ K ⊆ I ∧ ∀ t ∉ K, ∀ x, φ t x = 0

def SolenoidalTest (φ : Velocity) : Prop :=
  ∀ t x, ∑ i, partialX i (fun y => φ t y i) x = 0

def timeSpace (I : Set ℝ) : Measure (ℝ × Torus) :=
  (volume.restrict I).prod dx

/-- 逐个紧时间集上的时空 L² 条件，含强可测性。 -/
def LocalL2 (I : Set ℝ) (u : Velocity) : Prop :=
  AEStronglyMeasurable (Function.uncurry u) (timeSpace I) ∧
  ∀ K : Set ℝ, IsCompact K → K ⊆ I → MemLp (Function.uncurry u) 2 (timeSpace K)

def divPair (u : Velocity) (ψ : ℝ → Torus → ℝ) (z : ℝ × Torus) : ℝ :=
  ∑ i, u z.1 z.2 i * partialX i (ψ z.1) z.2

/-- (1.2) 中的被积函数，梯度的第二个指标是微分方向。 -/
def momentumPair (u φ : Velocity) (z : ℝ × Torus) : ℝ :=
  ∑ i, (u z.1 z.2 i * (deriv (fun t => φ t z.2 i) z.1 +
    laplacianX (fun x => φ z.1 x i) z.2) +
    ∑ j, u z.1 z.2 i * u z.1 z.2 j * partialX j (fun x => φ z.1 x i) z.2)

/-- (1.1) 按 (1.2) 理解。压力由无散测试场消去。无外力，黏性为一。
两个积分都显式要求可积，避免不可积时积分的默认值。 -/
def SolvesOn (I : Set ℝ) (u : Velocity) : Prop :=
  LocalL2 I u ∧
  (∀ ψ : ℝ → Torus → ℝ, Test I ψ →
    Integrable (divPair u ψ) (timeSpace I) ∧
    (∫ z, divPair u ψ z ∂timeSpace I) = 0) ∧
  (∀ φ : Velocity, Test I φ → SolenoidalTest φ →
    Integrable (momentumPair u φ) (timeSpace I) ∧
    (∫ z, momentumPair u φ z ∂timeSpace I) = 0)

def MeanZero (u : Velocity) : Prop := ∀ t, (∫ x, u t x ∂dx) = 0

def energy (u : Velocity) (t : ℝ) : ℝ := ∫ x, ‖u t x‖ ^ 2 ∂dx

def AtRest (f : Slice) : Prop := f =ᵐ[dx] 0

def timeSupport (u : Velocity) : Set ℝ := closure {t | ¬ AtRest (u t)}

/-- (1.4) 用差的 Lᵖ 范数趋零表示强连续性。 -/
def ContinuousLp (p : ℝ) (u : Velocity) : Prop :=
  (∀ t, MemLp (u t) (ENNReal.ofReal p) dx) ∧
  ∀ t, Tendsto (fun s => eLpNorm (u s - u t) (ENNReal.ofReal p) dx) (𝓝 t) (𝓝 0)

/-- 空间分布导数 g = ∂ⱼ f，按分量与光滑周期标量测试函数配对。 -/
def WeakPartial (j : Axis) (f g : Slice) : Prop :=
  ∀ i : Axis, ∀ ψ : Torus → ℝ, SmoothScalar ψ →
    (∫ x, g x i * ψ x ∂dx) = -(∫ x, f x i * partialX j ψ x ∂dx)

/-- (1.5) 函数与三个弱偏导数在 Lᵖ 中都连续。 -/
def ContinuousW1p (p : ℝ) (u : Velocity) : Prop :=
  ContinuousLp p u ∧
  ∀ j : Axis, ∃ g : Velocity, ContinuousLp p g ∧ ∀ t, WeakPartial j (u t) (g t)

/-- 空间分布涡量支撑的补集是涡量局部为零的点集。
用所有反对称分量，测试函数的支撑须在该邻域内。 -/
def curlSupport (f : Slice) : Set Torus :=
  {x | ¬ ∃ U : Set Torus, IsOpen U ∧ x ∈ U ∧
    ∀ ψ : Torus → ℝ, SmoothScalar ψ → tsupport ψ ⊆ U → ∀ i j : Axis,
      (∫ y, f y j * partialX i ψ y ∂dx) = (∫ y, f y i * partialX j ψ y ∂dx)}

def superlevel (f : Slice) (r : ℝ) : ℝ := dx.real {x | r < ‖f x‖}

/-- 弱 L³ 拟范数的三次方不超过 C。 -/
def WeakThreeBound (f : Slice) (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ^ 3 * superlevel f r ≤ C

def WeakThree (f : Slice) : Prop :=
  AEStronglyMeasurable f dx ∧ ∃ C : ℝ, WeakThreeBound f C

/-- ε 控制差的拟范数的三次方，邻域在闭区间内取。 -/
def ContinuousWeakThreeOn (J : Set ℝ) (u : Velocity) : Prop :=
  (∀ t ∈ J, WeakThree (u t)) ∧
  ∀ t ∈ J, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[J] t, WeakThreeBound (u s - u t) ε

/-- (1.3) 至 (1.6) 和第 2 页的空间均值约定。所有时间和指数共用 u。 -/
def Profile (E : ℝ → ℝ) (u : Velocity) : Prop :=
  SolvesOn univ u ∧ MeanZero u ∧ (∀ t, energy u t = E t) ∧
  timeSupport u = tsupport E ∧
  (∀ q : ℝ, 1 ≤ q → q < 3 → ContinuousLp q u) ∧
  (∀ p : ℝ, 1 ≤ p → p < 3 / 2 → ContinuousW1p p u) ∧
  ∀ t, 0 < E t → ¬ WeakThree (u t)

def LipEnergy (E : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ E t) ∧ HasCompactSupport E ∧ ∃ L : ℝ≥0, LipschitzWith L E

def supEnergy (E : ℝ → ℝ) : ℝ := ⨆ t : ℝ, |E t|

/-- 第 2 页定理 1.1。 -/
def Theorem11 : Prop :=
  ∀ E : ℝ → ℝ, (∀ t, 0 ≤ E t) → ContDiff ℝ ∞ E → HasCompactSupport E →
    ∃ u : Velocity, Profile E u

/-- 第 3 页定理 1.2。(1.7) 字面采用开球闭包，半径为零时它是空集。 -/
def Theorem12 : Prop :=
  ∀ E : ℝ → ℝ, LipEnergy E → ∀ x₀ : Torus, ∀ c : ℝ, 0 < c →
    c * Real.sqrt (1 + supEnergy E) < 1 / 40 →
    ∃ u : Velocity, Profile E u ∧
      ∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * Real.sqrt (E t)}

/-- 第 3 页命题 1.3。方程只在开区间上给出，结论包括两个端点。
不假设均值为零、能量不等式或额外正则性。 -/
def Proposition13 : Prop :=
  ∀ T : ℝ, 0 < T → ∀ u : Velocity, SolvesOn (Ioo 0 T) u →
    ContinuousWeakThreeOn (Icc 0 T) u → AtRest (u 0) →
      ∀ t ∈ Icc 0 T, AtRest (u t)

end CriticalNS
