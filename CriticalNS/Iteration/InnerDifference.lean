module

public import CriticalNS.Iteration.InnerSeparation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 第 8 层闭球上的投影差。任取 8<a<13，局部余项与全局质量分别计价。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open Set Metric MeasureTheory Hill Bogovskii Chart Radial HarmonicMean
open scoped ContDiff Real

variable {D R a : ℝ} {z : Slice} {x : Torus}

def innerWidth (n : ℕ) (a : ℝ) := (a-8)*zeta n

def innerFarCost (n : ℕ) (a : ℝ) :=
  projectionScale (innerWidth n a)⁻¹ * innerInputCost n / (innerWidth n a)^3

def innerNearCost (n : ℕ) (a : ℝ) :=
  remainderScale (innerWidth n a)⁻¹ * (innerWidth n a)^2 * (4*√3 * innerJetCost n a 2)

def innerDiffCost (n : ℕ) (a : ℝ) := innerFarCost n a + innerNearCost n a

theorem innerWidth_pos (n : ℕ) (ha : 8 < a) : 0 < innerWidth n a :=
  mul_pos (sub_pos.mpr ha) (zeta_pos n)

theorem innerFarCost_nonneg (n : ℕ) (ha : 8 < a) : 0 ≤ innerFarCost n a := by
  have hw := innerWidth_pos n ha
  exact div_nonneg (mul_nonneg (projectionScale_nonneg (by positivity))
    (innerInputCost_nonneg _)) (by positivity)

theorem innerNearCost_nonneg (n : ℕ) (ha : 8 < a) (ha' : a < 13) : 0 ≤ innerNearCost n a := by
  have hw := innerWidth_pos n ha
  exact mul_nonneg (mul_nonneg (remainderScale_nonneg (by positivity)) (sq_nonneg _))
    (mul_nonneg (by positivity) (innerJetCost_nonneg n (by linarith) ha' 2))

theorem innerDiffCost_nonneg (n : ℕ) (ha : 8 < a) (ha' : a < 13) : 0 ≤ innerDiffCost n a :=
  add_nonneg (innerFarCost_nonneg n ha) (innerNearCost_nonneg n ha ha')

theorem innerWidth_small (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (ha : 8 < a) (ha' : a < 13) :
    innerWidth n a * R / D < 1/2 := by
  have hw := (layer_width n hR (by norm_num : (0:ℝ) ≤ 8) ha (by linarith)).2
  exact (div_le_div_of_nonneg_right hw (by linarith : 0 ≤ D)).trans_lt
    (layer_small n hR hD (by norm_num) (by norm_num))

theorem innerWidth_cover (n : ℕ) (hd : 0 < D) (hx : D * flatDist x 0 ≤ layer n R 8)
    {y : Torus} (hy : D * flatDist y x < innerWidth n a * R) :
    D * flatDist y 0 ≤ layer n R a := by
  unfold innerWidth at hy
  linarith [layer_gap n R 8 a, mul_le_mul_of_nonneg_left (flatDist_triangle y x 0) hd.le]

theorem innerInput_physical_mass (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z) :
    physicalL1 D (innerInput n hR hD z) ≤ innerInputCost n * physicalL1 D z := by
  have hd : 0 < D := by linarith
  unfold physicalL1
  exact (mul_le_mul_of_nonneg_left (innerInput_mass n hR hD hz)
    (by positivity : 0 ≤ D^3)).trans_eq (mul_left_comm _ _ _)

theorem innerdiff_input (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (ha : 8 < a) (ha' : a < 13) (hx : D * flatDist x 0 ≤ layer n R 8) :
    ‖leray (innerInput n hR hD z) x‖ + R * ‖spatialGradient D (leray (innerInput n hR hD z)) x‖ ≤
      innerDiffCost n a * (physicalL1 D z / R^3) := by
  have hd : 0 < D := by linarith
  have hw := innerWidth_pos n ha
  have hJ := innerJetCost_nonneg n (by linarith) ha' 2
  have hZ : 0 ≤ physicalL1 D z :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have h := leray_local_physical (x := x) hd hR.le (mul_pos hw hR) (innerWidth_small n hR hD ha ha')
    (innerInput_smooth n hR hD hz)
    (by positivity : 0 ≤ 4*√3 * innerJetCost n a 2 / R^5 * physicalL1 D z)
    (fun y hy => innerInput_laplacian_bound n hR hD hz (by linarith) ha'
      (innerWidth_cover n hd hx hy))
  rw [show R / (innerWidth n a * R) = (innerWidth n a)⁻¹ by field_simp] at h
  refine (h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (innerInput_physical_mass n hR hD hz)
      (by positivity : 0 ≤ (innerWidth n a * R)^3))
    (projectionScale_nonneg (by positivity))) le_rfl)).trans_eq ?_
  rw [innerDiffCost,innerFarCost,innerNearCost,add_mul]
  congr 1 <;> field_simp

theorem leray_innerInput (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z) :
    leray (innerInput n hR hD z) = leray (unitLocal (div_pos hR (by linarith : 0 < D))
      (layerCut n D R 13 17) z) - leray z := by
  have hd : 0 < D := by linarith
  have h₀ := (layer_bounds n hR hd (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
  exact leray_sub (unitLocal_smooth (div_pos hR hd) h₀ (layer_small n hR hD (by norm_num) (by norm_num))
    (layerCut_smooth n hR hD (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 17) (by norm_num))
    (layerCut_outside n hR hd (by norm_num)) hz) hz

theorem innerdiff_of_layer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (hp : leray z = z) (ha : 8 < a) (ha' : a < 13)
    (hx : D * flatDist x 0 ≤ layer n R 8) :
    let d := leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z) - z
    ‖d x‖ + R * ‖spatialGradient D d x‖ ≤ innerDiffCost n a * (physicalL1 D z / R^3) := by
  have h := innerdiff_input n hR hD hz ha ha' hx
  rw [leray_innerInput n hR hD hz,hp] at h
  exact h

theorem innerdiff (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (hp : leray z = z) (hx : D * flatDist x 0 ≤ layer n R 8) :
    let d := leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z) - z
    ‖d x‖ + R * ‖spatialGradient D d x‖ ≤ innerDiffCost n 11 * (physicalL1 D z / R^3) :=
  innerdiff_of_layer n hR hD hz hp (by norm_num) (by norm_num) hx

theorem innerdiff_of_mass (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (hp : leray z = z) (hx : D * flatDist x 0 ≤ layer n R 8)
    {N : ℝ} (hN : physicalL1 D z ≤ N) :
    let d := leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z) - z
    ‖d x‖ + R * ‖spatialGradient D d x‖ ≤ innerDiffCost n 11 * (N / R^3) :=
  (innerdiff n hR hD hz hp hx).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hN (by positivity)) (innerDiffCost_nonneg n (by norm_num) (by norm_num)))
end CriticalNS.Fourier
