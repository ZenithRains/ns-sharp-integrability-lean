module

public import CriticalNS.Iteration.MeanControl
public import CriticalNS.Iteration.UnitTestDecay
public import CriticalNS.Iteration.InnerDifference
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 沿线段先积分投影测试核，避免将截断梯度的整个代价计入全局质量。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open Set Metric MeasureTheory Hill Bogovskii Chart Radial HarmonicMean
open scoped ContDiff Real

variable {D R a : ℝ} {z : Slice} {x : Torus}

def innerSlope (a : ℝ) := (a-8) * Radial.cost 1 / 4

def innerRayCost (n : ℕ) (a : ℝ) :=
  meanScale (rayCost (innerSlope a)) (innerWidth n a)⁻¹ / (innerWidth n a)^3

def innerDecayCost (n : ℕ) (a : ℝ) := innerRayCost n a + innerNearCost n a

theorem innerSlope_nonneg (ha : 8 < a) : 0 ≤ innerSlope a :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr ha.le) (Radial.cost_nonneg _)) (by norm_num)

theorem innerRayCost_nonneg (n : ℕ) (ha : 8 < a) : 0 ≤ innerRayCost n a := by
  have hw := innerWidth_pos n ha
  exact div_nonneg (add_nonneg (rayCost_nonneg weight_smooth weight_tsupport.subset
    (innerSlope_nonneg ha)) (mul_nonneg (by positivity) (norm_nonneg _))) (by positivity)

theorem innerDecayCost_nonneg (n : ℕ) (ha : 8 < a) (ha' : a < 13) : 0 ≤ innerDecayCost n a :=
  add_nonneg (innerRayCost_nonneg n ha) (innerNearCost_nonneg n ha ha')

theorem innerSlope_le (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (ha : 8 < a) (y : Torus) :
    innerWidth n a * R / D * ‖gradientX (layerCut n D R 13 17) y‖ ≤ innerSlope a := by
  have hd : 0 < D := by linarith
  have hh := layerCut_gradient n hR hD (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num) y
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le,inv_mul_le_iff₀ hd] at hh
  have ht := div_pos (mul_pos (innerWidth_pos n ha) hR) hd
  refine (mul_le_mul_of_nonneg_left hh ht.le).trans_eq ?_
  have hz := zeta_pos n
  rw [layerCutCost,layerFactor,innerSlope,innerWidth,pow_one]
  norm_num
  field_simp

theorem innerRay_radius (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hx : D * flatDist x 0 ≤ layer n R 8) : layer n R 17 / D + flatDist x 0 < 1/2 := by
  have hd : 0 < D := by linarith
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ hd]
  linarith [(layer_range n hR (i := 17) (by norm_num) (by norm_num)).2,
    (layer_range n hR (i := 8) (by norm_num) (by norm_num)).2]

theorem innerInput_mean (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (ha : 8 < a) (ha' : a < 13) (hx : D * flatDist x 0 ≤ layer n R 8)
    (K : Vec → ℝ) (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ closedBall 0 1) :
    ‖mean K (innerWidth n a * R / D) (leray (innerInput n hR hD z)) x‖ ≤
      rayCost (innerSlope a) K * (physicalL1 D z / (innerWidth n a * R)^3) := by
  have hd : 0 < D := by linarith
  have hw := innerWidth_pos n ha
  have h₀ := (layer_bounds n hR hd (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
  have hχ := layerCut_smooth n hR hD (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num)
  refine (norm_mean_leray_unitLocal_sub (div_pos hR hd) h₀ (layer_small n hR hD
    (by norm_num) (by norm_num)) (div_pos (mul_pos hw hR) hd) (innerWidth_small n hR hD ha ha')
    hK hs (innerRay_radius n hR hD hx) hχ (layerCut_outside n hR hd (by norm_num))
    (cutoff_mem _ _ _) (innerSlope_nonneg ha) (innerSlope_le n hR hD ha) hz).trans_eq ?_
  rw [physicalL1,div_pow]
  field_simp

theorem innerdiff_decay_input (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (ha : 8 < a) (ha' : a < 13) (hx : D * flatDist x 0 ≤ layer n R 8) :
    ‖leray (innerInput n hR hD z) x‖ + R * ‖spatialGradient D (leray (innerInput n hR hD z)) x‖ ≤
      innerDecayCost n a * (physicalL1 D z / R^3) := by
  have hd : 0 < D := by linarith
  have hw := innerWidth_pos n ha
  have hJ := innerJetCost_nonneg n (by linarith) ha' 2
  have hZ : 0 ≤ physicalL1 D z :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have h := local_of_means_all (x := x) (C := rayCost (innerSlope a)) hd hR.le (mul_pos hw hR)
    (smooth_leray (innerInput_smooth n hR hD hz))
    (by positivity : 0 ≤ physicalL1 D z / (innerWidth n a * R)^3)
    (by positivity : 0 ≤ 4*√3 * innerJetCost n a 2 / R^5 * physicalL1 D z)
    (fun y hy => innerInput_laplacian_bound n hR hD hz (by linarith) ha'
      (innerWidth_cover n hd hx hy)) (innerInput_mean n hR hD hz ha ha' hx)
  rw [show R / (innerWidth n a * R) = (innerWidth n a)⁻¹ by field_simp] at h
  refine h.trans_eq ?_
  rw [innerDecayCost,innerRayCost,innerNearCost,add_mul]
  congr 1 <;> field_simp

theorem innerdiff_decay (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (hp : leray z = z) (ha : 8 < a) (ha' : a < 13)
    (hx : D * flatDist x 0 ≤ layer n R 8) :
    let d := leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z) - z
    ‖d x‖ + R * ‖spatialGradient D d x‖ ≤ innerDecayCost n a * (physicalL1 D z / R^3) := by
  have h := innerdiff_decay_input n hR hD hz ha ha' hx
  rw [leray_innerInput n hR hD hz,hp] at h
  exact h
end CriticalNS.Fourier
