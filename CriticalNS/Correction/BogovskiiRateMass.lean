module

public import CriticalNS.Correction.BogovskiiRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 半径导数的绝对质量与尺度无关。线段长度保留输入支撑半径。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set MeasureTheory Metric
open scoped ContDiff Real

variable {r b V : ℝ} {f w : Vec → ℝ}

def densityRateMass := mass rateProfile

theorem densityRateMass_nonneg : 0 ≤ densityRateMass :=
  integral_nonneg fun _ => norm_nonneg _

theorem mass_densityRate (hr : 0 < r) : mass (densityRate hr) = densityRateMass := by
  unfold densityRateMass mass
  simp_rw [densityRate,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (r ^ 3)⁻¹)]
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y => ‖rateProfile y‖) hr.le]
  simp only [Vec,Axis,finrank_euclideanSpace_fin,smul_eq_mul]
  field_simp

theorem integral_norm_weighted_rate (hr : 0 < r) (hb : 0 ≤ b)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 b)
    {W : ℝ → ℝ} (hw : Continuous W) :
    (∫ x, ‖weighted W (densityRate hr) f id x‖) ≤
      (∫ t in (0:ℝ)..1, ‖W t‖) * (r/16 + b) * densityRateMass * ∫ y, ‖f y‖ := by
  refine (integral_norm_weighted_id (densityRate_smooth hr) hf
    (densityRate_tsupport hr) hs (by positivity) hw).trans_eq ?_
  rw [← mass_densityRate hr,mass]
  ring

theorem norm_weighted_rate (hr : 0 < r) (hb : 0 ≤ b)
    (hs : tsupport f ⊆ closedBall 0 b)
    (hf : ∀ y, ‖f y‖ ≤ V) {W : ℝ → ℝ} (hw : Continuous W) (x : Vec) :
    ‖weighted W (densityRate hr) f id x‖ ≤
      (∫ t in (0:ℝ)..1, ‖W t‖) * ((r ^ 3)⁻¹ * densityRateTop * V) *
        (π*(r/16 + b)^4) := by
  refine (norm_weighted_id (densityRate_tsupport hr) hs (by positivity)
    (fun y => (Real.norm_eq_abs _).le.trans (densityRate_bound hr hr le_rfl y)) hf hw x).trans_eq ?_
  ring

theorem integral_norm_weighted_time_rate (hr : 0 < r)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 r) :
    (∫ x, ‖weighted id (densityRate hr) f id x‖) ≤
      (17/32) * r * densityRateMass * ∫ y, ‖f y‖ := by
  refine (integral_norm_weighted_rate hr hr.le hf hs
    (show Continuous (id : ℝ → ℝ) from continuous_id)).trans_eq ?_
  rw [integral_weight_id]
  ring

theorem norm_weighted_time_rate (hr : 0 < r) (hs : tsupport f ⊆ closedBall 0 r)
    (hf : ∀ y, ‖f y‖ ≤ V) (x : Vec) :
    ‖weighted id (densityRate hr) f id x‖ ≤
      (1/2) * (densityRateTop * π * (17/16)^4) * r * V := by
  refine (norm_weighted_rate hr hr.le hs hf
    (show Continuous (id : ℝ → ℝ) from continuous_id) x).trans_eq ?_
  rw [integral_weight_id]
  field_simp
  ring
end CriticalNS.Bogovskii
