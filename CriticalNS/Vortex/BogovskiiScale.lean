module

public import CriticalNS.Vortex.BogovskiiMass
public import CriticalNS.Transport.HillMass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 位移球的精确矩，以及对三维归一化密度的端点估计。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii

open Set Filter Metric MeasureTheory
open scoped ContDiff Topology Real

variable {R A B U V : ℝ} {ρ f : Vec → ℝ} {w : ℝ → ℝ}

/-- 三维位移球的一阶矩。 -/
theorem integral_displacement (hR : 0 ≤ R) :
    (∫ z in closedBall (0 : Vec) R, ‖z‖) = π * R^4 := by
  let g := (Iic R).indicator (fun r => r)
  have he : (closedBall (0 : Vec) R).indicator (fun x => ‖x‖) = fun x => g ‖x‖ := by
    funext x
    simp only [g,indicator,mem_closedBall,dist_zero_right,mem_Iic]
  have h : (∫ r in Ioi (0:ℝ), r^2*g r) = ∫ r in (0:ℝ)..R, r^3 := by
    rw [intervalIntegral.integral_of_le hR, ← Ioi_inter_Iic,
      ← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    by_cases hr : r ∈ Iic R
    · simp only [g,indicator_of_mem hr]
      ring
    · simp only [g,indicator_of_notMem hr,mul_zero]
  rw [← integral_indicator measurableSet_closedBall,he,Hill.radial_integral g,h,integral_pow]
  norm_num
  ring

theorem norm_weighted_id (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 B) (hAB : 0 ≤ A+B)
    (hρ : ∀ x, ‖ρ x‖ ≤ U) (hf : ∀ x, ‖f x‖ ≤ V) (hw : Continuous w) (x : Vec) :
    ‖weighted w ρ f id x‖ ≤ (∫ t in (0:ℝ)..1, ‖w t‖) * ((U*V) * (π*(A+B)^4)) := by
  rw [← integral_displacement hAB]
  exact norm_weighted hsρ hsf hρ hf continuous_id hw x

theorem density_tsupport (hR : 0 < R) :
    tsupport (density hR) = closedBall 0 (R/16) := by
  rw [density,tsupport,Hill.Kernel.support_normed_eq,closure_ball _ (ne_of_gt (Hill.bump _).rOut_pos)]
  rfl

theorem integral_norm_density (hR : 0 < R) : (∫ x, ‖density hR x‖) = 1 := by
  simp_rw [Real.norm_of_nonneg (density_nonneg hR _)]
  exact density_unit hR

def densityUpper : ℝ :=
  1 / ∫ y, (Hill.bump (show 0 < (1:ℝ)/16 by norm_num)).raw y

theorem densityUpper_pos : 0 < densityUpper :=
  div_pos one_pos ((Hill.bump _).integral_pos (μ := volume))

theorem norm_density (hR : 0 < R) (x : Vec) :
    ‖density hR x‖ ≤ (R^3)⁻¹ * densityUpper := by
  rw [Real.norm_of_nonneg (density_nonneg hR _),density_rescale]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold density densityUpper Hill.Kernel.normed
  refine div_le_div_of_nonneg_right ?_ ((Hill.bump _).integral_pos (μ := volume)).le
  exact ((ContDiffBumpBase.ofInnerProductSpace Vec).mem_Icc 2 _).2

theorem integral_norm_weighted_density (hR : 0 < R)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 R) (hw : Continuous w) :
    (∫ x, ‖weighted w (density hR) f id x‖) ≤
      (∫ t in (0:ℝ)..1, ‖w t‖) * (17/16) * R * ∫ y, ‖f y‖ := by
  refine le_trans (integral_norm_weighted_id (density_smooth hR) hf
    (density_tsupport hR).subset hs (by positivity) hw) ?_
  rw [integral_norm_density]
  exact le_of_eq (by ring)

theorem norm_weighted_density (hR : 0 < R) (hs : tsupport f ⊆ closedBall 0 R)
    (hf : ∀ x, ‖f x‖ ≤ V) (hw : Continuous w) (x : Vec) :
    ‖weighted w (density hR) f id x‖ ≤
      (∫ t in (0:ℝ)..1, ‖w t‖) * (densityUpper*π*(17/16)^4) * R * V := by
  refine le_trans (norm_weighted_id (density_tsupport hR).subset hs (by positivity)
    (norm_density hR) hf hw x) ?_
  exact le_of_eq (by field_simp; ring)

theorem integral_norm_weighted_one (hR : 0 < R)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 R) :
    (∫ x, ‖weighted (fun _ => 1) (density hR) f id x‖) ≤ (17/16) * R * ∫ y, ‖f y‖ := by
  simpa only [integral_weight_one,one_mul] using
    integral_norm_weighted_density hR hf hs (show Continuous (fun _ : ℝ => (1:ℝ)) from continuous_const)

theorem integral_norm_weighted_time (hR : 0 < R)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 R) :
    (∫ x, ‖weighted id (density hR) f id x‖) ≤ (17/32) * R * ∫ y, ‖f y‖ := by
  have h := integral_norm_weighted_density hR hf hs (show Continuous (id : ℝ → ℝ) from continuous_id)
  rw [integral_weight_id] at h
  exact h.trans_eq (by ring)

end CriticalNS.Bogovskii
