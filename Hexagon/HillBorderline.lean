module

public import Hexagon.HillMass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 欧氏速度的临界尾部。任意两个外半径之间的质量按半径之比的对数增长。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Hill

open MeasureTheory Set Filter Metric Real
open scoped ENNReal

variable {ξ x : Vec} {A B : ℝ}

theorem V_outside_sq (hξ : ‖ξ‖ = 1) (hx : 1 ≤ ‖x‖) :
    ‖V ξ x‖ ^ 2 = (‖x‖ ^ 2 + 3 * z ξ x ^ 2) / (4 * ‖x‖ ^ 8) := by
  have h := q_outside hξ hx
  simp only [q, k, cut_outside hx, mul_zero, zero_mul, sub_zero, add_zero] at h
  calc
    _ = 2 * ((‖x‖ ^ 2 + 3 * z ξ x ^ 2) / (8 * ‖x‖ ^ 8)) := by linarith
    _ = _ := by ring

theorem V_two_sided (hξ : ‖ξ‖ = 1) (hx : 1 ≤ ‖x‖) :
    (1 / 2 : ℝ) * (‖x‖ ^ 3)⁻¹ ≤ ‖V ξ x‖ ∧ ‖V ξ x‖ ≤ (‖x‖ ^ 3)⁻¹ := by
  have hx' := zero_lt_one.trans_le hx
  have hz := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg x)).2 (z_bound hξ x)
  rw [sq_abs] at hz
  constructor
  · apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).1
    rw [V_outside_sq hξ hx]
    field_simp
    nlinarith [sq_nonneg (z ξ x)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [V_outside_sq hξ hx]
  field_simp
  nlinarith

theorem inverse_cube_annulus (hA : 0 < A) (hB : A ≤ B) :
    (∫ x : Vec in {x | ‖x‖ ∈ Ioc A B}, (‖x‖ ^ 3)⁻¹) = 4 * π * log (B / A) := by
  have hs : MeasurableSet {x : Vec | ‖x‖ ∈ Ioc A B} :=
    measurableSet_Ioc.preimage continuous_norm.measurable
  have hi : Ioc A B ⊆ Ioi (0:ℝ) := fun _ hr => hA.trans hr.1
  rw [← integral_indicator hs]
  change (∫ x : Vec, ((fun y => ‖y‖) ⁻¹' Ioc A B).indicator
    ((fun r : ℝ => (r ^ 3)⁻¹) ∘ (fun y => ‖y‖)) x) = _
  simp_rw [indicator_comp_right]
  rw [radial_integral, ← integral_inv_of_pos hA (hA.trans_le hB),
    intervalIntegral.integral_of_le hB]
  conv_rhs => rw [← inter_eq_self_of_subset_right hi, ← setIntegral_indicator measurableSet_Ioc]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : 0 < r := hr
  by_cases h : r ∈ Ioc A B
  · rw [indicator_of_mem h, indicator_of_mem h]
    field_simp
  rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

theorem V_annulus_mass (hξ : ‖ξ‖ = 1) (hA : 1 ≤ A) (hB : A ≤ B) :
    2 * π * log (B / A) ≤ (∫ x in {x | ‖x‖ ∈ Ioc A B}, ‖V ξ x‖) ∧
    (∫ x in {x | ‖x‖ ∈ Ioc A B}, ‖V ξ x‖) ≤ 4 * π * log (B / A) := by
  let S := {x : Vec | ‖x‖ ∈ Ioc A B}
  have hs : MeasurableSet S := measurableSet_Ioc.preimage continuous_norm.measurable
  have hb : S ⊆ closedBall 0 B := fun _ hx => by
    rw [mem_closedBall, dist_zero_right]
    exact hx.2
  have hv : IntegrableOn (fun x => ‖V ξ x‖) S :=
    ((V_continuous ξ).norm.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 B)).mono_set hb
  have hi : IntegrableOn (fun x : Vec => (‖x‖ ^ 3)⁻¹) S := by
    have hu : IntegrableOn (fun _ : Vec => (1 : ℝ)) S :=
      integrableOn_const (measure_mono hb |>.trans_lt measure_closedBall_lt_top).ne
    apply Integrable.mono' hu ((continuous_norm.measurable.pow_const (3 : ℕ)).inv.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hs] with x hx
    change ‖(‖x‖ ^ 3)⁻¹‖ ≤ 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (hA.trans hx.1.le))
  have ht := inverse_cube_annulus (zero_lt_one.trans_le hA) hB
  have h := setIntegral_mono_on (hi.const_mul (1/2)) hv hs
    (fun _ hx => (V_two_sided hξ (hA.trans hx.1.le)).1)
  rw [integral_const_mul] at h
  constructor
  · refine le_trans ?_ h
    rw [show (∫ x in S, (‖x‖ ^ 3)⁻¹) = _ from ht]
    exact le_of_eq (by ring)
  exact (setIntegral_mono_on hv hi hs
    (fun _ hx => (V_two_sided hξ (hA.trans hx.1.le)).2)).trans_eq ht

theorem V_not_integrable (hξ : ‖ξ‖ = 1) : ¬Integrable (V ξ) := by
  intro hi
  let M := ∫ x, ‖V ξ x‖
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  let B := exp ((M + 1) / (2 * π))
  have hB : 1 ≤ B := one_le_exp_iff.mpr (by positivity)
  have h : 2 * π * log (B / 1) ≤ M :=
    (V_annulus_mass hξ le_rfl hB).1.trans
      (integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun _ => norm_nonneg _) hi.norm)
  rw [div_one, show B = exp _ from rfl, log_exp, mul_div_cancel₀ _ (by positivity)] at h
  linarith

end Hexagon.Hill
