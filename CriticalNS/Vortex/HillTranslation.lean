module

public import CriticalNS.Transport.HillSmooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! 利用直线积分得到全局和远场的速度平移界。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

variable {ξ x y h : Vec}

theorem line_formula (hξ : ‖ξ‖ = 1) (hh : ‖h‖ = 1) (x : Vec) {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..t, dV ξ (x + r • h) h) = V ξ (x + t • h) - V ξ x := by
  have hc : Continuous (fun r : ℝ => x + r • h) := continuous_const.add
    (continuous_id.smul continuous_const)
  have hm := (dV_measurable ξ h).comp hc.measurable
  have hi : IntervalIntegrable (fun r : ℝ => dV ξ (x + r • h) h) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact (integrable_const (μ := volume.restrict (Ioc 0 t)) (22 : ℝ)).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun r =>
        (dV_decay hξ _ hh).trans (div_le_self (by norm_num) (one_le_pow₀ (R_one _))))
  have he := integral_deriv_off_finite (unit_line_finite x hh)
    ((V_continuous ξ).comp hc) ht hi (fun r _ hr => deriv_V (line_deriv x h r) hr ξ)
  simpa only [Function.comp_apply, zero_smul, add_zero] using he

theorem velocity_line_bound (hξ : ‖ξ‖ = 1) (hh : ‖h‖ = 1) (x : Vec) {t C : ℝ}
    (ht : 0 ≤ t) (hb : ∀ r ∈ Ioc 0 t, 22 / R (x + r • h) ^ 4 ≤ C) :
    ‖V ξ (x + t • h) - V ξ x‖ ≤ C * t := by
  rw [← line_formula hξ hh x ht]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun r => dV ξ (x + r • h) h) (C := C) (fun r hr =>
      (dV_decay hξ _ hh).trans (hb r (by rwa [uIoc_of_le ht] at hr)))
  simpa only [sub_zero, abs_of_nonneg ht] using he

theorem segment_direction {x y : Vec} (hxy : x ≠ y) :
    ∃ h : Vec, ‖h‖ = 1 ∧ y = x + ‖y - x‖ • h := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  refine ⟨‖y - x‖⁻¹ • (y - x), ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  · rw [smul_inv_smul₀ hn.ne', add_sub_cancel]

theorem V_lipschitz (hξ : ‖ξ‖ = 1) : LipschitzWith 22 (V ξ) := by
  apply LipschitzWith.of_dist_le_mul
  intro y x
  by_cases hxy : x = y
  · simp [hxy]
  obtain ⟨h, hh, he⟩ := segment_direction hxy
  have h1 := velocity_line_bound hξ hh x (norm_nonneg (y - x)) (C := 22)
    (fun _ _ => div_le_self (by norm_num) (one_le_pow₀ (R_one _)))
  rw [← he] at h1
  simpa [dist_eq_norm] using h1

theorem R_shift (x y : Vec) (hy : ‖y‖ ≤ 1) : R x ≤ 2 * R (x + y) := by
  rw [R]
  have h := norm_sub_norm_le x (-y)
  rw [norm_neg, sub_neg_eq_add] at h
  exact max_le (by linarith [R_one (x + y)])
    (by linarith [norm_le_R (x + y), R_one (x + y)])

theorem V_translate (hξ : ‖ξ‖ = 1) (hxy : ‖y - x‖ ≤ 1) :
    ‖V ξ y - V ξ x‖ ≤ 352 / R x ^ 4 * ‖y - x‖ := by
  by_cases he : x = y
  · simp [he]
  obtain ⟨h, hh, he⟩ := segment_direction he
  have h1 (r : ℝ) (hr : r ∈ Ioc 0 ‖y - x‖) :
      22 / R (x + r • h) ^ 4 ≤ 352 / R x ^ 4 := by
    have hu := R_shift x (r • h) (by
      rw [norm_smul, Real.norm_of_nonneg hr.1.le, hh, mul_one]
      exact hr.2.trans hxy)
    rw [div_le_div_iff₀ (pow_pos (R_pos _) _) (pow_pos (R_pos _) _)]
    have h2 := pow_le_pow_left₀ (R_pos x).le hu 4
    rw [mul_pow] at h2
    linarith
  have ht := velocity_line_bound hξ hh x (norm_nonneg (y - x)) h1
  rwa [← he] at ht

theorem average_V_error (hξ : ‖ξ‖ = 1) {K : Kernel} (hK : K.rOut ≤ 1) (x : Vec) :
    ‖average K (V ξ) x - V ξ x‖ ≤ 352 / R x ^ 4 * K.rOut := by
  rw [← dist_eq_norm]
  have hp := R_pos x
  have hK' := K.rOut_pos
  refine dist_convolution_le (by positivity) K.support_normed_eq.subset
    K.nonneg_normed K.integral_normed (V_continuous ξ).aestronglyMeasurable ?_
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  rw [dist_eq_norm]
  exact (V_translate hξ (hy.le.trans hK)).trans (mul_le_mul_of_nonneg_left hy.le (by positivity))

end CriticalNS.Hill
