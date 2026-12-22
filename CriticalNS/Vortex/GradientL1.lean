module

public import CriticalNS.Vortex.HillSecond
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 控制界面两侧梯度之差的总质量，常数对方向和位移一致。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open scoped Real
open Metric

theorem dV_bound {ξ h : Vec} (hξ : ‖ξ‖ = 1) (hh : ‖h‖ = 1) (x : Vec) :
    ‖dV ξ x h‖ ≤ 22 :=
  (dV_decay hξ x hh).trans (div_le_self (by norm_num) (one_le_pow₀ (R_one _)))

theorem dV_translation_L1 :
    ∃ A : ℝ, 0 < A ∧ ∀ {ξ h y : Vec}, ‖ξ‖ = 1 → ‖h‖ = 1 → ‖y‖ ≤ 1 →
      (∫ x, ‖dV ξ (x-y) h - dV ξ x h‖) ≤ A * ‖y‖ := by
  obtain ⟨C, hC, hb⟩ := exists_dV_no_crossing
  have hD : 0 ≤ decayMass 5 := integral_nonneg (fun x => by
    have := R_pos x
    positivity)
  refine ⟨C * decayMass 5 + 44 * (32/3) * π, by positivity, ?_⟩
  intro ξ h y hξ hh hy
  have hi := dV_integrable hξ hh
  have hm := crossing_measurable ‖y‖
  have hfin : volume (crossing ‖y‖) ≠ ⊤ :=
    ((measure_mono (show crossing ‖y‖ ⊆ closedBall 0 (1+‖y‖) from Set.sdiff_subset)).trans_lt
      measure_closedBall_lt_top).ne
  have hs : Integrable ((crossing ‖y‖).indicator (fun _ => (44:ℝ))) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hfin)
  have ht := (decay_integrable (by decide : 3 < 5)).const_mul (C * ‖y‖)
  refine (integral_mono ((hi.comp_sub_right y).sub hi).norm (ht.add hs) ?_).trans ?_
  · intro x
    simp only [Pi.add_apply, Pi.sub_apply]
    have hR := R_pos x
    by_cases hx : x ∈ crossing ‖y‖
    · rw [indicator_of_mem hx]
      have he := (norm_sub_le (dV ξ (x-y) h) (dV ξ x h)).trans
        (add_le_add (dV_bound hξ hh _) (dV_bound hξ hh _))
      exact he.trans (by simpa only [show (22:ℝ)+22 = 44 by norm_num] using
        (le_add_of_nonneg_left (by positivity : 0 ≤ C*‖y‖*(1/R x^5)) (a := (44:ℝ))))
    · rw [indicator_of_notMem hx, add_zero, ← mul_div_assoc, mul_one]
      have hd : ‖x-y-x‖ = ‖y‖ := by rw [sub_right_comm, sub_self, zero_sub, norm_neg]
      simpa only [hd] using hb hξ hh (y := x-y) (x := x) (hd.le.trans hy) (hd.symm ▸ hx)
  · simp only [Pi.add_apply]
    rw [integral_add ht hs, integral_indicator_const _ hm, integral_const_mul, smul_eq_mul]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (unit_shell_volume_le (norm_nonneg y) hy) (by norm_num : (0:ℝ) ≤ 44))).trans_eq ?_
    unfold decayMass
    ring


end CriticalNS.Hill
