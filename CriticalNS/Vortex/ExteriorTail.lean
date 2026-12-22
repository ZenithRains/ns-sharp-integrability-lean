module

public import CriticalNS.Transport.RadialMass
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 球外齐次核的精确积分，分别用于外部速度、张量的不同阶偏导。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Chart

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff RealInnerProductSpace

open scoped Real

theorem exterior_radial_mass {R : ℝ} (hR : 0 < R) (n : ℕ) :
    IntegrableOn (fun r : ℝ => r^2 * (1 / r^(n+4))) (Ioi R) ∧
    (∫ r in Ioi R, r^2 * (1 / r^(n+4))) =
       1 / (((n:ℝ)+1) * R^(n+1)) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have ha : -((n : ℝ) + 2) < -1 := by linarith
  have h_eq : EqOn (fun r : ℝ => r ^ (-((n : ℝ) + 2))) (fun r : ℝ => r^2 * (1 / r^(n+4))) (Ioi R) := by
    intro r hr
    dsimp only
    have hr_pos : 0 < r := lt_trans hR hr
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hexp : -((n : ℝ) + 2) = -(((n + 2 : ℕ) : ℝ)) := by
      push_cast
      ring
    rw [hexp, Real.rpow_neg (le_of_lt hr_pos), Real.rpow_natCast]
    have hpow : r ^ (n + 4) = r ^ (n + 2) * r ^ 2 := by ring
    rw [hpow]
    field_simp
  refine ⟨?_, ?_⟩
  · exact (integrableOn_Ioi_rpow_of_lt ha hR).congr_fun h_eq measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi h_eq]
    rw [integral_Ioi_rpow_of_lt ha hR]
    have hexp1 : -((n : ℝ) + 2) + 1 = -(((n + 1 : ℕ) : ℝ)) := by
      push_cast
      ring
    have hR_pow_ne : R ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (ne_of_gt hR)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by linarith
    rw [hexp1, Real.rpow_neg (le_of_lt hR), Real.rpow_natCast]
    push_cast
    field_simp

theorem radial_exterior (f : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in (Metric.closedBall (0 : Vec) R)ᶜ, f ‖x‖) = 4*π * ∫ r in Ioi R, r^2 * f r := by
  have he : (Metric.closedBall (0 : Vec) R)ᶜ.indicator (fun x => f ‖x‖) =
      (fun x : Vec => (Ioi R).indicator f ‖x‖) := by
    funext x
    simp only [indicator, mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_Ioi]
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet.compl, he,
    Hill.radial_integral ((Ioi R).indicator f)]
  refine congrArg (fun z : ℝ => 4*π*z) ?_
  conv_rhs => rw [← inter_eq_self_of_subset_right (Ioi_subset_Ioi hR), ← setIntegral_indicator measurableSet_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  by_cases ht : t ∈ Ioi R <;> simp [ht]

theorem exterior_mass {R : ℝ} (hR : 0 < R) (n : ℕ) :
    (∫ x in (Metric.closedBall (0 : Vec) R)ᶜ, 1 / ‖x‖^(n+4)) =
      4*π / (((n:ℝ)+1)*R^(n+1)) := by
  rw [radial_exterior (fun r => 1/r^(n+4)) hR.le, (exterior_radial_mass hR n).2]
  ring

theorem exterior_integrable {R : ℝ} (hR : 0 < R) (n : ℕ) :
    IntegrableOn (fun x : Vec => 1 / ‖x‖^(n+4)) (Metric.closedBall 0 R)ᶜ := by
  by_contra h
  have he := exterior_mass hR n
  rw [integral_undef h] at he
  exact (ne_of_gt (by positivity)) he.symm


end CriticalNS.Chart
