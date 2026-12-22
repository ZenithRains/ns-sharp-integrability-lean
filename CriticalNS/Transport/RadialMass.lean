module

public import CriticalNS.Transport.HillMass
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 三维速度与一阶导数的径向积分。精确保留对数项及有限半径修正。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Chart

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff RealInnerProductSpace

open scoped Real

variable {a r t : ℝ}

def tail (a : ℝ) (j : ℕ) (r : ℝ) := a^3 / (a+r)^j

theorem tail_continuous (ha : 0 < a) (j : ℕ) :
    ContinuousOn (tail a j) (Ici 0) := by
  unfold tail
  exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow j)
    (fun x hx => pow_ne_zero _ (add_pos_of_pos_of_nonneg ha hx).ne')

theorem ratio_deriv (ha : 0 < a) (ht : 0 ≤ t) :
    HasDerivAt (fun s => s/(a+s)) (a/(a+t)^2) t := by
  convert (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add a) (by positivity) using 1
  ring

theorem mass_primitive (ha : 0 < a) (ht : 0 ≤ t) :
    HasDerivAt (fun s => a^3 * (Real.log (a+s) - s/(a+s) - (s/(a+s))^2/2))
      (t^2 * tail a 3 t) t := by
  have h := ratio_deriv ha ht
  have hl := ((hasDerivAt_id' t).const_add a).log (by positivity)
  convert ((hl.sub h).sub ((h.pow 2).div_const 2)).const_mul (a^3) using 1
  unfold tail
  have hpos := add_pos_of_pos_of_nonneg ha ht
  norm_num
  field_simp
  ring

theorem grad_primitive (ha : 0 < a) (ht : 0 ≤ t) :
    HasDerivAt (fun s => a^2/3 * (s/(a+s))^3) (t^2 * tail a 4 t) t := by
  convert ((ratio_deriv ha ht).pow 3).const_mul (a^2/3) using 1
  unfold tail
  have hpos := add_pos_of_pos_of_nonneg ha ht
  norm_num
  field_simp

theorem radial_integrable (ha : 0 < a) (hr : 0 ≤ r) (j : ℕ) :
    IntervalIntegrable (fun t => t^2 * tail a j t) volume 0 r := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hr]
  exact (continuousOn_id.pow _).mul ((tail_continuous ha j).mono Icc_subset_Ici_self)

theorem radial_mass (ha : 0 < a) (hr : 0 ≤ r) :
    (∫ t in (0:ℝ)..r, t^2 * tail a 3 t) =
      a^3 * (Real.log ((a+r)/a) - r/(a+r) - (r/(a+r))^2/2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => mass_primitive ha ((uIcc_of_le hr ▸ hx : x ∈ Icc 0 r).1))
    (radial_integrable ha hr 3), Real.log_div (by positivity) ha.ne']
  simp only [add_zero, zero_div, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  ring

theorem radial_gradient (ha : 0 < a) (hr : 0 ≤ r) :
    (∫ t in (0:ℝ)..r, t^2 * tail a 4 t) = a^2/3 * (r/(a+r))^3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => grad_primitive ha ((uIcc_of_le hr ▸ hx : x ∈ Icc 0 r).1))
    (radial_integrable ha hr 4)]
  simp

theorem radial_closedBall (f : ℝ → ℝ) (hr : 0 ≤ r) :
    (∫ x in Metric.closedBall (0 : Vec) r, f ‖x‖) = 4*π * ∫ t in (0:ℝ)..r, t^2 * f t := by
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet,
    intervalIntegral.integral_of_le hr, ← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
  have he : (Metric.closedBall (0 : Vec) r).indicator (fun x => f ‖x‖) =
      (fun x : Vec => (Iic r).indicator f ‖x‖) := by
    funext x
    simp only [indicator, Metric.mem_closedBall, dist_zero_right, mem_Iic]
  rw [he, Hill.radial_integral ((Iic r).indicator f)]
  refine congrArg (fun z : ℝ => 4*π*z) (setIntegral_congr_fun measurableSet_Ioi ?_)
  intro t _
  by_cases ht : t ∈ Iic r <;> simp [ht]

theorem ball_mass (ha : 0 < a) (hr : 0 ≤ r) :
    (∫ x in Metric.closedBall (0 : Vec) r, tail a 3 ‖x‖) =
    4*π * (a^3 * (Real.log ((a+r)/a) - r/(a+r) - (r/(a+r))^2/2)) := by
  rw [radial_closedBall _ hr, radial_mass ha hr]

theorem ball_gradient (ha : 0 < a) (hr : 0 ≤ r) :
    (∫ x in Metric.closedBall (0 : Vec) r, tail a 4 ‖x‖) =
    4*π * (a^2/3 * (r/(a+r))^3) := by
  rw [radial_closedBall _ hr, radial_gradient ha hr]

theorem ball_mass_le (ha : 0 < a) (hr : 0 ≤ r) :
    (∫ x in Metric.closedBall (0 : Vec) r, tail a 3 ‖x‖) ≤
    4*π * (a^3 * Real.log ((a+r)/a)) := by
  rw [ball_mass ha hr]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

theorem ball_gradient_le (ha : 0 < a) (hr : 0 ≤ r) :
    (∫ x in Metric.closedBall (0 : Vec) r, tail a 4 ‖x‖) ≤ 4*π * (a^2/3) := by
  rw [ball_gradient ha hr]
  have h : r/(a+r) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) h)) (by positivity)


end CriticalNS.Chart
