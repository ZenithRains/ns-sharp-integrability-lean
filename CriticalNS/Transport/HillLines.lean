module

public import CriticalNS.Transport.Hill
public import CriticalNS.Foundation.LineIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 沿直线的球面交点与分部积分。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

theorem norm_line_sq (x : Vec) {u : Vec} (hu : ‖u‖ = 1) (t : ℝ) :
    ‖x + t • u‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪x, u⟫ + t ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hu, mul_one,
    Real.norm_eq_abs, sq_abs]
  ring

theorem unit_line_finite (x : Vec) {u : Vec} (hu : ‖u‖ = 1) :
    {t : ℝ | ‖x + t • u‖ = 1}.Finite := by
  let r := Real.sqrt (1 - ‖x‖ ^ 2 + ⟪x, u⟫ ^ 2)
  apply ((Set.finite_singleton (-⟪x, u⟫ - r)).insert (-⟪x, u⟫ + r)).subset
  intro t ht
  change ‖x + t • u‖ = 1 at ht
  have he : (t + ⟪x, u⟫) ^ 2 = 1 - ‖x‖ ^ 2 + ⟪x, u⟫ ^ 2 := by
    nlinarith [norm_line_sq x hu t]
  have hr : r ^ 2 = (t + ⟪x, u⟫) ^ 2 := by
    unfold r
    rw [← he, Real.sq_sqrt (sq_nonneg _)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (show t = _ by linarith)

theorem norm_axis_line_sq (x : Vec) (j : Axis) (t : ℝ) :
    ‖x + t • axis j‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * x j + t ^ 2 := by
  rw [norm_line_sq x (axis_norm j), inner_axis]

theorem sphere_finite (x : Vec) (j : Axis) :
    {t : ℝ | ‖x + t • axis j‖ = 1}.Finite := unit_line_finite x (axis_norm j)

theorem line_deriv (x h : Vec) (t : ℝ) : HasDerivAt (fun r : ℝ => x + r • h) h t := by
  simpa using! ((hasDerivAt_id' t).smul_const h).const_add x

/-- 跨界面时只要求原函数连续。球面上的导数值可以按任一侧延拓。 -/
theorem integral_axis_zero {f g : Vec → ℝ} (j : Axis)
    (hf : Continuous f) (hi : Integrable f) (hg : Integrable g) (hm : Measurable g)
    (hd : ∀ (u : ℝ → Vec) (t : ℝ), HasDerivAt u (axis j) t → ‖u t‖ ≠ 1 →
      HasDerivAt (fun r => f (u r)) (g (u t)) t) :
    (∫ x, g x) = 0 := by
  have hp : Continuous (fun t : ℝ => t • axis j) := continuous_id.smul continuous_const
  refine integral_translation_deriv_zero hp.measurable hi hg hm
    (fun x => hf.comp (continuous_const.add hp)) (fun x => ?_)
  exact ⟨_, sphere_finite x j, fun t ht => hd _ t (line_deriv x (axis j) t) ht⟩

end CriticalNS.Hill
