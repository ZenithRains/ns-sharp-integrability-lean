module

public import Hexagon.PulseImpulse
public import Hexagon.TorusTail
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 第 2 节补偿脉冲的条件均值。起点均匀分布，位移仅要求可测。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Pulse

open Set Filter
open scoped Topology ContDiff

open MeasureTheory

section
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] [Measure.IsAddRightInvariant μ]
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
theorem uniform_motion {f : X → ℝ} (hf : Continuous f) {a : Y → X} (ha : Measurable a)
    {g : Y → ℝ} (hg : Integrable g ν) :
    (∫ x, (∫ t, g t * f (x + a t) ∂ν) ∂μ) = (∫ t, g t ∂ν) * ∫ x, f x ∂μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hdom : Integrable (fun p : X × Y => C * ‖g p.2‖) (μ.prod ν) :=
    (integrable_const C).mul_prod hg.norm
  have hmeas_g : AEStronglyMeasurable (fun p : X × Y => g p.2) (μ.prod ν) := by
    simpa using ((integrable_const (1 : ℝ)).mul_prod hg).aestronglyMeasurable
  have hmeas_f : Measurable (fun p : X × Y => f (p.1 + a p.2)) :=
    hf.measurable.comp (measurable_fst.add (ha.comp measurable_snd))
  have hint : Integrable (Function.uncurry fun x t => g t * f (x + a t)) (μ.prod ν) := by
    refine hdom.mono' (hmeas_g.mul hmeas_f.aestronglyMeasurable) (Filter.Eventually.of_forall ?_)
    intro ⟨x, t⟩
    change ‖g t * f (x + a t)‖ ≤ C * ‖g t‖
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC (x + a t) (Set.mem_univ _)) (norm_nonneg _)
  rw [integral_integral_swap hint]
  simp_rw [integral_const_mul, integral_add_right_eq_self, integral_mul_const]

end

theorem uniform_deriv {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [Measure.IsAddRightInvariant μ]
    {A : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (hA : AbsolutelyContinuousOnInterval A s t)
    {a : ℝ → X} (ha : Measurable a) {f : X → ℝ} (hf : Continuous f) :
    (∫ x, (∫ r in s..t, deriv A r * f (x + a r)) ∂μ) =
      (A t - A s) * ∫ x, f x ∂μ := by
  rw [← hA.integral_deriv_eq_sub]
  simp_rw [intervalIntegral.integral_of_le hst]
  exact uniform_motion hf ha hA.intervalIntegrable_deriv.1

theorem compensation_mean {A : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hA : AbsolutelyContinuousOnInterval A s t) (hs : A s = 0) (ht : A t = 0)
    {a : ℝ → Torus} (ha : Measurable a) {f : Torus → ℝ} (hf : Continuous f) :
    (∫ x, (∫ r in s..t, deriv A r * f (x + a r)) ∂dx) = 0 := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  rw [uniform_deriv hst hA ha hf,hs,ht,sub_zero,zero_mul]

end Hexagon.Pulse
