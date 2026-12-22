module

public import CriticalNS.Vortex.PulseAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 任意绝对连续振幅在单窗内给出的力和应力预算。张量界只用两端振幅为零。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff

open CriticalNS.Fourier Chart Rotations MeasureTheory
open scoped Real RealInnerProductSpace

variable {D a b r : ℝ} {ξ : Vec} {X : ℝ → Vec} {A : ℝ → ℝ}
    (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X) (hA : AbsolutelyContinuousOnInterval A a b)

theorem windowImpulse_stress (ha : A a = 0) (hb : A b = 0) (D r : ℝ) (y : Torus) (φ : SpatialTest) :
    windowImpulse hab hX hA D r y φ =
      2*π*r^3 * ∫ t in Ioc a b, A t ^ 2 * rankPair D ξ φ (y + scaledWrap D⁻¹ (X t)) :=
  congrArg (fun z => 2*π*r^3 * z) (torus_impulse hab hX hA ha hb D y φ)

theorem windowImpulse_force_le (hr : 0 ≤ r) (hξ : ‖ξ‖ = 1) (D : ℝ) (y : Torus) :
    forceNorm (windowImpulse hab hX hA D r y) ≤
      ENNReal.ofReal (2*π*r^3 * ∫ t in Ioc a b, |deriv A t|) := by
  have hc : 0 ≤ 2*π*r^3 := by positivity
  apply (forceNorm_le_iff (mul_nonneg hc (integral_nonneg fun _ => abs_nonneg _))).mpr
  intro φ hφ
  change |2*π*r^3 * ∫ t in Ioc a b, deriv A t * probe D y ξ φ (X t)| ≤ _
  rw [abs_mul, abs_of_nonneg hc, ← Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ hc
  refine norm_integral_le_of_norm_le hA.intervalIntegrable_deriv.1.abs (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs,abs_mul,probe]
  exact mul_le_of_le_one_right (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
    (by rw [hξ,one_mul]; exact hφ _))

theorem windowImpulse_stress_le (ha : A a = 0) (hb : A b = 0)
    (hD : 0 < D) (hr : 0 ≤ r) (hξ : ‖ξ‖ = 1) (y : Torus) :
    stressNorm D (windowImpulse hab hX hA D r y) ≤
      ENNReal.ofReal (2*π*r^3 * ∫ t in Ioc a b, A t ^ 2) := by
  have hc : 0 ≤ 2*π*r^3 := by positivity
  have hi : IntervalIntegrable (fun t => A t ^ 2) volume a b :=
    (hA.continuousOn.pow 2).intervalIntegrable
  apply (stressNorm_le_iff (mul_nonneg hc (integral_nonneg fun _ => sq_nonneg _))).mpr
  intro φ hφ
  rw [windowImpulse_stress hab hX hA ha hb,abs_mul,abs_of_nonneg hc,← Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ hc
  refine norm_integral_le_of_norm_le hi.1 (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) ((rankPair_le hD ξ φ _).trans
    (by rw [hξ,one_pow,one_mul]; exact hφ _))

end CriticalNS.Pulse
