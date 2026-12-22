module

public import CriticalNS.Transport.WeightBounds
public import CriticalNS.Transport.PositiveSpectrum
public import CriticalNS.Transport.DampedKernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 将低通核的模平方与三维乘积权卷积，同时用于正权重和阻尼输运。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate Convolution SchwartzMap

def positiveKernel (x : Vec) := ∫ y, seed y * decayWeight (x-y) 6

def lowerMass := ∫ y, seed y / (1+‖y‖)^36

def upperMass := ∫ y, seed y * (1+‖y‖)^36

theorem kernel_comparison (x : Vec) :
    Integrable (fun y => seed y / (1+‖y‖)^36) ∧
    Integrable (fun y => seed y * decayWeight (x-y) 6) ∧
    lowerMass * decayWeight x 6 ≤ positiveKernel x ∧
    positiveKernel x ≤ upperMass * decayWeight x 6 :=
  convolution_weight_comparison (w := fun y => decayWeight y 6) (p := 36)
    (fun y => (decayWeight_pos y 6).le) seed_nonneg (fun y z => decayWeight_shift y z 6)
    (integrable_seed_moment 36) (decayWeight_smooth 6).continuous.measurable seed_continuous.measurable x

theorem lowerMass_pos : 0 < lowerMass := by
  have hc : Continuous (fun y => seed y / (1+‖y‖)^36) :=
    seed_continuous.div ((continuous_const.add continuous_norm).pow 36) (fun _ => by positivity)
  refine (integral_pos_iff_support_of_nonneg (fun y => div_nonneg (seed_nonneg _) (by positivity))
    (kernel_comparison 0).1).mpr (hc.isOpen_support.measure_pos _ ⟨0, ?_⟩)
  exact (div_pos seed_zero (by positivity)).ne'

theorem kernel_lower (x : Vec) : lowerMass / (1+‖x‖)^36 ≤ positiveKernel x := by
  rw [← mul_one_div]
  exact (mul_le_mul_of_nonneg_left (decayWeight_lower x 6) lowerMass_pos.le).trans
    (kernel_comparison x).2.2.1

theorem kernel_pos (x : Vec) : 0 < positiveKernel x :=
  (div_pos lowerMass_pos (by positivity)).trans_le (kernel_lower x)

theorem kernel_slow (x z : Vec) :
    positiveKernel (x-z) ≤ (1+‖z‖)^36 * positiveKernel x := by
  rw [positiveKernel, positiveKernel, ← integral_const_mul]
  refine integral_mono (kernel_comparison (x-z)).2.1
    ((kernel_comparison x).2.1.const_mul _) fun y => ?_
  rw [sub_right_comm]
  exact (mul_le_mul_of_nonneg_left (decayWeight_shift (x-y) z 6) (seed_nonneg y)).trans_eq
    (mul_left_comm _ _ _)

theorem kernel_integrable : Integrable positiveKernel :=
  integrable_seed.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ)
    (decayWeight_integrable (n := 6) (by decide))

theorem kernel_band {ξ : Vec} (h : 4 ≤ ‖ξ‖) :
    𝓕 (fun y => (positiveKernel y : ℂ)) ξ = 0 := by
  have he : (fun y => (positiveKernel y : ℂ)) =
      ((fun y => (seed y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun y => (decayWeight y 6 : ℂ))) := by
    funext x
    change ↑(∫ y, seed y * decayWeight (x-y) 6) = ∫ y, (seed y : ℂ) * ↑(decayWeight (x-y) 6)
    simp only [← Complex.ofReal_mul, integral_complex_ofReal]
  rw [he, Real.fourier_mul_convolution_eq (f₁ := fun y => (seed y : ℂ))
    (f₂ := fun y => (decayWeight y 6 : ℂ)) (Complex.ofRealCLM.integrable_comp integrable_seed)
    (Complex.ofRealCLM.integrable_comp (decayWeight_integrable (n := 6) (by decide))), seed_band h,
    zero_mul]

theorem actual_kernel : Damped.EuclideanEnvelope positiveKernel 36 lowerMass 4 :=
  ⟨lowerMass_pos, kernel_integrable, kernel_lower, kernel_slow, fun _ h => kernel_band h.le⟩

end CriticalNS.Scheme
