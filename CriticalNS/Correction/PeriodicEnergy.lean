module

public import CriticalNS.Vortex.PeriodicTravel
public import CriticalNS.Vortex.CompensationCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 单位环面上的绝对动能误差是周期误差张量对角积分之和。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Fourier Pulse Scale
open scoped Real

variable {a : ℝ} {K : Kernel} {ξ : Vec}

theorem integral_periodTensor_trace (ha : 0 < a) (K : Kernel) (hξ : ‖ξ‖ = 1) :
    (∑ i, ∫ x, periodTensor a K ξ i i x ∂dx) = a^3 * CV := by
  have ht (i : Axis) : (∫ x, periodTensor a K ξ i i x ∂dx) =
      a^3 * (2*π*ξ i^2 + 2*π/7) := by
    rw [integral_periodTensor ha K hξ, axis_apply, ite_eq_left rfl]
    ring
  simp_rw [ht]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq, hξ]
  refine congrArg (fun z : ℝ => a^3 * z) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, CV]
  norm_num
  ring

theorem integral_squareTensor_trace {u : Slice} (hu : SmoothSlice u) :
    (∑ i, ∫ x, squareTensor u i i x ∂dx) = ∫ x, ‖u x‖^2 ∂dx := by
  have hi (i : Axis) : Integrable (squareTensor u i i) dx :=
    (smooth_squareTensor hu i i).continuous.integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [squareTensor, sq])

theorem periodEnergy_error_eq (ha : 0 < a) (hK : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖periodVelocity a K ξ x‖^2 ∂dx) - a^3 * CV =
      ∑ i, ∫ x, periodError a K ξ i i x ∂dx := by
  have hu := smooth_periodVelocity ha hK ξ
  rw [← integral_squareTensor_trace hu, ← integral_periodTensor_trace ha K hξ,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs := (smooth_squareTensor hu i i).continuous.integrable_of_hasCompactSupport
    (μ := dx) (isClosed_tsupport _).isCompact
  have hm := (smooth_periodTensor ha hK hξ i i).continuous.integrable_of_hasCompactSupport
    (μ := dx) (isClosed_tsupport _).isCompact
  exact (integral_sub hs hm).symm

theorem periodEnergy_error_le (ha : 0 < a) (hK : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) :
    |(∫ x, ‖periodVelocity a K ξ x‖^2 ∂dx) - a^3 * CV| ≤
      ∑ i, ∫ x, |periodError a K ξ i i x| ∂dx := by
  rw [periodEnergy_error_eq ha hK hξ]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => abs_integral_le_integral_abs)

/-- 带中心平移及实数振幅的单个脉冲，恢复物理速度单位后的绝对能量差。 -/
theorem translated_energy_eq {u : Slice} (c : Torus) (A : ℝ) :
    (∫ x, ‖A • u (x-c)‖^2 ∂dx) = A^2 * ∫ x, ‖u x‖^2 ∂dx := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sub_eq_add_neg]
  rw [integral_const_mul, integral_add_right_eq_self (fun x => ‖u x‖^2)]

theorem physical_energy_error {l b r : ℝ} (hl : 0 < l) (hb : 0 < b) (hr : 0 < r)
    (hK : (l*r)*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) (c : Torus) (A : ℝ) :
    |(∫ x, ‖(U b l * A) • periodVelocity (l*r) K ξ (x-c)‖^2 ∂dx) -
      b*l*(CV*r^3*A^2)| ≤
      (U b l * A)^2 * ∑ i, ∫ x, |periodError (l*r) K ξ i i x| ∂dx := by
  have he : b*l*(CV*r^3*A^2) = (U b l*A)^2*((l*r)^3*CV) := by
    rw [← U_energy hb hl]
    ring
  rw [translated_energy_eq, he, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (periodEnergy_error_le (mul_pos hl hr) hK hξ) (sq_nonneg _)


end CriticalNS.Hill
