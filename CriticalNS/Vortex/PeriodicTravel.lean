module

public import CriticalNS.Vortex.HillPeriodic
public import CriticalNS.Transport.Tensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 周期投影下的行波恒等式与实际误差张量。全程只周期化可积量。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Fourier Chart

variable {a : ℝ} {K : Kernel} {ξ : Vec}

theorem averaged_flux (ha : 0 < a) (hK : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) (i j : Axis) :
    averaged a K (flux ξ i j) =
      (periodTensor a K ξ - directionalTensor (periodInput a K ξ) ξ -
        isotropic (periodPressure a K ξ)) i j := by
  have hm := tensor_integrable hξ i j
  have hi : Integrable (fun y => input ξ y i) :=
    (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integrable_comp (input_integrable ξ)
  have hw := hi.mul_const (ξ j)
  have hmw : Integrable (fun y => V ξ y i * V ξ y j - input ξ y i * ξ j) := hm.sub hw
  have hp := (q_integrable hξ).mul_const (axis i j)
  unfold flux
  rw [averaged_sub ha hK hmw hp, averaged_sub ha hK hm hw,
    averaged_mul_const, averaged_mul_const, ← averaged_coord ha hK (input_integrable ξ)]
  funext x
  change periodTensor a K ξ i j x - periodInput a K ξ x i * ξ j - periodPressure a K ξ x * axis i j =
    periodTensor a K ξ i j x - ξ j * periodInput a K ξ x i - axis i j * periodPressure a K ξ x
  ring

theorem period_flux_div (ha : 0 < a) (hK : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) :
    tensorDiv (periodTensor a K ξ - directionalTensor (periodInput a K ξ) ξ -
      isotropic (periodPressure a K ξ)) = 0 := by
  ext x i
  rw [tensorDiv_apply]
  simp_rw [← averaged_flux ha hK hξ]
  exact averaged_div ha hK (flux_integrable hξ i) (average_flux_div hξ K i) x

theorem periodic_travel (ha : 0 < a) (hK : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) :
    leray (tensorDiv (periodTensor a K ξ)) = along ξ (periodVelocity a K ξ) :=
  project_travel (smooth_periodTensor ha hK hξ) (smooth_periodInput ha hK ξ)
    (smooth_periodPressure ha hK hξ) ξ (period_flux_div ha hK hξ)

theorem smooth_squareTensor {u : Slice} (hu : SmoothSlice u) : SmoothTensor (squareTensor u) :=
  fun i j => (hu i).mul (hu j)

theorem smooth_periodError (ha : 0 < a) (hK : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) :
    SmoothTensor (periodError a K ξ) :=
  (smooth_squareTensor (smooth_periodVelocity ha hK ξ)).sub (smooth_periodTensor ha hK hξ)

theorem periodic_travel_error (ha : 0 < a) (hK : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) :
    leray (tensorDiv (squareTensor (periodVelocity a K ξ))) - along ξ (periodVelocity a K ξ) =
      leray (tensorDiv (periodError a K ξ)) := by
  have hs := smooth_squareTensor (smooth_periodVelocity ha hK ξ)
  have hm : SmoothTensor (periodTensor a K ξ) := smooth_periodTensor ha hK hξ
  change _ = leray (tensorDiv (squareTensor (periodVelocity a K ξ) - periodTensor a K ξ))
  rw [tensorDiv_sub hs hm, leray_sub hs.div hm.div, periodic_travel ha hK hξ]


end CriticalNS.Hill
