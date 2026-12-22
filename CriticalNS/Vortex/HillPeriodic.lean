module

public import CriticalNS.Transport.ScaledAverage
public import CriticalNS.Foundation.ProjectionSymmetry
public import CriticalNS.Vortex.CurveVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 物理周期为一的平滑 Hill 输入及其零均值投影。a 为物理半径 Lr。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Chart Fourier

def periodInput (a : ℝ) (K : Kernel) (ξ : Vec) : Slice := averaged a K (input ξ)
def periodVelocity (a : ℝ) (K : Kernel) (ξ : Vec) : Slice := leray (periodInput a K ξ)
def periodTensor (a : ℝ) (K : Kernel) (ξ : Vec) (i j : Axis) : Torus → ℝ :=
  averaged a K (fun y => V ξ y i * V ξ y j)
def periodPressure (a : ℝ) (K : Kernel) (ξ : Vec) : Torus → ℝ := averaged a K (q ξ)
def squareTensor (u : Slice) (i j : Axis) (x : Torus) : ℝ := u x i * u x j
def periodError (a : ℝ) (K : Kernel) (ξ : Vec) (i j : Axis) :=
  squareTensor (periodVelocity a K ξ) i j - periodTensor a K ξ i j

variable {a : ℝ} {K : Kernel} {ξ : Vec}

theorem smooth_periodInput (ha : 0 < a) (hK : a*K.rOut < 1/2) (ξ : Vec) :
    SmoothSlice (periodInput a K ξ) :=
  (contDiff_piLp 2).mp (smooth_averaged ha hK (input_integrable ξ))

theorem smooth_periodVelocity (ha : 0 < a) (hK : a*K.rOut < 1/2) (ξ : Vec) :
    SmoothSlice (periodVelocity a K ξ) := smooth_leray (smooth_periodInput ha hK ξ)

theorem smooth_periodTensor (ha : 0 < a) (hK : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) (i j : Axis) :
    SmoothScalar (periodTensor a K ξ i j) := smooth_averaged ha hK (tensor_integrable hξ i j)

theorem smooth_periodPressure (ha : 0 < a) (hK : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) :
    SmoothScalar (periodPressure a K ξ) := smooth_averaged ha hK (q_integrable hξ)

theorem periodVelocity_div (ha : 0 < a) (hK : a*K.rOut < 1/2) (ξ : Vec) :
    divergenceX (periodVelocity a K ξ) = 0 :=
  divergenceX_leray (smooth_periodInput ha hK ξ)

theorem integral_periodVelocity (ha : 0 < a) (hK : a*K.rOut < 1/2) (ξ : Vec) :
    (∫ x, periodVelocity a K ξ x ∂dx) = 0 :=
  integral_leray (smooth_periodInput ha hK ξ)

theorem integral_periodInput (ha : 0 < a) (K : Kernel) (ξ : Vec) :
    (∫ x, periodInput a K ξ x ∂dx) = a^3 • (2*Real.pi) • ξ := by
  rw [periodInput, integral_averaged ha K (input_integrable ξ), integral_input]

theorem integral_periodTensor (ha : 0 < a) (K : Kernel) (hξ : ‖ξ‖ = 1) (i j : Axis) :
    (∫ x, periodTensor a K ξ i j x ∂dx) =
      a^3 * (2*Real.pi*ξ i*ξ j + (2*Real.pi/7)*axis i j) := by
  rw [periodTensor, integral_averaged ha K (tensor_integrable hξ i j), integral_tensor hξ, smul_eq_mul]

theorem integral_periodPressure (ha : 0 < a) (K : Kernel) (hξ : ‖ξ‖ = 1) :
    (∫ x, periodPressure a K ξ x ∂dx) = a^3 * (2*Real.pi/7) := by
  rw [periodPressure, integral_averaged ha K (q_integrable hξ), integral_q hξ, smul_eq_mul]

theorem periodInput_zero (ha : 0 < a) (K : Kernel) (ξ : Vec) {x : Torus}
    (hx : a * (1+K.rOut) ≤ flatDist x 0) : periodInput a K ξ x = 0 := by
  have hz (k : Index) : scaled a (average K (input ξ)) (rep x + lattice k) = 0 := by
    have hd := Rotations.flatDist_wrap_le (rep x + lattice k) 0
    rw [wrap_shift, wrap_rep, wrap_zero, dist_zero_right] at hd
    apply average_input_support
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, le_inv_mul_iff₀ ha]
    exact hx.trans hd
  unfold periodInput averaged period periodSum
  simp_rw [hz, tsum_zero]

theorem periodVelocity_curlOff (ha : 0 < a) (hK : a*K.rOut < 1/2) (ξ : Vec) (c : Torus) :
    CurlOff {x | flatDist x c ≤ a * (1+K.rOut)} (fun x => periodVelocity a K ξ (x-c)) :=
  curlOff_leray_centered (smooth_periodInput ha hK ξ) (fun _ h => periodInput_zero ha K ξ h.le) c

theorem periodInput_on_cube (ha : 0 < a) (hK : a*(1+K.rOut) ≤ 1/2) (ξ : Vec) {x : Vec}
    (hx : x ∈ cube) :
    periodInput a K ξ (wrap x) = average K (input ξ) (a⁻¹ • x) := by
  rw [periodInput, averaged_wrap, periodSum, tsum_eq_single (0 : Index)]
  · simp [scaled]
  intro k hk
  have h : 1/2 ≤ ‖x + lattice k‖ := by
    by_contra! hn
    obtain ⟨j, _, hj⟩ := unique_representative x
    exact hk ((hj k (cube_of_norm_lt hn)).trans (hj 0 (by simpa)).symm)
  apply average_input_support
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, le_inv_mul_iff₀ ha]
  exact hK.trans h


end CriticalNS.Hill
