module

public import CriticalNS.Correction.BandMoments
public import CriticalNS.Correction.DampedFrobenius
public import CriticalNS.Correction.DampedPoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
式 vlocalone 的环面证明。任意分割尺度 r 下，短波只用 Laplacian 的质量，
长波利用涡量支撑半径 R。取 r=R 后只有速度的零阶质量含带数。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open MeasureTheory Chart Damped
open scoped Real

variable {L R r B : ℝ} {v : Slice}

theorem physicalL1_split (hL : 0 < L) (hv : SmoothSlice v) (r : ℝ) (js : List Axis) :
    physicalL1 L (physicalPartial L js v) ≤
      physicalL1 L (physicalPartial L js (fineVelocity L r v)) +
      physicalL1 L (physicalPartial L js (coarseVelocity L r v)) := by
  have hc := smooth_coarse hL r v
  have hi := physicalPartial_integrable hv L js
  have hj := physicalPartial_integrable hc L js
  rw [fineVelocity, physicalPartial_sub hv hc, physicalL1, physicalL1, physicalL1, ← mul_add,
    ← integral_add (hi.sub hj).norm hj.norm]
  exact mul_le_mul_of_nonneg_left (integral_mono hi.norm ((hi.sub hj).norm.add hj.norm)
    (fun _ => norm_le_norm_sub_add _ _)) (pow_pos hL _).le

theorem local_velocity_split (hL : 0 < L) (hr : 0 < r) (hb : R/L < 1/2)
    (hv : SmoothSlice v) (hz : (∫ x, v x ∂dx) = 0) (hd : divergenceX v = 0)
    (hs : ∀ x, R/L < flatDist x 0 → curlX v x = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) :
    physicalL1 L v ≤
      4/3 * kernelMoment (greenProfile bandProfile) 0 * Real.sqrt B * r^2 +
      greenTaylorCost [] * Real.sqrt B * R^2 * (retained L r).card := by
  have h := physicalL1_split hL hv r []
  have ht := coarse_velocity_moment hL hb hv hd hs hΔ r []
  simp only [physicalPartial_nil, List.length_nil, pow_zero, inv_one,
    Finset.sum_const, nsmul_eq_mul, mul_one] at h ht
  exact h.trans (add_le_add (fine_L1 hL hr hv hz hΔ) ht)

theorem local_derivative_split (hL : 0 < L) (hr : 0 < r) (hb : R/L < 1/2)
    (hv : SmoothSlice v) (hz : (∫ x, v x ∂dx) = 0) (hd : divergenceX v = 0)
    (hs : ∀ x, R/L < flatDist x 0 → curlX v x = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) (j : Axis) :
    physicalL1 L (physicalPartial L [j] v) ≤
      2 * kernelMoment (derivsProfile [j] (greenProfile bandProfile)) 0 * Real.sqrt B * r +
      greenTaylorCost [j] * Real.sqrt B * R^2 * (2 * r⁻¹) := by
  have ht := coarse_velocity_moment hL hb hv hd hs hΔ r [j]
  simp only [List.length_singleton, pow_one] at ht
  have hc := greenTaylorCost_nonneg [j]
  exact (physicalL1_split hL hv r [j]).trans (add_le_add (fine_gradient_L1 hL hr hv hz hΔ j)
    (ht.trans (mul_le_mul_of_nonneg_left (sum_retained_inv hL hr) (by positivity))))

def localVelocityCost (L R : ℝ) : ℝ :=
  4/3 * kernelMoment (greenProfile bandProfile) 0 + greenTaylorCost [] *
    (1 + Real.log (L/R) / Real.log 2)

def localDerivativeCost (j : Axis) : ℝ :=
  2 * (kernelMoment (derivsProfile [j] (greenProfile bandProfile)) 0 + greenTaylorCost [j])

def velocityGradientCost : ℝ := ∑ j, localDerivativeCost j

theorem localVelocityCost_nonneg (hR : 0 < R) (hRL : R ≤ L) : 0 ≤ localVelocityCost L R := by
  have h := Real.log_nonneg ((one_le_div hR).mpr hRL)
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hc := greenTaylorCost_nonneg []
  have hm := kernelMoment_nonneg (greenProfile bandProfile) 0
  unfold localVelocityCost
  positivity

theorem localDerivativeCost_nonneg (j : Axis) : 0 ≤ localDerivativeCost j :=
  mul_nonneg (by norm_num) (add_nonneg (kernelMoment_nonneg _ _) (greenTaylorCost_nonneg [j]))

theorem velocityGradientCost_nonneg : 0 ≤ velocityGradientCost :=
  Finset.sum_nonneg fun j _ => localDerivativeCost_nonneg j

theorem local_velocity_L1 (hL : 0 < L) (hR : 0 < R) (hb : R/L < 1/2)
    (hv : SmoothSlice v) (hz : (∫ x, v x ∂dx) = 0) (hd : divergenceX v = 0)
    (hs : ∀ x, R/L < flatDist x 0 → curlX v x = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) :
    physicalL1 L v ≤ localVelocityCost L R * Real.sqrt B * R^2 := by
  have hRL : R ≤ L := (div_le_one hL).mp (by linarith)
  have hc := greenTaylorCost_nonneg []
  refine ((local_velocity_split hL hR hb hv hz hd hs hΔ).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (retained_card_log hR hRL) (by positivity)))).trans_eq ?_
  unfold localVelocityCost
  ring

theorem local_derivative_L1 (hL : 0 < L) (hR : 0 < R) (hb : R/L < 1/2)
    (hv : SmoothSlice v) (hz : (∫ x, v x ∂dx) = 0) (hd : divergenceX v = 0)
    (hs : ∀ x, R/L < flatDist x 0 → curlX v x = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) (j : Axis) :
    physicalL1 L (physicalPartial L [j] v) ≤ localDerivativeCost j * Real.sqrt B * R := by
  refine (local_derivative_split hL hR hb hv hz hd hs hΔ j).trans_eq ?_
  unfold localDerivativeCost
  field_simp

theorem local_directionalMass (hL : 0 < L) (hR : 0 < R) (hb : R/L < 1/2)
    (hv : SmoothSlice v) (hz : (∫ x, v x ∂dx) = 0) (hd : divergenceX v = 0)
    (hs : ∀ x, R/L < flatDist x 0 → curlX v x = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) :
    directionalMass L v ≤ velocityGradientCost * Real.sqrt B * R := by
  rw [directionalMass, velocityGradientCost, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  simpa only [physicalPartial, List.length_singleton, pow_one, partialsSlice_cons,
    partialsSlice_nil, physicalDiff] using local_derivative_L1 hL hR hb hv hz hd hs hΔ j

theorem physicalL1_laplace (hL : 0 < L) (v : Slice) :
    physicalL1 L (physicalLaplace L v) = L * ∫ x, ‖laplacianSlice v x‖ ∂dx := by
  rw [physicalLaplace, physicalL1_smul, abs_of_pos (inv_pos.mpr (pow_pos hL 2))]
  field_simp

theorem vlocalone (hL : 0 < L) (hR : 0 < R) (hb : R/L < 1/2)
    (hv : SmoothSlice v) (hz : (∫ x, v x ∂dx) = 0) (hd : divergenceX v = 0)
    (hs : ∀ x, R/L < flatDist x 0 → curlX v x = 0)
    (hΔ : physicalL1 L (physicalLaplace L v) ≤ Real.sqrt B) :
    physicalL1 L v ≤ localVelocityCost L R * Real.sqrt B * R^2 ∧
      (∫ x, ‖spatialGradient L v x‖ ∂boxVolume L⁻¹) ≤ velocityGradientCost * Real.sqrt B * R := by
  rw [physicalL1_laplace hL] at hΔ
  exact ⟨local_velocity_L1 hL hR hb hv hz hd hs hΔ,
    (Damped.integral_gradient_le L hL hv).trans
      (local_directionalMass hL hR hb hv hz hd hs hΔ)⟩

end CriticalNS.Fourier
