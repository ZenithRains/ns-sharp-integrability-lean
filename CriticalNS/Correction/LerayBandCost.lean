module

public import CriticalNS.Correction.BandMoments
public import CriticalNS.Correction.DampedOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 投影在单个频带的两个端点。常数用单位频带的 欧氏核矩表示。
原场与物理旋度两条估计在各带独立取较小值。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open MeasureTheory Damped
open scoped Real FourierTransform

variable {r d D U W : ℝ} {v : Slice}

def lerayBandCost : ℝ :=
  kernelMoment bandProfile 0 +
    ∑ i : Axis, ∑ j : Axis, kernelMoment (derivsProfile [i,j] (greenProfile bandProfile)) 0

def curlBandCost : ℝ :=
  ∑ i : Axis, kernelMoment (derivsProfile [i] (greenProfile bandProfile)) 0

theorem lerayBandCost_nonneg : 0 ≤ lerayBandCost :=
  add_nonneg (kernelMoment_nonneg _ _) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => kernelMoment_nonneg _ _)

theorem curlBandCost_nonneg : 0 ≤ curlBandCost :=
  Finset.sum_nonneg fun _ _ => kernelMoment_nonneg _ _

theorem lerayMajorant_band_bound (hr : 0 < r) :
    (∫ x, lerayMajorant (bandSymbol r) x ∂dx) ≤ lerayBandCost := by
  have hm := finite_bandSymbol hr
  have hi (i j : Axis) := ((hm.green.deriv j).deriv i).integrable_abs_kernel
  have hs (i : Axis) := integrable_finsetSum Finset.univ fun j _ => hi i j
  simp only [lerayMajorant]
  rw [integral_add hm.integrable_abs_kernel (integrable_finsetSum Finset.univ fun i _ => hs i),
    integral_finsetSum _ (fun i _ => hs i)]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
  · simpa only [kernelMoment,pow_zero,mul_one,one_mul] using integral_abs_band hr
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_le_sum fun j _ => (green_band_kernel_L1 hr [i,j]).trans_eq (by
    simp only [List.length_cons,List.length_nil]
    field_simp
    ring)

theorem potentialMajorant_band_bound (hr : 0 < r) :
    (∫ x, potentialMajorant (bandSymbol r) x ∂dx) ≤ curlBandCost * r := by
  have hm := finite_bandSymbol hr
  simp only [potentialMajorant,curlBandCost]
  rw [integral_finsetSum _ (fun i _ => (hm.green.deriv i).integrable_abs_kernel),Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (green_band_kernel_L1 hr [i]).trans_eq (by
    simp only [List.length_cons,List.length_nil]
    field_simp
    ring)

def lerayBandPrice (d U W : ℝ) := min (lerayBandCost * U) (curlBandCost * d * W)

theorem lerayBandPrice_nonneg (hd : 0 ≤ d) (hu : 0 ≤ U) (hw : 0 ≤ W) :
    0 ≤ lerayBandPrice d U W :=
  le_min (mul_nonneg lerayBandCost_nonneg hu) (mul_nonneg (mul_nonneg curlBandCost_nonneg hd) hw)

theorem priorBand_leray_via_curl (hD : 0 < D) (hv : SmoothSlice v) (i : ℕ) :
    priorBand D i (leray v) =
      vectorPotential (vectorMultiplier (bandSymbol (wavelength D i / D)) (curlX v)) := by
  rw [(finite_bandSymbol (div_pos (wavelength_pos hD i) hD)).vectorPotential_vector
    (smooth_curlX hv),vectorPotential_curlX hv]
  rfl

theorem priorBand_leray_mass (hD : 0 < D) (hv : SmoothSlice v) (i : ℕ) :
    physicalL1 D (priorBand D i (leray v)) ≤
      lerayBandPrice (wavelength D i) (physicalL1 D v) (physicalL1 D (physicalCurl D v)) := by
  have hr := div_pos (wavelength_pos hD i) hD
  have hm := finite_bandSymbol hr
  apply le_min
  · rw [priorBand,← hm.leray_vector hv,← hm.vectorDensity_dx hv.integrable,physicalL1,physicalL1]
    refine (mul_le_mul_of_nonneg_left ((hm.integral_leray (bandSymbol_zero _) hv.integrable).trans
      (mul_le_mul_of_nonneg_right (lerayMajorant_band_bound hr)
        (integral_nonneg fun _ => norm_nonneg _))) (by positivity : 0 ≤ D^3)).trans_eq ?_
    ring
  · have hc := (smooth_curlX hv).integrable
    rw [priorBand_leray_via_curl hD hv,← hm.vectorDensity_dx hc,physicalL1,physicalCurl,
      physicalL1_smul,abs_of_pos (inv_pos.mpr hD)]
    refine (mul_le_mul_of_nonneg_left ((hm.integral_potential hc).trans
      (mul_le_mul_of_nonneg_right (potentialMajorant_band_bound hr)
        (integral_nonneg fun _ => norm_nonneg _))) (by positivity : 0 ≤ D^3)).trans_eq ?_
    field_simp

theorem priorBand_leray_point (hD : 0 < D) (hv : SmoothSlice v)
    (hu : ∀ x, ‖v x‖ ≤ U) (hw : ∀ x, ‖physicalCurl D v x‖ ≤ W) (i : ℕ) (x : Torus) :
    ‖priorBand D i (leray v) x‖ ≤ lerayBandPrice (wavelength D i) U W := by
  have hr := div_pos (wavelength_pos hD i) hD
  have hm := finite_bandSymbol hr
  have hU := (norm_nonneg _).trans (hu 0)
  have hW := (norm_nonneg _).trans (hw 0)
  apply le_min
  · rw [priorBand,← hm.leray_vector hv]
    exact (hm.norm_leray_of_bound (bandSymbol_zero _) hv.integrable (ae_of_all _ hu) x).trans
      (mul_le_mul_of_nonneg_right (lerayMajorant_band_bound hr) hU)
  · have h (y : Torus) : ‖curlX v y‖ ≤ D * W := by
      have hh := hw y
      rw [physicalCurl,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hD).le,
        inv_mul_le_iff₀ hD] at hh
      exact hh
    rw [priorBand_leray_via_curl hD hv]
    refine ((hm.norm_potential_of_bound (smooth_curlX hv).integrable (ae_of_all _ h) x).trans
      (mul_le_mul_of_nonneg_right (potentialMajorant_band_bound hr) (mul_nonneg hD.le hW))).trans_eq ?_
    field_simp

theorem priorBand_zero_low (hD : 0 < D) (v : Slice) {i : ℕ} (hi : i < 2) :
    priorBand D i v = 0 := by
  have hr : 1 ≤ π * (wavelength D i / D) := by
    rw [wavelength,show D / 2^i / D = (2^i)⁻¹ by field_simp]
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i ≤ 1 by omega)).trans
      ((pow_one _).le.trans Real.two_le_pi)
  rw [priorBand,bandSymbol_empty hr]
  ext x j
  simp [vectorMultiplier,scalarMultiplier,realSynthesis,synthesis]
end CriticalNS.Fourier
