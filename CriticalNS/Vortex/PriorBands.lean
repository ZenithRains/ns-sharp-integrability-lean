module

public import CriticalNS.Transport.PhysicalEstimates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
第 3 节旧速度的二进频带估计。L 是物理周期，r 是物理波长。
输入 Δ 的物理 L¹ 范数是 L 乘单位环面上的积分。所有阶保留精确核矩与频带半径。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory
open scoped Real

variable {m : (Axis → ℤ) → ℂ} {L r B : ℝ} {v : Slice}

theorem sliceCoeff_laplacian (hv : SmoothSlice v) (k : Axis → ℤ) :
    sliceCoeff (laplacianSlice v) k = -(frequencySquare k : ℂ) • sliceCoeff v k := by
  funext i
  simp only [sliceCoeff, laplacianSlice_apply, Pi.smul_apply, smul_eq_mul]
  exact mFourierCoeff_laplacianX (hv i) k

theorem FiniteSymbol.vector_laplacian (hm : FiniteSymbol m) (hv : SmoothSlice v) :
    vectorMultiplier m (laplacianSlice v) = laplacianSlice (vectorMultiplier m v) := by
  refine smoothSlice_ext_of_coeff (hm.smooth_vector _) (smooth_laplacianSlice (hm.smooth_vector v)) ?_
  intro k
  rw [hm.coeff_vector, sliceCoeff_laplacian hv, sliceCoeff_laplacian (hm.smooth_vector v),
    hm.coeff_vector, smul_comm]

theorem FiniteSymbol.via_laplacian (hm : FiniteSymbol m) (hz : m 0 = 0) (hv : SmoothSlice v) :
    vectorMultiplier m v = -vectorMultiplier (greenSymbol m) (laplacianSlice v) := by
  rw [hm.green.vector_laplacian hv, hm.laplacian_green hz v, neg_neg]

theorem FiniteSymbol.norm_partials_laplacian (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hv : SmoothSlice v) (js : List Axis) (x : Torus) :
    ‖partialsSlice js (vectorMultiplier m v) x‖ =
      ‖vectorMultiplier (derivsSymbol js (greenSymbol m)) (laplacianSlice v) x‖ := by
  rw [hm.via_laplacian hz hv, ← neg_one_smul ℝ (vectorMultiplier (greenSymbol m) _),
    partialsSlice_smul (hm.green.smooth_vector _), hm.green.partialSlices_vector,
    neg_one_smul, Pi.neg_apply, norm_neg]

theorem green_band_kernel_L1 (hr : 0 < r) (js : List Axis) :
    (∫ x, |kernel (derivsSymbol js (greenSymbol (bandSymbol r))) x| ∂dx) ≤
      r^2 * kernelMoment (derivsProfile js (greenProfile bandProfile)) 0 / r^js.length := by
  have h := annularSupport_bandProfile
  have hm := (finite_bandSymbol hr).green
  simpa only [hm.partialXs_kernel, pow_zero, mul_one, one_mul, abs_of_nonneg (sq_nonneg r)] using
    hm.weighted_partialXs (smooth_greenProfile smooth_bandProfile h) h.green.compact hr
      (greenSymbol_eq hr (bandSymbol_sample r)) 0 js

theorem green_band_kernel_LInf (hr : 0 < r) (js : List Axis) (x : Torus) :
    |kernel (derivsSymbol js (greenSymbol (bandSymbol r))) x| ≤
      (3/(π*r))^3 * (r^2 / r^js.length * 2^(js.length - 2 + (2 - js.length))) := by
  have h := annularSupport_bandProfile
  have hm := (finite_bandSymbol hr).green
  simpa only [heatSymbol_zero, hm.partialXs_kernel, zero_div, neg_zero, Real.exp_zero, mul_one,
    one_mul, abs_of_nonneg (sq_nonneg r)] using
    hm.abs_partial_heat h.green hr (le_refl (0:ℝ)) (greenSymbol_eq hr (bandSymbol_sample r)) js
      (h.derivs_green_bound norm_bandProfile_le js) x

theorem priorBand_partials_L1 (hr : 0 < r) (hL : 0 < L) (hv : SmoothSlice v) (js : List Axis) :
    L^3 * (∫ x, ‖(L^js.length)⁻¹ • partialsSlice js
      (vectorMultiplier (bandSymbol (r/L)) v) x‖ ∂dx) ≤
      kernelMoment (derivsProfile js (greenProfile bandProfile)) 0 *
        (L * ∫ x, ‖laplacianSlice v x‖ ∂dx) * r^2 / r^js.length := by
  have hs := div_pos hr hL
  have h := finite_bandSymbol hs
  have hv' := (smooth_laplacianSlice hv).integrable
  have hK := green_band_kernel_L1 hs js
  have hm := (h.green.derivs js).integral_norm_vector_le hv'
  simp_rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (L^js.length)⁻¹),
    h.norm_partials_laplacian (bandSymbol_zero _) hv, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_mul_of_nonneg_right hK (integral_nonneg fun _ => norm_nonneg _)))
    (by positivity)) (by positivity)).trans_eq ?_
  rw [div_pow, div_pow]
  field_simp

theorem priorBand_partials_LInf (hr : 0 < r) (hL : 0 < L) (hv : SmoothSlice v)
    (js : List Axis) (x : Torus) :
    ‖(L^js.length)⁻¹ • partialsSlice js (vectorMultiplier (bandSymbol (r/L)) v) x‖ ≤
      2^(js.length - 2 + (2 - js.length)) * (3/π)^3 *
        (L * ∫ y, ‖laplacianSlice v y‖ ∂dx) / r^(js.length+1) := by
  have hs := div_pos hr hL
  have h := finite_bandSymbol hs
  have hv' := (smooth_laplacianSlice hv).integrable
  have hk := h.green.derivs js
  have hb := norm_density_of_bound hv' (green_band_kernel_LInf hs js) x
  rw [hk.vectorDensity_dx hv'] at hb
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (L^js.length)⁻¹),
    h.norm_partials_laplacian (bandSymbol_zero _) hv]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  rw [div_pow (r) L 2, div_pow (r) L js.length, pow_succ]
  field_simp
  ring

theorem priorBand_L1 (hr : 0 < r) (hL : 0 < L) (hv : SmoothSlice v)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) :
    L^3 * (∫ x, ‖vectorMultiplier (bandSymbol (r/L)) v x‖ ∂dx) ≤
      kernelMoment (greenProfile bandProfile) 0 * Real.sqrt B * r^2 := by
  have h := priorBand_partials_L1 hr hL hv []
  simp only [List.length_nil, pow_zero, inv_one, one_smul, partialsSlice_nil, derivsProfile,
    div_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hΔ (kernelMoment_nonneg _ _)) (sq_nonneg _))

theorem priorBand_LInf (hr : 0 < r) (hL : 0 < L) (hv : SmoothSlice v)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) (x : Torus) :
    ‖vectorMultiplier (bandSymbol (r/L)) v x‖ ≤ (4*(3/π)^3) * Real.sqrt B / r := by
  have h := priorBand_partials_LInf hr hL hv [] x
  norm_num [partialsSlice_nil] at h
  exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ (by positivity)) hr.le)

end CriticalNS.Fourier
