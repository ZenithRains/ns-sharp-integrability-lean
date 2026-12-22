module

public import CriticalNS.Vortex.TensorTranslation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
有限与径向频带的矩阵乘子。先保留每个矩阵的 Frobenius 范数做卷积，
再取物理总质量。对梯度也先整体卷积，从而没有逐分量取绝对值得到的维数损失。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart
open scoped Real FourierTransform

variable {m : (Axis → ℤ) → ℂ} {F H : TensorField} {D d : ℝ}

def tensorMultiplier (m : (Axis → ℤ) → ℂ) (F : TensorField) : TensorField :=
  fun i j => scalarMultiplier m (F i j)

theorem tensorMultiplier_column (m : (Axis → ℤ) → ℂ) (F : TensorField) (j : Axis) :
    column (tensorMultiplier m F) j = vectorMultiplier m (column F j) := rfl

theorem tensorMultiplier_symmetric (m : (Axis → ℤ) → ℂ)
    (h : ∀ x i j, F i j x = F j i x) (x : Torus) (i j : Axis) :
    tensorMultiplier m F i j x = tensorMultiplier m F j i x := by
  rw [tensorMultiplier, tensorMultiplier, funext (fun y => h y i j)]

theorem FiniteSymbol.smooth_tensor (hm : FiniteSymbol m) (F : TensorField) :
    SmoothTensor (tensorMultiplier m F) := fun _ _ => hm.smooth_scalar _

theorem FiniteSymbol.tensor_mem (hm : FiniteSymbol m) {r Q : ℝ} (hr : 0 < r)
    (hs : ∀ k, m k ≠ 0 → ‖scaledFrequency r k‖ ≤ Q) (F : TensorField) (i j : Axis) :
    tensorMultiplier m F i j ∈ Scheme.band (Scheme.freqBall r Q) := by
  refine (Scheme.mem_freq_band hr).mpr ⟨hm.smooth_scalar _, fun k hk => ?_⟩
  have he : m k = 0 := by_contra fun h => hk.not_ge (hs k h)
  rw [Scheme.coeff, tensorMultiplier, hm.coeff_scalar, he, zero_mul]

theorem FiniteSymbol.tensor_eq_integral (hm : FiniteSymbol m)
    (hF : Integrable (tensorValue F) dx) (x : Torus) :
    tensorValue (tensorMultiplier m F) x = ∫ y, kernel m (x-y) • tensorValue F y ∂dx := by
  apply PiLp.ext
  intro j
  let P : StressSpace →L[ℝ] Vec := PiLp.proj 2 (fun _ : Axis => Vec) j
  change vectorMultiplier m (column F j) x = P (∫ y, kernel m (x-y) • tensorValue F y ∂dx)
  rw [hm.vector_eq_integral (integrable_column hF j),
    ← P.integral_comp_comm (integrable_smul_convolution hm.smooth_kernel.continuous hF x)]
  simp only [map_smul]
  rfl

theorem FiniteSymbol.tensorMass_le (hm : FiniteSymbol m) (hD : 0 < D)
    (hF : Integrable (tensorValue F) dx) :
    tensorMass (boxVolume D⁻¹) (tensorMultiplier m F) ≤
      (∫ y, |kernel m y| ∂dx) * tensorMass (boxVolume D⁻¹) F := by
  rw [tensorMass_box hD, tensorMass_box hD, mul_left_comm _ (D^3)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [tensorMass, hm.tensor_eq_integral hF]
  exact integral_norm_convolution_le hm.smooth_kernel.continuous hF

theorem FiniteSymbol.tensorMass_sub_le (hm : FiniteSymbol m) (hD : 0 < D)
    (hF : SmoothTensor F) :
    tensorMass (boxVolume D⁻¹) (tensorMultiplier m F - (∫ y, kernel m y ∂dx) • F) ≤
      (∫ y, |kernel m y| * flatDist y 0 ∂dx) * D * tensorGradientMass D F := by
  have hi := (continuous_tensorValue hF).integrable_of_hasCompactSupport
    (μ := dx) (.of_compactSpace _)
  have he (x : Torus) :
      tensorValue (tensorMultiplier m F - (∫ y, kernel m y ∂dx) • F) x =
        tensorValue (tensorMultiplier m F) x - (∫ y, kernel m y ∂dx) • tensorValue F x := rfl
  rw [tensorMass_box hD, tensorGradientMass_box hD]
  simp only [tensorMass, he, hm.tensor_eq_integral hi]
  exact (mul_le_mul_of_nonneg_left
    (integral_torus_convolution_sub_le hm.smooth_kernel.continuous (continuous_tensorValue hF)
      (integral_tensor_shift_le hD hF)) (by positivity : 0 ≤ D^3)).trans_eq (by ring)

theorem FiniteSymbol.tensor_partials (hm : FiniteSymbol m) (hF : SmoothTensor F)
    (js : List Axis) :
    tensorMultiplier m (partialsTensor js F) = partialsTensor js (tensorMultiplier m F) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    funext a b
    change scalarMultiplier m (partialX j (partialsTensor js F a b)) =
      partialX j (partialsTensor js (tensorMultiplier m F) a b)
    rw [← ih]
    exact hm.scalar_partialX (smooth_partialsTensor hF js a b) j

theorem FiniteSymbol.tensor_physicalPartial (hm : FiniteSymbol m) (hF : SmoothTensor F)
    (D : ℝ) (js : List Axis) :
    tensorMultiplier m (physicalTensorPartial D js F) =
      physicalTensorPartial D js (tensorMultiplier m F) := by
  rw [physicalTensorPartial, physicalTensorPartial, ← hm.tensor_partials hF]
  funext i j
  exact hm.scalar_const_mul _ _

theorem FiniteSymbol.tensorGradient_eq_integral (hm : FiniteSymbol m)
    (hF : SmoothTensor F) (D : ℝ) (x : Torus) :
    tensorGradient D (tensorMultiplier m F) x =
      ∫ y, kernel m (x-y) • tensorGradient D F y ∂dx := by
  apply PiLp.ext
  intro j
  let P : TensorGradientSpace →L[ℝ] StressSpace := PiLp.proj 2 (fun _ : Axis => StressSpace) j
  have hi := (continuous_tensorGradient hF D).integrable_of_hasCompactSupport
    (μ := dx) (.of_compactSpace _)
  have hj := (continuous_tensorValue (smooth_physicalTensorPartial hF D [j])).integrable_of_hasCompactSupport
    (μ := dx) (.of_compactSpace _)
  change tensorValue (physicalTensorPartial D [j] (tensorMultiplier m F)) x =
    P (∫ y, kernel m (x-y) • tensorGradient D F y ∂dx)
  rw [← hm.tensor_physicalPartial hF, hm.tensor_eq_integral hj,
    ← P.integral_comp_comm (integrable_smul_convolution hm.smooth_kernel.continuous hi x)]
  simp only [map_smul]
  rfl

theorem FiniteSymbol.tensorGradientMass_le (hm : FiniteSymbol m) (hD : 0 < D)
    (hF : SmoothTensor F) :
    tensorGradientMass D (tensorMultiplier m F) ≤
      (∫ y, |kernel m y| ∂dx) * tensorGradientMass D F := by
  rw [tensorGradientMass_box hD, tensorGradientMass_box hD, mul_left_comm _ (D^3)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp_rw [hm.tensorGradient_eq_integral hF]
  exact integral_norm_convolution_le hm.smooth_kernel.continuous
    ((continuous_tensorGradient hF D).integrable_of_hasCompactSupport (.of_compactSpace _))

theorem tensorGradient_sub (hF : SmoothTensor F) (hH : SmoothTensor H) (D : ℝ) (x : Torus) :
    tensorGradient D (F-H) x = tensorGradient D F x - tensorGradient D H x := by
  ext j i l
  change (D^1)⁻¹ * partialX j (fun y => F l i y - H l i y) x =
    (D^1)⁻¹ * partialX j (F l i) x - (D^1)⁻¹ * partialX j (H l i) x
  rw [partialX_sub (hF l i) (hH l i), mul_sub]

theorem tensorGradientMass_sub_le (hF : SmoothTensor F) (hH : SmoothTensor H) (D : ℝ) :
    tensorGradientMass D (F-H) ≤ tensorGradientMass D F + tensorGradientMass D H := by
  have hi := (continuous_tensorGradient hF D).norm.integrable_of_hasCompactSupport
    (μ := boxVolume D⁻¹) (.of_compactSpace _)
  have hj := (continuous_tensorGradient hH D).norm.integrable_of_hasCompactSupport
    (μ := boxVolume D⁻¹) (.of_compactSpace _)
  simp only [tensorGradientMass, tensorGradient_sub hF hH]
  rw [← integral_add hi hj]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.add hj)
    (ae_of_all _ fun _ => norm_sub_le _ _)

def bandMassKernel : ℝ := ∫ y, ‖𝓕⁻ bandProfile y‖

def bandMoment : ℝ := 2 * π * ∫ y, ‖y‖ * ‖𝓕⁻ bandProfile y‖

theorem bandMassKernel_nonneg : 0 ≤ bandMassKernel := integral_nonneg fun _ => norm_nonneg _

theorem bandMoment_nonneg : 0 ≤ bandMoment :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

theorem lowTensor_mass (hd : 0 < d) (hD : 0 < D) (hF : Integrable (tensorValue F) dx) :
    tensorMass (boxVolume D⁻¹) (tensorMultiplier (lowSymbol (d/D)) F) ≤
      lowMass * tensorMass (boxVolume D⁻¹) F :=
  ((finite_lowSymbol (div_pos hd hD)).tensorMass_le hD hF).trans
    (mul_le_mul_of_nonneg_right (integral_abs_low (div_pos hd hD)) (tensorMass_nonneg _ _))

theorem bandTensor_mass (hd : 0 < d) (hD : 0 < D) (hF : Integrable (tensorValue F) dx) :
    tensorMass (boxVolume D⁻¹) (tensorMultiplier (bandSymbol (d/D)) F) ≤
      bandMassKernel * tensorMass (boxVolume D⁻¹) F :=
  ((finite_bandSymbol (div_pos hd hD)).tensorMass_le hD hF).trans
    (mul_le_mul_of_nonneg_right (integral_abs_band (div_pos hd hD)) (tensorMass_nonneg _ _))

theorem lowTensor_gradientMass (hd : 0 < d) (hD : 0 < D) (hF : SmoothTensor F) :
    tensorGradientMass D (tensorMultiplier (lowSymbol (d/D)) F) ≤
      lowMass * tensorGradientMass D F :=
  ((finite_lowSymbol (div_pos hd hD)).tensorGradientMass_le hD hF).trans
    (mul_le_mul_of_nonneg_right (integral_abs_low (div_pos hd hD)) (tensorGradientMass_nonneg _ _))

theorem bandTensor_gradientMass (hd : 0 < d) (hD : 0 < D) (hF : SmoothTensor F) :
    tensorGradientMass D (tensorMultiplier (bandSymbol (d/D)) F) ≤
      bandMassKernel * tensorGradientMass D F :=
  ((finite_bandSymbol (div_pos hd hD)).tensorGradientMass_le hD hF).trans
    (mul_le_mul_of_nonneg_right (integral_abs_band (div_pos hd hD)) (tensorGradientMass_nonneg _ _))

theorem lowTensor_mass_error (hd : 0 < d) (hD : 0 < D) (hF : SmoothTensor F) :
    tensorMass (boxVolume D⁻¹) (tensorMultiplier (lowSymbol (d/D)) F - F) ≤
      lowMoment * d * tensorGradientMass D F := by
  have hr := div_pos hd hD
  have h := (finite_lowSymbol hr).tensorMass_sub_le hD hF
  rw [integral_kernel_low hr, one_smul] at h
  refine h.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (first_moment_low hr) hD.le).trans_eq ?_)
    (tensorGradientMass_nonneg _ _))
  unfold lowMoment
  field_simp

theorem bandTensor_mass_derivative (hd : 0 < d) (hD : 0 < D) (hF : SmoothTensor F) :
    tensorMass (boxVolume D⁻¹) (tensorMultiplier (bandSymbol (d/D)) F) ≤
      bandMoment * d * tensorGradientMass D F := by
  have hr := div_pos hd hD
  have h := (finite_bandSymbol hr).tensorMass_sub_le hD hF
  rw [integral_kernel_band hr, zero_smul, sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (first_moment_band hr) hD.le).trans_eq ?_)
    (tensorGradientMass_nonneg _ _))
  unfold bandMoment
  field_simp

theorem lowTensor_gradient_error (hd : 0 < d) (hD : 0 < D) (hF : SmoothTensor F) :
    tensorGradientMass D (tensorMultiplier (lowSymbol (d/D)) F - F) ≤
      (1 + lowMass) * tensorGradientMass D F := by
  rw [add_mul, one_mul, add_comm]
  exact (tensorGradientMass_sub_le ((finite_lowSymbol (div_pos hd hD)).smooth_tensor F) hF D).trans
    (add_le_add_left (lowTensor_gradientMass hd hD hF) _)

theorem FiniteSymbol.tensorDiv_multiplier (hm : FiniteSymbol m) (hF : SmoothTensor F) :
    tensorDiv (tensorMultiplier m F) = vectorMultiplier m (tensorDiv F) := by
  have hi (j : Axis) := (smooth_partialSlice (hF.column j) j).integrable
  rw [← hm.vectorDensity_dx hF.div.integrable, tensorDiv, tensorDiv,
    hm.vectorDensity_sum (V := fun j => partialSlice j (column F j)) hi]
  exact Finset.sum_congr rfl fun j _ => by
    rw [tensorMultiplier_column, hm.vectorDensity_dx (hi j), hm.vector_partialSlice (hF.column j)]

theorem norm_physical_div_le (D : ℝ) (F : TensorField) (x : Torus) :
    ‖D⁻¹ • tensorDiv F x‖ ≤ Real.sqrt 3 * ‖tensorGradient D F x‖ := by
  rw [tensorDiv, Finset.sum_apply, Finset.smul_sum]
  refine (norm_sum_le _ _).trans ?_
  have h (j : Axis) : ‖D⁻¹ • partialSlice j (column F j) x‖ ≤
      ‖tensorGradient D F x j‖ := by
    have he : D⁻¹ • partialSlice j (column F j) x = tensorGradient D F x j j := by
      simp only [tensorGradient, physicalTensorPartial, List.length_singleton, pow_one]
      rfl
    rw [he]
    exact PiLp.norm_apply_le _ _
  refine (Finset.sum_le_sum (fun j _ => h j)).trans (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), PiLp.norm_sq_eq_of_L2]
  simpa [Axis] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Axis => (1:ℝ))
    (fun j => ‖tensorGradient D F x j‖)

theorem integral_physical_div_le (D : ℝ) (hF : SmoothTensor F) :
    (∫ x, ‖D⁻¹ • tensorDiv F x‖ ∂boxVolume D⁻¹) ≤ Real.sqrt 3 * tensorGradientMass D F := by
  rw [tensorGradientMass, ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (((continuous_tensorGradient hF D).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _) (ae_of_all _ (norm_physical_div_le D F))

end CriticalNS.Fourier
