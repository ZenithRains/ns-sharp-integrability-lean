module

public import CriticalNS.Foundation.LowKernel
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
有限乘子核的 Young 端点估计。先处理任意可积密度与底测度的卷积，
再用于实标量和向量乘子。单位体积下两个端点的常数皆为一。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Rotations
open scoped Real FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Torus} {f : Torus → E} {K : Torus → ℝ} {m : (Axis → ℤ) → ℂ}
  {u : Slice} {v : Torus → ℝ}

theorem integral_reflect (f : Torus → E) (x : Torus) :
    (∫ y, f (x-y) ∂dx) = ∫ y, f y ∂dx := by
  let _ : Measure.IsAddHaarMeasure dx := by unfold dx; infer_instance
  let _ : Measure.IsNegInvariant dx := Measure.IsAddHaarMeasure.isNegInvariant_of_regular dx
  exact integral_sub_left_eq_self f dx x

theorem integrable_smul_convolution (hK : Continuous K) (hf : Integrable f μ) (x : Torus) :
    Integrable (fun y => K (x-y) • f y) μ :=
  hf.bdd_smul ‖(⟨K, hK⟩ : C(Torus, ℝ))‖
    (hK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun y => (⟨K, hK⟩ : C(Torus, ℝ)).norm_coe_le_norm (x-y))

theorem integrable_smul_prod [SFinite μ] (hK : Continuous K) (hf : Integrable f μ) :
    Integrable (fun z : Torus × Torus => K (z.1-z.2) • f z.2) (dx.prod μ) :=
  (hf.comp_snd dx).bdd_smul ‖(⟨K, hK⟩ : C(Torus, ℝ))‖
    (hK.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    (ae_of_all _ fun z => (⟨K, hK⟩ : C(Torus, ℝ)).norm_coe_le_norm (z.1-z.2))

theorem integral_norm_smul_prod [SFinite μ] (hK : Continuous K) (hf : Integrable f μ) :
    (∫ x, ∫ y, ‖K (x-y) • f y‖ ∂μ ∂dx) =
      (∫ z, |K z| ∂dx) * ∫ y, ‖f y‖ ∂μ := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  rw [integral_integral_swap (integrable_smul_prod hK hf).norm]
  simp_rw [norm_smul, Real.norm_eq_abs, integral_mul_const,
    integral_sub_right_eq_self (fun z => |K z|)]
  exact integral_const_mul _ _

theorem integral_norm_convolution_le [SFinite μ] (hK : Continuous K) (hf : Integrable f μ) :
    (∫ x, ‖∫ y, K (x-y) • f y ∂μ‖ ∂dx) ≤
      (∫ z, |K z| ∂dx) * ∫ y, ‖f y‖ ∂μ := by
  rw [← integral_norm_smul_prod hK hf]
  have hi := integrable_smul_prod hK hf
  exact integral_mono hi.integral_prod_left.norm hi.norm.integral_prod_left
    fun x => norm_integral_le_integral_norm _

theorem norm_convolution_le_of_bound (hf : Integrable f μ) {C : ℝ}
    (hb : ∀ z, |K z| ≤ C) (x : Torus) :
    ‖∫ y, K (x-y) • f y ∂μ‖ ≤ C * ∫ y, ‖f y‖ ∂μ := by
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) (hf.norm.const_mul C) ?_)
  filter_upwards with y
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

theorem norm_convolution_le (hK : Continuous K) {C : ℝ}
    (hb : ∀ᵐ y ∂dx, ‖f y‖ ≤ C) (x : Torus) :
    ‖∫ y, K (x-y) • f y ∂dx‖ ≤ (∫ z, |K z| ∂dx) * C := by
  have hc : Continuous (fun y => |K (x-y)|) := (hK.comp (continuous_const.sub continuous_id)).abs
  have hi : Integrable (fun y => |K (x-y)|) dx :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_reflect (fun z => |K z|) x, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) (hi.mul_const C) ?_)
  filter_upwards [hb] with y hy
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

theorem FiniteSymbol.integral_norm_vector_le (hm : FiniteSymbol m) (hu : Integrable u dx) :
    (∫ x, ‖vectorMultiplier m u x‖ ∂dx) ≤ (∫ x, |kernel m x| ∂dx) * ∫ y, ‖u y‖ ∂dx := by
  simp_rw [hm.vector_eq_integral hu]
  exact integral_norm_convolution_le hm.smooth_kernel.continuous hu

theorem FiniteSymbol.norm_vector_le (hm : FiniteSymbol m) (hu : Integrable u dx)
    {C : ℝ} (hb : ∀ᵐ y ∂dx, ‖u y‖ ≤ C) (x : Torus) :
    ‖vectorMultiplier m u x‖ ≤ (∫ z, |kernel m z| ∂dx) * C := by
  rw [hm.vector_eq_integral hu]
  exact norm_convolution_le hm.smooth_kernel.continuous hb x

theorem FiniteSymbol.integral_abs_scalar_le (hm : FiniteSymbol m) (hv : Integrable v dx) :
    (∫ x, |scalarMultiplier m v x| ∂dx) ≤ (∫ x, |kernel m x| ∂dx) * ∫ y, |v y| ∂dx := by
  simp_rw [hm.scalar_eq_integral hv]
  simpa only [smul_eq_mul, Real.norm_eq_abs] using
    integral_norm_convolution_le hm.smooth_kernel.continuous hv

theorem FiniteSymbol.abs_scalar_le (hm : FiniteSymbol m) (hv : Integrable v dx)
    {C : ℝ} (hb : ∀ᵐ y ∂dx, |v y| ≤ C) (x : Torus) :
    |scalarMultiplier m v x| ≤ (∫ z, |kernel m z| ∂dx) * C := by
  rw [hm.scalar_eq_integral hv]
  have h : ∀ᵐ y ∂dx, ‖v y‖ ≤ C := by simpa only [Real.norm_eq_abs] using hb
  simpa only [smul_eq_mul, Real.norm_eq_abs] using
    norm_convolution_le hm.smooth_kernel.continuous h x

theorem norm_convolution_sub_le [CompleteSpace E] (hK : Continuous K) (hf : Integrable f dx)
    {L : ℝ} (hl : ∀ x y, ‖f y - f x‖ ≤ L * flatDist x y) (x : Torus) :
    ‖(∫ y, K (x-y) • f y ∂dx) - (∫ z, K z ∂dx) • f x‖ ≤
      (∫ z, |K z| * flatDist z 0 ∂dx) * L := by
  have hc : Continuous (fun y => K (x-y)) := hK.comp (continuous_const.sub continuous_id)
  have hi : Integrable (fun y => K (x-y) • f x) dx :=
    (hc.smul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hw : Continuous (fun y => |K (x-y)| * flatDist (x-y) 0) :=
    hc.abs.mul ((continuous_flatDist 0).comp (continuous_const.sub continuous_id))
  rw [← integral_reflect K x, ← integral_smul_const, ← integral_sub (integrable_smul_convolution hK hf x) hi,
    ← integral_reflect (fun z => |K z| * flatDist z 0) x, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _)
    ((hw.integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const L) ?_)
  filter_upwards with y
  have hdist : flatDist (x-y) 0 = flatDist x y := by
    simpa only [sub_self] using flatDist_sub x y y
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, hdist, mul_assoc, mul_comm _ L]
  exact mul_le_mul_of_nonneg_left (hl x y) (abs_nonneg _)

theorem FiniteSymbol.vector_lip_error (hm : FiniteSymbol m) (hu : Integrable u dx)
    {L : ℝ} (hl : ∀ x y, ‖u y - u x‖ ≤ L * flatDist x y) (x : Torus) :
    ‖vectorMultiplier m u x - (∫ z, kernel m z ∂dx) • u x‖ ≤
      (∫ z, |kernel m z| * flatDist z 0 ∂dx) * L := by
  rw [hm.vector_eq_integral hu]
  exact norm_convolution_sub_le hm.smooth_kernel.continuous hu hl x

theorem norm_low_sub_le {r : ℝ} (hr : 0 < r) (hu : Integrable u dx)
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ x y, ‖u y - u x‖ ≤ L * flatDist x y) (x : Torus) :
    ‖vectorMultiplier (lowSymbol r) u x - u x‖ ≤
      (2*π*r * ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖) * L := by
  have h := (finite_lowSymbol hr).vector_lip_error hu hl x
  rw [integral_kernel_low hr, one_smul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (first_moment_low hr) hL)

theorem norm_band_of_lip {r : ℝ} (hr : 0 < r) (hu : Integrable u dx)
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ x y, ‖u y - u x‖ ≤ L * flatDist x y) (x : Torus) :
    ‖vectorMultiplier (bandSymbol r) u x‖ ≤
      (2*π*r * ∫ y, ‖y‖ * ‖𝓕⁻ bandProfile y‖) * L := by
  have h := (finite_bandSymbol hr).vector_lip_error hu hl x
  rw [integral_kernel_band hr, zero_smul, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (first_moment_band hr) hL)


theorem kernel_lowPass {r : ℝ} (hr : 0 < r) :
    kernel (lowPassSymbol r) = fun x => kernel (lowSymbol r) x - 1 := by
  have h := finite_lowSymbol hr
  have hc : SmoothScalar (fun _ => 1) := contDiff_const
  refine smooth_ext_of_mFourierCoeff (finite_lowPassSymbol hr).smooth_kernel
    (ContDiff.sub h.smooth_kernel hc) ?_
  intro k
  rw [(finite_lowPassSymbol hr).coeff_kernel, mFourierCoeff_real_sub h.smooth_kernel hc,
    h.coeff_kernel, mFourierCoeff_real_const, lowPassSymbol]
  by_cases hk : k = 0
  · simp [hk, lowSymbol_zero]
  simp [hk]

theorem vector_lowPass {r : ℝ} (hr : 0 < r) (hu : Integrable u dx) (x : Torus) :
    vectorMultiplier (lowPassSymbol r) u x =
      vectorMultiplier (lowSymbol r) u x - ∫ y, u y ∂dx := by
  have h := finite_lowSymbol hr
  rw [(finite_lowPassSymbol hr).vector_eq_integral hu, h.vector_eq_integral hu, kernel_lowPass hr]
  simp_rw [sub_smul, one_smul]
  exact integral_sub (integrable_smul_convolution h.smooth_kernel.continuous hu x) hu

theorem vector_lowPass_of_mean_zero {r : ℝ} (hr : 0 < r) (hu : Integrable u dx)
    (hz : (∫ y, u y ∂dx) = 0) :
    vectorMultiplier (lowPassSymbol r) u = vectorMultiplier (lowSymbol r) u := by
  funext x
  rw [vector_lowPass hr hu, hz, sub_zero]

theorem norm_highPass_of_lip {r : ℝ} (hr : 0 < r) (hu : Integrable u dx)
    (hz : (∫ y, u y ∂dx) = 0)
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ x y, ‖u y - u x‖ ≤ L * flatDist x y) (x : Torus) :
    ‖u x - vectorMultiplier (lowPassSymbol r) u x‖ ≤
      (2*π*r * ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖) * L := by
  rw [vector_lowPass_of_mean_zero hr hu hz, norm_sub_rev]
  exact norm_low_sub_le hr hu hL hl x

theorem norm_lowPass_of_bound {r : ℝ} (hr : 0 < r) (hu : Integrable u dx)
    (hz : (∫ y, u y ∂dx) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ y ∂dx, ‖u y‖ ≤ C) (x : Torus) :
    ‖vectorMultiplier (lowPassSymbol r) u x‖ ≤ (∫ y, ‖𝓕⁻ lowProfile y‖) * C := by
  rw [vector_lowPass_of_mean_zero hr hu hz]
  exact ((finite_lowSymbol hr).norm_vector_le hu hb x).trans
    (mul_le_mul_of_nonneg_right (integral_abs_low hr) hC)

theorem norm_highPass_of_bound {r : ℝ} (hr : 0 < r) (hu : Integrable u dx)
    (hz : (∫ y, u y ∂dx) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, ‖u y‖ ≤ C) (x : Torus) :
    ‖u x - vectorMultiplier (lowPassSymbol r) u x‖ ≤ (1 + ∫ y, ‖𝓕⁻ lowProfile y‖) * C := by
  rw [add_mul, one_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb x)
    (norm_lowPass_of_bound hr hu hz hC (ae_of_all _ hb) x))


end CriticalNS.Fourier
