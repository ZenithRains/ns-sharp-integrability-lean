module

public import CriticalNS.Transport.ResidualBands
public import CriticalNS.Transport.ScaledAverage
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
低通和高通在原始对偶范数上的作用。把乘子转移到零均值无散测试场。
高通的应力估计只用低通核的一阶矩和梯度控制的 Lipschitz 界。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart
open scoped Real ContDiff FourierTransform ENNReal NNReal

variable {m : (Axis → ℤ) → ℂ} {u v : Slice} {D r C B : ℝ} {G : Residual}

theorem axis_decomposition (v : Vec) : ∑ j, v j • Hill.axis j = v := by
  ext i
  rw [show (∑ j, v j • Hill.axis j) i = ∑ j, (v j • Hill.axis j) i from
    map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (fun j => v j • Hill.axis j) Finset.univ]
  simp [Hill.axis_apply]

theorem norm_linear_le_columns (T : Vec →L[ℝ] Vec) :
    ‖T‖ ≤ ‖(WithLp.toLp 2 (fun j => T (Hill.axis j)) : StressSpace)‖ := by
  refine T.opNorm_le_bound (norm_nonneg _) fun v => ?_
  have he := congrArg T (axis_decomposition v)
  rw [map_sum] at he
  rw [← he]
  refine (norm_sum_le _ _).trans ?_
  simp only [map_smul, norm_smul]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, mul_comm]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => ‖v j‖) (fun j => ‖T (Hill.axis j)‖)

theorem fderiv_wrap_axis (hu : SmoothSlice u) (x : Vec) (j : Axis) :
    fderiv ℝ (u ∘ wrap) x (Hill.axis j) = partialSlice j u (wrap x) := by
  have hV : ContDiff ℝ ∞ (u ∘ wrap) :=
    ContDiff.comp (g := fun y => u (project y)) hu.contDiff PiLp.contDiff_ofLp
  ext i
  let P : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  rw [partialSlice_apply, partialX_lift (v := P ∘ (u ∘ wrap)) (fun _ => rfl)
    (P.differentiable.comp (hV.differentiable (by simp))),
    (P.hasFDerivAt.comp x (hV.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

theorem norm_fderiv_wrap_le (hD : 0 < D) (hu : SmoothSlice u) (x : Vec) :
    ‖fderiv ℝ (u ∘ wrap) x‖ ≤ D * ‖spatialGradient D u (wrap x)‖ := by
  refine (norm_linear_le_columns _).trans_eq ?_
  simp_rw [fderiv_wrap_axis hu, spatialGradient, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hD).le, mul_inv_cancel_left₀ hD.ne']

theorem gradient_lipschitz (hD : 0 < D) (hu : SmoothSlice u)
    (h : ∀ x, ‖spatialGradient D u x‖ ≤ C) (x y : Torus) :
    ‖u y - u x‖ ≤ D * C * flatDist x y := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (h 0)
  have hV : ContDiff ℝ ∞ (u ∘ wrap) :=
    ContDiff.comp (g := fun y => u (project y)) hu.contDiff PiLp.contDiff_ofLp
  have hl : LipschitzWith (⟨D*C, mul_nonneg hD.le hC⟩ : ℝ≥0) (u ∘ wrap) :=
    lipschitzWith_of_nnNorm_fderiv_le (hV.differentiable (by simp)) fun z =>
      (norm_fderiv_wrap_le hD hu z).trans (mul_le_mul_of_nonneg_left (h _) hD.le)
  have hb := hl.dist_le_mul (rep (y-x) + rep x) (rep x)
  rw [Function.comp_apply, Function.comp_apply, wrap_add, wrap_rep x, rep_centered,
    dist_eq_norm, dist_eq_norm, add_sub_cancel_right, rep_dist, flatDist_comm] at hb
  exact hb

theorem integrable_spatialGradient (D : ℝ) (hu : SmoothSlice u) :
    Integrable (spatialGradient D u) dx :=
  (continuous_spatialGradient D hu).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem FiniteSymbol.gradient_vector (hm : FiniteSymbol m) (hu : SmoothSlice u)
    (D : ℝ) (x : Torus) :
    spatialGradient D (vectorMultiplier m u) x =
      ∫ y, kernel m (x-y) • spatialGradient D u y ∂dx := by
  apply PiLp.ext
  intro j
  let P : StressSpace →L[ℝ] Vec := PiLp.proj 2 (fun _ : Axis => Vec) j
  change D⁻¹ • partialSlice j (vectorMultiplier m u) x =
    P (∫ y, kernel m (x-y) • spatialGradient D u y ∂dx)
  rw [← P.integral_comp_comm (integrable_smul_convolution hm.smooth_kernel.continuous
    (integrable_spatialGradient D hu) x), ← hm.vector_partialSlice hu,
    hm.vector_eq_integral (smooth_partialSlice hu j).integrable, ← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun y => by
    change D⁻¹ • kernel m (x-y) • partialSlice j u y = P (kernel m (x-y) • spatialGradient D u y)
    rw [map_smul, smul_comm]
    rfl)

theorem FiniteSymbol.norm_gradient_vector (hm : FiniteSymbol m) (hu : SmoothSlice u)
    (h : ∀ x, ‖spatialGradient D u x‖ ≤ C) (x : Torus) :
    ‖spatialGradient D (vectorMultiplier m u) x‖ ≤ (∫ z, |kernel m z| ∂dx) * C := by
  rw [hm.gradient_vector hu]
  exact norm_convolution_le hm.smooth_kernel.continuous (ae_of_all _ h) x

theorem FiniteSymbol.vector_add (hm : FiniteSymbol m) (hu : Integrable u dx) (hv : Integrable v dx) :
    vectorMultiplier m (u+v) = vectorMultiplier m u + vectorMultiplier m v := by
  funext x
  rw [hm.vector_eq_integral (hu.add hv), Pi.add_apply, hm.vector_eq_integral hu, hm.vector_eq_integral hv]
  simp_rw [Pi.add_apply, smul_add]
  exact integral_add (integrable_smul_convolution hm.smooth_kernel.continuous hu x)
    (integrable_smul_convolution hm.smooth_kernel.continuous hv x)

theorem FiniteSymbol.vector_smul (hm : FiniteSymbol m) (hu : Integrable u dx) (a : ℝ) :
    vectorMultiplier m (a • u) = a • vectorMultiplier m u := by
  rw [← hm.vectorDensity_dx (hu.smul a), vectorDensity_smul, hm.vectorDensity_dx hu]

def FiniteSymbol.testMap (hm : FiniteSymbol m) : SpatialTest →ₗ[ℝ] SpatialTest where
  toFun φ := ⟨vectorMultiplier m φ.val, hm.smooth_vector _, by
    rw [hm.leray_vector (test_smooth φ), test_projected]⟩
  map_add' := fun φ ψ => Subtype.ext
    (hm.vector_add (test_smooth φ).integrable (test_smooth ψ).integrable)
  map_smul' := fun a φ => Subtype.ext (hm.vector_smul (test_smooth φ).integrable a)

def lowTest {r : ℝ} (hr : 0 < r) : SpatialTest →ₗ[ℝ] SpatialTest :=
  (finite_lowPassSymbol hr).testMap

def highTest {r : ℝ} (hr : 0 < r) : SpatialTest →ₗ[ℝ] SpatialTest :=
  LinearMap.id - lowTest hr

def lowResidual {r : ℝ} (hr : 0 < r) (G : Residual) : Residual := G.comp (lowTest hr)

def highResidual {r : ℝ} (hr : 0 < r) (G : Residual) : Residual := G.comp (highTest hr)

theorem lowTest_eq (hr : 0 < r) (φ : SpatialTest) :
    (lowTest hr φ).val = vectorMultiplier (lowSymbol r) φ.val :=
  vector_lowPass_of_mean_zero hr (test_smooth φ).integrable (test_mean_zero φ)

theorem highTest_eq (hr : 0 < r) (φ : SpatialTest) :
    (highTest hr φ).val = φ.val - vectorMultiplier (lowSymbol r) φ.val := by
  rw [← lowTest_eq hr φ]
  rfl

theorem highResidual_eq (hr : 0 < r) (G : Residual) :
    highResidual hr G = G - lowResidual hr G := by
  ext φ
  change G (φ - lowTest hr φ) = G φ - G (lowTest hr φ)
  rw [map_sub]

def lowMass : ℝ := ∫ y, ‖𝓕⁻ lowProfile y‖

def lowMoment : ℝ := 2 * π * ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖

theorem one_le_lowMass : 1 ≤ lowMass := by
  have h := norm_integral_le_integral_norm (μ := dx) (kernel (lowSymbol 1))
  rw [integral_kernel_low zero_lt_one, norm_one] at h
  simp only [Real.norm_eq_abs] at h
  exact h.trans (integral_abs_low zero_lt_one)

theorem lowMass_pos : 0 < lowMass := zero_lt_one.trans_le one_le_lowMass

theorem lowMoment_pos : 0 < lowMoment := by
  unfold lowMoment
  refine mul_pos (by positivity) ?_
  have hi : Integrable (fun y => ‖y‖ * ‖𝓕⁻ lowProfile y‖) := by
    have h := (𝓕⁻ (compactSupport_lowProfile.toSchwartzMap smooth_lowProfile)).integrable_pow_mul volume 1
    rw [SchwartzMap.fourierInv_coe] at h
    simp only [pow_one] at h
    exact h
  refine lt_of_le_of_ne (integral_nonneg fun _ => by positivity) fun hz => ?_
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hi).mp hz.symm
  have h0 : lowMass = 0 := by
    unfold lowMass
    refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [he, Measure.ae_ne (volume : Measure Vec) 0] with y hy hne
    exact (mul_eq_zero.mp hy).resolve_left (norm_ne_zero_iff.mpr hne)
  exact lowMass_pos.ne' h0

theorem dualSize_transfer {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : SpatialTest →ₗ[ℝ] E} {K : SpatialTest →ₗ[ℝ] F} (T : SpatialTest →ₗ[ℝ] SpatialTest)
    (hC : 0 < C) (hb : ∀ φ, ‖K φ‖ ≤ 1 → ‖J (T φ)‖ ≤ C) (G : Residual) :
    dualSize K (G.comp T) ≤ ENNReal.ofReal C * dualSize J G := by
  by_cases h : dualSize J G = ⊤
  · rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top
  have he : dualSize J G ≤ ENNReal.ofReal (dualSize J G).toReal := (ENNReal.ofReal_toReal h).ge
  conv_rhs => rw [← ENNReal.ofReal_toReal h, ← ENNReal.ofReal_mul hC.le]
  rw [dualSize_le_iff (by positivity)]
  intro φ hφ
  exact (dualSize_bound ENNReal.toReal_nonneg he (T φ)).trans
    ((mul_le_mul_of_nonneg_left (hb φ hφ) ENNReal.toReal_nonneg).trans_eq (mul_comm _ _))

theorem lowResidual_force (hr : 0 < r) (G : Residual) :
    forceNorm (lowResidual hr G) ≤ ENNReal.ofReal lowMass * forceNorm G := by
  refine dualSize_transfer (J := forceTest) (K := forceTest) (lowTest hr) lowMass_pos ?_ G
  intro φ hb
  rw [forceTest_norm_le_iff, lowTest_eq]
  intro x
  have h := (finite_lowSymbol hr).norm_vector_le (test_smooth φ).integrable
    (ae_of_all _ ((forceTest_norm_le_iff φ).mp hb)) x
  rw [mul_one] at h
  exact h.trans (integral_abs_low hr)

theorem lowResidual_stress (hr : 0 < r) (D : ℝ) (G : Residual) :
    stressNorm D (lowResidual hr G) ≤ ENNReal.ofReal lowMass * stressNorm D G := by
  refine dualSize_transfer (J := stressTest D) (K := stressTest D) (lowTest hr) lowMass_pos ?_ G
  intro φ hb
  rw [stressTest_norm_le_iff, lowTest_eq]
  intro x
  have h := (finite_lowSymbol hr).norm_gradient_vector (test_smooth φ)
    ((stressTest_norm_le_iff D φ).mp hb) x
  rw [mul_one] at h
  exact h.trans (integral_abs_low hr)

theorem highResidual_force (hr : 0 < r) (G : Residual) :
    forceNorm (highResidual hr G) ≤ ENNReal.ofReal (1 + lowMass) * forceNorm G := by
  refine dualSize_transfer (J := forceTest) (K := forceTest) (highTest hr)
    (add_pos zero_lt_one lowMass_pos) ?_ G
  intro φ hb
  rw [forceTest_norm_le_iff, highTest_eq]
  intro x
  have hφ := (forceTest_norm_le_iff φ).mp hb
  have h := (finite_lowSymbol hr).norm_vector_le (test_smooth φ).integrable (ae_of_all _ hφ) x
  rw [mul_one] at h
  exact (norm_sub_le _ _).trans (add_le_add (hφ x) (h.trans (integral_abs_low hr)))

theorem highResidual_stress (hr : 0 < r) (hD : 0 < D) (G : Residual) :
    stressNorm D (highResidual hr G) ≤ ENNReal.ofReal (lowMoment * r * D) * forceNorm G := by
  refine dualSize_transfer (J := forceTest) (K := stressTest D) (highTest hr)
    (mul_pos (mul_pos lowMoment_pos hr) hD) ?_ G
  intro φ hb
  rw [forceTest_norm_le_iff, highTest_eq]
  intro x
  rw [Pi.sub_apply, norm_sub_rev]
  refine (norm_low_sub_le hr (test_smooth φ).integrable (mul_nonneg hD.le zero_le_one)
    (gradient_lipschitz hD (test_smooth φ) ((stressTest_norm_le_iff D φ).mp hb)) x).trans_eq ?_
  unfold lowMoment
  ring

theorem highResidual_stress_physical {d : ℝ} (hd : 0 < d) (hD : 0 < D) (G : Residual) :
    stressNorm D (highResidual (div_pos hd hD) G) ≤ ENNReal.ofReal (lowMoment * d) * forceNorm G := by
  rw [← show lowMoment * (d / D) * D = lowMoment * d by field_simp]
  exact highResidual_stress (div_pos hd hD) hD G

end CriticalNS.Fourier
