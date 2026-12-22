module

public import CriticalNS.Transport.DampedJets
public import CriticalNS.Transport.HillAveraging
public import CriticalNS.Transport.ResidualRiesz
public import CriticalNS.Vortex.DampedHeat
public import CriticalNS.Vortex.HillCommutators
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cutoff Residual Tensors, Dyadic Decompositions, and Equivariant Shell Rotations

Monograph chapter `CriticalNS.Vortex.ResidualRotation` consolidating 10 topological layer sections.
-/

public section
noncomputable section

section Shard_ProductCost

/-! Integral bound for the difference of products of two components, requiring L¹ integrability only of the two integrated factors. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
theorem product_perturbation {u v f g : X → ℝ} {A B : ℝ}
    (hu : AEStronglyMeasurable u μ) (hg : AEStronglyMeasurable g μ)
    (hv : Integrable v μ) (hf : Integrable f μ)
    (ha : ∀ᵐ x ∂μ, |u x - f x| ≤ A) (hb : ∀ᵐ x ∂μ, |v x - g x| ≤ B) :
    Integrable (fun x => u x * v x - f x * g x) μ ∧
      (∫ x, |u x * v x - f x * g x| ∂μ) ≤
        A * (∫ x, |v x| ∂μ) + B * (∫ x, |f x| ∂μ) := by
  have hdom : Integrable (fun x => A * |v x| + B * |f x|) μ :=
    (hv.abs.const_mul A).add (hf.abs.const_mul B)
  have hmeas : AEStronglyMeasurable (fun x => u x * v x - f x * g x) μ :=
    (hu.mul hv.aestronglyMeasurable).sub (hf.aestronglyMeasurable.mul hg)
  have hbound : ∀ᵐ x ∂μ, |u x * v x - f x * g x| ≤ A * |v x| + B * |f x| := by
    filter_upwards [ha, hb] with x hxa hxb
    calc |u x * v x - f x * g x|
        = |(u x - f x) * v x + (v x - g x) * f x| := by ring_nf
      _ ≤ |(u x - f x) * v x| + |(v x - g x) * f x| := abs_add_le _ _
      _ = |u x - f x| * |v x| + |v x - g x| * |f x| := by rw [abs_mul, abs_mul]
      _ ≤ A * |v x| + B * |f x| :=
          add_le_add (mul_le_mul_of_nonneg_right hxa (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hxb (abs_nonneg _))
  have hint : Integrable (fun x => u x * v x - f x * g x) μ :=
    hdom.mono' hmeas (hbound.mono fun _ hx => by rwa [Real.norm_eq_abs])
  refine ⟨hint, ?_⟩
  calc (∫ x, |u x * v x - f x * g x| ∂μ)
      ≤ ∫ x, (A * |v x| + B * |f x|) ∂μ := integral_mono_ae hint.abs hdom hbound
    _ = (∫ x, A * |v x| ∂μ) + ∫ x, B * |f x| ∂μ :=
        integral_add (hv.abs.const_mul A) (hf.abs.const_mul B)
    _ = A * (∫ x, |v x| ∂μ) + B * (∫ x, |f x| ∂μ) := by
        rw [integral_const_mul, integral_const_mul]

end CriticalNS.Hill

end Shard_ProductCost

section Shard_ResidualCutoff

/-!
Action of low-pass and high-pass filters on the primal dual norms, transferring
multipliers to mean-zero divergence-free test fields. The high-pass stress
estimate uses only the first moment of the low-pass kernel and the Lipschitz
bound controlled by the gradient.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart
open scoped Real ContDiff FourierTransform ENNReal NNReal

variable {m : (Axis → ℤ) → ℂ} {u v : Slice} {D r C B : ℝ} {G : Residual}

theorem axis_decomposition (v : Vec) : ∑ j, v j • Hill.axis j = v := by
  ext i
  rw [show (∑ j, v j • Hill.axis j) i = ∑ j, (v j • Hill.axis j) i from
    map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (fun j => v j • Hill.axis j) Finset.univ]
  simp [Hill.axis_apply]

private theorem norm_linear_le_columns (T : Vec →L[ℝ] Vec) :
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

private theorem integrable_spatialGradient (D : ℝ) (hu : SmoothSlice u) :
    Integrable (spatialGradient D u) dx :=
  (continuous_spatialGradient D hu).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem FiniteSymbol.gradient_vector (hm : FiniteSymbol m) (hu : SmoothSlice u)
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

private theorem FiniteSymbol.norm_gradient_vector (hm : FiniteSymbol m) (hu : SmoothSlice u)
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

@[expose] def FiniteSymbol.testMap (hm : FiniteSymbol m) : SpatialTest →ₗ[ℝ] SpatialTest where
  toFun φ := ⟨vectorMultiplier m φ.val, hm.smooth_vector _, by
    rw [hm.leray_vector (test_smooth φ), test_projected]⟩
  map_add' := fun φ ψ => Subtype.ext
    (hm.vector_add (test_smooth φ).integrable (test_smooth ψ).integrable)
  map_smul' := fun a φ => Subtype.ext (hm.vector_smul (test_smooth φ).integrable a)

@[expose] def lowTest {r : ℝ} (hr : 0 < r) : SpatialTest →ₗ[ℝ] SpatialTest :=
  (finite_lowPassSymbol hr).testMap

@[expose] def highTest {r : ℝ} (hr : 0 < r) : SpatialTest →ₗ[ℝ] SpatialTest :=
  LinearMap.id - lowTest hr

@[expose] def lowResidual {r : ℝ} (hr : 0 < r) (G : Residual) : Residual := G.comp (lowTest hr)

@[expose] def highResidual {r : ℝ} (hr : 0 < r) (G : Residual) : Residual := G.comp (highTest hr)

theorem lowTest_eq (hr : 0 < r) (φ : SpatialTest) :
    (lowTest hr φ).val = vectorMultiplier (lowSymbol r) φ.val :=
  vector_lowPass_of_mean_zero hr (test_smooth φ).integrable (test_mean_zero φ)

private theorem highTest_eq (hr : 0 < r) (φ : SpatialTest) :
    (highTest hr φ).val = φ.val - vectorMultiplier (lowSymbol r) φ.val := by
  rw [← lowTest_eq hr φ]
  rfl

theorem highResidual_eq (hr : 0 < r) (G : Residual) :
    highResidual hr G = G - lowResidual hr G := by
  ext φ
  change G (φ - lowTest hr φ) = G φ - G (lowTest hr φ)
  rw [map_sub]

@[expose] def lowMass : ℝ := ∫ y, ‖𝓕⁻ lowProfile y‖

@[expose] def lowMoment : ℝ := 2 * π * ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖

private theorem one_le_lowMass : 1 ≤ lowMass := by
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

end Shard_ResidualCutoff

section Shard_ResidualHeat

/-!
Action of the heat potential on physical frequency bands directly on residuals
tested against test fields. Force and stress representatives may carry distinct
underlying measures; verifying equality on mean-zero divergence-free test fields
yields the same heat potential at every time.
-/

namespace CriticalNS.Fourier
open MeasureTheory
open scoped Real RealInnerProductSpace ENNReal

variable {L d : ℝ} {μ η : Measure Torus} {u : Slice} {R : TensorField} {G : Residual}

@[expose] def forceAction (μ : Measure Torus) (u : Slice) (hu : Integrable u μ) : Residual where
  toFun φ := ∫ x, ⟪φ.val x, u x⟫ ∂μ
  map_add' := by
    intro φ ψ
    change (∫ x, ⟪φ.val x + ψ.val x, u x⟫ ∂μ) = _
    simp_rw [inner_add_left]
    exact integral_add (integrable_inner_continuous (test_smooth φ).continuous hu)
      (integrable_inner_continuous (test_smooth ψ).continuous hu)
  map_smul' := by
    intro a φ
    change (∫ x, ⟪a • φ.val x, u x⟫ ∂μ) = a * ∫ x, ⟪φ.val x, u x⟫ ∂μ
    simp_rw [real_inner_smul_left, integral_const_mul]

@[expose] def residualPotential (hd : 0 < d) (hL : 0 < L) (ν : ℝ) (G : Residual) (t : ℝ) : Slice :=
  (L/L^3) • vectorPotential ((finite_heatBandSymbol hd hL ν t).residual G)

theorem residualPotential_force (hd : 0 < d) (hL : 0 < L) (ν : ℝ)
    (hu : Integrable u μ) (he : ∀ φ : SpatialTest, (∫ x, ⟪φ.val x, u x⟫ ∂μ) = G φ) :
    residualPotential hd hL ν G = physicalPotential L d ν μ u := by
  funext t
  have hm := finite_heatBandSymbol hd hL ν t
  rw [residualPotential, hm.residual_of_force (heatBandSymbol_zero L d ν t) hu he,
    vectorPotential_leray (hm.smooth_vectorDensity hu), physicalPotential]

theorem residualPotential_stress (hd : 0 < d) (hL : 0 < L) (ν : ℝ)
    (hR : Integrable (tensorValue R) η)
    (he : ∀ φ : SpatialTest, (∫ x, ⟪-spatialGradient L φ.val x, tensorValue R x⟫ ∂η) = G φ) :
    residualPotential hd hL ν G = physicalStressPotential L d ν η R := by
  funext t
  have hm := finite_heatBandSymbol hd hL ν t
  have hs (j : Axis) := (hm.deriv j).smooth_vectorDensity (integrable_column hR j)
  rw [residualPotential, hm.residual_of_stress hR he, vectorPotential_sum
    (V := fun j => L⁻¹ • leray (vectorDensity (derivSymbol j (heatBandSymbol L d ν t)) η (column R j)))
    (fun j => (smooth_leray (hs j)).smul _), Finset.smul_sum, physicalStressPotential]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hv := hm.smooth_vectorDensity (integrable_column hR j)
  rw [vectorPotential_smul (smooth_leray (hs j)), vectorPotential_leray (hs j),
    physicalPotential, partialSlice_smul (smooth_vectorPotential hv),
    ← vectorPotential_partialSlice hv, smul_comm]
  have hp := hm.partials_vectorDensity (integrable_column hR j) [j]
  rw [partialsSlice_cons, partialsSlice_nil, derivsSymbol, derivsSymbol] at hp
  rw [hp]

private theorem physicalPotential_eq_stress (hd : 0 < d) (hL : 0 < L) (ν : ℝ)
    (hu : Integrable u μ) (hR : Integrable (tensorValue R) η)
    (h : ∀ φ : SpatialTest, (∫ x, ⟪φ.val x, u x⟫ ∂μ) =
      ∫ x, ⟪-spatialGradient L φ.val x, tensorValue R x⟫ ∂η) (t : ℝ) :
    physicalPotential L d ν μ u t = physicalStressPotential L d ν η R t := by
  let G := forceAction μ u hu
  have hf : ∀ φ : SpatialTest, (∫ x, ⟪φ.val x, u x⟫ ∂μ) = G φ := fun _ => rfl
  exact congrFun ((residualPotential_force hd hL ν hu hf).symm.trans
    (residualPotential_stress hd hL ν hR fun φ => (h φ).symm.trans (hf φ))) t

private theorem residualPotential_curl (hd : 0 < d) (hL : 0 < L) (ν t : ℝ)
    (h : forceNorm G ≠ ∞) :
    L⁻¹ • curlX (residualPotential hd hL ν G t) =
      (finite_heatBandSymbol hd hL ν t).physicalResidual L G := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  rw [residualPotential_force hd hL ν hu he, physicalPotential_curl hd hL ν t hu,
    physicalProjected, FiniteSymbol.physicalResidual,
    (finite_heatBandSymbol hd hL ν t).residual_of_force (heatBandSymbol_zero L d ν t) hu he]

theorem residualPotential_initial_curl (hd : 0 < d) (hL : 0 < L) (ν : ℝ)
    (h : forceNorm G ≠ ∞) :
    L⁻¹ • curlX (residualPotential hd hL ν G 0) = residualBand hd hL G := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  rw [residualPotential_force hd hL ν hu he, physicalPotential_curl hd hL ν 0 hu,
    physicalProjected, heatBandSymbol_initial, residualBand, FiniteSymbol.physicalResidual,
    (finite_bandSymbol (div_pos hd hL)).residual_of_force (bandSymbol_zero _) hu he]

private theorem residualPotential_heat_equation (hd : 0 < d) (hL : 0 < L) (ν t : ℝ)
    (h : forceNorm G ≠ ∞) (x : Torus) :
    HasDerivAt (fun s => residualPotential hd hL ν G s x)
      ((ν/L^2) • laplacianSlice (residualPotential hd hL ν G t) x) t := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  rw [residualPotential_force hd hL ν hu he]
  exact physicalPotential_heat_equation hd hL ν t hu x

end CriticalNS.Fourier

end Shard_ResidualHeat

section Shard_StressAction

/-! Componentwise negative physical gradient; isotropic terms vanish pointwise on every projected test field. -/

namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus Rotations Chart Set Filter
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate

variable {D : ℝ} {H : TensorField} {p : Torus → ℝ}

@[expose] def stressEntry (D : ℝ) (φ : SpatialTest) (i j : Axis) (x : Torus) : ℝ :=
  -D⁻¹ * partialX j (fun y => φ.val y i) x

theorem stressEntry_eq (D : ℝ) (φ : SpatialTest) (i j : Axis) (x : Torus) :
    stressEntry D φ i j x = stressTest D φ x j i := by
  simp [stressEntry, stressTest_apply, spatialGradient, partialSlice]

theorem stressEntry_smooth (D : ℝ) (φ : SpatialTest) (i j : Axis) :
    SmoothScalar (stressEntry D φ i j) :=
  ContDiff.mul contDiff_const (((test_smooth φ) i).partialX j)

private theorem stressEntry_trace (D : ℝ) (φ : SpatialTest) (x : Torus) :
    ∑ i, stressEntry D φ i i x = 0 := by
  simp only [stressEntry, ← Finset.mul_sum]
  change -D⁻¹ * divergenceX φ.val x = 0
  rw [test_divergence_zero, Pi.zero_apply, mul_zero]

private theorem stressEntry_cancel (D : ℝ) (φ : SpatialTest) (H : TensorField) (p : Torus → ℝ) (x : Torus) :
    (∑ i, ∑ j, (H i j x + p x * Hill.axis i j) * stressEntry D φ i j x) =
      ∑ i, ∑ j, H i j x * stressEntry D φ i j x := by
  simp only [add_mul, Finset.sum_add_distrib, Hill.axis_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum,
    stressEntry_trace, add_zero]

theorem matrixIntegral_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : Axis → Axis → X → ℝ} (hi : ∀ i j, Integrable (F i j) μ) :
    (∑ i, ∑ j, ∫ x, F i j x ∂μ) = ∫ x, ∑ i, ∑ j, F i j x ∂μ := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hi i j).symm

private theorem stressEntry_ibp (hD : 0 < D) (hH : SmoothTensor H) (φ : SpatialTest) (i j : Axis) :
    (∫ x, H i j x * stressEntry D φ i j x ∂boxVolume D⁻¹) =
      ∫ x, D⁻¹ * (partialX j (H i j) x * φ.val x i) ∂boxVolume D⁻¹ := by
  rw [integral_boxVolume (inv_pos.mpr hD), integral_boxVolume (inv_pos.mpr hD)]
  simp_rw [stressEntry, mul_left_comm (H i j _) (-D⁻¹)]
  rw [integral_const_mul, integral_const_mul, integral_partialX_mul (hH i j) (test_smooth φ i)]
  ring

theorem stressAction (hD : 0 < D) (hH : SmoothTensor H) (hp : SmoothScalar p) (φ : SpatialTest) :
    (∑ i, ∑ j, ∫ x, (H i j x + p x * Hill.axis i j) * stressEntry D φ i j x ∂boxVolume D⁻¹) =
      ∫ x, ⟪φ.val x, D⁻¹ • tensorDiv H x⟫ ∂boxVolume D⁻¹ := by
  have ha (i j : Axis) : Integrable (fun x =>
      (H i j x + p x * Hill.axis i j) * stressEntry D φ i j x) (boxVolume D⁻¹) :=
    (((hH i j).continuous.add (hp.continuous.mul continuous_const)).mul
      (stressEntry_smooth D φ i j).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb (i j : Axis) : Integrable (fun x => H i j x * stressEntry D φ i j x) (boxVolume D⁻¹) :=
    ((hH i j).continuous.mul (stressEntry_smooth D φ i j).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc (i j : Axis) : Integrable (fun x => D⁻¹ * (partialX j (H i j) x * φ.val x i))
      (boxVolume D⁻¹) :=
    (continuous_const.mul (((hH i j).partialX j).continuous.mul
      (test_smooth φ i).continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [matrixIntegral_sum ha]
  simp_rw [stressEntry_cancel]
  rw [← matrixIntegral_sum hb]
  simp_rw [stressEntry_ibp hD hH φ]
  rw [matrixIntegral_sum hc]
  simp_rw [real_inner_smul_right, real_inner_comm _ (φ.val _), Hill.inner_sum,
    tensorDiv_apply, Finset.sum_mul, Finset.mul_sum]

end CriticalNS.Fourier

end Shard_StressAction

section Shard_ResidualDyadic

/-!
Action of band-limited and low-pass residuals in physical volume. Reflecting the
multiplier gives the transpose of the kernel, and mean-zero divergence-free test
fields eliminate the Leray projection. Dyadic summation uses the same wavelengths
and indices as the coarse drift.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Damped
open scoped Real ENNReal RealInnerProductSpace

variable {μ : Measure Torus} {u v : Slice} {m : (Axis → ℤ) → ℂ} {G : Residual} {D d : ℝ}

private theorem FiniteSymbol.integral_inner_density [SFinite μ] (hm : FiniteSymbol m)
    (hu : Integrable u μ) (hv : SmoothSlice v) :
    (∫ x, ⟪v x, vectorDensity m μ u x⟫ ∂dx) =
      ∫ y, ⟪vectorMultiplier (reflectedSymbol m) v y, u y⟫ ∂μ := by
  have hp := integrable_smul_prod hm.smooth_kernel.continuous hu
  let V : C(Torus, Vec) := ⟨v, hv.continuous⟩
  have hi : Integrable (fun z : Torus × Torus => ⟪v z.1, kernel m (z.1-z.2) • u z.2⟫)
      (dx.prod μ) := by
    refine (hp.norm.const_mul ‖V‖).mono'
      ((hv.continuous.comp continuous_fst).aestronglyMeasurable.inner hp.aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (V.norm_coe_le_norm z.1) (norm_nonneg _))
  simp_rw [vectorDensity, ← integral_inner (integrable_smul_convolution hm.smooth_kernel.continuous hu _)]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [hm.reflect.vector_eq_integral hv.integrable y, real_inner_comm (u y) _,
    ← integral_inner (integrable_smul_convolution hm.reflect.smooth_kernel.continuous hv.integrable y)]
  simp_rw [kernel_reflect, neg_sub, real_inner_smul_right, real_inner_comm (u y)]

private theorem FiniteSymbol.physicalResidual_action (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hD : 0 < D) (h : forceNorm G ≠ ∞) (φ : SpatialTest) :
    (∫ x, ⟪φ.val x, hm.physicalResidual D G x⟫ ∂boxVolume D⁻¹) =
      G (hm.reflect.testMap φ) := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  simp only [integral_boxVolume (inv_pos.mpr hD), inv_pow, inv_inv, FiniteSymbol.physicalResidual,
    hm.residual_of_force hz hu he, Pi.smul_apply, real_inner_smul_right,
    integral_const_mul, mul_inv_cancel_left₀ (pow_ne_zero 3 hD.ne')]
  rw [← integral_inner_leray_self_adjoint (test_smooth φ) (hm.smooth_vectorDensity hu),
    test_projected, hm.integral_inner_density hu (test_smooth φ), ← he]
  rfl

private theorem bandSymbol_reflect (r : ℝ) : reflectedSymbol (bandSymbol r) = bandSymbol r := by
  funext k
  simp only [reflectedSymbol, bandSymbol, lowSymbol, scaledFrequency_neg, cutoff_eq, norm_neg]

private theorem lowPassSymbol_reflect (r : ℝ) : reflectedSymbol (lowPassSymbol r) = lowPassSymbol r := by
  funext k
  simp only [reflectedSymbol, lowPassSymbol, neg_eq_zero, lowSymbol, scaledFrequency_neg,
    cutoff_eq, norm_neg]

private theorem residualBand_action (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞)
    (φ : SpatialTest) :
    (∫ x, ⟪φ.val x, residualBand hd hD G x⟫ ∂boxVolume D⁻¹) =
      G ((finite_bandSymbol (div_pos hd hD)).testMap φ) := by
  have hm := finite_bandSymbol (div_pos hd hD)
  rw [residualBand, hm.physicalResidual_action (bandSymbol_zero _) hD h]
  congr 1
  apply Subtype.ext
  change vectorMultiplier (reflectedSymbol (bandSymbol (d/D))) φ.val =
    vectorMultiplier (bandSymbol (d/D)) φ.val
  rw [bandSymbol_reflect]

private theorem lowResidual_action (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞)
    (φ : SpatialTest) :
    (∫ x, ⟪φ.val x, (finite_lowPassSymbol (div_pos hd hD)).physicalResidual D G x⟫
      ∂boxVolume D⁻¹) = lowResidual (div_pos hd hD) G φ := by
  have hm := finite_lowPassSymbol (div_pos hd hD)
  rw [hm.physicalResidual_action (lowPassSymbol_zero _) hD h]
  change G (hm.reflect.testMap φ) = G (hm.testMap φ)
  congr 1
  apply Subtype.ext
  change vectorMultiplier (reflectedSymbol (lowPassSymbol (d/D))) φ.val =
    vectorMultiplier (lowPassSymbol (d/D)) φ.val
  rw [lowPassSymbol_reflect]

private theorem bandTest_sum (hD : 0 < D) (n : ℕ) (φ : SpatialTest) :
    (∑ b : Fin (n+1), (finite_bandSymbol (div_pos (wavelength_pos hD b.val) hD)).testMap φ) =
      lowTest (div_pos (wavelength_pos hD n) hD) φ := by
  apply Subtype.ext
  rw [← Submodule.subtype_apply, map_sum]
  change (∑ b : Fin (n+1), priorBand D b.val φ.val) =
    vectorMultiplier (lowPassSymbol (wavelength D n / D)) φ.val
  rw [Fin.sum_univ_eq_sum_range (fun i => priorBand D i φ.val), band_prefix hD, wavelength]
  congr 2
  field_simp

private theorem residualBand_action_sum (hD : 0 < D) (h : forceNorm G ≠ ∞) (n : ℕ) (φ : SpatialTest) :
    (∑ b : Fin (n+1), ∫ x, ⟪φ.val x, residualBand (wavelength_pos hD b.val) hD G x⟫
      ∂boxVolume D⁻¹) = lowResidual (div_pos (wavelength_pos hD n) hD) G φ := by
  simp_rw [residualBand_action _ hD h]
  rw [← map_sum]
  exact congrArg G (bandTest_sum hD n φ)

theorem smooth_residualBand (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞) :
    SmoothSlice (residualBand hd hD G) :=
  ((finite_bandSymbol (div_pos hd hD)).smooth_residual_of_force (bandSymbol_zero _) h).smul _

theorem residualBand_sum_action (hD : 0 < D) (h : forceNorm G ≠ ∞) (n : ℕ) (φ : SpatialTest) :
    (∫ x, ⟪φ.val x, (∑ b : Fin (n+1), residualBand (wavelength_pos hD b.val) hD G) x⟫
      ∂boxVolume D⁻¹) = lowResidual (div_pos (wavelength_pos hD n) hD) G φ := by
  simp_rw [Finset.sum_apply, inner_sum]
  rw [integral_finsetSum _ (fun b _ => integrable_inner_continuous (test_smooth φ).continuous
    (smooth_integrable_finite (μ := boxVolume D⁻¹) (smooth_residualBand (wavelength_pos hD b.val) hD h)))]
  exact residualBand_action_sum hD h n φ

end CriticalNS.Fourier

end Shard_ResidualDyadic

section Shard_ResidualRotation

/-!
Action of orientation-preserving signed permutations on primal residuals. Test
fields transform by the inverse rotation, so both force and stress
representatives push forward by the same rotation; both norms are strictly
invariant and group averaging is a contraction.
-/

namespace CriticalNS.Fourier
open MeasureTheory Rotations
open scoped Real ENNReal RealInnerProductSpace

variable {u : Slice} {m : (Axis → ℤ) → ℂ} {G : Residual} {D d r : ℝ}

/-! Viewing the stress as three columns, defines the isometric linear action A ↦ g A gᵀ. -/
@[expose] def rotateStress (g : Gamma) : StressSpace →ₗᵢ[ℝ] StressSpace where
  toFun A := WithLp.toLp 2 fun j => ((g.ε j : ℤ) : ℝ) • rotate g (A (g.perm j))
  map_add' A B := by
    ext j i
    simp [map_add, smul_add]
  map_smul' a A := by
    ext j i
    simp only [PiLp.smul_apply, map_smul, RingHom.id_apply]
    rw [smul_comm]
  norm_map' A := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      ← Equiv.sum_comp g.perm (fun j => ‖A j‖^2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases Int.units_eq_one_or (g.ε j) with h | h <;> simp [h]

theorem rotateStress_apply (g : Gamma) (A : StressSpace) (j : Axis) :
    rotateStress g A j = ((g.ε j : ℤ) : ℝ) • rotate g (A (g.perm j)) := rfl

theorem rotateStress_one (A : StressSpace) : rotateStress 1 A = A := by
  apply PiLp.ext
  intro j
  simp [rotateStress_apply]

theorem rotateStress_mul (g h : Gamma) (A : StressSpace) :
    rotateStress (g*h) A = rotateStress g (rotateStress h A) := by
  apply PiLp.ext
  intro j
  simp [rotateStress_apply, rotate_mul, map_smul, smul_smul]

theorem spatialGradient_push (hu : SmoothSlice u) (g : Gamma) (D : ℝ) (x : Torus) :
    spatialGradient D (push g u) x = rotateStress g (spatialGradient D u (act g⁻¹ x)) := by
  apply PiLp.ext
  intro j
  rw [spatialGradient_apply, partialSlice_push hu, rotateStress_apply, spatialGradient_apply,
    map_smul, smul_comm]

@[expose] def pushTest (g : Gamma) : SpatialTest →ₗ[ℝ] SpatialTest where
  toFun φ := ⟨push g φ.val, smooth_push (test_smooth φ) g, by
    rw [leray_push (test_smooth φ), test_projected]⟩
  map_add' φ ψ := by
    apply Subtype.ext
    funext x
    exact map_add (rotate g) (φ.val _) (ψ.val _)
  map_smul' a φ := by
    apply Subtype.ext
    funext x
    exact map_smul (rotate g) a (φ.val _)

theorem pushTest_apply (g : Gamma) (φ : SpatialTest) : (pushTest g φ).val = push g φ.val := rfl

private theorem pushTest_one (φ : SpatialTest) : pushTest 1 φ = φ := Subtype.ext (push_one φ.val)

theorem pushTest_mul (g h : Gamma) (φ : SpatialTest) :
    pushTest (g*h) φ = pushTest g (pushTest h φ) := Subtype.ext (push_mul g h φ.val)

@[expose] def pushResidual (g : Gamma) : Residual →ₗ[ℝ] Residual where
  toFun G := G.comp (pushTest g⁻¹)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pushResidual_apply (g : Gamma) (G : Residual) (φ : SpatialTest) :
    pushResidual g G φ = G (pushTest g⁻¹ φ) := rfl

private theorem pushResidual_one (G : Residual) : pushResidual 1 G = G := by
  ext φ
  rw [pushResidual_apply, inv_one, pushTest_one]

private theorem pushResidual_mul (g h : Gamma) (G : Residual) :
    pushResidual (g*h) G = pushResidual g (pushResidual h G) := by
  ext φ
  simp only [pushResidual_apply, mul_inv_rev, pushTest_mul]

@[expose] def EquivariantResidual (G : Residual) : Prop := ∀ g, pushResidual g G = G

@[expose] def residualOrbit : Residual →ₗ[ℝ] Residual := ∑ g, pushResidual g

@[expose] def residualAverage : Residual →ₗ[ℝ] Residual := (24 : ℝ)⁻¹ • residualOrbit

theorem residualOrbit_apply (G : Residual) : residualOrbit G = ∑ g, pushResidual g G := by
  rw [residualOrbit, LinearMap.sum_apply]

theorem residualAverage_apply (G : Residual) :
    residualAverage G = (24 : ℝ)⁻¹ • ∑ g, pushResidual g G := by
  rw [residualAverage, LinearMap.smul_apply, residualOrbit_apply]

theorem residualOrbit_equivariant (G : Residual) : EquivariantResidual (residualOrbit G) := by
  intro g
  rw [residualOrbit_apply, map_sum]
  simp_rw [← pushResidual_mul]
  exact Rotations.sum_mul_left g (fun h => pushResidual h G)

theorem residualAverage_equivariant (G : Residual) : EquivariantResidual (residualAverage G) := by
  intro g
  rw [residualAverage, LinearMap.smul_apply, map_smul, residualOrbit_equivariant G g]

theorem EquivariantResidual.average_eq_self (h : EquivariantResidual G) :
    residualAverage G = G := by
  simp [residualAverage_apply, h _, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

theorem forceTest_push_le (g : Gamma) (φ : SpatialTest) (h : ‖forceTest φ‖ ≤ 1) :
    ‖forceTest (pushTest g φ)‖ ≤ 1 := by
  rw [forceTest_norm_le_iff, pushTest_apply]
  intro x
  rw [push, LinearIsometryEquiv.norm_map]
  exact (forceTest_norm_le_iff φ).mp h _

theorem stressTest_push_le (D : ℝ) (g : Gamma) (φ : SpatialTest) (h : ‖stressTest D φ‖ ≤ 1) :
    ‖stressTest D (pushTest g φ)‖ ≤ 1 := by
  rw [stressTest_norm_le_iff, pushTest_apply]
  intro x
  rw [spatialGradient_push (test_smooth φ), LinearIsometry.norm_map]
  exact (stressTest_norm_le_iff D φ).mp h _

private theorem dualSize_push {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : SpatialTest →ₗ[ℝ] E}
    (hJ : ∀ g φ, ‖J φ‖ ≤ 1 → ‖J (pushTest g φ)‖ ≤ 1) (g : Gamma) (G : Residual) :
    dualSize J (pushResidual g G) = dualSize J G := by
  have h (a : Gamma) (H : Residual) : dualSize J (pushResidual a H) ≤ dualSize J H := by
    change dualSize J (H.comp (pushTest a⁻¹)) ≤ dualSize J H
    simpa only [ENNReal.ofReal_one, one_mul] using dualSize_transfer
      (J := J) (K := J) (pushTest a⁻¹) zero_lt_one (hJ a⁻¹) H
  refine le_antisymm (h g G) ?_
  have hi := h g⁻¹ (pushResidual g G)
  rw [← pushResidual_mul, inv_mul_cancel, pushResidual_one] at hi
  exact hi

private theorem forceNorm_push (g : Gamma) (G : Residual) :
    forceNorm (pushResidual g G) = forceNorm G := dualSize_push forceTest_push_le g G

private theorem stressNorm_push (D : ℝ) (g : Gamma) (G : Residual) :
    stressNorm D (pushResidual g G) = stressNorm D G := dualSize_push (stressTest_push_le D) g G

private theorem dualSize_average_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : SpatialTest →ₗ[ℝ] E}
    (hJ : ∀ g φ, ‖J φ‖ ≤ 1 → ‖J (pushTest g φ)‖ ≤ 1) (G : Residual) :
    dualSize J (residualAverage G) ≤ dualSize J G := by
  let T := (24 : ℝ)⁻¹ • ∑ g : Gamma, pushTest g⁻¹
  have he : residualAverage G = G.comp T := by
    ext φ
    simp only [residualAverage_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      pushResidual_apply, LinearMap.comp_apply, T, map_smul, map_sum]
  have hb (φ : SpatialTest) (hφ : ‖J φ‖ ≤ 1) : ‖J (T φ)‖ ≤ 1 := by
    unfold T
    rw [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
      norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (24 : ℝ)⁻¹)]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum (fun g _ => hJ g⁻¹ φ hφ))) (by norm_num : 0 ≤ (24 : ℝ)⁻¹)).trans_eq ?_
    norm_num
  rw [he]
  simpa only [ENNReal.ofReal_one, one_mul] using
    dualSize_transfer (J := J) (K := J) T zero_lt_one hb G

theorem forceNorm_average_le (G : Residual) :
    forceNorm (residualAverage G) ≤ forceNorm G := dualSize_average_le forceTest_push_le G

theorem stressNorm_average_le (D : ℝ) (G : Residual) :
    stressNorm D (residualAverage G) ≤ stressNorm D G := dualSize_average_le (stressTest_push_le D) G

private theorem FiniteSymbol.testMap_push (hm : FiniteSymbol m) (g : Gamma)
    (he : ∀ k, m (act g k) = m k) (φ : SpatialTest) :
    hm.testMap (pushTest g φ) = pushTest g (hm.testMap φ) :=
  Subtype.ext (hm.vector_push g he φ.val)

private theorem lowResidual_push (hr : 0 < r) (g : Gamma) (G : Residual) :
    lowResidual hr (pushResidual g G) = pushResidual g (lowResidual hr G) := by
  ext φ
  exact congrArg G ((finite_lowPassSymbol hr).testMap_push g⁻¹ (lowPassSymbol_act r g⁻¹) φ).symm

private theorem highResidual_push (hr : 0 < r) (g : Gamma) (G : Residual) :
    highResidual hr (pushResidual g G) = pushResidual g (highResidual hr G) := by
  rw [highResidual_eq, lowResidual_push, highResidual_eq, map_sub]

theorem EquivariantResidual.low (h : EquivariantResidual G) (hr : 0 < r) :
    EquivariantResidual (lowResidual hr G) := by
  intro g
  rw [← lowResidual_push, h g]

theorem EquivariantResidual.high (h : EquivariantResidual G) (hr : 0 < r) :
    EquivariantResidual (highResidual hr G) := by
  intro g
  rw [← highResidual_push, h g]

private theorem kernel_act (g : Gamma) (he : ∀ k, m (act g k) = m k) (x : Torus) :
    kernel m (act g x) = kernel m x := by
  unfold kernel realSynthesis synthesis
  congr 1
  rw [← (actEquiv (A := ℤ) g).toEquiv.tsum_eq (fun k => m k * UnitAddTorus.mFourier k (act g x))]
  exact tsum_congr fun k => by
    change m (act g k) * UnitAddTorus.mFourier (act g k) (act g x) = _
    rw [he, mFourier_act]

private theorem kernelTest_push (g : Gamma) (he : ∀ k, m (act g k) = m k) (x : Torus) (i : Axis) :
    push g⁻¹ (kernelTest m x i) =
      ((g.ε i : ℤ) : ℝ) • kernelTest m (act g⁻¹ x) (g.perm i) := by
  have hr := rotate_single g⁻¹ (g.perm i)
  simp only [perm_inv, ε_inv, Equiv.symm_apply_apply] at hr
  funext y
  have hk : kernel m (x - act g y) = kernel m (act g⁻¹ x-y) := by
    rw [← kernel_act g he (act g⁻¹ x-y), act_sub, act_act_inv]
  rw [push, inv_inv, kernelTest, map_smul, hr, hk, smul_comm]
  rfl

theorem FiniteSymbol.residual_push (hm : FiniteSymbol m) (g : Gamma)
    (he : ∀ k, m (act g k) = m k) (G : Residual) :
    hm.residual (pushResidual g G) = push g (hm.residual G) := by
  ext x i
  have hp : pushTest g⁻¹ (projectTest (kernelTest m x i) (hm.smooth_kernelTest x i)) =
      ((g.ε i : ℤ) : ℝ) • projectTest (kernelTest m (act g⁻¹ x) (g.perm i))
        (hm.smooth_kernelTest _ _) := by
    apply Subtype.ext
    change push g⁻¹ (leray (kernelTest m x i)) =
      ((g.ε i : ℤ) : ℝ) • leray (kernelTest m (act g⁻¹ x) (g.perm i))
    rw [← leray_push (hm.smooth_kernelTest _ _), kernelTest_push g he,
      leray_smul (hm.smooth_kernelTest _ _)]
  rw [hm.residual_apply, pushResidual_apply, hp, map_smul, push, rotate_apply, smul_eq_mul]
  rfl

private theorem FiniteSymbol.residual_average (hm : FiniteSymbol m)
    (he : ∀ g k, m (act g k) = m k) (G : Residual) :
    hm.residual (residualAverage G) = Rotations.average (hm.residual G) := by
  rw [residualAverage_apply, Rotations.average, orbit_eq_sum]
  simp_rw [← hm.residual_push _ (he _)]
  ext x i
  rw [hm.residual_apply, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply,
    PiLp.smul_apply, Finset.sum_apply]
  congr 1

private theorem residualBand_push (hd : 0 < d) (hD : 0 < D) (g : Gamma) (G : Residual) :
    residualBand hd hD (pushResidual g G) = push g (residualBand hd hD G) := by
  have hm := finite_bandSymbol (div_pos hd hD)
  rw [residualBand, FiniteSymbol.physicalResidual, hm.residual_push g (bandSymbol_act _ g)]
  funext x
  simp only [push, residualBand, FiniteSymbol.physicalResidual, Pi.smul_apply, map_smul]

theorem EquivariantResidual.band (h : EquivariantResidual G) (hd : 0 < d) (hD : 0 < D) :
    Equivariant (residualBand hd hD G) := by
  rw [equivariant_iff_push]
  intro g
  rw [← residualBand_push, h g]

private theorem residualOrbit_push (g : Gamma) (G : Residual) :
    residualOrbit (pushResidual g G) = residualOrbit G := by
  rw [residualOrbit_apply, residualOrbit_apply]
  simp_rw [← pushResidual_mul]
  exact Rotations.sum_mul_right g (fun h => pushResidual h G)

private theorem residualAverage_push (g : Gamma) (G : Residual) :
    residualAverage (pushResidual g G) = residualAverage G := by
  rw [residualAverage, LinearMap.smul_apply, LinearMap.smul_apply, residualOrbit_push]

private theorem residualAverage_idempotent (G : Residual) :
    residualAverage (residualAverage G) = residualAverage G :=
  (residualAverage_equivariant G).average_eq_self

private theorem lowResidual_average (hr : 0 < r) (G : Residual) :
    lowResidual hr (residualAverage G) = residualAverage (lowResidual hr G) := by
  rw [residualAverage_apply, residualAverage_apply]
  simp_rw [← lowResidual_push hr]
  ext φ
  simp only [lowResidual, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply]

private theorem highResidual_average (hr : 0 < r) (G : Residual) :
    highResidual hr (residualAverage G) = residualAverage (highResidual hr G) := by
  rw [highResidual_eq, lowResidual_average, highResidual_eq, map_sub]

end CriticalNS.Fourier

end Shard_ResidualRotation

section Shard_TensorTranslation

/-!
L¹ translation modulus and first moment on the unit torus. Applying the
fundamental theorem of calculus pointwise to Banach-space-valued maps and
integrating via translation invariance, tensors use the Frobenius norm and
gradients use the Euclidean norm of third-order tensors.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Set
open scoped Real ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : Torus → E} {g K : Torus → ℝ} {F : TensorField} {D : ℝ}

private theorem norm_torus_shift_le (hs : ContDiff ℝ 1 (f ∘ wrap)) (hg : Continuous g)
    (hb : ∀ x, ‖fderiv ℝ (f ∘ wrap) x‖ ≤ g (wrap x)) (x a : Torus) :
    ‖f (x-a) - f x‖ ≤ (∫ t in Ioc (0:ℝ) 1, g (x - wrap (t • rep a))) * flatDist a 0 := by
  let p (t : ℝ) := rep x - t • rep a
  have hp : Continuous p := continuous_const.sub (continuous_id.smul continuous_const)
  have hd (t : ℝ) : HasDerivAt p (-rep a) t := by
    exact ((hasDerivAt_const t (rep x)).sub
      ((hasDerivAt_id' t).smul_const (rep a))).congr_deriv (by simp)
  let q (t : ℝ) := fderiv ℝ (f ∘ wrap) (p t) (-rep a)
  have hq : Continuous q :=
    ((hs.continuous_fderiv one_ne_zero).comp hp).clm_apply continuous_const
  have h (t : ℝ) : HasDerivAt ((f ∘ wrap) ∘ p) (q t) t :=
    ((hs.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hd t))
  have he : (∫ t in Ioc (0:ℝ) 1, q t) = f (x-a) - f x := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (hq.intervalIntegrable _ _)]
    simp only [Function.comp_apply, p, one_smul, zero_smul, sub_zero, wrap_sub, wrap_rep]
  have hc : Continuous (fun t : ℝ => g (x - wrap (t • rep a))) :=
    hg.comp (continuous_const.sub (wrap_continuous.comp (continuous_id.smul continuous_const)))
  rw [← he, ← integral_mul_const]
  refine (norm_integral_le_integral_norm q).trans (integral_mono
    (hq.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hc.mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_)
  intro t
  exact ((fderiv ℝ (f ∘ wrap) (p t)).le_opNorm (-rep a)).trans
    ((mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)).trans_eq (by
      simp only [p, wrap_sub, wrap_rep, norm_neg, rep_norm]))

theorem integral_torus_shift_le (hs : ContDiff ℝ 1 (f ∘ wrap)) (hg : Continuous g)
    (hb : ∀ x, ‖fderiv ℝ (f ∘ wrap) x‖ ≤ g (wrap x)) (a : Torus) :
    (∫ x, ‖f (x-a) - f x‖ ∂dx) ≤ flatDist a 0 * ∫ x, g x ∂dx := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  let G : C(Torus, ℝ) := ⟨g, hg⟩
  have hc : Continuous (fun z : Torus × ℝ => g (z.1 - wrap (z.2 • rep a))) :=
    hg.comp (continuous_fst.sub (wrap_continuous.comp (continuous_snd.smul continuous_const)))
  have hi : Integrable (fun z : Torus × ℝ => g (z.1 - wrap (z.2 • rep a)))
      (dx.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    refine (integrable_const ‖G‖).mono' hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    exact G.norm_coe_le_norm _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hi.integral_prod_left.mul_const (flatDist a 0))
    (ae_of_all _ fun x => norm_torus_shift_le hs hg hb x a)).trans_eq ?_
  rw [integral_mul_const, integral_integral_swap hi]
  simp_rw [integral_sub_right_eq_self g]
  simp [mul_comm]

private theorem torus_convolution_sub (hK : Continuous K) (hf : Continuous f) (x : Torus) :
    (∫ y, K (x-y) • f y ∂dx) - (∫ y, K y ∂dx) • f x =
      ∫ y, K y • (f (x-y) - f x) ∂dx := by
  have hi : Integrable (fun y => K y • f (x-y)) dx :=
    (hK.smul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj : Integrable (fun y => K y • f x) dx :=
    (hK.smul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_reflect (fun y => K (x-y) • f y) x, ← integral_smul_const]
  simp_rw [sub_sub_cancel, smul_sub, integral_sub hi hj]

private theorem integral_torus_convolution_sub_le (hK : Continuous K) (hf : Continuous f)
    {B : ℝ} (hb : ∀ a, (∫ x, ‖f (x-a) - f x‖ ∂dx) ≤ flatDist a 0 * B) :
    (∫ x, ‖(∫ y, K (x-y) • f y ∂dx) - (∫ y, K y ∂dx) • f x‖ ∂dx) ≤
      (∫ y, |K y| * flatDist y 0 ∂dx) * B := by
  have hc : Continuous (fun z : Torus × Torus => K z.2 • (f (z.1-z.2) - f z.1)) :=
    (hK.comp continuous_snd).smul
      ((hf.comp (continuous_fst.sub continuous_snd)).sub (hf.comp continuous_fst))
  have hi : Integrable (fun z : Torus × Torus => K z.2 • (f (z.1-z.2) - f z.1))
      (dx.prod dx) := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [torus_convolution_sub hK hf]
  refine (integral_mono hi.integral_prod_left.norm hi.norm.integral_prod_left
    (fun _ => norm_integral_le_integral_norm _)).trans ?_
  rw [integral_integral_swap hi.norm, ← integral_mul_const]
  refine integral_mono hi.norm.integral_prod_right
    (((hK.abs.mul (continuous_flatDist 0)).mul continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)) ?_
  intro y
  simp only [norm_smul, Real.norm_eq_abs, integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _)

abbrev TensorGradientSpace := PiLp 2 (fun _ : Axis => StressSpace)

@[expose] def tensorGradient (D : ℝ) (F : TensorField) (x : Torus) : TensorGradientSpace :=
  WithLp.toLp 2 fun j => tensorValue (physicalTensorPartial D [j] F) x

@[expose] def tensorGradientMass (D : ℝ) (F : TensorField) : ℝ :=
  ∫ x, ‖tensorGradient D F x‖ ∂boxVolume D⁻¹

theorem continuous_tensorValue (hF : SmoothTensor F) : Continuous (tensorValue F) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => Vec)).symm.continuous.comp
    (continuous_pi fun j => (hF.column j).continuous)

private theorem smooth_physicalTensorPartial (hF : SmoothTensor F) (D : ℝ) (js : List Axis) :
    SmoothTensor (physicalTensorPartial D js F) := smoothTensor_smul (smooth_partialsTensor hF js) _

theorem continuous_tensorGradient (hF : SmoothTensor F) (D : ℝ) :
    Continuous (tensorGradient D F) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => StressSpace)).symm.continuous.comp
    (continuous_pi fun j => continuous_tensorValue (smooth_physicalTensorPartial hF D [j]))

private theorem contDiff_tensor_wrap (hF : SmoothTensor F) : ContDiff ℝ ∞ (tensorValue F ∘ wrap) :=
  (contDiff_piLp 2).mpr fun j =>
    ContDiff.comp (g := fun y => column F j (project y)) (hF.column j).contDiff PiLp.contDiff_ofLp

private theorem fderiv_tensor_axis (hF : SmoothTensor F) (x : Vec) (j : Axis) :
    fderiv ℝ (tensorValue F ∘ wrap) x (Hill.axis j) = tensorValue (partialsTensor [j] F) (wrap x) := by
  apply PiLp.ext
  intro l
  let P : StressSpace →L[ℝ] Vec := PiLp.proj 2 (fun _ : Axis => Vec) l
  have h := (P.hasFDerivAt.comp x
    (((contDiff_tensor_wrap hF).differentiable (by simp)) x).hasFDerivAt).fderiv
  change fderiv ℝ (column F l ∘ wrap) x = _ at h
  exact (congrArg (fun T : Vec →L[ℝ] Vec => T (Hill.axis j)) h.symm).trans
    (fderiv_wrap_axis (hF.column l) x j)

omit [CompleteSpace E] in
private theorem norm_le_axis_values (T : Vec →L[ℝ] E) :
    ‖T‖ ≤ ‖(WithLp.toLp 2 (fun j => T (Hill.axis j)) : PiLp 2 (fun _ : Axis => E))‖ := by
  refine T.opNorm_le_bound (norm_nonneg _) fun v => ?_
  have he := congrArg T (axis_decomposition v)
  rw [map_sum] at he
  rw [← he]
  refine (norm_sum_le _ _).trans ?_
  simp only [map_smul, norm_smul]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, mul_comm]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => ‖v j‖) (fun j => ‖T (Hill.axis j)‖)

private theorem norm_fderiv_tensor_le (hD : 0 < D) (hF : SmoothTensor F) (x : Vec) :
    ‖fderiv ℝ (tensorValue F ∘ wrap) x‖ ≤ D * ‖tensorGradient D F (wrap x)‖ := by
  refine (norm_le_axis_values _).trans_eq ?_
  have he : (WithLp.toLp 2 (fun j => fderiv ℝ (tensorValue F ∘ wrap) x (Hill.axis j)) :
      TensorGradientSpace) = D • tensorGradient D F (wrap x) := by
    apply PiLp.ext
    intro j
    simp only [fderiv_tensor_axis hF, PiLp.smul_apply,
      tensorGradient, physicalTensorPartial, List.length_singleton, pow_one]
    change tensorValue (partialsTensor [j] F) (wrap x) =
      D • D⁻¹ • tensorValue (partialsTensor [j] F) (wrap x)
    rw [smul_inv_smul₀ hD.ne']
  rw [he, norm_smul, Real.norm_of_nonneg hD.le]

private theorem integral_tensor_shift_le (hD : 0 < D) (hF : SmoothTensor F) (a : Torus) :
    (∫ x, ‖tensorValue F (x-a) - tensorValue F x‖ ∂dx) ≤
      flatDist a 0 * (D * ∫ x, ‖tensorGradient D F x‖ ∂dx) := by
  rw [← integral_const_mul]
  exact integral_torus_shift_le ((contDiff_tensor_wrap hF).of_le (by simp))
    (continuous_const.mul (continuous_tensorGradient hF D).norm) (norm_fderiv_tensor_le hD hF) a

theorem tensorGradientMass_box (hD : 0 < D) (F : TensorField) :
    tensorGradientMass D F = D^3 * ∫ x, ‖tensorGradient D F x‖ ∂dx := by
  rw [tensorGradientMass, integral_boxVolume (inv_pos.mpr hD), inv_pow, inv_inv]

theorem tensorGradientMass_nonneg (D : ℝ) (F : TensorField) : 0 ≤ tensorGradientMass D F :=
  integral_nonneg fun _ => norm_nonneg _

theorem tensorMass_nonneg (μ : Measure Torus) (F : TensorField) : 0 ≤ tensorMass μ F :=
  integral_nonneg fun _ => norm_nonneg _

theorem tensorGradientMass_le_sum (hF : SmoothTensor F) (D : ℝ) :
    tensorGradientMass D F ≤ ∑ j, tensorMass (boxVolume D⁻¹) (physicalTensorPartial D [j] F) := by
  have hi (j : Axis) : Integrable (fun x => ‖tensorValue (physicalTensorPartial D [j] F) x‖)
      (boxVolume D⁻¹) :=
    (continuous_tensorValue (smooth_physicalTensorPartial hF D [j])).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [tensorMass, tensorGradientMass]
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun j _ => hi j)) (ae_of_all _ fun x => ?_)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg
    (fun j _ => norm_nonneg (tensorValue (physicalTensorPartial D [j] F) x))

private theorem tensorPartial_mass_le (hF : SmoothTensor F) (D : ℝ) (j : Axis) :
    tensorMass (boxVolume D⁻¹) (physicalTensorPartial D [j] F) ≤ tensorGradientMass D F :=
  integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((continuous_tensorGradient hF D).norm.integrable_of_hasCompactSupport (.of_compactSpace _))
    (ae_of_all _ fun x => PiLp.norm_apply_le (tensorGradient D F x) j)

end CriticalNS.Fourier

end Shard_TensorTranslation

section Shard_TensorMultiplier

/-!
Matrix multipliers for finite and radial frequency bands. Convolution is
performed while preserving the Frobenius norm of each matrix before taking
physical total mass; gradients are likewise convolved as a whole, avoiding the
dimensional loss from componentwise absolute values.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart
open scoped Real FourierTransform

variable {m : (Axis → ℤ) → ℂ} {F H : TensorField} {D d : ℝ}

@[expose] def tensorMultiplier (m : (Axis → ℤ) → ℂ) (F : TensorField) : TensorField :=
  fun i j => scalarMultiplier m (F i j)

private theorem tensorMultiplier_column (m : (Axis → ℤ) → ℂ) (F : TensorField) (j : Axis) :
    column (tensorMultiplier m F) j = vectorMultiplier m (column F j) := rfl

private theorem tensorMultiplier_symmetric (m : (Axis → ℤ) → ℂ)
    (h : ∀ x i j, F i j x = F j i x) (x : Torus) (i j : Axis) :
    tensorMultiplier m F i j x = tensorMultiplier m F j i x := by
  rw [tensorMultiplier, tensorMultiplier, funext (fun y => h y i j)]

theorem FiniteSymbol.smooth_tensor (hm : FiniteSymbol m) (F : TensorField) :
    SmoothTensor (tensorMultiplier m F) := fun _ _ => hm.smooth_scalar _

private theorem FiniteSymbol.tensor_mem (hm : FiniteSymbol m) {r Q : ℝ} (hr : 0 < r)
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

private theorem FiniteSymbol.tensorMass_le (hm : FiniteSymbol m) (hD : 0 < D)
    (hF : Integrable (tensorValue F) dx) :
    tensorMass (boxVolume D⁻¹) (tensorMultiplier m F) ≤
      (∫ y, |kernel m y| ∂dx) * tensorMass (boxVolume D⁻¹) F := by
  rw [tensorMass_box hD, tensorMass_box hD, mul_left_comm _ (D^3)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [tensorMass, hm.tensor_eq_integral hF]
  exact integral_norm_convolution_le hm.smooth_kernel.continuous hF

private theorem FiniteSymbol.tensorMass_sub_le (hm : FiniteSymbol m) (hD : 0 < D)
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

private theorem FiniteSymbol.tensor_partials (hm : FiniteSymbol m) (hF : SmoothTensor F)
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

private theorem FiniteSymbol.tensor_physicalPartial (hm : FiniteSymbol m) (hF : SmoothTensor F)
    (D : ℝ) (js : List Axis) :
    tensorMultiplier m (physicalTensorPartial D js F) =
      physicalTensorPartial D js (tensorMultiplier m F) := by
  rw [physicalTensorPartial, physicalTensorPartial, ← hm.tensor_partials hF]
  funext i j
  exact hm.scalar_const_mul _ _

private theorem FiniteSymbol.tensorGradient_eq_integral (hm : FiniteSymbol m)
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

private theorem FiniteSymbol.tensorGradientMass_le (hm : FiniteSymbol m) (hD : 0 < D)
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

private theorem tensorGradientMass_sub_le (hF : SmoothTensor F) (hH : SmoothTensor H) (D : ℝ) :
    tensorGradientMass D (F-H) ≤ tensorGradientMass D F + tensorGradientMass D H := by
  have hi := (continuous_tensorGradient hF D).norm.integrable_of_hasCompactSupport
    (μ := boxVolume D⁻¹) (.of_compactSpace _)
  have hj := (continuous_tensorGradient hH D).norm.integrable_of_hasCompactSupport
    (μ := boxVolume D⁻¹) (.of_compactSpace _)
  simp only [tensorGradientMass, tensorGradient_sub hF hH]
  rw [← integral_add hi hj]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.add hj)
    (ae_of_all _ fun _ => norm_sub_le _ _)

@[expose] def bandMassKernel : ℝ := ∫ y, ‖𝓕⁻ bandProfile y‖

@[expose] def bandMoment : ℝ := 2 * π * ∫ y, ‖y‖ * ‖𝓕⁻ bandProfile y‖

private theorem bandMassKernel_nonneg : 0 ≤ bandMassKernel := integral_nonneg fun _ => norm_nonneg _

private theorem bandMoment_nonneg : 0 ≤ bandMoment :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

private theorem lowTensor_mass (hd : 0 < d) (hD : 0 < D) (hF : Integrable (tensorValue F) dx) :
    tensorMass (boxVolume D⁻¹) (tensorMultiplier (lowSymbol (d/D)) F) ≤
      lowMass * tensorMass (boxVolume D⁻¹) F :=
  ((finite_lowSymbol (div_pos hd hD)).tensorMass_le hD hF).trans
    (mul_le_mul_of_nonneg_right (integral_abs_low (div_pos hd hD)) (tensorMass_nonneg _ _))

private theorem bandTensor_mass (hd : 0 < d) (hD : 0 < D) (hF : Integrable (tensorValue F) dx) :
    tensorMass (boxVolume D⁻¹) (tensorMultiplier (bandSymbol (d/D)) F) ≤
      bandMassKernel * tensorMass (boxVolume D⁻¹) F :=
  ((finite_bandSymbol (div_pos hd hD)).tensorMass_le hD hF).trans
    (mul_le_mul_of_nonneg_right (integral_abs_band (div_pos hd hD)) (tensorMass_nonneg _ _))

private theorem lowTensor_gradientMass (hd : 0 < d) (hD : 0 < D) (hF : SmoothTensor F) :
    tensorGradientMass D (tensorMultiplier (lowSymbol (d/D)) F) ≤
      lowMass * tensorGradientMass D F :=
  ((finite_lowSymbol (div_pos hd hD)).tensorGradientMass_le hD hF).trans
    (mul_le_mul_of_nonneg_right (integral_abs_low (div_pos hd hD)) (tensorGradientMass_nonneg _ _))

private theorem bandTensor_gradientMass (hd : 0 < d) (hD : 0 < D) (hF : SmoothTensor F) :
    tensorGradientMass D (tensorMultiplier (bandSymbol (d/D)) F) ≤
      bandMassKernel * tensorGradientMass D F :=
  ((finite_bandSymbol (div_pos hd hD)).tensorGradientMass_le hD hF).trans
    (mul_le_mul_of_nonneg_right (integral_abs_band (div_pos hd hD)) (tensorGradientMass_nonneg _ _))

private theorem lowTensor_mass_error (hd : 0 < d) (hD : 0 < D) (hF : SmoothTensor F) :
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

private theorem bandTensor_mass_derivative (hd : 0 < d) (hD : 0 < D) (hF : SmoothTensor F) :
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

private theorem lowTensor_gradient_error (hd : 0 < d) (hD : 0 < D) (hF : SmoothTensor F) :
    tensorGradientMass D (tensorMultiplier (lowSymbol (d/D)) F - F) ≤
      (1 + lowMass) * tensorGradientMass D F := by
  rw [add_mul, one_mul, add_comm]
  exact (tensorGradientMass_sub_le ((finite_lowSymbol (div_pos hd hD)).smooth_tensor F) hF D).trans
    (add_le_add_left (lowTensor_gradientMass hd hD hF) _)

private theorem FiniteSymbol.tensorDiv_multiplier (hm : FiniteSymbol m) (hF : SmoothTensor F) :
    tensorDiv (tensorMultiplier m F) = vectorMultiplier m (tensorDiv F) := by
  have hi (j : Axis) := (smooth_partialSlice (hF.column j) j).integrable
  rw [← hm.vectorDensity_dx hF.div.integrable, tensorDiv, tensorDiv,
    hm.vectorDensity_sum (V := fun j => partialSlice j (column F j)) hi]
  exact Finset.sum_congr rfl fun j _ => by
    rw [tensorMultiplier_column, hm.vectorDensity_dx (hi j), hm.vector_partialSlice (hF.column j)]

private theorem norm_physical_div_le (D : ℝ) (F : TensorField) (x : Torus) :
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

private theorem integral_physical_div_le (D : ℝ) (hF : SmoothTensor F) :
    (∫ x, ‖D⁻¹ • tensorDiv F x‖ ∂boxVolume D⁻¹) ≤ Real.sqrt 3 * tensorGradientMass D F := by
  rw [tensorGradientMass, ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (((continuous_tensorGradient hF D).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _) (ae_of_all _ (norm_physical_div_le D F))

end CriticalNS.Fourier

end Shard_TensorMultiplier

section Shard_PositionBands

/-!
Initial position frequency bands of Section 5, using only d₀ and its successive
halvings. The leading term includes the constant mode, so the finite sum is
precisely a mean-preserving low-pass filter; for arbitrary smooth inputs, both
mass and gradient totals are bounded separately before substituting a uniform bound.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Damped
open scoped Real

variable {D d₀ ρ : ℝ} {F : TensorField} {N : ℕ}

theorem wavelength_strictAnti (hD : 0 < D) : StrictAnti (wavelength D) := by
  refine strictAnti_nat_of_succ_lt fun n => ?_
  rw [wavelength_succ]
  exact half_lt_self (wavelength_pos hD n)

private theorem wavelength_add (D : ℝ) (k j : ℕ) :
    wavelength (wavelength D k) j = wavelength D (k+j) := by
  rw [wavelength, wavelength, wavelength, pow_add]
  field_simp

theorem position_depth (hD : 1 ≤ D) (hN : wavelength D N ≤ 1) :
    ∃ k ≤ N, 1 ≤ wavelength D k ∧ wavelength D k < 2 ∧
      wavelength (wavelength D k) (N-k) = wavelength D N ∧
      ∀ j, (1 ≤ wavelength D j ∧ wavelength D j < 2) ↔ j = k := by
  obtain ⟨k, hl, hu⟩ := exists_nat_pow_near hD (one_lt_two : (1:ℝ) < 2)
  have hm := wavelength_strictAnti (zero_lt_one.trans_le hD)
  have h₀ : 1 ≤ wavelength D k := (one_le_div (by positivity)).mpr hl
  have h₁ : wavelength D k < 2 := by
    rw [wavelength, div_lt_iff₀ (by positivity)]
    simpa only [pow_succ'] using hu
  have hk := hm.le_iff_ge.mp (hN.trans h₀)
  refine ⟨k, hk, h₀, h₁, by rw [wavelength_add, Nat.add_sub_of_le hk], ?_⟩
  intro j
  refine ⟨fun ⟨hj, hj'⟩ => ?_, fun he => he.symm ▸ And.intro h₀ h₁⟩
  rcases lt_trichotomy j k with hjk | he | hkj
  · have h := hm.antitone (show j+1 ≤ k from hjk)
    rw [wavelength_succ] at h
    linarith
  · exact he
  · have h := hm.antitone (show k+1 ≤ j from hkj)
    rw [wavelength_succ] at h
    linarith

private theorem position_indices (hD : 0 < D) {k N : ℕ} (hk : k ≤ N) (i : ℕ) :
    wavelength D N ≤ wavelength D i ∧ wavelength D i ≤ wavelength D k ↔
      ∃ j : Fin (N-k+1), i = k+j.val := by
  rw [(wavelength_strictAnti hD).le_iff_ge, (wavelength_strictAnti hD).le_iff_ge]
  constructor
  · intro hi
    exact ⟨⟨i-k, by omega⟩, (Nat.add_sub_of_le hi.2).symm⟩
  · rintro ⟨j, rfl⟩
    omega

@[expose] def positionSymbol (D d₀ : ℝ) (j : ℕ) : (Axis → ℤ) → ℂ :=
  if j = 0 then lowSymbol (d₀/D) else bandSymbol (wavelength d₀ j / D)

@[expose] def positionBand (D d₀ : ℝ) (j : ℕ) (F : TensorField) : TensorField :=
  tensorMultiplier (positionSymbol D d₀ j) F

theorem positionSymbol_zero (D d₀ : ℝ) :
    positionSymbol D d₀ 0 = lowSymbol (d₀/D) := ite_eq_left rfl

theorem positionSymbol_succ (D d₀ : ℝ) (j : ℕ) :
    positionSymbol D d₀ (j+1) = bandSymbol (wavelength d₀ (j+1) / D) := ite_eq_right (Nat.succ_ne_zero _)

private theorem positionSymbol_mean (D d₀ : ℝ) (j : ℕ) :
    positionSymbol D d₀ j 0 = if j = 0 then 1 else 0 := by
  cases j <;> simp [positionSymbol_zero, positionSymbol_succ, lowSymbol_zero, bandSymbol_zero]

theorem finite_positionSymbol (hD : 0 < D) (h₀ : 0 < d₀) (j : ℕ) :
    FiniteSymbol (positionSymbol D d₀ j) := by
  cases j with
  | zero => rw [positionSymbol_zero]; exact finite_lowSymbol (div_pos h₀ hD)
  | succ j => rw [positionSymbol_succ]; exact finite_bandSymbol (div_pos (wavelength_pos h₀ _) hD)

private theorem positionSymbol_sum (D d₀ : ℝ) (n : ℕ) (k : Axis → ℤ) :
    (∑ j : Fin (n+1), positionSymbol D d₀ j.val k) = lowSymbol (wavelength d₀ n / D) k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => positionSymbol D d₀ j k)]
  induction n with
  | zero => simp [positionSymbol_zero, wavelength]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, positionSymbol_succ, bandSymbol]
    have he : 2 * (wavelength d₀ (n+1) / D) = wavelength d₀ n / D := by
      rw [wavelength_succ]
      ring
    rw [he, add_sub_cancel]

private theorem positionBand_sum (hD : 0 < D) (h₀ : 0 < d₀) (n : ℕ) (F : TensorField) :
    (∑ j : Fin (n+1), positionBand D d₀ j.val F) =
      tensorMultiplier (lowSymbol (wavelength d₀ n / D)) F := by
  have he := funext (positionSymbol_sum D d₀ n)
  funext i l x
  rw [← he, tensorMultiplier, scalarMultiplier_sum _
    (a := fun j : Fin (n+1) => positionSymbol D d₀ j.val)
    (fun j _ => finite_positionSymbol hD h₀ j.val)]
  simp only [Finset.sum_apply, positionBand, tensorMultiplier]

private theorem positionSymbol_support (D d₀ : ℝ) (j : ℕ) {k : Axis → ℤ}
    (hk : positionSymbol D d₀ j k ≠ 0) : ‖scaledFrequency (wavelength d₀ j / D) k‖ < 2 := by
  cases j with
  | zero =>
    rw [positionSymbol_zero] at hk
    simp only [wavelength, pow_zero, div_one]
    exact lt_of_not_ge fun h => hk ((lowSymbol_eq_zero_iff _ _).mpr h)
  | succ j =>
    rw [positionSymbol_succ] at hk
    exact ((bandSymbol_ne_zero_iff _ _).mp hk).2

theorem positionBand_mem (hD : 0 < D) (h₀ : 0 < d₀) (j : ℕ) (F : TensorField) (i l : Axis) :
    positionBand D d₀ j F i l ∈ Scheme.band (Scheme.freqBall (wavelength d₀ j / D) 2) :=
  (finite_positionSymbol hD h₀ j).tensor_mem (div_pos (wavelength_pos h₀ j) hD)
    (fun _ hk => (positionSymbol_support D d₀ j hk).le) F i l

theorem positionBand_symmetric (D d₀ : ℝ) (j : ℕ) (h : ∀ x i l, F i l x = F l i x)
    (x : Torus) (i l : Axis) :
    positionBand D d₀ j F i l x = positionBand D d₀ j F l i x :=
  tensorMultiplier_symmetric _ h x i l

theorem positionBand_smooth (hD : 0 < D) (h₀ : 0 < d₀) (j : ℕ) (F : TensorField) :
    SmoothTensor (positionBand D d₀ j F) := (finite_positionSymbol hD h₀ j).smooth_tensor _

private theorem positionBand_top_mass (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F) :
    tensorMass (boxVolume D⁻¹) (positionBand D d₀ 0 F) ≤
      lowMass * tensorMass (boxVolume D⁻¹) F := by
  rw [positionBand, positionSymbol_zero]
  exact lowTensor_mass h₀ hD ((continuous_tensorValue hF).integrable_of_hasCompactSupport
    (.of_compactSpace _))

private theorem positionBand_fine_mass (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F) (j : ℕ) :
    tensorMass (boxVolume D⁻¹) (positionBand D d₀ (j+1) F) ≤
      min (bandMassKernel * tensorMass (boxVolume D⁻¹) F)
        (bandMoment * wavelength d₀ (j+1) * tensorGradientMass D F) := by
  rw [positionBand, positionSymbol_succ]
  have hd := wavelength_pos h₀ (j+1)
  exact le_min (bandTensor_mass hd hD ((continuous_tensorValue hF).integrable_of_hasCompactSupport
    (.of_compactSpace _))) (bandTensor_mass_derivative hd hD hF)

theorem positionBand_mass (hD : 0 < D) (h₀ : 1 ≤ d₀) (h₂ : d₀ < 2) (hF : SmoothTensor F)
    (hM : tensorMass (boxVolume D⁻¹) F ≤ ρ) (hG : tensorGradientMass D F ≤ ρ) (j : ℕ) :
    tensorMass (boxVolume D⁻¹) (positionBand D d₀ j F) ≤
      max lowMass bandMoment * ρ * min (wavelength d₀ j) 1 := by
  have hp := zero_lt_one.trans_le h₀
  cases j with
  | zero =>
    simp only [wavelength, pow_zero, div_one, min_eq_right h₀, mul_one]
    exact (positionBand_top_mass hD hp hF).trans (mul_le_mul
      (le_max_left _ _) hM (tensorMass_nonneg _ _) (lowMass_pos.le.trans (le_max_left _ _)))
  | succ j =>
    have hw : wavelength d₀ (j+1) ≤ 1 := by
      rw [wavelength_succ]
      linarith [wavelength_le hp.le j]
    rw [min_eq_left hw, mul_right_comm]
    exact ((positionBand_fine_mass hD hp hF j).trans (min_le_right _ _)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (wavelength_pos hp _).le)
        hG (tensorGradientMass_nonneg _ _) (mul_nonneg (lowMass_pos.le.trans (le_max_left _ _))
          (wavelength_pos hp _).le))

private theorem positionBand_error (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F) (n : ℕ) :
    let H := ∑ j : Fin (n+1), positionBand D d₀ j.val F
    tensorMass (boxVolume D⁻¹) (H - F) ≤ lowMoment * wavelength d₀ n * tensorGradientMass D F ∧
    tensorGradientMass D (H - F) ≤ (1 + lowMass) * tensorGradientMass D F := by
  rw [positionBand_sum hD h₀]
  exact ⟨lowTensor_mass_error (wavelength_pos h₀ n) hD hF,
    lowTensor_gradient_error (wavelength_pos h₀ n) hD hF⟩

/-! Summing the mass of fine bands incurs only the difference between the first and last wavelengths, with no factor for the number of bands. -/
private theorem positionBand_mass_sum (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F) (n : ℕ) :
    (∑ j : Fin (n+1), tensorMass (boxVolume D⁻¹) (positionBand D d₀ j.val F)) ≤
      lowMass * tensorMass (boxVolume D⁻¹) F +
      bandMoment * (d₀ - wavelength d₀ n) * tensorGradientMass D F := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_castSucc]
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.val_last, wavelength, pow_zero, div_one, sub_self,
      mul_zero, zero_mul, add_zero] using positionBand_top_mass hD h₀ hF
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    refine (add_le_add ih ((positionBand_fine_mass hD h₀ hF n).trans (min_le_right _ _))).trans_eq ?_
    rw [wavelength_succ]
    ring

private theorem positionBand_inverse_mass_sum (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F) (n : ℕ) :
    (∑ j : Fin (n+1), (wavelength d₀ j.val)⁻¹ *
      tensorMass (boxVolume D⁻¹) (positionBand D d₀ j.val F)) ≤
      d₀⁻¹ * (lowMass * tensorMass (boxVolume D⁻¹) F) +
      n * (bandMoment * tensorGradientMass D F) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_castSucc]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.val_last, wavelength, pow_zero, div_one, Nat.cast_zero,
      zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (positionBand_top_mass hD h₀ hF) (inv_pos.mpr h₀).le
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    refine add_le_add ih ?_
    rw [inv_mul_le_iff₀ (wavelength_pos h₀ _), ← mul_assoc, mul_comm (wavelength d₀ (n+1))]
    exact (positionBand_fine_mass hD h₀ hF n).trans (min_le_right _ _)

end CriticalNS.Fourier

end Shard_PositionBands

section Shard_PositionResidual

/-!
Action of the row divergence of a smooth tensor on projected test fields. Both
the original tensor and its row divergence are retained as representatives,
yielding the dual-norm bound for the second error term of Section 5; the minus
sign on the high-pass operator reflects that the error is low-pass minus original.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Damped
open scoped Real ENNReal RealInnerProductSpace

variable {F H : TensorField} {D d₀ r : ℝ} {G : Residual}

@[expose] def stressResidual (D : ℝ) {F : TensorField} (hF : SmoothTensor F) : Residual :=
  forceAction (boxVolume D⁻¹) (D⁻¹ • tensorDiv F) (smooth_integrable_finite (hF.div.smul _))

theorem stressResidual_apply (D : ℝ) (hF : SmoothTensor F) (φ : SpatialTest) :
    stressResidual D hF φ = ∫ x, ⟪φ.val x, D⁻¹ • tensorDiv F x⟫ ∂boxVolume D⁻¹ := rfl

theorem stressResidual_entries (hD : 0 < D) (hF : SmoothTensor F) (φ : SpatialTest) :
    stressResidual D hF φ =
      ∑ i, ∑ j, ∫ x, F i j x * stressEntry D φ i j x ∂boxVolume D⁻¹ := by
  rw [stressResidual_apply]
  simpa only [Pi.zero_apply, zero_mul, add_zero] using
    (stressAction hD hF (p := 0) contDiff_const φ).symm

theorem stressResidual_stress (hD : 0 < D) (hF : SmoothTensor F) (φ : SpatialTest) :
    (∫ x, ⟪-spatialGradient D φ.val x, tensorValue F x⟫ ∂boxVolume D⁻¹) =
      stressResidual D hF φ := by
  have hi (i j : Axis) : Integrable (fun x => F i j x * stressEntry D φ i j x)
      (boxVolume D⁻¹) :=
    ((hF i j).continuous.mul (stressEntry_smooth D φ i j).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [stressResidual_entries hD hF, matrixIntegral_sum hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ⟪stressTest D φ x, tensorValue F x⟫ = ∑ i, ∑ j, F i j x * stressEntry D φ i j x
  rw [PiLp.inner_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Hill.inner_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [stressEntry_eq, mul_comm]; rfl

theorem stressResidual_stressNorm (hD : 0 < D) (hF : SmoothTensor F) :
    stressNorm D (stressResidual D hF) ≤ ENNReal.ofReal (tensorMass (boxVolume D⁻¹) F) :=
  stressNorm_le_mass ((continuous_tensorValue hF).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (stressResidual_stress hD hF)

theorem stressResidual_forceNorm (D : ℝ) (hF : SmoothTensor F) :
    forceNorm (stressResidual D hF) ≤
      ENNReal.ofReal (∫ x, ‖D⁻¹ • tensorDiv F x‖ ∂boxVolume D⁻¹) :=
  forceNorm_le_mass (smooth_integrable_finite (μ := boxVolume D⁻¹) (hF.div.smul D⁻¹))
    (fun _ => rfl)

private theorem stressResidual_gradient (D : ℝ) (hF : SmoothTensor F) :
    forceNorm (stressResidual D hF) ≤ ENNReal.ofReal (Real.sqrt 3 * tensorGradientMass D F) :=
  (stressResidual_forceNorm D hF).trans (ENNReal.ofReal_le_ofReal (integral_physical_div_le D hF))

theorem stressResidual_sub (D : ℝ) (hF : SmoothTensor F) (hH : SmoothTensor H) :
    stressResidual D (hF.sub hH) = stressResidual D hF - stressResidual D hH := by
  ext φ
  rw [LinearMap.sub_apply, stressResidual_apply, stressResidual_apply, stressResidual_apply,
    tensorDiv_sub hF hH]
  simp_rw [Pi.sub_apply, smul_sub, inner_sub_right]
  exact integral_sub
    (integrable_inner_continuous (test_smooth φ).continuous (smooth_integrable_finite (hF.div.smul _)))
    (integrable_inner_continuous (test_smooth φ).continuous (smooth_integrable_finite (hH.div.smul _)))

private theorem lowSymbol_reflect (r : ℝ) : reflectedSymbol (lowSymbol r) = lowSymbol r := by
  funext k
  simp only [reflectedSymbol, lowSymbol, scaledFrequency_neg, cutoff_eq, norm_neg]

private theorem stressResidual_low (hD : 0 < D) (hr : 0 < r) (hF : SmoothTensor F) :
    stressResidual D ((finite_lowSymbol hr).smooth_tensor F) =
      lowResidual hr (stressResidual D hF) := by
  have hm := finite_lowSymbol hr
  ext φ
  change stressResidual D (hm.smooth_tensor F) φ = stressResidual D hF (lowTest hr φ)
  rw [stressResidual_apply, stressResidual_apply, lowTest_eq, hm.tensorDiv_multiplier hF,
    integral_boxVolume (inv_pos.mpr hD), integral_boxVolume (inv_pos.mpr hD)]
  simp only [real_inner_smul_right, integral_const_mul, ← hm.vectorDensity_dx hF.div.integrable,
    hm.integral_inner_density hF.div.integrable (test_smooth φ), lowSymbol_reflect]

theorem stressResidual_sum_of_eq {ι : Type*} [Fintype ι] {V : ι → TensorField}
    (hD : 0 < D) (hV : ∀ a, SmoothTensor (V a)) (hH : SmoothTensor H)
    (he : ∑ a, V a = H) :
    (∑ a, stressResidual D (hV a)) = stressResidual D hH := by
  ext φ
  rw [LinearMap.sum_apply, stressResidual_entries hD hH]
  simp_rw [stressResidual_entries hD]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi (a : ι) : Integrable (fun x => V a i j x * stressEntry D φ i j x)
      (boxVolume D⁻¹) :=
    ((hV a i j).continuous.mul (stressEntry_smooth D φ i j).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [← he, Finset.sum_apply, Finset.sum_mul]
  exact (integral_finsetSum _ fun a _ => hi a).symm

theorem positionBand_residual_sum (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F) (n : ℕ) :
    (∑ j : Fin (n+1), stressResidual D (positionBand_smooth hD h₀ j.val F)) =
      lowResidual (div_pos (wavelength_pos h₀ n) hD) (stressResidual D hF) := by
  rw [← stressResidual_low hD _ hF]
  exact stressResidual_sum_of_eq hD (fun j : Fin (n+1) => positionBand_smooth hD h₀ j.val F)
    _ (positionBand_sum hD h₀ n F)

private theorem positionBand_residual_error (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F) (n : ℕ) :
    (∑ j : Fin (n+1), stressResidual D (positionBand_smooth hD h₀ j.val F)) - stressResidual D hF =
      -highResidual (div_pos (wavelength_pos h₀ n) hD) (stressResidual D hF) := by
  rw [positionBand_residual_sum hD h₀ hF, highResidual_eq, neg_sub]

theorem positionBand_residual_bounds (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F) (n : ℕ) :
    let G := (∑ j : Fin (n+1), stressResidual D (positionBand_smooth hD h₀ j.val F)) -
      stressResidual D hF
    forceNorm G ≤ ENNReal.ofReal (Real.sqrt 3 * (1 + lowMass) * tensorGradientMass D F) ∧
    stressNorm D G ≤ ENNReal.ofReal (lowMoment * wavelength d₀ n * tensorGradientMass D F) := by
  have hd := wavelength_pos h₀ n
  have he := ((finite_lowSymbol (div_pos hd hD)).smooth_tensor F).sub hF
  dsimp only
  rw [positionBand_residual_sum hD h₀ hF, ← stressResidual_low hD _ hF,
    ← stressResidual_sub, mul_assoc]
  exact ⟨(stressResidual_gradient D he).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (lowTensor_gradient_error hd hD hF) (Real.sqrt_nonneg _))),
    (stressResidual_stressNorm hD he).trans (ENNReal.ofReal_le_ofReal
      (lowTensor_mass_error hd hD hF))⟩

end CriticalNS.Fourier

end Shard_PositionResidual
