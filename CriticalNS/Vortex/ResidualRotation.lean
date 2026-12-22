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

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology Real FourierTransform ENNReal NNReal

namespace CriticalNS.Hill

/-!
## Product Cost

Integral bound for the difference of products of two components, requiring L¹ integrability only of the two integrated factors.
-/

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
  have hbound : ∀ᵐ x ∂μ, |u x * v x - f x * g x| ≤ A * |v x| + B * |f x| := by
    filter_upwards [ha, hb] with x hxa hxb
    calc |u x * v x - f x * g x|
        = |(u x - f x) * v x + (v x - g x) * f x| := by ring_nf
      _ ≤ |u x - f x| * |v x| + |v x - g x| * |f x| := by
          simpa only [abs_mul] using abs_add_le ((u x - f x) * v x) ((v x - g x) * f x)
      _ ≤ A * |v x| + B * |f x| := by gcongr
  have hint : Integrable (fun x => u x * v x - f x * g x) μ :=
    hdom.mono' ((hu.mul hv.aestronglyMeasurable).sub (hf.aestronglyMeasurable.mul hg))
      (hbound.mono fun _ hx => by rwa [Real.norm_eq_abs])
  refine ⟨hint, (integral_mono_ae hint.abs hdom hbound).trans_eq ?_⟩
  rw [integral_add (hv.abs.const_mul A) (hf.abs.const_mul B), integral_const_mul, integral_const_mul]

end CriticalNS.Hill

namespace CriticalNS.Fourier

open Chart Rotations Damped

/-!
## Residual Cutoff

Action of low-pass and high-pass filters on the primal dual norms, transferring
multipliers to mean-zero divergence-free test fields. The high-pass stress
estimate uses only the first moment of the low-pass kernel and the Lipschitz
bound controlled by the gradient.
-/

section

open scoped ContDiff

variable {m : (Axis → ℤ) → ℂ} {u v : Slice} {D r C B : ℝ} {G : Residual}

/-- Continuous maps on compact spaces are integrable against locally finite measures. -/
private theorem compact_integrable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Smooth torus slices pull back to smooth periodic maps on `Vec`. -/
private theorem SmoothSlice.contDiff_wrap (hu : SmoothSlice u) : ContDiff ℝ ∞ (u ∘ wrap) :=
  ContDiff.comp (g := fun y => u (project y)) hu.contDiff PiLp.contDiff_ofLp

/-- Componentwise kernel convolution lifts to `PiLp 2` vectors. -/
private theorem piLp_convolution_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : Torus → ℝ} (hK : Continuous K)
    {f g : Torus → PiLp 2 (fun _ : Axis => E)} (hg : Integrable g dx)
    (hcomp : ∀ j x, f x j = ∫ y, K (x - y) • g y j ∂dx) (x : Torus) :
    f x = ∫ y, K (x - y) • g y ∂dx := PiLp.ext fun j => by
  let P : PiLp 2 (fun _ : Axis => E) →L[ℝ] E := PiLp.proj 2 _ j
  change f x j = P (∫ y, K (x - y) • g y ∂dx)
  rw [hcomp j x, ← P.integral_comp_comm (integrable_smul_convolution hK hg x)]; rfl

/-- `L¹` convolution contraction on `boxVolume D⁻¹`. -/
private theorem box_convolution_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : Torus → ℝ} (hK : Continuous K) (hD : 0 < D)
    {f g : Torus → E} (hg : Integrable g dx) (hconv : ∀ x, f x = ∫ y, K (x - y) • g y ∂dx) :
    (∫ x, ‖f x‖ ∂boxVolume D⁻¹) ≤ (∫ y, |K y| ∂dx) * ∫ x, ‖g x‖ ∂boxVolume D⁻¹ := by
  rw [integral_boxVolume (inv_pos.mpr hD), integral_boxVolume (inv_pos.mpr hD),
    mul_left_comm _ ((D⁻¹) ^ 3)⁻¹]
  gcongr; simpa only [hconv] using integral_norm_convolution_le hK hg

theorem axis_decomposition (v : Vec) : ∑ j, v j • Hill.axis j = v := by
  ext i
  rw [show (∑ j, v j • Hill.axis j) i = ∑ j, (v j • Hill.axis j) i from
    map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (fun j => v j • Hill.axis j) Finset.univ]
  simp [Hill.axis_apply]

/-- Operator norm of a linear map from `Vec` is controlled by the `L²` norm of its axis values. -/
private theorem opNorm_le_axis_values {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Vec →L[ℝ] E) :
    ‖T‖ ≤ ‖(WithLp.toLp 2 (fun j => T (Hill.axis j)) : PiLp 2 (fun _ : Axis => E))‖ :=
  T.opNorm_le_bound (norm_nonneg _) fun v => by
    rw [show T v = ∑ j, v j • T (Hill.axis j) by
      simpa [map_sum, map_smul] using congrArg T (axis_decomposition v).symm]
    refine (norm_sum_le _ _).trans <| le_of_sq_le_sq ?_ (by positivity)
    simpa only [norm_smul, mul_pow, PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, mul_comm] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) (fun j => ‖T (Hill.axis j)‖)

theorem fderiv_wrap_axis (hu : SmoothSlice u) (x : Vec) (j : Axis) :
    fderiv ℝ (u ∘ wrap) x (Hill.axis j) = partialSlice j u (wrap x) := by
  ext i
  let P : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd := hu.contDiff_wrap.differentiable (by simp)
  rw [partialSlice_apply, partialX_lift (v := P ∘ (u ∘ wrap)) (fun _ => rfl) (P.differentiable.comp hd),
    (P.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv]; rfl

theorem norm_fderiv_wrap_le (hD : 0 < D) (hu : SmoothSlice u) (x : Vec) :
    ‖fderiv ℝ (u ∘ wrap) x‖ ≤ D * ‖spatialGradient D u (wrap x)‖ :=
  (opNorm_le_axis_values _).trans_eq <| by
    simp_rw [fderiv_wrap_axis hu, spatialGradient, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hD).le, mul_inv_cancel_left₀ hD.ne']

theorem gradient_lipschitz (hD : 0 < D) (hu : SmoothSlice u)
    (h : ∀ x, ‖spatialGradient D u x‖ ≤ C) (x y : Torus) :
    ‖u y - u x‖ ≤ D * C * flatDist x y := by
  have hl : LipschitzWith (⟨D * C, mul_nonneg hD.le ((norm_nonneg _).trans (h 0))⟩ : ℝ≥0) (u ∘ wrap) :=
    lipschitzWith_of_nnNorm_fderiv_le (hu.contDiff_wrap.differentiable (by simp)) fun z =>
      (norm_fderiv_wrap_le hD hu z).trans (mul_le_mul_of_nonneg_left (h _) hD.le)
  have hb := hl.dist_le_mul (rep (y - x) + rep x) (rep x)
  simp only [Function.comp_apply, wrap_add, wrap_rep, sub_add_cancel, dist_eq_norm,
    add_sub_cancel_right, rep_dist, flatDist_comm] at hb
  exact hb

theorem FiniteSymbol.vector_add (hm : FiniteSymbol m) (hu : Integrable u dx) (hv : Integrable v dx) :
    vectorMultiplier m (u+v) = vectorMultiplier m u + vectorMultiplier m v := funext fun x => by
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

theorem highResidual_eq (hr : 0 < r) (G : Residual) :
    highResidual hr G = G - lowResidual hr G :=
  LinearMap.ext fun φ => map_sub G φ (lowTest hr φ)

@[expose] def lowMass : ℝ := ∫ y, ‖𝓕⁻ lowProfile y‖
@[expose] def lowMoment : ℝ := 2 * π * ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖

theorem lowMass_pos : 0 < lowMass := zero_lt_one.trans_le <| by
  have h := norm_integral_le_integral_norm (μ := dx) (kernel (lowSymbol 1))
  rw [integral_kernel_low zero_lt_one, norm_one] at h
  simp only [Real.norm_eq_abs] at h
  exact h.trans (integral_abs_low zero_lt_one)

theorem lowMoment_pos : 0 < lowMoment := mul_pos (by positivity) <| by
  have hi : Integrable (fun y => ‖y‖ * ‖𝓕⁻ lowProfile y‖) := by
    have h := (𝓕⁻ (compactSupport_lowProfile.toSchwartzMap smooth_lowProfile)).integrable_pow_mul volume 1
    rw [SchwartzMap.fourierInv_coe] at h; simp only [pow_one] at h; exact h
  refine lt_of_le_of_ne (integral_nonneg fun _ => by positivity) fun hz => lowMass_pos.ne' ?_
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hi).mp hz.symm
  refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [he, Measure.ae_ne (volume : Measure Vec) 0] with y hy hne
  exact (mul_eq_zero.mp hy).resolve_left (norm_ne_zero_iff.mpr hne)

theorem dualSize_transfer {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : SpatialTest →ₗ[ℝ] E} {K : SpatialTest →ₗ[ℝ] F} (T : SpatialTest →ₗ[ℝ] SpatialTest)
    (hC : 0 < C) (hb : ∀ φ, ‖K φ‖ ≤ 1 → ‖J (T φ)‖ ≤ C) (G : Residual) :
    dualSize K (G.comp T) ≤ ENNReal.ofReal C * dualSize J G := by
  by_cases h : dualSize J G = ⊤
  · rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']; exact le_top
  conv_rhs => rw [← ENNReal.ofReal_toReal h, ← ENNReal.ofReal_mul hC.le]
  refine (dualSize_le_iff (by positivity)).mpr fun φ hφ => ?_
  calc |G (T φ)| ≤ (dualSize J G).toReal * ‖J (T φ)‖ :=
        dualSize_bound ENNReal.toReal_nonneg (ENNReal.ofReal_toReal h).ge (T φ)
    _ ≤ (dualSize J G).toReal * C := by gcongr; exact hb φ hφ
    _ = C * (dualSize J G).toReal := mul_comm _ _

theorem lowResidual_force (hr : 0 < r) (G : Residual) :
    forceNorm (lowResidual hr G) ≤ ENNReal.ofReal lowMass * forceNorm G :=
  dualSize_transfer (J := forceTest) (K := forceTest) (lowTest hr) lowMass_pos
    (fun φ hb => (forceTest_norm_le_iff _).mpr fun x => by
      rw [lowTest_eq]
      have h := (finite_lowSymbol hr).norm_vector_le (test_smooth φ).integrable
        (ae_of_all _ ((forceTest_norm_le_iff φ).mp hb)) x
      rw [mul_one] at h; exact h.trans (integral_abs_low hr)) G

theorem lowResidual_stress (hr : 0 < r) (D : ℝ) (G : Residual) :
    stressNorm D (lowResidual hr G) ≤ ENNReal.ofReal lowMass * stressNorm D G :=
  dualSize_transfer (J := stressTest D) (K := stressTest D) (lowTest hr) lowMass_pos
    (fun φ hb => (stressTest_norm_le_iff D _).mpr fun x => by
      have hm := finite_lowSymbol hr
      have hconv := piLp_convolution_eq
        (f := spatialGradient D (vectorMultiplier (lowSymbol r) φ.val))
        hm.smooth_kernel.continuous
        (compact_integrable (continuous_spatialGradient D (test_smooth φ))) (fun j x => by
          change D⁻¹ • partialSlice j (vectorMultiplier (lowSymbol r) φ.val) x =
            ∫ y, kernel (lowSymbol r) (x - y) • (D⁻¹ • partialSlice j φ.val y) ∂dx
          rw [← hm.vector_partialSlice (test_smooth φ),
            hm.vector_eq_integral (smooth_partialSlice (test_smooth φ) j).integrable, ← integral_smul]
          simp_rw [smul_comm D⁻¹]) x
      rw [lowTest_eq, hconv]
      have h := norm_convolution_le hm.smooth_kernel.continuous
        (ae_of_all _ ((stressTest_norm_le_iff D φ).mp hb)) x
      rw [mul_one] at h; exact h.trans (integral_abs_low hr)) G

theorem highResidual_force (hr : 0 < r) (G : Residual) :
    forceNorm (highResidual hr G) ≤ ENNReal.ofReal (1 + lowMass) * forceNorm G :=
  dualSize_transfer (J := forceTest) (K := forceTest) (highTest hr) (add_pos zero_lt_one lowMass_pos)
    (fun φ hb => (forceTest_norm_le_iff _).mpr fun x => by
      change ‖φ.val x - (lowTest hr φ).val x‖ ≤ 1 + lowMass
      have hφ := (forceTest_norm_le_iff φ).mp hb
      have h := (finite_lowSymbol hr).norm_vector_le (test_smooth φ).integrable (ae_of_all _ hφ) x
      rw [lowTest_eq]; rw [mul_one] at h
      calc ‖φ.val x - vectorMultiplier (lowSymbol r) φ.val x‖
          ≤ ‖φ.val x‖ + ‖vectorMultiplier (lowSymbol r) φ.val x‖ := norm_sub_le _ _
        _ ≤ 1 + lowMass := by gcongr; exact hφ x; exact h.trans (integral_abs_low hr)) G

theorem highResidual_stress (hr : 0 < r) (hD : 0 < D) (G : Residual) :
    stressNorm D (highResidual hr G) ≤ ENNReal.ofReal (lowMoment * r * D) * forceNorm G :=
  dualSize_transfer (J := forceTest) (K := stressTest D) (highTest hr)
    (mul_pos (mul_pos lowMoment_pos hr) hD)
    (fun φ hb => (forceTest_norm_le_iff _).mpr fun x => by
      change ‖φ.val x - (lowTest hr φ).val x‖ ≤ _
      rw [lowTest_eq, norm_sub_rev]
      exact (norm_low_sub_le hr (test_smooth φ).integrable (by positivity)
        (gradient_lipschitz hD (test_smooth φ) ((stressTest_norm_le_iff D φ).mp hb)) x).trans_eq
        (by unfold lowMoment; ring)) G

theorem highResidual_stress_physical {d : ℝ} (hd : 0 < d) (hD : 0 < D) (G : Residual) :
    stressNorm D (highResidual (div_pos hd hD) G) ≤ ENNReal.ofReal (lowMoment * d) * forceNorm G := by
  rw [← show lowMoment * (d / D) * D = lowMoment * d by field_simp]
  exact highResidual_stress (div_pos hd hD) hD G

end

/-!
## Residual Heat

Action of the heat potential on physical frequency bands directly on residuals
tested against test fields. Force and stress representatives may carry distinct
underlying measures; verifying equality on mean-zero divergence-free test fields
yields the same heat potential at every time.
-/

section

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
    residualPotential hd hL ν G = physicalPotential L d ν μ u := funext fun t => by
  have hm := finite_heatBandSymbol hd hL ν t
  rw [residualPotential, hm.residual_of_force (heatBandSymbol_zero L d ν t) hu he,
    vectorPotential_leray (hm.smooth_vectorDensity hu), physicalPotential]

theorem residualPotential_stress (hd : 0 < d) (hL : 0 < L) (ν : ℝ)
    (hR : Integrable (tensorValue R) η)
    (he : ∀ φ : SpatialTest, (∫ x, ⟪-spatialGradient L φ.val x, tensorValue R x⟫ ∂η) = G φ) :
    residualPotential hd hL ν G = physicalStressPotential L d ν η R := funext fun t => by
  have hm := finite_heatBandSymbol hd hL ν t
  have hs (j : Axis) := (hm.deriv j).smooth_vectorDensity (integrable_column hR j)
  rw [residualPotential, hm.residual_of_stress hR he, vectorPotential_sum
    (V := fun j => L⁻¹ • leray (vectorDensity (derivSymbol j (heatBandSymbol L d ν t)) η (column R j)))
    (fun j => (smooth_leray (hs j)).smul _), Finset.smul_sum, physicalStressPotential]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hv := hm.smooth_vectorDensity (integrable_column hR j)
  have hp := hm.partials_vectorDensity (integrable_column hR j) [j]
  rw [partialsSlice_cons, partialsSlice_nil, derivsSymbol, derivsSymbol] at hp
  rw [vectorPotential_smul (smooth_leray (hs j)), vectorPotential_leray (hs j),
    physicalPotential, partialSlice_smul (smooth_vectorPotential hv),
    ← vectorPotential_partialSlice hv, smul_comm, hp]

theorem residualPotential_initial_curl (hd : 0 < d) (hL : 0 < L) (ν : ℝ)
    (h : forceNorm G ≠ ∞) :
    L⁻¹ • curlX (residualPotential hd hL ν G 0) = residualBand hd hL G := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  rw [residualPotential_force hd hL ν hu he, physicalPotential_curl hd hL ν 0 hu,
    physicalProjected, heatBandSymbol_initial, residualBand, FiniteSymbol.physicalResidual,
    (finite_bandSymbol (div_pos hd hL)).residual_of_force (bandSymbol_zero _) hu he]

end

/-!
## Stress Action

Componentwise negative physical gradient; isotropic terms vanish pointwise on every projected test field.
-/

section

variable {D : ℝ} {H : TensorField} {p : Torus → ℝ}

@[expose] def stressEntry (D : ℝ) (φ : SpatialTest) (i j : Axis) (x : Torus) : ℝ :=
  -D⁻¹ * partialX j (fun y => φ.val y i) x

theorem stressEntry_eq (D : ℝ) (φ : SpatialTest) (i j : Axis) (x : Torus) :
    stressEntry D φ i j x = stressTest D φ x j i := by
  simp [stressEntry, stressTest_apply, spatialGradient, partialSlice]
theorem stressEntry_smooth (D : ℝ) (φ : SpatialTest) (i j : Axis) :
    SmoothScalar (stressEntry D φ i j) :=
  ContDiff.mul contDiff_const (((test_smooth φ) i).partialX j)

theorem matrixIntegral_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : Axis → Axis → X → ℝ} (hi : ∀ i j, Integrable (F i j) μ) :
    (∑ i, ∑ j, ∫ x, F i j x ∂μ) = ∫ x, ∑ i, ∑ j, F i j x ∂μ := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hi i j).symm

theorem stressAction (hD : 0 < D) (hH : SmoothTensor H) (hp : SmoothScalar p) (φ : SpatialTest) :
    (∑ i, ∑ j, ∫ x, (H i j x + p x * Hill.axis i j) * stressEntry D φ i j x ∂boxVolume D⁻¹) =
      ∫ x, ⟪φ.val x, D⁻¹ • tensorDiv H x⟫ ∂boxVolume D⁻¹ := by
  have hs (i j) := (stressEntry_smooth D φ i j).continuous
  have htrace (x : Torus) : ∑ i, stressEntry D φ i i x = 0 := by
    simp only [stressEntry, ← Finset.mul_sum]
    change -D⁻¹ * divergenceX φ.val x = 0; rw [test_divergence_zero, Pi.zero_apply, mul_zero]
  have hcancel (x : Torus) : (∑ i, ∑ j, (H i j x + p x * Hill.axis i j) * stressEntry D φ i j x) =
      ∑ i, ∑ j, H i j x * stressEntry D φ i j x := by
    simp [add_mul, Finset.sum_add_distrib, Hill.axis_apply, ← Finset.mul_sum, htrace]
  have hibp (i j : Axis) : (∫ x, H i j x * stressEntry D φ i j x ∂boxVolume D⁻¹) =
      ∫ x, D⁻¹ * (partialX j (H i j) x * φ.val x i) ∂boxVolume D⁻¹ := by
    rw [integral_boxVolume (inv_pos.mpr hD), integral_boxVolume (inv_pos.mpr hD)]
    simp_rw [stressEntry, mul_left_comm (H i j _) (-D⁻¹)]
    rw [integral_const_mul, integral_const_mul, integral_partialX_mul (hH i j) (test_smooth φ i)]; ring
  rw [matrixIntegral_sum (F := fun i j x => (H i j x + p x * Hill.axis i j) * stressEntry D φ i j x)
      fun i j => compact_integrable (((hH i j).continuous.add (hp.continuous.mul continuous_const)).mul (hs i j))]
  simp_rw [hcancel]
  rw [← matrixIntegral_sum (F := fun i j x => H i j x * stressEntry D φ i j x)
      fun i j => compact_integrable ((hH i j).continuous.mul (hs i j))]
  simp_rw [hibp]
  rw [matrixIntegral_sum (F := fun i j x => D⁻¹ * (partialX j (H i j) x * φ.val x i)) fun i j =>
      compact_integrable (continuous_const.mul (((hH i j).partialX j).continuous.mul (test_smooth φ i).continuous))]
  simp_rw [real_inner_smul_right, real_inner_comm _ (φ.val _), Hill.inner_sum,
    tensorDiv_apply, Finset.sum_mul, Finset.mul_sum]

end

/-!
## Residual Dyadic

Action of band-limited and low-pass residuals in physical volume. Reflecting the
multiplier gives the transpose of the kernel, and mean-zero divergence-free test
fields eliminate the Leray projection. Dyadic summation uses the same wavelengths
and indices as the coarse drift.
-/

section

variable {μ : Measure Torus} {u v : Slice} {m : (Axis → ℤ) → ℂ} {G : Residual} {D d : ℝ}

private theorem FiniteSymbol.integral_inner_density [SFinite μ] (hm : FiniteSymbol m)
    (hu : Integrable u μ) (hv : SmoothSlice v) :
    (∫ x, ⟪v x, vectorDensity m μ u x⟫ ∂dx) =
      ∫ y, ⟪vectorMultiplier (reflectedSymbol m) v y, u y⟫ ∂μ := by
  have hp := integrable_smul_prod hm.smooth_kernel.continuous hu
  let V : C(Torus, Vec) := ⟨v, hv.continuous⟩
  have hi : Integrable (fun z : Torus × Torus => ⟪v z.1, kernel m (z.1 - z.2) • u z.2⟫) (dx.prod μ) :=
    (hp.norm.const_mul ‖V‖).mono'
      ((hv.continuous.comp continuous_fst).aestronglyMeasurable.inner hp.aestronglyMeasurable)
      (ae_of_all _ fun z => (norm_inner_le_norm _ _).trans <| by gcongr; exact V.norm_coe_le_norm _)
  simp_rw [vectorDensity, ← integral_inner (integrable_smul_convolution hm.smooth_kernel.continuous hu _)]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun y => by
    dsimp only
    rw [hm.reflect.vector_eq_integral hv.integrable y, real_inner_comm (u y) _,
      ← integral_inner (integrable_smul_convolution hm.reflect.smooth_kernel.continuous hv.integrable y)]
    simp_rw [kernel_reflect, neg_sub, real_inner_smul_right, real_inner_comm (u y)])

theorem smooth_residualBand (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞) :
    SmoothSlice (residualBand hd hD G) :=
  ((finite_bandSymbol (div_pos hd hD)).smooth_residual_of_force (bandSymbol_zero _) h).smul _

theorem residualBand_sum_action (hD : 0 < D) (h : forceNorm G ≠ ∞) (n : ℕ) (φ : SpatialTest) :
    (∫ x, ⟪φ.val x, (∑ b : Fin (n+1), residualBand (wavelength_pos hD b.val) hD G) x⟫
      ∂boxVolume D⁻¹) = lowResidual (div_pos (wavelength_pos hD n) hD) G φ := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  have hact (b : Fin (n + 1)) :
      (∫ x, ⟪φ.val x, residualBand (wavelength_pos hD b.val) hD G x⟫ ∂boxVolume D⁻¹) =
        G ((finite_bandSymbol (div_pos (wavelength_pos hD b.val) hD)).testMap φ) := by
    have hm := finite_bandSymbol (div_pos (wavelength_pos hD b.val) hD)
    simp only [residualBand, FiniteSymbol.physicalResidual, integral_boxVolume (inv_pos.mpr hD),
      inv_pow, inv_inv, hm.residual_of_force (bandSymbol_zero _) hu he, Pi.smul_apply,
      real_inner_smul_right, integral_const_mul, mul_inv_cancel_left₀ (pow_ne_zero 3 hD.ne')]
    rw [← integral_inner_leray_self_adjoint (test_smooth φ) (hm.smooth_vectorDensity hu),
      test_projected, hm.integral_inner_density hu (test_smooth φ), ← he,
      show reflectedSymbol (bandSymbol (wavelength D b.val / D)) =
        bandSymbol (wavelength D b.val / D) from
        funext fun k => by simp [reflectedSymbol, bandSymbol, lowSymbol, scaledFrequency_neg, cutoff_eq]]
    rfl
  simp_rw [Finset.sum_apply, inner_sum]
  rw [integral_finsetSum _ fun b _ => integrable_inner_continuous (test_smooth φ).continuous
    (smooth_integrable_finite (smooth_residualBand (wavelength_pos hD b.val) hD h))]
  simp_rw [hact, ← map_sum]
  refine congrArg G (Subtype.ext ?_)
  rw [← Submodule.subtype_apply, map_sum]
  change (∑ b : Fin (n + 1), priorBand D b.val φ.val) =
    vectorMultiplier (lowPassSymbol (wavelength D n / D)) φ.val
  rw [Fin.sum_univ_eq_sum_range (fun i => priorBand D i φ.val), band_prefix hD, wavelength]
  congr 2; field_simp

/-!
## Residual Rotation

Action of orientation-preserving signed permutations on primal residuals. Test
fields transform by the inverse rotation, so both force and stress
representatives push forward by the same rotation; both norms are strictly
invariant and group averaging is a contraction.
-/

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
theorem rotateStress_one (A : StressSpace) : rotateStress 1 A = A :=
  PiLp.ext fun j => by simp [rotateStress_apply]
theorem rotateStress_mul (g h : Gamma) (A : StressSpace) :
    rotateStress (g*h) A = rotateStress g (rotateStress h A) :=
  PiLp.ext fun j => by simp [rotateStress_apply, rotate_mul, map_smul, smul_smul]

theorem spatialGradient_push (hu : SmoothSlice u) (g : Gamma) (D : ℝ) (x : Torus) :
    spatialGradient D (push g u) x = rotateStress g (spatialGradient D u (act g⁻¹ x)) :=
  PiLp.ext fun j => by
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
theorem pushTest_mul (g h : Gamma) (φ : SpatialTest) :
    pushTest (g*h) φ = pushTest g (pushTest h φ) := Subtype.ext (push_mul g h φ.val)

@[expose] def pushResidual (g : Gamma) : Residual →ₗ[ℝ] Residual where
  toFun G := G.comp (pushTest g⁻¹)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pushResidual_apply (g : Gamma) (G : Residual) (φ : SpatialTest) :
    pushResidual g G φ = G (pushTest g⁻¹ φ) := rfl

@[expose] def EquivariantResidual (G : Residual) : Prop := ∀ g, pushResidual g G = G
@[expose] def residualOrbit : Residual →ₗ[ℝ] Residual := ∑ g, pushResidual g
@[expose] def residualAverage : Residual →ₗ[ℝ] Residual := (24 : ℝ)⁻¹ • residualOrbit

theorem residualOrbit_apply (G : Residual) : residualOrbit G = ∑ g, pushResidual g G :=
  LinearMap.sum_apply _ _ G
theorem residualAverage_apply (G : Residual) :
    residualAverage G = (24 : ℝ)⁻¹ • ∑ g, pushResidual g G := by
  rw [residualAverage, LinearMap.smul_apply, residualOrbit_apply]

theorem residualOrbit_equivariant (G : Residual) : EquivariantResidual (residualOrbit G) := fun g => by
  have hmul (h : Gamma) : pushResidual g (pushResidual h G) = pushResidual (g * h) G :=
    LinearMap.ext fun φ => by simp [pushResidual_apply, mul_inv_rev, pushTest_mul]
  rw [residualOrbit_apply, map_sum]; simp_rw [hmul]
  exact Rotations.sum_mul_left g (fun h => pushResidual h G)

theorem residualAverage_equivariant (G : Residual) : EquivariantResidual (residualAverage G) := fun g => by
  rw [residualAverage, LinearMap.smul_apply, map_smul, residualOrbit_equivariant G g]

theorem EquivariantResidual.average_eq_self (h : EquivariantResidual G) :
    residualAverage G = G := by
  simp [residualAverage_apply, h _, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

theorem forceTest_push_le (g : Gamma) (φ : SpatialTest) (h : ‖forceTest φ‖ ≤ 1) :
    ‖forceTest (pushTest g φ)‖ ≤ 1 :=
  (forceTest_norm_le_iff _).mpr fun x => by
    simpa [pushTest_apply, push] using (forceTest_norm_le_iff φ).mp h (act g⁻¹ x)

theorem stressTest_push_le (D : ℝ) (g : Gamma) (φ : SpatialTest) (h : ‖stressTest D φ‖ ≤ 1) :
    ‖stressTest D (pushTest g φ)‖ ≤ 1 :=
  (stressTest_norm_le_iff D _).mpr fun x => by
    simpa [pushTest_apply, spatialGradient_push (test_smooth φ)] using
      (stressTest_norm_le_iff D φ).mp h (act g⁻¹ x)

private theorem dualSize_average_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : SpatialTest →ₗ[ℝ] E} (hJ : ∀ g φ, ‖J φ‖ ≤ 1 → ‖J (pushTest g φ)‖ ≤ 1) (G : Residual) :
    dualSize J (residualAverage G) ≤ dualSize J G := by
  let T := (24 : ℝ)⁻¹ • ∑ g : Gamma, pushTest g⁻¹
  have he : residualAverage G = G.comp T := LinearMap.ext fun φ => by
    simp [residualAverage_apply, pushResidual_apply, T, map_sum]
  have hb (φ : SpatialTest) (hφ : ‖J φ‖ ≤ 1) : ‖J (T φ)‖ ≤ 1 := by
    calc ‖J (T φ)‖ = (24 : ℝ)⁻¹ * ‖∑ g : Gamma, J (pushTest g⁻¹ φ)‖ := by simp [T, map_sum, norm_smul]
      _ ≤ (24 : ℝ)⁻¹ * ∑ g : Gamma, ‖J (pushTest g⁻¹ φ)‖ := by gcongr; exact norm_sum_le _ _
      _ ≤ (24 : ℝ)⁻¹ * ∑ _g : Gamma, (1 : ℝ) := by gcongr with g; exact hJ g⁻¹ φ hφ
      _ = 1 := by norm_num
  rw [he]; simpa using dualSize_transfer (J := J) (K := J) T zero_lt_one hb G

theorem forceNorm_average_le (G : Residual) :
    forceNorm (residualAverage G) ≤ forceNorm G := dualSize_average_le forceTest_push_le G
theorem stressNorm_average_le (D : ℝ) (G : Residual) :
    stressNorm D (residualAverage G) ≤ stressNorm D G := dualSize_average_le (stressTest_push_le D) G

theorem EquivariantResidual.low (h : EquivariantResidual G) (hr : 0 < r) :
    EquivariantResidual (lowResidual hr G) := fun g => LinearMap.ext fun φ => by
  have hp : lowTest hr (pushTest g⁻¹ φ) = pushTest g⁻¹ (lowTest hr φ) :=
    Subtype.ext <| (finite_lowPassSymbol hr).vector_push g⁻¹ (lowPassSymbol_act r g⁻¹) φ.val
  change G (lowTest hr (pushTest g⁻¹ φ)) = G (lowTest hr φ)
  rw [hp]; exact congrArg (fun R : Residual => R (lowTest hr φ)) (h g)
theorem EquivariantResidual.high (h : EquivariantResidual G) (hr : 0 < r) :
    EquivariantResidual (highResidual hr G) := fun g => by
  rw [highResidual_eq, map_sub, h g, (h.low hr) g]

theorem FiniteSymbol.residual_push (hm : FiniteSymbol m) (g : Gamma)
    (he : ∀ k, m (act g k) = m k) (G : Residual) :
    hm.residual (pushResidual g G) = push g (hm.residual G) := by
  have hker (z : Torus) : kernel m (act g z) = kernel m z := by
    unfold kernel realSynthesis synthesis; congr 1
    rw [← (actEquiv (A := ℤ) g).toEquiv.tsum_eq (fun k => m k * UnitAddTorus.mFourier k (act g z))]
    exact tsum_congr fun k => by
      change m (act g k) * UnitAddTorus.mFourier (act g k) (act g z) = _; rw [he, mFourier_act]
  ext x i
  have hkt : push g⁻¹ (kernelTest m x i) =
      ((g.ε i : ℤ) : ℝ) • kernelTest m (act g⁻¹ x) (g.perm i) := funext fun y => by
    have hr := rotate_single g⁻¹ (g.perm i)
    simp only [perm_inv, ε_inv, Equiv.symm_apply_apply] at hr
    have hk : kernel m (x - act g y) = kernel m (act g⁻¹ x - y) := by
      rw [← hker (act g⁻¹ x - y), act_sub, act_act_inv]
    rw [push, inv_inv, kernelTest, map_smul, hr, hk, smul_comm]; rfl
  have hp : pushTest g⁻¹ (projectTest (kernelTest m x i) (hm.smooth_kernelTest x i)) =
      ((g.ε i : ℤ) : ℝ) • projectTest (kernelTest m (act g⁻¹ x) (g.perm i))
        (hm.smooth_kernelTest _ _) := Subtype.ext <| by
    change push g⁻¹ (leray (kernelTest m x i)) =
      ((g.ε i : ℤ) : ℝ) • leray (kernelTest m (act g⁻¹ x) (g.perm i))
    rw [← leray_push (hm.smooth_kernelTest _ _), hkt, leray_smul (hm.smooth_kernelTest _ _)]
  rw [hm.residual_apply, pushResidual_apply, hp, map_smul, push, rotate_apply, smul_eq_mul]; rfl

theorem EquivariantResidual.band (h : EquivariantResidual G) (hd : 0 < d) (hD : 0 < D) :
    Equivariant (residualBand hd hD G) := by
  rw [equivariant_iff_push]; intro g
  have hm := finite_bandSymbol (div_pos hd hD)
  have hr := (hm.residual_push g (bandSymbol_act _ g) G).symm.trans (by rw [h g])
  funext x
  have hx := congrFun hr x
  simp only [residualBand, FiniteSymbol.physicalResidual, push, Pi.smul_apply, map_smul] at hx ⊢
  rw [hx]

end

/-!
## Tensor Translation

L¹ translation modulus and first moment on the unit torus. Applying the
fundamental theorem of calculus pointwise to Banach-space-valued maps and
integrating via translation invariance, tensors use the Frobenius norm and
gradients use the Euclidean norm of third-order tensors.
-/

section

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : Torus → E} {g K : Torus → ℝ} {F : TensorField} {D : ℝ}

theorem integral_torus_shift_le (hs : ContDiff ℝ 1 (f ∘ wrap)) (hg : Continuous g)
    (hb : ∀ x, ‖fderiv ℝ (f ∘ wrap) x‖ ≤ g (wrap x)) (a : Torus) :
    (∫ x, ‖f (x - a) - f x‖ ∂dx) ≤ flatDist a 0 * ∫ x, g x ∂dx := by
  have hshift (x : Torus) :
      ‖f (x - a) - f x‖ ≤ (∫ t in Ioc (0 : ℝ) 1, g (x - wrap (t • rep a))) * flatDist a 0 := by
    let p (t : ℝ) := rep x - t • rep a
    let q (t : ℝ) := fderiv ℝ (f ∘ wrap) (p t) (-rep a)
    have hq : Continuous q :=
      ((hs.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply continuous_const
    have hd (t : ℝ) : HasDerivAt ((f ∘ wrap) ∘ p) (q t) t :=
      (hs.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t <|
        ((hasDerivAt_const t (rep x)).sub ((hasDerivAt_id' t).smul_const (rep a))).congr_deriv (by simp)
    have he : (∫ t in Ioc (0 : ℝ) 1, q t) = f (x - a) - f x := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hq.intervalIntegrable _ _)]
      simp [p, wrap_sub, wrap_rep]
    rw [← he, ← integral_mul_const]
    refine (norm_integral_le_integral_norm q).trans <| integral_mono
      (hq.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (((hg.comp (continuous_const.sub (wrap_continuous.comp (continuous_id.smul continuous_const)))).mul
        continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self) fun t => ?_
    calc ‖q t‖ ≤ ‖fderiv ℝ (f ∘ wrap) (p t)‖ * ‖-rep a‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ g (wrap (p t)) * ‖-rep a‖ := by gcongr; exact hb _
      _ = g (x - wrap (t • rep a)) * flatDist a 0 := by simp [p, wrap_sub, wrap_rep, rep_norm]
  let G : C(Torus, ℝ) := ⟨g, hg⟩
  have hi : Integrable (fun z : Torus × ℝ => g (z.1 - wrap (z.2 • rep a)))
      (dx.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    (integrable_const ‖G‖).mono'
      (hg.comp (continuous_fst.sub (wrap_continuous.comp (continuous_snd.smul continuous_const)))).aestronglyMeasurable
      (ae_of_all _ fun _ => G.norm_coe_le_norm _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hi.integral_prod_left.mul_const _) (ae_of_all _ hshift)).trans_eq ?_
  rw [integral_mul_const, integral_integral_swap hi]
  simp_rw [integral_sub_right_eq_self g]; simp [mul_comm]

private theorem integral_torus_convolution_sub_le (hK : Continuous K) (hf : Continuous f)
    {B : ℝ} (hb : ∀ a, (∫ x, ‖f (x - a) - f x‖ ∂dx) ≤ flatDist a 0 * B) :
    (∫ x, ‖(∫ y, K (x - y) • f y ∂dx) - (∫ y, K y ∂dx) • f x‖ ∂dx) ≤
      (∫ y, |K y| * flatDist y 0 ∂dx) * B := by
  have hsub (x : Torus) :
      (∫ y, K (x - y) • f y ∂dx) - (∫ y, K y ∂dx) • f x = ∫ y, K y • (f (x - y) - f x) ∂dx := by
    rw [← integral_reflect (fun y => K (x - y) • f y) x, ← integral_smul_const]
    simp_rw [sub_sub_cancel, smul_sub]
    exact (integral_sub (f := fun y => K y • f (x - y)) (g := fun y => K y • f x)
      (compact_integrable (hK.smul (hf.comp (continuous_const.sub continuous_id))))
      (compact_integrable (hK.smul continuous_const))).symm
  have hi : Integrable (fun z : Torus × Torus => K z.2 • (f (z.1 - z.2) - f z.1)) (dx.prod dx) :=
    compact_integrable <| (hK.comp continuous_snd).smul
      ((hf.comp (continuous_fst.sub continuous_snd)).sub (hf.comp continuous_fst))
  simp_rw [hsub]
  refine (integral_mono hi.integral_prod_left.norm hi.norm.integral_prod_left
    fun _ => norm_integral_le_integral_norm _).trans ?_
  rw [integral_integral_swap hi.norm, ← integral_mul_const]
  refine integral_mono hi.norm.integral_prod_right
    (compact_integrable ((hK.abs.mul (continuous_flatDist 0)).mul continuous_const)) fun y => by
      simp only [norm_smul, Real.norm_eq_abs, integral_const_mul, mul_assoc]; gcongr; exact hb y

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

private theorem integral_tensor_shift_le (hD : 0 < D) (hF : SmoothTensor F) (a : Torus) :
    (∫ x, ‖tensorValue F (x - a) - tensorValue F x‖ ∂dx) ≤
      flatDist a 0 * (D * ∫ x, ‖tensorGradient D F x‖ ∂dx) := by
  have hwrap : ContDiff ℝ ∞ (tensorValue F ∘ wrap) :=
    (contDiff_piLp 2).mpr fun l => (hF.column l).contDiff_wrap
  rw [← integral_const_mul]
  refine integral_torus_shift_le (hwrap.of_le (by simp))
    (continuous_const.mul (continuous_tensorGradient hF D).norm) (fun x => ?_) a
  refine (opNorm_le_axis_values _).trans_eq ?_
  have he : (WithLp.toLp 2 (fun j => fderiv ℝ (tensorValue F ∘ wrap) x (Hill.axis j)) :
      TensorGradientSpace) = D • tensorGradient D F (wrap x) := PiLp.ext fun j => by
    have hax : fderiv ℝ (tensorValue F ∘ wrap) x (Hill.axis j) =
        tensorValue (partialsTensor [j] F) (wrap x) := PiLp.ext fun l => by
      let P : StressSpace →L[ℝ] Vec := PiLp.proj 2 _ l
      have h := (P.hasFDerivAt.comp x ((hwrap.differentiable (by simp)) x).hasFDerivAt).fderiv
      exact (congrArg (fun T : Vec →L[ℝ] Vec => T (Hill.axis j)) h.symm).trans
        (fderiv_wrap_axis (hF.column l) x j)
    simp only [hax, PiLp.smul_apply, tensorGradient, physicalTensorPartial,
      List.length_singleton, pow_one]
    exact (smul_inv_smul₀ hD.ne' (tensorValue (partialsTensor [j] F) (wrap x))).symm
  rw [he, norm_smul, Real.norm_of_nonneg hD.le]; rfl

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
    compact_integrable (continuous_tensorValue (smooth_physicalTensorPartial hF D [j])).norm
  simp only [tensorMass, tensorGradientMass]
  rw [← integral_finsetSum _ fun j _ => hi j]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ fun j _ => hi j) (ae_of_all _ fun x => le_of_sq_le_sq ?_ (by positivity))
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _

end

/-!
## Tensor Multiplier

Matrix multipliers for finite and radial frequency bands. Convolution is
performed while preserving the Frobenius norm of each matrix before taking
physical total mass; gradients are likewise convolved as a whole, avoiding the
dimensional loss from componentwise absolute values.
-/

section

variable {m : (Axis → ℤ) → ℂ} {F H : TensorField} {D d : ℝ}

@[expose] def tensorMultiplier (m : (Axis → ℤ) → ℂ) (F : TensorField) : TensorField :=
  fun i j => scalarMultiplier m (F i j)

theorem FiniteSymbol.smooth_tensor (hm : FiniteSymbol m) (F : TensorField) :
    SmoothTensor (tensorMultiplier m F) := fun _ _ => hm.smooth_scalar _

theorem FiniteSymbol.tensor_eq_integral (hm : FiniteSymbol m)
    (hF : Integrable (tensorValue F) dx) (x : Torus) :
    tensorValue (tensorMultiplier m F) x = ∫ y, kernel m (x-y) • tensorValue F y ∂dx :=
  piLp_convolution_eq hm.smooth_kernel.continuous hF
    (fun j => hm.vector_eq_integral (integrable_column hF j)) x

private theorem FiniteSymbol.tensorMass_sub_le (hm : FiniteSymbol m) (hD : 0 < D)
    (hF : SmoothTensor F) {M : ℝ} (hM : (∫ y, |kernel m y| * flatDist y 0 ∂dx) * D ≤ M) :
    tensorMass (boxVolume D⁻¹) (tensorMultiplier m F - (∫ y, kernel m y ∂dx) • F) ≤
      M * tensorGradientMass D F := by
  rw [tensorMass_box hD, tensorGradientMass_box hD]
  have hconv : tensorMass dx (tensorMultiplier m F - (∫ y, kernel m y ∂dx) • F) ≤
      (∫ y, |kernel m y| * flatDist y 0 ∂dx) * (D * ∫ x, ‖tensorGradient D F x‖ ∂dx) := by
    change (∫ x, ‖tensorValue (tensorMultiplier m F) x -
      (∫ y, kernel m y ∂dx) • tensorValue F x‖ ∂dx) ≤ _
    simp_rw [hm.tensor_eq_integral (compact_integrable (continuous_tensorValue hF))]
    exact integral_torus_convolution_sub_le hm.smooth_kernel.continuous
      (continuous_tensorValue hF) (integral_tensor_shift_le hD hF)
  calc D ^ 3 * tensorMass dx (tensorMultiplier m F - (∫ y, kernel m y ∂dx) • F)
      ≤ D ^ 3 * ((∫ y, |kernel m y| * flatDist y 0 ∂dx) * (D * ∫ x, ‖tensorGradient D F x‖ ∂dx)) := by gcongr
    _ = (∫ y, |kernel m y| * flatDist y 0 ∂dx) * D * (D ^ 3 * ∫ x, ‖tensorGradient D F x‖ ∂dx) := by ring
    _ ≤ M * (D ^ 3 * ∫ x, ‖tensorGradient D F x‖ ∂dx) := by gcongr

theorem tensorGradient_sub (hF : SmoothTensor F) (hH : SmoothTensor H) (D : ℝ) (x : Torus) :
    tensorGradient D (F-H) x = tensorGradient D F x - tensorGradient D H x := by
  ext j i l
  change (D^1)⁻¹ * partialX j (fun y => F l i y - H l i y) x =
    (D^1)⁻¹ * partialX j (F l i) x - (D^1)⁻¹ * partialX j (H l i) x
  rw [partialX_sub (hF l i) (hH l i), mul_sub]

@[expose] def bandMoment : ℝ := 2 * π * ∫ y, ‖y‖ * ‖𝓕⁻ bandProfile y‖

/-!
## Position Bands

Initial position frequency bands of Section 5, using only d₀ and its successive
halvings. The leading term includes the constant mode, so the finite sum is
precisely a mean-preserving low-pass filter; for arbitrary smooth inputs, both
mass and gradient totals are bounded separately before substituting a uniform bound.
-/

variable {D d₀ ρ : ℝ} {F : TensorField} {N : ℕ}

theorem wavelength_strictAnti (hD : 0 < D) : StrictAnti (wavelength D) :=
  strictAnti_nat_of_succ_lt fun n => by rw [wavelength_succ]; exact half_lt_self (wavelength_pos hD n)

theorem position_depth (hD : 1 ≤ D) (hN : wavelength D N ≤ 1) :
    ∃ k ≤ N, 1 ≤ wavelength D k ∧ wavelength D k < 2 ∧
      wavelength (wavelength D k) (N-k) = wavelength D N ∧
      ∀ j, (1 ≤ wavelength D j ∧ wavelength D j < 2) ↔ j = k := by
  obtain ⟨k, hl, hu⟩ := exists_nat_pow_near hD (one_lt_two : (1 : ℝ) < 2)
  have hm := wavelength_strictAnti (zero_lt_one.trans_le hD)
  have h₀ : 1 ≤ wavelength D k := (one_le_div (by positivity)).mpr hl
  have h₁ : wavelength D k < 2 := by
    rw [wavelength, div_lt_iff₀ (by positivity)]; simpa only [pow_succ'] using hu
  have hk := hm.le_iff_ge.mp (hN.trans h₀)
  refine ⟨k, hk, h₀, h₁, ?_, fun j => ⟨fun ⟨hj, hj'⟩ => ?_, fun he => he ▸ ⟨h₀, h₁⟩⟩⟩
  · rw [wavelength, wavelength, wavelength, div_div, ← pow_add, Nat.add_sub_of_le hk]
  · rcases lt_trichotomy j k with hjk | rfl | hkj
    · have h := hm.antitone (show j + 1 ≤ k from hjk); rw [wavelength_succ] at h; linarith
    · rfl
    · have h := hm.antitone (show k + 1 ≤ j from hkj); rw [wavelength_succ] at h; linarith

@[expose] def positionSymbol (D d₀ : ℝ) (j : ℕ) : (Axis → ℤ) → ℂ :=
  if j = 0 then lowSymbol (d₀/D) else bandSymbol (wavelength d₀ j / D)
@[expose] def positionBand (D d₀ : ℝ) (j : ℕ) (F : TensorField) : TensorField :=
  tensorMultiplier (positionSymbol D d₀ j) F

theorem positionSymbol_zero (D d₀ : ℝ) :
    positionSymbol D d₀ 0 = lowSymbol (d₀/D) := ite_eq_left rfl
theorem positionSymbol_succ (D d₀ : ℝ) (j : ℕ) :
    positionSymbol D d₀ (j+1) = bandSymbol (wavelength d₀ (j+1) / D) := ite_eq_right (Nat.succ_ne_zero _)

theorem finite_positionSymbol (hD : 0 < D) (h₀ : 0 < d₀) (j : ℕ) :
    FiniteSymbol (positionSymbol D d₀ j) := by
  cases j with
  | zero => rw [positionSymbol_zero]; exact finite_lowSymbol (div_pos h₀ hD)
  | succ j => rw [positionSymbol_succ]; exact finite_bandSymbol (div_pos (wavelength_pos h₀ _) hD)

theorem positionBand_mem (hD : 0 < D) (h₀ : 0 < d₀) (j : ℕ) (F : TensorField) (i l : Axis) :
    positionBand D d₀ j F i l ∈ Scheme.band (Scheme.freqBall (wavelength d₀ j / D) 2) := by
  refine (Scheme.mem_freq_band (div_pos (wavelength_pos h₀ j) hD)).mpr
    ⟨(finite_positionSymbol hD h₀ j).smooth_scalar _, fun k hk => ?_⟩
  have hz : positionSymbol D d₀ j k = 0 := by
    cases j with
    | zero => rw [positionSymbol_zero, lowSymbol_eq_zero_iff]; simpa [wavelength] using hk.le
    | succ j =>
      by_contra hne; rw [positionSymbol_succ] at hne
      exact hk.not_gt ((bandSymbol_ne_zero_iff _ _).mp hne).2
  rw [Scheme.coeff, positionBand, tensorMultiplier, (finite_positionSymbol hD h₀ j).coeff_scalar, hz, zero_mul]

theorem positionBand_symmetric (D d₀ : ℝ) (j : ℕ) (h : ∀ x i l, F i l x = F l i x)
    (x : Torus) (i l : Axis) :
    positionBand D d₀ j F i l x = positionBand D d₀ j F l i x := by
  rw [positionBand, tensorMultiplier, tensorMultiplier, funext (fun y => h y i l)]
theorem positionBand_smooth (hD : 0 < D) (h₀ : 0 < d₀) (j : ℕ) (F : TensorField) :
    SmoothTensor (positionBand D d₀ j F) := (finite_positionSymbol hD h₀ j).smooth_tensor _

theorem positionBand_mass (hD : 0 < D) (h₀ : 1 ≤ d₀) (h₂ : d₀ < 2) (hF : SmoothTensor F)
    (hM : tensorMass (boxVolume D⁻¹) F ≤ ρ) (hG : tensorGradientMass D F ≤ ρ) (j : ℕ) :
    tensorMass (boxVolume D⁻¹) (positionBand D d₀ j F) ≤
      max lowMass bandMoment * ρ * min (wavelength d₀ j) 1 := by
  have hp := zero_lt_one.trans_le h₀
  have hmax : 0 ≤ max lowMass bandMoment := lowMass_pos.le.trans (le_max_left _ _)
  cases j with
  | zero =>
    have hm := finite_lowSymbol (div_pos hp hD)
    have hi := compact_integrable (μ := dx) (continuous_tensorValue hF)
    have hnn := tensorMass_nonneg (boxVolume D⁻¹) F
    rw [positionBand, positionSymbol_zero]
    simp only [wavelength, pow_zero, div_one, min_eq_right h₀, mul_one]
    calc tensorMass (boxVolume D⁻¹) (tensorMultiplier (lowSymbol (d₀ / D)) F)
        ≤ (∫ y, |kernel (lowSymbol (d₀ / D)) y| ∂dx) * tensorMass (boxVolume D⁻¹) F :=
          box_convolution_le hm.smooth_kernel.continuous hD hi (hm.tensor_eq_integral hi)
      _ ≤ lowMass * tensorMass (boxVolume D⁻¹) F := by gcongr; exact integral_abs_low (div_pos hp hD)
      _ ≤ max lowMass bandMoment * ρ := by gcongr; exact le_max_left _ _
  | succ j =>
    set d := wavelength d₀ (j + 1)
    have hd : 0 < d := wavelength_pos hp (j + 1)
    have hgnn := tensorGradientMass_nonneg D F
    have hw : d ≤ 1 := by rw [show d = wavelength d₀ j / 2 from wavelength_succ _ _]; linarith [wavelength_le hp.le j]
    have hsub := (finite_bandSymbol (div_pos hd hD)).tensorMass_sub_le hD hF (M := bandMoment * d) <|
      (mul_le_mul_of_nonneg_right (first_moment_band (div_pos hd hD)) hD.le).trans_eq
        (by unfold bandMoment; field_simp)
    rw [integral_kernel_band (div_pos hd hD), zero_smul, sub_zero] at hsub
    rw [positionBand, positionSymbol_succ, min_eq_left hw]
    calc tensorMass (boxVolume D⁻¹) (tensorMultiplier (bandSymbol (d / D)) F)
        ≤ bandMoment * d * tensorGradientMass D F := hsub
      _ = bandMoment * tensorGradientMass D F * d := by ring
      _ ≤ max lowMass bandMoment * ρ * d := by gcongr; exact le_max_right _ _

/-! Summing the mass of fine bands incurs only the difference between the first and last wavelengths, with no factor for the number of bands. -/

/-!
## Position Residual

Action of the row divergence of a smooth tensor on projected test fields. Both
the original tensor and its row divergence are retained as representatives,
yielding the dual-norm bound for the second error term of Section 5; the minus
sign on the high-pass operator reflects that the error is low-pass minus original.
-/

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
  rw [stressResidual_entries hD hF,
    matrixIntegral_sum (F := fun i j x => F i j x * stressEntry D φ i j x) fun i j =>
      compact_integrable <| (hF i j).continuous.mul (stressEntry_smooth D φ i j).continuous]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ⟪stressTest D φ x, tensorValue F x⟫ = ∑ i, ∑ j, F i j x * stressEntry D φ i j x
  rw [PiLp.inner_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Hill.inner_sum]; exact Finset.sum_congr rfl fun i _ => by rw [stressEntry_eq, mul_comm]; rfl

theorem stressResidual_stressNorm (hD : 0 < D) (hF : SmoothTensor F) :
    stressNorm D (stressResidual D hF) ≤ ENNReal.ofReal (tensorMass (boxVolume D⁻¹) F) :=
  stressNorm_le_mass (compact_integrable (continuous_tensorValue hF)) (stressResidual_stress hD hF)
theorem stressResidual_forceNorm (D : ℝ) (hF : SmoothTensor F) :
    forceNorm (stressResidual D hF) ≤
      ENNReal.ofReal (∫ x, ‖D⁻¹ • tensorDiv F x‖ ∂boxVolume D⁻¹) :=
  forceNorm_le_mass (smooth_integrable_finite (μ := boxVolume D⁻¹) (hF.div.smul D⁻¹)) (fun _ => rfl)

private theorem stressResidual_gradient (D : ℝ) (hF : SmoothTensor F) :
    forceNorm (stressResidual D hF) ≤ ENNReal.ofReal (Real.sqrt 3 * tensorGradientMass D F) := by
  refine (stressResidual_forceNorm D hF).trans <| ENNReal.ofReal_le_ofReal ?_
  rw [tensorGradientMass, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((compact_integrable (continuous_tensorGradient hF D).norm).const_mul _) (ae_of_all _ fun x => ?_)
  dsimp only; rw [tensorDiv, Finset.sum_apply, Finset.smul_sum]
  refine (norm_sum_le _ _).trans <| le_of_sq_le_sq ?_ (by positivity)
  have hdiag (j : Axis) : ‖D⁻¹ • partialSlice j (column F j) x‖ ≤ ‖tensorGradient D F x j‖ :=
    (show D⁻¹ • partialSlice j (column F j) x = tensorGradient D F x j j by
      simp only [tensorGradient, physicalTensorPartial, List.length_singleton, pow_one]; rfl) ▸
      PiLp.norm_apply_le _ _
  calc (∑ j, ‖D⁻¹ • partialSlice j (column F j) x‖) ^ 2
      ≤ (∑ j, (1 : ℝ) * ‖tensorGradient D F x j‖) ^ 2 := by gcongr with j; simpa using hdiag j
    _ ≤ (∑ _j : Axis, (1 : ℝ) ^ 2) * ∑ j, ‖tensorGradient D F x j‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (Real.sqrt 3 * ‖tensorGradient D F x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), PiLp.norm_sq_eq_of_L2]; norm_num [Axis]

theorem stressResidual_sub (D : ℝ) (hF : SmoothTensor F) (hH : SmoothTensor H) :
    stressResidual D (hF.sub hH) = stressResidual D hF - stressResidual D hH := LinearMap.ext fun φ => by
  simp only [LinearMap.sub_apply, stressResidual_apply, tensorDiv_sub hF hH,
    Pi.sub_apply, smul_sub, inner_sub_right]
  exact integral_sub
    (integrable_inner_continuous (test_smooth φ).continuous (smooth_integrable_finite (hF.div.smul _)))
    (integrable_inner_continuous (test_smooth φ).continuous (smooth_integrable_finite (hH.div.smul _)))

private theorem stressResidual_low (hD : 0 < D) (hr : 0 < r) (hF : SmoothTensor F) :
    stressResidual D ((finite_lowSymbol hr).smooth_tensor F) =
      lowResidual hr (stressResidual D hF) := by
  have hm := finite_lowSymbol hr
  have hdiv : tensorDiv (tensorMultiplier (lowSymbol r) F) =
      vectorMultiplier (lowSymbol r) (tensorDiv F) := by
    have hi (j : Axis) := (smooth_partialSlice (hF.column j) j).integrable
    rw [← hm.vectorDensity_dx hF.div.integrable, tensorDiv, tensorDiv,
      hm.vectorDensity_sum (V := fun j => partialSlice j (column F j)) hi]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hm.vectorDensity_dx (hi j), hm.vector_partialSlice (hF.column j)]; rfl
  refine LinearMap.ext fun φ => ?_
  change stressResidual D (hm.smooth_tensor F) φ = stressResidual D hF (lowTest hr φ)
  rw [stressResidual_apply, stressResidual_apply, lowTest_eq, hdiv,
    integral_boxVolume (inv_pos.mpr hD), integral_boxVolume (inv_pos.mpr hD)]
  simp only [real_inner_smul_right, integral_const_mul, ← hm.vectorDensity_dx hF.div.integrable,
    hm.integral_inner_density hF.div.integrable (test_smooth φ),
    show reflectedSymbol (lowSymbol r) = lowSymbol r from
      funext fun k => by simp [reflectedSymbol, lowSymbol, scaledFrequency_neg, cutoff_eq]]

theorem stressResidual_sum_of_eq {ι : Type*} [Fintype ι] {V : ι → TensorField}
    (hD : 0 < D) (hV : ∀ a, SmoothTensor (V a)) (hH : SmoothTensor H)
    (he : ∑ a, V a = H) :
    (∑ a, stressResidual D (hV a)) = stressResidual D hH := LinearMap.ext fun φ => by
  rw [LinearMap.sum_apply, stressResidual_entries hD hH]
  simp_rw [stressResidual_entries hD]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => (Finset.sum_comm.trans <| Finset.sum_congr rfl fun j _ => ?_)
  simp only [← he, Finset.sum_apply, Finset.sum_mul]
  exact (integral_finsetSum _ fun a _ => compact_integrable <|
    (hV a i j).continuous.mul (stressEntry_smooth D φ i j).continuous).symm

theorem positionBand_residual_sum (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F) (n : ℕ) :
    (∑ j : Fin (n+1), stressResidual D (positionBand_smooth hD h₀ j.val F)) =
      lowResidual (div_pos (wavelength_pos h₀ n) hD) (stressResidual D hF) := by
  have hsym (k : Axis → ℤ) :
      (∑ j : Fin (n + 1), positionSymbol D d₀ j.val k) = lowSymbol (wavelength d₀ n / D) k := by
    rw [Fin.sum_univ_eq_sum_range (fun j => positionSymbol D d₀ j k)]
    induction n with
    | zero => simp [positionSymbol_zero, wavelength]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, positionSymbol_succ, bandSymbol,
        show 2 * (wavelength d₀ (n + 1) / D) = wavelength d₀ n / D by rw [wavelength_succ]; ring,
        add_sub_cancel]
  have hsum : (∑ j : Fin (n + 1), positionBand D d₀ j.val F) =
      tensorMultiplier (lowSymbol (wavelength d₀ n / D)) F := funext fun i => funext fun l => funext fun x => by
    rw [← funext hsym, tensorMultiplier, scalarMultiplier_sum _
      (a := fun j : Fin (n + 1) => positionSymbol D d₀ j.val)
      (fun j _ => finite_positionSymbol hD h₀ j.val)]
    simp [positionBand, tensorMultiplier]
  rw [← stressResidual_low hD _ hF]
  exact stressResidual_sum_of_eq hD (fun j : Fin (n + 1) => positionBand_smooth hD h₀ j.val F) _ hsum

theorem positionBand_residual_bounds (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F) (n : ℕ) :
    let G := (∑ j : Fin (n+1), stressResidual D (positionBand_smooth hD h₀ j.val F)) -
      stressResidual D hF
    forceNorm G ≤ ENNReal.ofReal (Real.sqrt 3 * (1 + lowMass) * tensorGradientMass D F) ∧
    stressNorm D G ≤ ENNReal.ofReal (lowMoment * wavelength d₀ n * tensorGradientMass D F) := by
  have hr : 0 < wavelength d₀ n / D := div_pos (wavelength_pos h₀ n) hD
  set r := wavelength d₀ n / D
  have hm := finite_lowSymbol hr
  have he := (hm.smooth_tensor F).sub hF
  dsimp only
  rw [positionBand_residual_sum hD h₀ hF, ← stressResidual_low hD _ hF, ← stressResidual_sub]
  refine ⟨(stressResidual_gradient D he).trans <| ENNReal.ofReal_le_ofReal ?_, ?_⟩
  · rw [mul_assoc]
    have hgrad : tensorGradientMass D (tensorMultiplier (lowSymbol r) F) ≤
        (∫ y, |kernel (lowSymbol r) y| ∂dx) * tensorGradientMass D F :=
      box_convolution_le hm.smooth_kernel.continuous hD (compact_integrable (continuous_tensorGradient hF D)) <|
        piLp_convolution_eq (f := tensorGradient D (tensorMultiplier (lowSymbol r) F))
          (g := tensorGradient D F) hm.smooth_kernel.continuous
          (compact_integrable (continuous_tensorGradient hF D)) fun j x => by
            have hcomm : physicalTensorPartial D [j] (tensorMultiplier (lowSymbol r) F) =
                tensorMultiplier (lowSymbol r) (physicalTensorPartial D [j] F) :=
              funext fun a => funext fun b => funext fun y => by
                change (D ^ 1)⁻¹ * partialX j (scalarMultiplier _ (F a b)) y =
                  scalarMultiplier _ (fun z => (D ^ 1)⁻¹ * partialX j (F a b) z) y
                rw [hm.scalar_const_mul, ← hm.scalar_partialX (hF a b) j]
            change tensorValue (physicalTensorPartial D [j] _) x = _
            rw [hcomm, hm.tensor_eq_integral (compact_integrable
              (continuous_tensorValue (smooth_physicalTensorPartial hF D [j])))]; rfl
    have hsub : tensorGradientMass D (tensorMultiplier (lowSymbol r) F - F) ≤
        tensorGradientMass D (tensorMultiplier (lowSymbol r) F) + tensorGradientMass D F := by
      have hi := compact_integrable (μ := boxVolume D⁻¹) (continuous_tensorGradient (hm.smooth_tensor F) D).norm
      have hj := compact_integrable (μ := boxVolume D⁻¹) (continuous_tensorGradient hF D).norm
      simp only [tensorGradientMass, tensorGradient_sub (hm.smooth_tensor F) hF]
      rw [← integral_add hi hj]
      exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.add hj) (ae_of_all _ fun _ => norm_sub_le _ _)
    have hmass : (∫ y, |kernel (lowSymbol r) y| ∂dx) ≤ lowMass := integral_abs_low hr
    have hgnn := tensorGradientMass_nonneg D F
    gcongr
    calc tensorGradientMass D (tensorMultiplier (lowSymbol r) F - F)
        ≤ (∫ y, |kernel (lowSymbol r) y| ∂dx) * tensorGradientMass D F + tensorGradientMass D F := by linarith
      _ ≤ lowMass * tensorGradientMass D F + tensorGradientMass D F := by gcongr
      _ = (1 + lowMass) * tensorGradientMass D F := by ring
  · have hsub := hm.tensorMass_sub_le hD hF (M := lowMoment * wavelength d₀ n) <|
      (mul_le_mul_of_nonneg_right (first_moment_low hr) hD.le).trans_eq (by unfold lowMoment; simp only [r]; field_simp)
    rw [integral_kernel_low hr, one_smul] at hsub
    exact (stressResidual_stressNorm hD he).trans (ENNReal.ofReal_le_ofReal hsub)

end

end CriticalNS.Fourier

namespace Mathlib.Meta.Positivity

open Lean Qq CriticalNS

/-- `positivity` extension: `Fourier.lowMass > 0`. -/
@[positivity CriticalNS.Fourier.lowMass]
meta def evalFourierLowMass : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Fourier.lowMass) =>
    assertInstancesCommute; pure (.positive q(CriticalNS.Fourier.lowMass_pos))
  | _, _, _ => throwError "not Fourier.lowMass"

/-- `positivity` extension: `Fourier.lowMoment > 0`. -/
@[positivity CriticalNS.Fourier.lowMoment]
meta def evalFourierLowMoment : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Fourier.lowMoment) =>
    assertInstancesCommute; pure (.positive q(CriticalNS.Fourier.lowMoment_pos))
  | _, _, _ => throwError "not Fourier.lowMoment"

end Mathlib.Meta.Positivity
