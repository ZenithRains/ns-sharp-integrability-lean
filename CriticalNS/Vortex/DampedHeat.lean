module

public import Mathlib.Tactic.Positivity.Core
public import CriticalNS.Foundation.HeatSobolev
public import CriticalNS.Scales.Exponents
public import CriticalNS.Transport.AnnularHeat
public import CriticalNS.Transport.DampedJets
public import CriticalNS.Transport.DampedTorus
public import CriticalNS.Vortex.TransportCommutator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prior Frequency Bands, Fine-Scale Damped Splits, and Damped Heat Operator Norms

Monograph chapter `CriticalNS.Vortex.DampedHeat` consolidating 9 topological layer sections.
-/

public section
noncomputable section

section Shard_PriorBands

/-!
Dyadic frequency-band estimates for the old velocity in Section 3, where L is
the physical period and r is the physical wavelength. The physical L¹ norm of
the input Δ is L times its integral over the unit torus, retaining exact
kernel moments and band radii at all orders.
-/

namespace CriticalNS.Fourier
open MeasureTheory
open scoped Real

variable {m : (Axis → ℤ) → ℂ} {L r B : ℝ} {v : Slice}

private theorem sliceCoeff_laplacian (hv : SmoothSlice v) (k : Axis → ℤ) :
    sliceCoeff (laplacianSlice v) k = -(frequencySquare k : ℂ) • sliceCoeff v k := by
  funext i
  simp only [sliceCoeff, laplacianSlice_apply, Pi.smul_apply, smul_eq_mul]
  exact mFourierCoeff_laplacianX (hv i) k

private theorem FiniteSymbol.vector_laplacian (hm : FiniteSymbol m) (hv : SmoothSlice v) :
    vectorMultiplier m (laplacianSlice v) = laplacianSlice (vectorMultiplier m v) := by
  refine smoothSlice_ext_of_coeff (hm.smooth_vector _) (smooth_laplacianSlice (hm.smooth_vector v)) ?_
  intro k
  rw [hm.coeff_vector, sliceCoeff_laplacian hv, sliceCoeff_laplacian (hm.smooth_vector v),
    hm.coeff_vector, smul_comm]

private theorem FiniteSymbol.via_laplacian (hm : FiniteSymbol m) (hz : m 0 = 0) (hv : SmoothSlice v) :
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

private theorem green_band_kernel_LInf (hr : 0 < r) (js : List Axis) (x : Torus) :
    |kernel (derivsSymbol js (greenSymbol (bandSymbol r))) x| ≤
      (3/(π*r))^3 * (r^2 / r^js.length * 2^(js.length - 2 + (2 - js.length))) := by
  have h := annularSupport_bandProfile
  have hm := (finite_bandSymbol hr).green
  simpa only [heatSymbol_zero, hm.partialXs_kernel, zero_div, neg_zero, Real.exp_zero, mul_one,
    one_mul, abs_of_nonneg (sq_nonneg r)] using
    hm.abs_partial_heat h.green hr (le_refl (0:ℝ)) (greenSymbol_eq hr (bandSymbol_sample r)) js
      (h.derivs_green_bound norm_bandProfile_le js) x

private theorem priorBand_partials_L1 (hr : 0 < r) (hL : 0 < L) (hv : SmoothSlice v) (js : List Axis) :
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

private theorem priorBand_partials_LInf (hr : 0 < r) (hL : 0 < L) (hv : SmoothSlice v)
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

private theorem priorBand_L1 (hr : 0 < r) (hL : 0 < L) (hv : SmoothSlice v)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) :
    L^3 * (∫ x, ‖vectorMultiplier (bandSymbol (r/L)) v x‖ ∂dx) ≤
      kernelMoment (greenProfile bandProfile) 0 * Real.sqrt B * r^2 := by
  have h := priorBand_partials_L1 hr hL hv []
  simp only [List.length_nil, pow_zero, inv_one, one_smul, partialsSlice_nil, derivsProfile,
    div_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hΔ (kernelMoment_nonneg _ _)) (sq_nonneg _))

private theorem priorBand_LInf (hr : 0 < r) (hL : 0 < L) (hv : SmoothSlice v)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) (x : Torus) :
    ‖vectorMultiplier (bandSymbol (r/L)) v x‖ ≤ (4*(3/π)^3) * Real.sqrt B / r := by
  have h := priorBand_partials_LInf hr hL hv [] x
  norm_num [partialsSlice_nil] at h
  exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ (by positivity)) hr.le)

end CriticalNS.Fourier

end Shard_PriorBands

section Shard_DampedSplit

/-!
# Intermediate and Far Ranges of the Envelope

The low-frequency drift uses all bands of physical wavelength at least r₀. The
intermediate range [r₀, r₁) is estimated in physical L¹ and the far range
[r₁, ∞) pointwise, with costs depending only on the fixed kernel mass and two
geometric constants.
-/

namespace CriticalNS.Damped

open Chart CriticalNS.Fourier Set MeasureTheory

variable {L r r₀ r₁ c R A D t : ℝ} {p : ℕ} {W : Vec → ℝ} {v : Velocity}
  {J : Finset ℕ}

/-! Actual envelope on the unit torus, with wavelengths indexed by integers. -/
@[expose] def sumEnvelope (W : Vec → ℝ) (L : ℝ) (J : Finset ℕ) (v : Velocity) (t : ℝ)
    (x : Torus) : ℝ :=
  ∑ i ∈ J, physicalEnvelope W L (wavelength L i) v t x

private theorem totalEnvelope_apply (W : Vec → ℝ) (L : ℝ) (J : Finset ℕ) (v : Velocity)
    (t : ℝ) (x : Vec) :
    totalEnvelope W L J (wavelength L) v t x = sumEnvelope W L J v t (wrap x) :=
  bandEnvelope_apply _ _ _ _

private theorem split_sumEnvelope (W : Vec → ℝ) (L : ℝ) (h₀ : 0 < r₀) (h₁ : r₀ ≤ r₁)
    (v : Velocity) (t : ℝ) :
    sumEnvelope W L (retained L r₀) v t =
      sumEnvelope W L (middle L r₀ r₁) v t + sumEnvelope W L (retained L r₁) v t := by
  funext x
  exact split_retained L h₀ h₁ (fun i => physicalEnvelope W L (wavelength L i) v t x)

namespace EuclideanEnvelope

theorem mass_nonneg (hw : EuclideanEnvelope W p c R) : 0 ≤ ∫ z, W z :=
  integral_nonneg hw.nonneg

private theorem sumEnvelope_nonneg (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (J : Finset ℕ)
    (v : Velocity) (t : ℝ) (x : Torus) : 0 ≤ sumEnvelope W L J v t x :=
  Finset.sum_nonneg fun i _ => hw.band_nonneg hL (wavelength_pos hL i) v t x

private theorem sumEnvelope_smooth (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (J : Finset ℕ)
    (v : Velocity) (t : ℝ) : SmoothScalar (sumEnvelope W L J v t) :=
  ContDiff.sum fun i _ =>
    envelope_smooth (hw.finite (div_pos (wavelength_pos hL i) hL)) _ _

private theorem sumEnvelope_integrable (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (J : Finset ℕ)
    (v : Velocity) (t : ℝ) : Integrable (sumEnvelope W L J v t) dx :=
  ((hw.sumEnvelope_smooth hL J v t).memLp 1).integrable le_rfl

private theorem band_mass_le (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (hr : 0 < r)
    (hv : L ^ 3 * (∫ y, ‖velocityBand L r v t y‖ ∂dx) ≤ A * r ^ 2) :
    L ^ 3 * (∫ x, physicalEnvelope W L r v t x ∂dx) ≤ (∫ z, W z) * A * r := by
  rw [hw.mass hL hr]
  calc
    _ = (∫ z, W z) * (r⁻¹ * (L ^ 3 * ∫ y, ‖velocityBand L r v t y‖ ∂dx)) := by ring
    _ ≤ (∫ z, W z) * (r⁻¹ * (A * r ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (inv_pos.mpr hr).le) hw.mass_nonneg
    _ = _ := by field_simp

private theorem band_sup_le (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (hr : 0 < r)
    (hv : ∀ᵐ y ∂dx, ‖velocityBand L r v t y‖ ≤ D / r) (x : Torus) :
    physicalEnvelope W L r v t x ≤ (∫ z, W z) * D * (r ^ 2)⁻¹ := by
  exact ((le_abs_self _).trans (hw.sup_le hL hr hv x)).trans_eq (by field_simp)

private theorem middle_mass_le (hw : EuclideanEnvelope W p c R)
    (hL : 0 < L) (h₀ : 0 < r₀) (h₁ : 0 ≤ r₁) (hA : 0 ≤ A)
    (hv : ∀ i ∈ middle L r₀ r₁,
      L ^ 3 * (∫ y, ‖velocityBand L (wavelength L i) v t y‖ ∂dx) ≤ A * (wavelength L i) ^ 2) :
    L ^ 3 * (∫ x, sumEnvelope W L (middle L r₀ r₁) v t x ∂dx) ≤
      2 * (∫ z, W z) * A * r₁ := by
  have hi (i : ℕ) (_ : i ∈ middle L r₀ r₁) :
      Integrable (physicalEnvelope W L (wavelength L i) v t) dx :=
    ((envelope_smooth (hw.finite (div_pos (wavelength_pos hL i) hL)) _ _).memLp 1).integrable le_rfl
  unfold sumEnvelope
  rw [integral_finsetSum _ hi, Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i hi => hw.band_mass_le hL (wavelength_pos hL i)
    (hv i hi))).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_middle hL h₀ h₁)
    (mul_nonneg hw.mass_nonneg hA)).trans_eq (by ring)

private theorem retained_sup_le (hw : EuclideanEnvelope W p c R)
    (hL : 0 < L) (hr : 0 < r) (hD : 0 ≤ D)
    (hv : ∀ i ∈ retained L r, ∀ᵐ y ∂dx,
      ‖velocityBand L (wavelength L i) v t y‖ ≤ D / wavelength L i) (x : Torus) :
    sumEnvelope W L (retained L r) v t x ≤ 4/3 * (∫ z, W z) * D * (r ^ 2)⁻¹ := by
  refine (Finset.sum_le_sum (fun i hi => hw.band_sup_le hL (wavelength_pos hL i)
    (hv i hi) x)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_retained_inv_sq hL hr)
    (mul_nonneg hw.mass_nonneg hD)).trans_eq (by ring)

end EuclideanEnvelope

open CriticalNS.Scheme
open scoped Real

/-- Intermediate-range mass constant for the fixed kernel. -/
@[expose] def midConstant : ℝ :=
  2 * (∫ z, positiveKernel z) * kernelMoment (greenProfile bandProfile) 0

/-- Far-range pointwise constant for the fixed kernel. -/
@[expose] def farConstant : ℝ :=
  4/3 * (∫ z, positiveKernel z) * (4 * (3/π)^3)

theorem midConstant_nonneg : 0 ≤ midConstant :=
  mul_nonneg (mul_nonneg (by norm_num) actual_kernel.mass_nonneg) (kernelMoment_nonneg _ _)

theorem farConstant_nonneg : 0 ≤ farConstant :=
  mul_nonneg (mul_nonneg (by norm_num) actual_kernel.mass_nonneg) (by positivity)

@[expose] def majorant (L r : ℝ) (v : Velocity) (t : ℝ) : Torus → ℝ :=
  sumEnvelope positiveKernel L (retained L r) v t

theorem majorant_wrap (L r : ℝ) (v : Velocity) (t : ℝ) (x : Vec) :
    majorant L r v t (wrap x) =
      totalEnvelope positiveKernel L (retained L r) (wavelength L) v t x :=
  (totalEnvelope_apply _ _ _ _ _ _).symm

theorem majorant_nonneg (hL : 0 < L) (r : ℝ) (v : Velocity) (t : ℝ) (x : Torus) :
    0 ≤ majorant L r v t x :=
  actual_kernel.sumEnvelope_nonneg hL _ v t x

theorem majorant_smooth (hL : 0 < L) (r : ℝ) (v : Velocity) (t : ℝ) :
    SmoothScalar (majorant L r v t) :=
  actual_kernel.sumEnvelope_smooth hL _ v t

variable {B : ℝ}

private theorem middle_bound (hL : 0 < L) (h₀ : 0 < r₀) (h₁ : 0 ≤ r₁)
    (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B) :
    L ^ 3 * (∫ x, sumEnvelope positiveKernel L (middle L r₀ r₁) v t x ∂dx) ≤
      midConstant * Real.sqrt B * r₁ := by
  refine (actual_kernel.middle_mass_le hL h₀ h₁
    (mul_nonneg (kernelMoment_nonneg _ _) (Real.sqrt_nonneg B))
    (v := v) (t := t) (fun i _ => priorBand_L1 (wavelength_pos hL i) hL hv hΔ)).trans_eq ?_
  unfold midConstant
  ring

/-- Setting r = r₁ gives the far-range bound, while r = r₀ gives the pointwise bound for the full envelope. -/
private theorem majorant_bound (hL : 0 < L) (hr : 0 < r)
    (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B) (x : Torus) :
    majorant L r v t x ≤ farConstant * Real.sqrt B * (r ^ 2)⁻¹ := by
  refine (actual_kernel.retained_sup_le hL hr
    (D := 4 * (3/π)^3 * Real.sqrt B) (v := v) (t := t) (by positivity)
    (fun i _ => .of_forall (priorBand_LInf (wavelength_pos hL i) hL hv hΔ)) x).trans_eq ?_
  unfold farConstant
  ring

end CriticalNS.Damped

end Shard_DampedSplit

section Shard_DampedFine

/-!
# Coarse–Fine Drift Decomposition

For mean-zero smooth inputs, the full dyadic sum and its derivatives of all
orders converge in L¹ by low-pass reproduction. Consequently, only finite sums
over short-wavelength bands are needed, without assuming pointwise convergence
of the infinite band expansion.
-/

namespace CriticalNS.Damped

open Chart CriticalNS.Fourier Set MeasureTheory Filter
open scoped Real Topology

variable {L r B : ℝ} {v : Slice}

@[expose] def priorBand (L : ℝ) (i : ℕ) (v : Slice) : Slice :=
  vectorMultiplier (bandSymbol (wavelength L i / L)) v

@[expose] def coarseVelocity (L r : ℝ) (v : Slice) : Slice :=
  ∑ i ∈ retained L r, priorBand L i v

@[expose] def fineVelocity (L r : ℝ) (v : Slice) : Slice := v - coarseVelocity L r v

@[expose] def physicalPartial (L : ℝ) (l : List Axis) (v : Slice) : Slice :=
  (L ^ l.length)⁻¹ • partialsSlice l v

theorem coarseDrift_apply (L r : ℝ) (V : Velocity) (t : ℝ) (x : Vec) :
    coarseDrift L (retained L r) (wavelength L) V t x =
      L⁻¹ • coarseVelocity L r (V t) (wrap x) := by
  simp only [coarseDrift, bandDrift, drift, velocityBand, coarseVelocity, priorBand,
    Finset.sum_apply, Finset.smul_sum]

theorem smooth_oldBand (hL : 0 < L) (i : ℕ) (v : Slice) : SmoothSlice (priorBand L i v) :=
  (finite_bandSymbol (div_pos (wavelength_pos hL i) hL)).smooth_vector v

theorem smooth_coarse (hL : 0 < L) (r : ℝ) (v : Slice) : SmoothSlice (coarseVelocity L r v) :=
  smoothSlice_sum _ (fun i _ => smooth_oldBand hL i v)

theorem smooth_fine (hL : 0 < L) (r : ℝ) (hv : SmoothSlice v) :
    SmoothSlice (fineVelocity L r v) := hv.sub (smooth_coarse hL r v)

theorem physicalPartial_sum {ι : Type} {J : Finset ι} {u : ι → Slice}
    (hu : ∀ i ∈ J, SmoothSlice (u i)) (L : ℝ) (l : List Axis) :
    physicalPartial L l (∑ i ∈ J, u i) = ∑ i ∈ J, physicalPartial L l (u i) := by
  rw [← Finset.sum_coe_sort J, ← Finset.sum_coe_sort J, physicalPartial,
    partialsSlice_sum (V := fun i : J => u i) (fun i => hu i i.property), Finset.smul_sum]
  rfl

theorem physicalPartial_sub {f g : Slice} (hf : SmoothSlice f) (hg : SmoothSlice g)
    (L : ℝ) (l : List Axis) :
    physicalPartial L l (f - g) = physicalPartial L l f - physicalPartial L l g := by
  rw [physicalPartial, partialsSlice_sub hf hg, smul_sub]
  rfl

theorem band_prefix (hL : 0 < L) (v : Slice) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), priorBand L i v =
      vectorMultiplier (lowPassSymbol ((2 : ℝ) ^ n)⁻¹) v := by
  rw [dyadicVector (r := ((2 : ℝ)^n)⁻¹) (by positivity) (n := n) (mul_inv_cancel₀ (by positivity)),
    ← Finset.sum_range_reflect (fun i => priorBand L i v)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [priorBand, wavelength, Nat.add_sub_cancel, pow_sub₀ _ (by norm_num) hin]
  congr 2
  field_simp

private theorem partials_multiplier {m : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m)
    (hv : SmoothSlice v) (l : List Axis) :
    partialsSlice l (vectorMultiplier m v) = vectorMultiplier m (partialsSlice l v) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [partialsSlice_cons, ih, ← hm.vector_partialSlice (smooth_partialsSlice hv l)]
    rfl

private theorem partials_mean_zero (hv : SmoothSlice v) (hz : (∫ x, v x ∂dx) = 0)
    (l : List Axis) : (∫ x, partialsSlice l v x ∂dx) = 0 := by
  cases l with
  | nil => exact hz
  | cons j l => exact integral_partialSlice (smooth_partialsSlice hv l) j

private theorem physicalPartial_prefix (hL : 0 < L) (hv : SmoothSlice v)
    (hz : (∫ x, v x ∂dx) = 0) (l : List Axis) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), physicalPartial L l (priorBand L i v) =
      (L ^ l.length)⁻¹ • vectorMultiplier (lowSymbol ((2 : ℝ) ^ n)⁻¹) (partialsSlice l v) := by
  have hr : 0 < ((2 : ℝ) ^ n)⁻¹ := by positivity
  rw [← physicalPartial_sum (u := fun i => priorBand L i v) (fun i _ => smooth_oldBand hL i v),
    band_prefix hL, physicalPartial, partials_multiplier (finite_lowPassSymbol hr) hv,
    vector_lowPass_of_mean_zero hr (smooth_partialsSlice hv l).integrable
      (partials_mean_zero hv hz l)]

/-! In physical L¹, higher-order derivatives of the full dyadic sum likewise converge to the original derivatives. -/
theorem physicalPartial_limit (hL : 0 < L) (hv : SmoothSlice v)
    (hz : (∫ x, v x ∂dx) = 0) (l : List Axis) :
    Tendsto (fun n => physicalL1 L
      ((∑ i ∈ Finset.range (n+1), physicalPartial L l (priorBand L i v)) -
        physicalPartial L l v)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h := tendsto_integral_norm_low_sub (smooth_partialsSlice hv l).integrable
    (fun n => by positivity) ht
  simp_rw [physicalPartial_prefix hL hv hz, physicalPartial, ← smul_sub, physicalL1,
    Pi.smul_apply, norm_smul, integral_const_mul, Pi.sub_apply]
  simpa only [mul_zero] using
    (h.const_mul ‖(L ^ l.length)⁻¹‖).const_mul (L ^ 3)

/-- Triangle inequality in physical L¹ for finite sums. -/
theorem physicalL1_sum_le {J : Finset ℕ} {f : ℕ → Slice}
    (hL : 0 < L) (hf : ∀ i ∈ J, Integrable (f i) dx) :
    physicalL1 L (∑ i ∈ J, f i) ≤ ∑ i ∈ J, physicalL1 L (f i) := by
  unfold physicalL1
  rw [← Finset.mul_sum, ← integral_finsetSum J (fun i hi => (hf i hi).norm)]
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (.of_forall fun _ => norm_nonneg _) (integrable_finsetSum J (fun i hi => (hf i hi).norm))
    (.of_forall fun x => ?_)) (pow_pos hL _).le
  simp only [Finset.sum_apply]
  exact norm_sum_le _ _

theorem physicalL1_sub_le (hL : 0 < L) {f g h : Slice}
    (hf : Integrable f dx) (hg : Integrable g dx) (hh : Integrable h dx) :
    physicalL1 L (f - g) ≤ physicalL1 L (h - f) + physicalL1 L (h - g) := by
  unfold physicalL1
  rw [← mul_add, ← integral_add (hh.sub hf).norm (hh.sub hg).norm]
  refine mul_le_mul_of_nonneg_left (integral_mono (hf.sub hg).norm
    ((hh.sub hf).norm.add (hh.sub hg).norm) (fun x => ?_)) (pow_pos hL _).le
  simp only [Pi.sub_apply]
  rw [norm_sub_rev (h x) (f x)]
  simpa only [dist_eq_norm] using dist_triangle (f x) (h x) (g x)

theorem physicalPartial_integrable (hv : SmoothSlice v) (L : ℝ) (l : List Axis) :
    Integrable (physicalPartial L l v) dx :=
  ((smooth_partialsSlice hv l).smul _).integrable

/-- A uniform upper bound on finite short-wavelength sums controls the complementary tail. -/
private theorem physicalPartial_tail (hL : 0 < L) (hr : 0 < r) (hv : SmoothSlice v)
    (hz : (∫ x, v x ∂dx) = 0) (l : List Axis) {C : ℝ}
    (hb : ∀ J : Finset ℕ, (∀ i ∈ J, wavelength L i < r) →
      (∑ i ∈ J, physicalL1 L (physicalPartial L l (priorBand L i v))) ≤ C) :
    physicalL1 L (physicalPartial L l (fineVelocity L r v)) ≤ C := by
  let f (i : ℕ) := physicalPartial L l (priorBand L i v)
  have hi (i : ℕ) : Integrable (f i) dx :=
    physicalPartial_integrable (smooth_oldBand hL i v) L l
  have hsum (J : Finset ℕ) : Integrable (∑ i ∈ J, f i) dx :=
    integrable_finsetSum' J fun i _ => hi i
  have hlim := (physicalPartial_limit hL hv hz l).add_const C
  rw [zero_add] at hlim
  rw [fineVelocity, physicalPartial_sub hv (smooth_coarse hL r v), coarseVelocity,
    physicalPartial_sum (u := fun i => priorBand L i v) (fun i _ => smooth_oldBand hL i v)]
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop ((retained L r).sup id)] with n hn
  let I := Finset.range (n+1)
  have hsub : retained L r ⊆ I := (retained L r).subset_range_sup_succ.trans
    (Finset.range_mono (Nat.succ_le_succ hn))
  refine (physicalL1_sub_le hL (physicalPartial_integrable hv L l)
    (hsum (retained L r)) (hsum I)).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_sdiff_eq_sub hsub]
  refine (physicalL1_sum_le hL (fun i _ => hi i)).trans (hb _ (fun i hi => ?_))
  exact lt_of_not_ge (fun h => (Finset.mem_sdiff.mp hi).2 ((mem_retained hr).mpr h))

@[simp] theorem physicalPartial_nil (L : ℝ) (v : Slice) : physicalPartial L [] v = v := by
  simp [physicalPartial]

theorem fine_L1 (hL : 0 < L) (hr : 0 < r) (hv : SmoothSlice v)
    (hz : (∫ x, v x ∂dx) = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) :
    physicalL1 L (fineVelocity L r v) ≤
      4/3 * kernelMoment (greenProfile bandProfile) 0 * Real.sqrt B * r ^ 2 := by
  rw [← physicalPartial_nil L (fineVelocity L r v)]
  refine physicalPartial_tail hL hr hv hz [] (fun J hJ => ?_)
  simp only [physicalPartial_nil]
  refine (Finset.sum_le_sum (fun i (_ : i ∈ J) =>
    priorBand_L1 (wavelength_pos hL i) hL hv hΔ)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left
    (sum_wavelength_sq hL (J := J) fun i hi => (hJ i hi).le)
    (mul_nonneg (kernelMoment_nonneg _ _) (Real.sqrt_nonneg _))).trans_eq (by ring)

theorem fine_gradient_L1 (hL : 0 < L) (hr : 0 < r) (hv : SmoothSlice v)
    (hz : (∫ x, v x ∂dx) = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) (j : Axis) :
    physicalL1 L (physicalPartial L [j] (fineVelocity L r v)) ≤
      2 * kernelMoment (derivsProfile [j] (greenProfile bandProfile)) 0 * Real.sqrt B * r := by
  let C := kernelMoment (derivsProfile [j] (greenProfile bandProfile)) 0
  have hc : 0 ≤ C := kernelMoment_nonneg _ _
  have hband (i : ℕ) : physicalL1 L (physicalPartial L [j] (priorBand L i v)) ≤
      C * Real.sqrt B * wavelength L i := by
    have hw := wavelength_pos hL i
    have h := priorBand_partials_L1 hw hL hv [j]
    refine h.trans ?_
    change C * _ * wavelength L i ^ 2 / wavelength L i ^ 1 ≤ _
    rw [pow_one, mul_div_assoc, sq, mul_div_cancel_right₀ _ hw.ne']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ hc) hw.le
  refine physicalPartial_tail hL hr hv hz [j] (fun J hJ => ?_)
  refine (Finset.sum_le_sum fun i (_ : i ∈ J) => hband i).trans ?_
  rw [← Finset.mul_sum]
  have hs := sum_geometric_falling (by norm_num : (1 : ℝ) < 2)
    (fun i => (wavelength_pos hL i).le)
    (fun i => by rw [wavelength_succ]; ring) hr.le (J := J) (fun i hi => (hJ i hi).le)
  exact (mul_le_mul_of_nonneg_left hs (mul_nonneg hc (Real.sqrt_nonneg _))).trans_eq
    (by unfold C; ring)

theorem sum_retained_inv_pow (hL : 0 < L) (hr : 0 < r) (n : ℕ) :
    ∑ i ∈ retained L r, ((wavelength L i) ^ (n+1))⁻¹ ≤
      (2 ^ (n+1) / (2 ^ (n+1) - 1)) * (r ^ (n+1))⁻¹ := by
  refine sum_geometric_rising (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n))
    (fun i => (inv_pos.mpr (pow_pos (wavelength_pos hL i) _)).le)
    ?_ (inv_pos.mpr (pow_pos hr _)).le ?_
  · intro i
    rw [wavelength_succ, div_pow, inv_div, div_eq_mul_inv]
  · exact fun i hi => inv_anti₀ (pow_pos hr _)
      (pow_le_pow_left₀ hr.le ((mem_retained hr).mp hi) _)

/-- Order j retains j + 1 negative powers of r together with the exact geometric constant. -/
theorem coarse_LInf (hL : 0 < L) (hr : 0 < r) (hv : SmoothSlice v)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B)
    (l : List Axis) (x : Torus) :
    ‖physicalPartial L l (coarseVelocity L r v) x‖ ≤
      (2 ^ (l.length - 2 + (2 - l.length)) * (3/π)^3 * Real.sqrt B) *
        (2 ^ (l.length + 1) / (2 ^ (l.length + 1) - 1) * (r ^ (l.length + 1))⁻¹) := by
  let C : ℝ := 2 ^ (l.length - 2 + (2 - l.length)) * (3/π)^3
  have hc : 0 ≤ C := by unfold C; positivity
  have hband (i : ℕ) : ‖physicalPartial L l (priorBand L i v) x‖ ≤
      C * Real.sqrt B * (wavelength L i ^ (l.length + 1))⁻¹ := by
    have hw := wavelength_pos hL i
    refine (priorBand_partials_LInf hw hL hv l x).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ hc) (by positivity)
  rw [coarseVelocity, physicalPartial_sum (u := fun i => priorBand L i v)
    (fun i _ => smooth_oldBand hL i v), Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hband i).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_retained_inv_pow hL hr l.length)
    (mul_nonneg hc (Real.sqrt_nonneg _))

/-- Physical gradient summed over the moduli of the three directions, with zeroth-order constant 8 and single-direction gradient constant 8/3. -/
private theorem coarse_value_gradient (hL : 0 < L) (hr : 0 < r) (hv : SmoothSlice v)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) (x : Torus) :
    ‖coarseVelocity L r v x‖ +
      r * (∑ j : Axis, ‖physicalPartial L [j] (coarseVelocity L r v) x‖) ≤
      16 * (3/π)^3 * Real.sqrt B / r := by
  have h₀ := coarse_LInf hL hr hv hΔ [] x
  rw [physicalPartial_nil] at h₀
  have h₁ := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => coarse_LInf hL hr hv hΔ [j] x)
  refine (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ hr.le)).trans_eq ?_
  simp only [List.length_cons, List.length_nil, Finset.sum_const, Finset.card_univ,
    Axis, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  field_simp
  ring

@[expose] def fineConstant : ℝ :=
  4/3 * kernelMoment (greenProfile bandProfile) 0 +
    ∑ j : Axis, 2 * kernelMoment (derivsProfile [j] (greenProfile bandProfile)) 0

private theorem fineConstant_nonneg : 0 ≤ fineConstant :=
  add_nonneg (mul_nonneg (by norm_num) (kernelMoment_nonneg _ _))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (kernelMoment_nonneg _ _))

private theorem fine_value_gradient (hL : 0 < L) (hr : 0 < r) (hv : SmoothSlice v)
    (hz : (∫ x, v x ∂dx) = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) :
    physicalL1 L (fineVelocity L r v) +
      r * (∑ j : Axis, physicalL1 L (physicalPartial L [j] (fineVelocity L r v))) ≤
      fineConstant * Real.sqrt B * r ^ 2 := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => fine_gradient_L1 hL hr hv hz hΔ j)
  refine (add_le_add (fine_L1 hL hr hv hz hΔ) (mul_le_mul_of_nonneg_left h₁ hr.le)).trans_eq ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, fineConstant]
  ring

end CriticalNS.Damped

end Shard_DampedFine

section Shard_DampedPairing

/-!
# Single-Term Damping Pairing

The splitting scale between intermediate and far ranges may be any positive
number: when it lies below the minimal wavelength of the coarse drift, the
intermediate range is empty and the far-range estimate still yields the full
bound. This allows optimizing the splitting scale without modifying the drift
or envelope.
-/

namespace CriticalNS.Damped

open Chart CriticalNS.Fourier CriticalNS.Scheme Set MeasureTheory
open scoped ENNReal

variable {L r r₀ r₁ A U B t : ℝ} {v : Velocity}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Torus → E}

private theorem majorant_antitone (hL : 0 < L) (h₀ : 0 < r₀) (h₁ : r₀ ≤ r₁)
    (v : Velocity) (t : ℝ) (x : Torus) : majorant L r₁ v t x ≤ majorant L r₀ v t x := by
  unfold majorant
  rw [split_sumEnvelope _ _ h₀ h₁, Pi.add_apply]
  exact le_add_of_nonneg_left (actual_kernel.sumEnvelope_nonneg hL _ _ _ _)

private theorem majorant_split_le (hL : 0 < L) (h₀ : 0 < r₀) (h₁ : 0 < r₁)
    (v : Velocity) (t : ℝ) (x : Torus) :
    majorant L r₀ v t x ≤ sumEnvelope positiveKernel L (middle L r₀ r₁) v t x +
      majorant L r₁ v t x := by
  rcases le_total r₀ r₁ with h | h
  · exact (congrFun (split_sumEnvelope positiveKernel L h₀ h v t) x).le
  · exact (majorant_antitone hL h₁ h v t x).trans
      (le_add_of_nonneg_left (actual_kernel.sumEnvelope_nonneg hL _ _ _ _))

private theorem integrable_majorant_smul (hL : 0 < L) (hY : Integrable Y dx)
    (r : ℝ) (v : Velocity) (t : ℝ) :
    Integrable (fun x => majorant L r v t x • Y x) dx :=
  hY.smul_of_top_right ((majorant_smooth hL r v t).memLp ∞)

private theorem pairing_bound (hL : 0 < L) (h₀ : 0 < r₀) (h₁ : 0 < r₁)
    (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B)
    (hY : Integrable Y dx) (hU : ∀ᵐ x ∂dx, ‖Y x‖ ≤ U)
    (hA : L ^ 3 * (∫ x, ‖Y x‖ ∂dx) ≤ A) :
    L ^ 3 * (∫ x, ‖majorant L r₀ v t x • Y x‖ ∂dx) ≤
      midConstant * Real.sqrt B * r₁ * U + farConstant * Real.sqrt B * (r₁ ^ 2)⁻¹ * A := by
  let M := sumEnvelope positiveKernel L (middle L r₀ r₁) v t
  let D := farConstant * Real.sqrt B * (r₁ ^ 2)⁻¹
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg farConstant_nonneg (Real.sqrt_nonneg _))
    (inv_nonneg.mpr (sq_nonneg _))
  have hu : 0 ≤ U := by
    obtain ⟨x, hx⟩ := hU.exists
    exact (norm_nonneg _).trans hx
  have hi : Integrable M dx := actual_kernel.sumEnvelope_integrable hL _ _ _
  have hb : ∀ᵐ x ∂dx, ‖majorant L r₀ v t x • Y x‖ ≤ M x * U + D * ‖Y x‖ := by
    filter_upwards [hU] with x hx
    rw [norm_smul, Real.norm_of_nonneg (majorant_nonneg hL _ _ _ _)]
    refine (mul_le_mul_of_nonneg_right (majorant_split_le hL h₀ h₁ v t x)
      (norm_nonneg _)).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx
      (actual_kernel.sumEnvelope_nonneg hL _ _ _ _))
      (mul_le_mul_of_nonneg_right (majorant_bound hL h₁ hv hΔ x) (norm_nonneg _))
  have h := integral_mono_ae (integrable_majorant_smul hL hY r₀ v t).norm
    ((hi.mul_const U).add (hY.norm.const_mul D)) hb
  simp only [Pi.add_apply] at h
  rw [integral_add (hi.mul_const U) (hY.norm.const_mul D), integral_mul_const, integral_const_mul] at h
  refine (mul_le_mul_of_nonneg_left h (pow_pos hL 3).le).trans ?_
  rw [mul_add, ← mul_assoc, mul_left_comm (L ^ 3) D]
  exact add_le_add (mul_le_mul_of_nonneg_right (middle_bound hL h₀ h₁.le hv hΔ) hu)
    (mul_le_mul_of_nonneg_left hA hD)

/-! Natural scale balancing the two terms. -/
private theorem split_balance (hA : 0 < A) (hU : 0 < U) :
    let r := (A / U) ^ (1/3 : ℝ)
    r * U = U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ) ∧ (r ^ 2)⁻¹ * A = r * U := by
  let r := (A / U) ^ (1/3 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hA hU) _
  have hc : r ^ 3 = A / U := by
    unfold r
    rw [← Real.rpow_mul_natCast (div_pos hA hU).le]
    norm_num
  constructor
  · rw [Real.div_rpow hA.le hU.le, div_mul_eq_mul_div,
      div_eq_iff (Real.rpow_pos_of_pos hU _).ne']
    calc
      _ = U * A ^ (1/3 : ℝ) := mul_comm _ _
      _ = (U ^ (2/3 : ℝ) * U ^ (1/3 : ℝ)) * A ^ (1/3 : ℝ) := by
        rw [← Real.rpow_add hU]
        norm_num
      _ = _ := by ring
  · change (r ^ 2)⁻¹ * A = r * U
    rw [← div_eq_inv_mul, div_eq_iff (pow_pos hr _).ne']
    exact (div_eq_iff hU.ne').mp hc.symm |>.trans (by ring)

/-- Balanced envelope cost: z is a free positive parameter adjusting the fixed
constants of the two terms, preserving the exact zero bound whenever either norm
of the input vanishes. -/
theorem pairing_interpolation {z : ℝ} (hz : 0 < z)
    (hL : 0 < L) (h₀ : 0 < r₀) (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B)
    (hY : Integrable Y dx) (hU : ∀ᵐ x ∂dx, ‖Y x‖ ≤ U)
    (hA : L ^ 3 * (∫ x, ‖Y x‖ ∂dx) ≤ A) :
    L ^ 3 * (∫ x, ‖majorant L r₀ v t x • Y x‖ ∂dx) ≤
      (midConstant * z + farConstant * (z ^ 2)⁻¹) * Real.sqrt B *
        (U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ)) := by
  have hu : 0 ≤ U := by
    obtain ⟨x, hx⟩ := hU.exists
    exact (norm_nonneg _).trans hx
  have ha : 0 ≤ A := (mul_nonneg (pow_pos hL 3).le (integral_nonneg
    (fun x => norm_nonneg (Y x)))).trans hA
  by_cases hpos : 0 < U ∧ 0 < A
  · let r := (A / U) ^ (1/3 : ℝ)
    have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hpos.2 hpos.1) _
    obtain ⟨h₁, h₂⟩ := split_balance hpos.2 hpos.1
    refine (pairing_bound hL h₀ (mul_pos hz hr) hv hΔ hY hU hA).trans_eq ?_
    rw [← h₁, mul_pow, mul_inv, mul_assoc _ _ A, mul_assoc _ _ A, h₂]
    ring
  · have hzero : ∀ᵐ x ∂dx, ‖Y x‖ = 0 := by
      rcases hu.eq_or_lt with hu' | hu'
      · exact hU.mono fun x hx => le_antisymm (hx.trans hu'.ge) (norm_nonneg _)
      · have ha' : A = 0 := le_antisymm (not_lt.mp (fun h => hpos ⟨hu', h⟩)) ha
        have hmass : (∫ x, ‖Y x‖ ∂dx) = 0 := by
          refine le_antisymm ?_ (integral_nonneg fun _ => norm_nonneg _)
          apply le_of_mul_le_mul_left _ (pow_pos hL 3)
          rw [mul_zero]
          exact hA.trans ha'.le
        exact (integral_eq_zero_iff_of_nonneg_ae
          (.of_forall fun _ => norm_nonneg _) hY.norm).mp hmass
    have hreplace : (fun x => ‖majorant L r₀ v t x • Y x‖) =ᵐ[dx] (0 : Torus → ℝ) :=
      hzero.mono fun x hx => by simp only [norm_smul, hx, mul_zero, Pi.zero_apply]
    rw [integral_congr_ae hreplace]
    simp only [Pi.zero_apply, integral_zero, mul_zero]
    have hm := midConstant_nonneg
    have hf := farConstant_nonneg
    positivity

end CriticalNS.Damped

end Shard_DampedPairing

section Shard_DampedCost

/-!
# Raw Exponents of the Damping Pairing

The splitting wavelength is taken as B^α d and the time-window length as B^(−β).
Both terms retain separate constants for the envelope and data before
substituting α = 11/20, β = 3/2, and the minimal wavelength exponent γ₂ = 1/100.
-/

namespace CriticalNS.Damped

open CriticalNS.Fourier MeasureTheory

variable {B d L r₀ t : ℝ} {v : Velocity}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Torus → E}

/-! Long-wavelength gain of a single band. -/
@[expose] def sigma (d : ℝ) : ℝ := min 1 d⁻¹

theorem sigma_pos (hd : 0 < d) : 0 < sigma d := lt_min zero_lt_one (inv_pos.mpr hd)
theorem sigma_le_one (d : ℝ) : sigma d ≤ 1 := min_le_left _ _
theorem mul_sigma_le_one (hd : 0 < d) : d * sigma d ≤ 1 :=
  (mul_le_mul_of_nonneg_left (min_le_right _ _) hd.le).trans_eq (mul_inv_cancel₀ hd.ne')

/-- Two-term damped-pairing cost parameterized by the coarse-cutoff exponent `α ∈ (1/2, 2/3]`. -/
@[expose] def bCost (α B d : ℝ) : ℝ :=
  B ^ (α - 1) * d⁻¹ + B ^ (1 - 2 * α) * (d * sigma d)

private theorem mid_scale (hB : 0 < B) (hd : 0 < d) (α β P : ℝ) :
    midConstant * Real.sqrt B * (B ^ α * d) * (P * B ^ (-β) * (d ^ 2)⁻¹) =
      midConstant * P * (B ^ (1/2 + α - β) * d⁻¹) := by
  rw [Real.sqrt_eq_rpow, sub_eq_add_neg, Real.rpow_add hB, Real.rpow_add hB]
  field_simp

private theorem far_scale (hB : 0 < B) (hd : 0 < d) (α Q s : ℝ) :
    farConstant * Real.sqrt B * ((B ^ α * d) ^ 2)⁻¹ * (Q * Real.sqrt B * d ^ 3 * s) =
      farConstant * Q * (B ^ (1 - 2 * α) * (d * s)) := by
  have hr : B ^ (1 - 2 * α) = B / (B ^ α) ^ 2 := by
    rw [Real.rpow_sub hB, Real.rpow_one, ← Real.rpow_mul_natCast hB.le]
    norm_num
    ring_nf
  rw [hr]
  have hb := Real.rpow_pos_of_pos hB α
  calc
    _ = farConstant * Q * ((Real.sqrt B)^2 / (B ^ α)^2 * (d * s)) := by
      field_simp
    _ = _ := by rw [Real.sq_sqrt hB.le]

/-- The data-endpoint constants P and Q may carry separate step-dependent losses. -/
private theorem pairing_at_scales {α β P Q s : ℝ} (hL : 0 < L) (h₀ : 0 < r₀)
    (hB : 0 < B) (hd : 0 < d) (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B)
    (hY : Integrable Y dx) (hU : ∀ᵐ x ∂dx, ‖Y x‖ ≤ P * B ^ (-β) * (d ^ 2)⁻¹)
    (hA : L ^ 3 * (∫ x, ‖Y x‖ ∂dx) ≤ Q * Real.sqrt B * d ^ 3 * s) :
    L ^ 3 * (∫ x, ‖majorant L r₀ v t x • Y x‖ ∂dx) ≤
      midConstant * P * (B ^ (1/2 + α - β) * d⁻¹) +
        farConstant * Q * (B ^ (1 - 2 * α) * (d * s)) := by
  rw [← mid_scale hB hd, ← far_scale hB hd]
  exact pairing_bound hL h₀ (mul_pos (Real.rpow_pos_of_pos hB _) hd) hv hΔ hY hU hA


private theorem pairing_bCost {α P Q : ℝ} (hL : 0 < L) (h₀ : 0 < r₀)
    (hB : 0 < B) (hd : 0 < d) (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B)
    (hY : Integrable Y dx) (hU : ∀ᵐ x ∂dx, ‖Y x‖ ≤ P * Scale.τ B * (d ^ 2)⁻¹)
    (hA : L ^ 3 * (∫ x, ‖Y x‖ ∂dx) ≤ Q * Real.sqrt B * d ^ 3 * sigma d) :
    L ^ 3 * (∫ x, ‖majorant L r₀ v t x • Y x‖ ∂dx) ≤
      max (midConstant * P) (farConstant * Q) * bCost α B d := by
  rw [Scale.τ_rpow hB] at hU
  have hb := pairing_at_scales (α := α) (β := 3/2) hL h₀ hB hd hv hΔ hY hU hA
  rw [show (1 / 2 + α - 3 / 2 : ℝ) = α - 1 by ring] at hb
  rw [bCost, mul_add]
  have hs := sigma_pos hd
  exact hb.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

theorem inv_le_of_cutoff {γ : ℝ} (hB : 0 < B) (hd : B ^ (-γ) ≤ d) :
    d⁻¹ ≤ B ^ γ := by
  rw [Real.rpow_neg hB.le] at hd
  exact (inv_anti₀ (inv_pos.mpr (Real.rpow_pos_of_pos hB _)) hd).trans_eq (inv_inv _)

private theorem bCost_uniform {α γ : ℝ} (hB : 0 < B) (hd : B ^ (-γ) ≤ d) :
    bCost α B d ≤ B ^ ((α - 1) + γ) + B ^ (1 - 2 * α) ∧
    d⁻¹ * bCost α B d ≤ B ^ ((α - 1) + 2 * γ) + B ^ (1 - 2 * α) := by
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have hinv := inv_le_of_cutoff hB hd
  unfold bCost
  constructor
  · rw [Real.rpow_add hB]
    exact add_le_add (mul_le_mul_of_nonneg_left hinv (by positivity))
      (mul_le_of_le_one_right (by positivity) (mul_sigma_le_one hd'))
  · rw [mul_add, mul_left_comm d⁻¹, mul_left_comm d⁻¹ _ (d * sigma d), inv_mul_cancel_left₀ hd'.ne',
      Real.rpow_add hB, two_mul γ, Real.rpow_add hB γ]
    exact add_le_add (mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by positivity) hinv)
      (by positivity)) (mul_le_of_le_one_right (by positivity) (sigma_le_one d))

/-- For estimates with j extra spatial derivatives, the far range offsets the first loss via the long-wavelength gain. -/
private theorem free_scale_uniform {γ : ℝ} (hB : 0 < B) (hd : B ^ (-γ) ≤ d)
    (α β : ℝ) (j : ℕ) :
    (d⁻¹) ^ j * (B ^ (1/2 + α - β) * d⁻¹) ≤
      B ^ (1/2 + α - β + (1 + (j : ℝ)) * γ) ∧
    (d⁻¹) ^ j * (B ^ (1 - 2*α) * (d * sigma d)) ≤
      B ^ (1 - 2*α + ((j-1 : ℕ) : ℝ) * γ) := by
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have hinv := inv_le_of_cutoff hB hd
  have hpow (n : ℕ) : (d⁻¹)^n ≤ B ^ ((n : ℝ) * γ) := by
    rw [mul_comm, Real.rpow_mul_natCast hB.le]
    exact pow_le_pow_left₀ (inv_pos.mpr hd').le hinv n
  constructor
  · rw [mul_left_comm, ← pow_succ, Real.rpow_add hB,
      show (1 + (j : ℝ)) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact mul_le_mul_of_nonneg_left (hpow _) (by positivity)
  · rw [mul_left_comm, Real.rpow_add hB]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    cases j with
    | zero => simpa using mul_sigma_le_one hd'
    | succ j =>
      rw [pow_succ, mul_assoc, inv_mul_cancel_left₀ hd'.ne', Nat.succ_sub_one]
      exact (mul_le_of_le_one_right (by positivity) (sigma_le_one d)).trans (hpow _)

/-- Here γ is the minimal wavelength exponent and j is the number of extra
spatial derivatives. Requiring decay of at least η in both intermediate and far
terms yields the feasibility constraint and exact threshold below. -/
private theorem pairing_constraints (α β γ η : ℝ) (j : ℕ) :
    (1/2 + α - β + (1 + (j : ℝ))*γ ≤ -η ∧ 1 - 2*α + ((j-1 : ℕ) : ℝ)*γ ≤ -η) ↔
      (1/2 + α + (1 + (j : ℝ))*γ + η ≤ β ∧ 1 + ((j-1 : ℕ) : ℝ)*γ + η ≤ 2*α) := by
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

end CriticalNS.Damped

namespace Mathlib.Meta.Positivity

open Lean Qq CriticalNS

/-- `positivity` extension: `Damped.sigma d > 0` when `d > 0`. -/
@[positivity CriticalNS.Damped.sigma _]
meta def evalDampedSigma : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Damped.sigma $d) =>
    assertInstancesCommute
    let rd ← core q(inferInstance) (some q(inferInstance)) d
    match rd with
    | .positive pd => pure (.positive q(CriticalNS.Damped.sigma_pos $pd))
    | _ => failure
  | _, _, _ => throwError "not Damped.sigma"

end Mathlib.Meta.Positivity

end Shard_DampedCost

section Shard_PhysicalPairing

/-! Section 3: sums the moduli of ordered partial derivatives before pairing
with a shared spatial splitting scale; the total L¹ cost transfers by equality
without multiplying by the number of derivatives. -/

namespace CriticalNS.Damped

open Set MeasureTheory CriticalNS.Fourier
open scoped ENNReal NNReal

variable {g : List Axis → Slice} {L d r₀ r₁ z t U A B : ℝ} {k : ℕ} {v : Velocity}

@[expose] def jetMass (d : ℝ) (k : ℕ) (g : List Axis → Slice) (x : Torus) : ℝ :=
  ∑ j ∈ words k, ‖d ^ j.length • g j x‖

theorem jetMass_nonneg (d : ℝ) (k : ℕ) (g : List Axis → Slice) (x : Torus) :
    0 ≤ jetMass d k g x := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem jetMass_integrable (d : ℝ) (hg : ∀ j ∈ words k, Integrable (g j) dx) :
    Integrable (jetMass d k g) dx :=
  integrable_finsetSum _ fun j hj => ((hg j hj).smul (d ^ j.length)).norm

theorem jetMass_smul (m : Torus → ℝ) (d : ℝ) (k : ℕ) (g : List Axis → Slice) (x : Torus) :
    jetMass d k (fun j y => m y • g j y) x = ‖m x • jetMass d k g x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (jetMass_nonneg _ _ _ _)]
  unfold jetMass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_comm, norm_smul (m x)]

theorem physicalNorm_one_jetMass (hL : 0 < L) (hd : 0 ≤ d)
    (hg : ∀ j ∈ words k, Integrable (g j) dx) :
    physicalNorm L d k 1 g =
      ENNReal.ofReal (L ^ 3 * ∫ x, jetMass (d / L) k g x ∂dx) := by
  have hi (j : List Axis) (hj : j ∈ words k) :
      Integrable (fun x => ‖(d / L) ^ j.length • g j x‖) dx :=
    ((hg j hj).smul ((d / L) ^ j.length)).norm
  rw [physicalNorm_one hL hd, ENNReal.ofReal_pow hL.le, weightedNorm, Finset.mul_sum]
  unfold jetMass
  rw [integral_finsetSum _ hi, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl fun j hj =>
      weighted_order_physical (hg j hj) hL.le (div_nonneg hd hL.le) j.length
  · exact fun _ _ => mul_nonneg (pow_nonneg hL.le _) (integral_nonneg fun _ => norm_nonneg _)

theorem jetMass_ae_le_top (hL : 0 < L) (hd : 0 ≤ d)
    (hg : ∀ j ∈ words k, Integrable (g j) dx) :
    ∀ᵐ x ∂dx, ENNReal.ofReal (jetMass (d / L) k g x) ≤ physicalNorm L d k ∞ g := by
  have ha : ∀ᵐ x ∂dx, ∀ j : List Axis, ‖g j x‖ₑ ≤ eLpNormEssSup (g j) dx :=
    ae_all_iff.mpr fun _ => ae_le_eLpNormEssSup
  filter_upwards [ha] with x hx
  rw [physicalNorm_top hL hd, weightedNorm, jetMass,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (div_nonneg hd hL.le) _),
    ENNReal.ofReal_mul (pow_nonneg (div_nonneg hd hL.le) _),
    ENNReal.ofReal_pow (div_nonneg hd hL.le), ofReal_norm,
    eLpNorm_exponent_top (hg j hj).aestronglyMeasurable]
  exact mul_le_mul_right (hx j) _

/-! Any scalar pairing estimate applies to the sum of moduli of spatial derivatives without changing the splitting scale across orders. -/
private theorem physicalNorm_pair_of_estimate {m : Torus → ℝ} {Q : ℝ}
    (hL : 0 < L) (hd : 0 ≤ d) (hm : MemLp m ∞ dx)
    (hg : ∀ j ∈ words k, Integrable (g j) dx)
    (hU : 0 ≤ U) (hA : 0 ≤ A)
    (htop : physicalNorm L d k ∞ g ≤ ENNReal.ofReal U)
    (hone : physicalNorm L d k 1 g ≤ ENNReal.ofReal A)
    (hest : ∀ Y : Torus → ℝ, Integrable Y dx → (∀ᵐ x ∂dx, ‖Y x‖ ≤ U) →
      L ^ 3 * (∫ x, ‖Y x‖ ∂dx) ≤ A → L ^ 3 * (∫ x, ‖m x • Y x‖ ∂dx) ≤ Q) :
    physicalNorm L d k 1 (fun j x => m x • g j x) ≤ ENNReal.ofReal Q := by
  have hsup : ∀ᵐ x ∂dx, ‖jetMass (d / L) k g x‖ ≤ U := by
    filter_upwards [jetMass_ae_le_top hL hd hg] with x hx
    rw [Real.norm_of_nonneg (jetMass_nonneg _ _ _ _)]
    exact (ENNReal.ofReal_le_ofReal_iff hU).mp (hx.trans htop)
  have hmass : L ^ 3 * (∫ x, ‖jetMass (d / L) k g x‖ ∂dx) ≤ A := by
    simp_rw [Real.norm_of_nonneg (jetMass_nonneg (d / L) k g _)]
    rw [physicalNorm_one_jetMass hL hd hg] at hone
    exact (ENNReal.ofReal_le_ofReal_iff hA).mp hone
  rw [physicalNorm_one_jetMass (g := fun j x => m x • g j x) hL hd
    (fun j hj => (hg j hj).smul_of_top_right hm)]
  simp_rw [jetMass_smul]
  exact ENNReal.ofReal_le_ofReal (hest _ (jetMass_integrable _ hg) hsup hmass)

private theorem physicalNorm_pairing (hL : 0 < L) (hd : 0 ≤ d) (h₀ : 0 < r₀) (h₁ : 0 < r₁)
    (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B)
    (hg : ∀ j ∈ words k, Integrable (g j) dx)
    (hU : 0 ≤ U) (hA : 0 ≤ A)
    (htop : physicalNorm L d k ∞ g ≤ ENNReal.ofReal U)
    (hone : physicalNorm L d k 1 g ≤ ENNReal.ofReal A) :
    physicalNorm L d k 1 (fun j x => majorant L r₀ v t x • g j x) ≤
      ENNReal.ofReal (midConstant * Real.sqrt B * r₁ * U +
        farConstant * Real.sqrt B * (r₁ ^ 2)⁻¹ * A) :=
  physicalNorm_pair_of_estimate hL hd ((majorant_smooth hL r₀ v t).memLp ∞)
    hg hU hA htop hone fun _ => pairing_bound hL h₀ h₁ hv hΔ

theorem physicalNorm_interpolation (hz : 0 < z) (hL : 0 < L) (hd : 0 ≤ d) (h₀ : 0 < r₀)
    (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B)
    (hg : ∀ j ∈ words k, Integrable (g j) dx)
    (hU : 0 ≤ U) (hA : 0 ≤ A)
    (htop : physicalNorm L d k ∞ g ≤ ENNReal.ofReal U)
    (hone : physicalNorm L d k 1 g ≤ ENNReal.ofReal A) :
    physicalNorm L d k 1 (fun j x => majorant L r₀ v t x • g j x) ≤
      ENNReal.ofReal ((midConstant * z + farConstant * (z ^ 2)⁻¹) * Real.sqrt B *
        (U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ))) :=
  physicalNorm_pair_of_estimate hL hd ((majorant_smooth hL r₀ v t).memLp ∞)
    hg hU hA htop hone fun _ => pairing_interpolation hz hL h₀ hv hΔ

end CriticalNS.Damped

end Shard_PhysicalPairing

section Shard_PhysicalCommutator

/-! Section 3: actual low-frequency drift, fixed envelope, and physical diffusion commutator. -/

namespace CriticalNS.Damped

open Set MeasureTheory Chart PDE.Analysis CriticalNS.Fourier CriticalNS.Scheme
open scoped ENNReal NNReal ContDiff

variable {L d r₀ z t U A B a b s : ℝ} {k : ℕ} {v : Velocity} {f : Slice}

private theorem weightedNorm_const_smul (d : ℝ) (k : ℕ) (p : ℝ≥0∞) (g : List Axis → Slice) (c : ℝ) :
    weightedNorm d k p (fun j => c • g j) = ‖c‖ₑ * weightedNorm d k p g := by
  rw [weightedNorm, weightedNorm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [eLpNorm_const_smul, mul_left_comm]

private theorem physical_diffusion_scale (hL : 0 < L) (hd : 0 ≤ d) (k : ℕ) (hf : SmoothSlice f) :
    ENNReal.ofReal d ^ 2 * physicalNorm L d k 1
      (fun l => partialsSlice l ((L ^ 2)⁻¹ • f)) =
    ENNReal.ofReal (L ^ 3) * (ENNReal.ofReal (d / L) ^ 2 *
      weightedNorm (d / L) k 1 (fun l => partialsSlice l f)) := by
  simp_rw [physicalNorm_one hL hd, partialsSlice_smul hf]
  rw [weightedNorm_const_smul _ _ _ (fun l => partialsSlice l f), mul_left_comm,
    ← mul_assoc (ENNReal.ofReal d ^ 2), ← ofReal_norm,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg L)), ← ENNReal.ofReal_pow hd,
    ← ENNReal.ofReal_mul (sq_nonneg d), ← ENNReal.ofReal_pow (div_nonneg hd hL.le),
    div_pow, div_eq_mul_inv (d ^ 2)]

/-! A spatially smooth single-time slice is itself a smooth family on a degenerate closed interval. -/
private theorem spatiallySmooth_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Vec → E} (hf : ContDiff ℝ ∞ (F t)) : SpatiallySmooth F (Icc t t) := by
  intro n
  refine (isSmoothFamilyOn_const (contDiff_infty.mp hf n)).congr fun r hr => ?_
  rw [le_antisymm hr.2 hr.1]

private theorem smooth_coarseDrift_at {ι : Type} {ρ : ι → ℝ} {J : Finset ι}
    (hL : 0 < L) (hρ : ∀ j ∈ J, 0 < ρ j) (v : Velocity) (t : ℝ) :
    ContDiff ℝ ∞ (coarseDrift L J ρ v t) := by
  have h : coarseDrift L J ρ v t = (fun x => ∑ j ∈ J, drift L (velocityBand L (ρ j) v) t x) := by
    funext x
    simp only [coarseDrift, bandDrift, Finset.sum_apply]
  rw [h]
  refine ContDiff.sum fun j hj => ?_
  have hv := (finite_bandSymbol (div_pos (hρ j hj) hL)).smooth_vector (v t)
  exact (ContDiff.comp (g := fun y => velocityBand L (ρ j) v t (project y)) hv.contDiff
    (PiLp.contDiff_ofLp (p := 2))).const_smul _

/-- Uses the physical Laplacian L⁻²Δ and the actual fixed damping coefficient. -/
@[expose] def physicalCommutator (L r₀ : ℝ) (v : Velocity) (t : ℝ) (f : Slice) : Slice :=
  (L ^ 2)⁻¹ • diffusionCommutator
    (coarseDrift L (retained L r₀) (wavelength L) v)
    (fun r y => fixedDamping * totalEnvelope positiveKernel L (retained L r₀)
      (wavelength L) v r y) t f

@[expose] def commutatorCost (k : ℕ) : ℝ≥0∞ :=
  ∑ l ∈ words k, ENNReal.ofReal (diffusionLoss fixedDamping (envelopeCosts 36 4)
    (velocityCosts 36 lowerMass) l.length)

theorem commutatorCost_ne_top (k : ℕ) : commutatorCost k ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top

/-- The fixed-time physical commutator bound requires neither time regularity, divergence-freeness, nor norms of the old velocity. -/
theorem physicalCommutator_bound (hL : 0 < L) (hd : 0 < d) (h₀ : d ≤ r₀)
    (hf : SmoothSlice f) (v : Velocity) (t : ℝ) (k : ℕ) :
    SmoothSlice (physicalCommutator L r₀ v t f) ∧
    ENNReal.ofReal d ^ 2 * physicalNorm L d k 1
      (fun j => partialsSlice j (physicalCommutator L r₀ v t f)) ≤
    commutatorCost k * physicalNorm L d (2 + k) 1
      (fun j y => majorant L r₀ v t y • partialsSlice j f y) := by
  let J := retained L r₀
  let u := coarseDrift L J (wavelength L) v
  let M := totalEnvelope positiveKernel L J (wavelength L) v
  have hρ (j : ℕ) (hj : j ∈ J) : d ≤ wavelength L j :=
    h₀.trans ((mem_retained (hd.trans_le h₀)).mp hj)
  have hu : SpatiallySmooth u (Icc t t) :=
    spatiallySmooth_at (smooth_coarseDrift_at hL (fun j hj => hd.trans_le (hρ j hj)) v t)
  have hM : SpatiallySmooth M (Icc t t) := by
    refine spatiallySmooth_at ?_
    have hm := smooth_wrap (majorant_smooth hL r₀ v t)
    exact (show (majorant L r₀ v t ∘ wrap) = M t from funext (majorant_wrap L r₀ v t)) ▸ hm
  have hp : PeriodicOn u (Icc t t) := by
    unfold u coarseDrift
    rw [bandDrift_eq]
    exact periodic_drift _ _ _
  have hq : PeriodicOn M (Icc t t) := periodic_bandEnvelope _ _ _
  have ht : t ∈ Icc t t := ⟨le_rfl, le_rfl⟩
  have hc : 0 ≤ fixedDamping := zero_le_one.trans (dampingCoeff_ge _ _ _)
  have hmaj := actual_kernel.majorized hL hd hρ v (2 + k) t
  have hb := diffusion_weighted_bound hu hM hp hq ht hf (div_pos hd hL).le hc
    (envelopeCosts_nonneg 36 4) (velocityCosts_nonneg 36 lowerMass_pos.le)
    hmaj (n := k) le_rfl (p := 1) le_rfl
  have hrep (y : Torus) : M t (rep y) = majorant L r₀ v t y := by
    exact (majorant_wrap L r₀ v t (rep y)).symm.trans (congrArg _ (wrap_rep y))
  simp_rw [hrep] at hb
  have hD := smooth_diffusionCommutator hu (hM.scaled fixedDamping) hp
    (hq.scaled fixedDamping) ht hf
  refine ⟨hD.smul _, ?_⟩
  rw [physicalCommutator, physical_diffusion_scale hL hd.le k hD,
    physicalNorm_one hL hd.le, mul_left_comm (commutatorCost k)]
  exact mul_le_mul_right hb _


/-- All ordered derivatives share a single optimizable splitting parameter z, including at the zero endpoint. -/
private theorem physicalCommutator_interpolation (hz : 0 < z) (hL : 0 < L) (hd : 0 < d) (h₀ : d ≤ r₀)
    (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B)
    (hf : SmoothSlice f) (hU : 0 ≤ U) (hA : 0 ≤ A)
    (htop : physicalNorm L d (2 + k) ⊤ (fun j => partialsSlice j f) ≤ ENNReal.ofReal U)
    (hone : physicalNorm L d (2 + k) 1 (fun j => partialsSlice j f) ≤ ENNReal.ofReal A) :
    ENNReal.ofReal d ^ 2 * physicalNorm L d k 1
      (fun j => partialsSlice j (physicalCommutator L r₀ v t f)) ≤
    commutatorCost k * ENNReal.ofReal
      ((midConstant * z + farConstant * (z ^ 2)⁻¹) * Real.sqrt B *
        (U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ))) :=
  (physicalCommutator_bound hL hd h₀ hf v t k).2.trans <| mul_le_mul_right
    (physicalNorm_interpolation hz hL hd.le (hd.trans_le h₀) hv hΔ
      (g := fun j => partialsSlice j f) (fun j _ => (smooth_partialsSlice hf j).integrable)
      hU hA htop hone) _

/-- For smooth initial data, actual partial derivatives replace the existentially quantified weak-derivative representative. -/
private theorem solution_smooth_bound {ι : Type} {J : Finset ι} {ρ : ι → ℝ}
    (hL : 0 < L) (hd : 0 < d) (hρ : ∀ j ∈ J, d ≤ ρ j)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hvsm : ∀ r ∈ Icc a b, SmoothSlice (v r))
    (hdiv : ∀ r ∈ Icc a b, divergenceX (v r) = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hk : k ≤ 6) {q : ℝ≥0∞} (hq : 1 ≤ q) (hf : SmoothSlice f) :
    SmoothSlice (solution L J ρ v a b t s f) ∧
    physicalNorm L d k q (fun l => partialsSlice l (solution L J ρ v a b t s f)) ≤
      normCost k * physicalNorm L d k q (fun l => partialsSlice l f) := by
  obtain ⟨hu, hm, hpu, hpm, _, hfield, htr⟩ :=
    actual_kernel.regular (J := J) (ρ := ρ) hL (fun j hj => hd.trans_le (hρ j hj)) hv hvsm hdiv
  have hc : 1 ≤ fixedDamping := dampingCoeff_ge 36 lowerMass 4
  have hc' : 0 < fixedDamping := zero_lt_one.trans_le hc
  refine ⟨smooth_advect hfield hu (hm.scaled fixedDamping) hpu (hpm.scaled fixedDamping)
      hs ht hf, ?_⟩
  have hcost := fixedDamping_reserve hk
  have hb := advect_bound hfield hu hm hpu hpm htr hs ht hst hf (div_pos hd hL).le
    hc'.le (inv_pos.mpr hc') (inv_le_one_of_one_le₀ hc)
    (envelopeCosts_nonneg 36 4) (velocityCosts_nonneg 36 lowerMass_pos.le)
    (k := k) (by linarith) (fun r _ => actual_kernel.majorized hL hd hρ v k r) hq
  rw [physicalNorm_eq hL hd.le, physicalNorm_eq hL hd.le, mul_left_comm (normCost k)]
  rw [factor_eq, inv_inv] at hb
  exact mul_le_mul_right hb _

/-- Taking the pairing at intermediate time s as input preserves the same interpolation exponent after applying U(t, s). -/
theorem solution_commutator_bound (hz : 0 < z) (hL : 0 < L) (hd : 0 < d) (h₀ : d ≤ r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hvsm : ∀ r ∈ Icc a b, SmoothSlice (v r))
    (hdiv : ∀ r ∈ Icc a b, divergenceX (v r) = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (hk : k ≤ 6)
    (hΔ : L * (∫ x, ‖laplacianSlice (v s) x‖ ∂dx) ≤ Real.sqrt B)
    (hf : SmoothSlice f) (hU : 0 ≤ U) (hA : 0 ≤ A)
    (htop : physicalNorm L d (2 + k) ⊤ (fun j => partialsSlice j f) ≤ ENNReal.ofReal U)
    (hone : physicalNorm L d (2 + k) 1 (fun j => partialsSlice j f) ≤ ENNReal.ofReal A) :
    ENNReal.ofReal d ^ 2 * physicalNorm L d k 1
      (fun j => partialsSlice j (solution L (retained L r₀) (wavelength L) v a b t s
        (physicalCommutator L r₀ v s f))) ≤
    normCost k * (commutatorCost k * ENNReal.ofReal
      ((midConstant * z + farConstant * (z ^ 2)⁻¹) * Real.sqrt B *
        (U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ)))) := by
  have hρ (j : ℕ) (hj : j ∈ retained L r₀) : d ≤ wavelength L j :=
    h₀.trans ((mem_retained (hd.trans_le h₀)).mp hj)
  have he := (solution_smooth_bound hL hd hρ hv hvsm hdiv hs ht hst hk (le_refl (1 : ℝ≥0∞))
    (physicalCommutator_bound hL hd h₀ hf v s k).1).2
  refine (mul_le_mul_right he (ENNReal.ofReal d ^ 2)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_right
    (physicalCommutator_interpolation hz hL hd h₀ (hvsm s hs) hΔ hf hU hA htop hone) _

end CriticalNS.Damped

end Shard_PhysicalCommutator

section Shard_DampedNormOps

/-!
# Finite-Sum Operations for Physically Weighted Spatial Norms

Signed blocks are combined as needed before taking absolute values. The sum
inequality also applies to L∞, where it is used only to combine distinct blocks
while preserving cancellation within each block.
-/

namespace CriticalNS.Damped

open Chart CriticalNS.Fourier Set MeasureTheory
open scoped ENNReal NNReal

variable {ι : Type} {J : Finset ι} {L d : ℝ} {k : ℕ} {q : ℝ≥0∞} {f : Slice}

/-! Uses the actual partial derivatives for smooth slices. -/
@[expose] def sliceNorm (L d : ℝ) (k : ℕ) (q : ℝ≥0∞) (f : Slice) : ℝ≥0∞ :=
  physicalNorm L d k q (fun l => partialsSlice l f)

theorem sliceNorm_eq (L d : ℝ) (k : ℕ) (q : ℝ≥0∞) (f : Slice) :
    sliceNorm L d k q f =
      ∑ l ∈ words k, ENNReal.ofReal d ^ l.length * eLpNorm (physicalPartial L l f) q
        (boxVolume L⁻¹) := by
  simp only [sliceNorm, physicalNorm, physicalPartial, inv_pow]

theorem sliceNorm_smul (L d : ℝ) (k : ℕ) (q : ℝ≥0∞) (hf : SmoothSlice f) (z : ℝ) :
    sliceNorm L d k q (z • f) = ENNReal.ofReal |z| * sliceNorm L d k q f := by
  rw [sliceNorm, sliceNorm, physicalNorm, physicalNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [partialsSlice_smul hf, smul_comm _ z, eLpNorm_const_smul z, ← ofReal_norm,
    Real.norm_eq_abs, mul_left_comm]

theorem sliceNorm_neg (L d : ℝ) (k : ℕ) (q : ℝ≥0∞) (hf : SmoothSlice f) :
    sliceNorm L d k q (-f) = sliceNorm L d k q f := by
  rw [← neg_one_smul ℝ, sliceNorm_smul _ _ _ _ hf]
  simp

theorem smooth_negative (hf : SmoothSlice f) : SmoothSlice (-f) := by
  rw [← neg_one_smul ℝ]
  exact hf.smul _

theorem sliceNorm_sum_le (L d : ℝ) (k : ℕ) (hq : 1 ≤ q)
    {Z : ι → Slice} (hZ : ∀ i ∈ J, SmoothSlice (Z i)) :
    sliceNorm L d k q (∑ i ∈ J, Z i) ≤ ∑ i ∈ J, sliceNorm L d k q (Z i) := by
  simp only [sliceNorm, physicalNorm]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  rw [← Finset.sum_coe_sort J, partialsSlice_sum (V := fun i : J => Z i)
    (fun i => hZ i i.property), Finset.smul_sum, ← Finset.sum_coe_sort J]
  exact eLpNorm_sum_le hq

theorem sliceNorm_sum_of_bounds (L d : ℝ) (k : ℕ) (hq : 1 ≤ q)
    {Z : ι → Slice} {A : ι → ℝ} (hZ : ∀ i ∈ J, SmoothSlice (Z i))
    (hA : ∀ i ∈ J, 0 ≤ A i)
    (hb : ∀ i ∈ J, sliceNorm L d k q (Z i) ≤ ENNReal.ofReal (A i)) :
    sliceNorm L d k q (∑ i ∈ J, Z i) ≤ ENNReal.ofReal (∑ i ∈ J, A i) := by
  rw [ENNReal.ofReal_sum_of_nonneg hA]
  exact (sliceNorm_sum_le L d k hq hZ).trans (Finset.sum_le_sum hb)

theorem sliceNorm_one_eq (hL : 0 < L) (hd : 0 ≤ d) (k : ℕ) (hf : SmoothSlice f) :
    sliceNorm L d k 1 f =
      ENNReal.ofReal (∑ l ∈ words k, d ^ l.length * physicalL1 L (physicalPartial L l f)) := by
  have hnn (l : List Axis) (_ : l ∈ words k) :
      0 ≤ d ^ l.length * physicalL1 L (physicalPartial L l f) :=
    mul_nonneg (pow_nonneg hd _) (mul_nonneg (pow_pos hL _).le
      (integral_nonneg fun _ => norm_nonneg _))
  rw [sliceNorm_eq L, ENNReal.ofReal_sum_of_nonneg hnn]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hi : Integrable (physicalPartial L l f) (boxVolume L⁻¹) :=
    smooth_integrable_finite ((smooth_partialsSlice hf l).smul _)
  rw [physicalL1_boxVolume hL, ENNReal.ofReal_mul (pow_nonneg hd _),
    ENNReal.ofReal_pow hd, eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ofReal_integral_norm_eq_lintegral_eNorm hi]

theorem sliceNorm_one_of_orders (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f)
    {A : List Axis → ℝ}
    (hb : ∀ l ∈ words k, d ^ l.length * physicalL1 L (physicalPartial L l f) ≤ A l) :
    sliceNorm L d k 1 f ≤ ENNReal.ofReal (∑ l ∈ words k, A l) := by
  rw [sliceNorm_one_eq hL hd k hf]
  exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum hb)

theorem sliceNorm_top_of_orders (L : ℝ) (hd : 0 ≤ d) (hf : SmoothSlice f)
    {A : List Axis → ℝ}
    (hb : ∀ l ∈ words k, ∀ x, d ^ l.length * ‖physicalPartial L l f x‖ ≤ A l) :
    sliceNorm L d k ∞ f ≤ ENNReal.ofReal (∑ l ∈ words k, A l) := by
  have hnn (l : List Axis) (hl : l ∈ words k) : 0 ≤ A l :=
    (mul_nonneg (pow_nonneg hd _) (norm_nonneg _)).trans (hb l hl 0)
  rw [sliceNorm_eq L, ENNReal.ofReal_sum_of_nonneg hnn]
  refine Finset.sum_le_sum fun l hl => ?_
  have hi : AEStronglyMeasurable (d ^ l.length • physicalPartial L l f) (boxVolume L⁻¹) :=
    (((smooth_partialsSlice hf l).smul _).smul _).continuous.aestronglyMeasurable
  rw [← ENNReal.ofReal_pow hd, ← Real.eNorm_of_nonneg (pow_nonneg hd _),
    ← eLpNorm_const_smul, eLpNorm_exponent_top hi]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x => ?_)
  rw [← ofReal_norm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (pow_nonneg hd _)]
  exact ENNReal.ofReal_le_ofReal (hb l hl x)

private theorem sliceNorm_one_le_top (hL : 0 < L) (hd : 0 ≤ d) (k : ℕ) (f : Slice) :
    sliceNorm L d k 1 f ≤ ENNReal.ofReal (L ^ 3) * sliceNorm L d k ∞ f := by
  rw [sliceNorm, physicalNorm_one hL hd, sliceNorm, physicalNorm_top hL hd]
  apply mul_le_mul_right
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le le_top) _

theorem sliceNorm_mono (L : ℝ) {d' : ℝ} {k' : ℕ} (hd : d' ≤ d) (hk : k' ≤ k)
    (q : ℝ≥0∞) (f : Slice) : sliceNorm L d' k' q f ≤ sliceNorm L d k q f := by
  simp only [sliceNorm, physicalNorm]
  refine (Finset.sum_le_sum fun l _ => mul_le_mul_left
    (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hd) l.length) _).trans ?_
  exact Finset.sum_le_sum_of_subset fun l hl => mem_words.mpr ((mem_words.mp hl).trans hk)

variable {r₀ a b s t : ℝ} {v : Velocity}

theorem sliceNorm_solution (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hvsm : ∀ r ∈ Icc a b, SmoothSlice (v r))
    (hdiv : ∀ r ∈ Icc a b, divergenceX (v r) = 0)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hk : k ≤ 6) (hq : 1 ≤ q) (hf : SmoothSlice f) :
    SmoothSlice (solution L (retained L r₀) (wavelength L) v a b t s f) ∧
    sliceNorm L d k q (solution L (retained L r₀) (wavelength L) v a b t s f) ≤
      normCost k * sliceNorm L d k q f :=
  solution_smooth_bound hL hd (fun _ hj => hr.trans ((mem_retained (hd.trans_le hr)).mp hj))
    hv hvsm hdiv hs ht hst hk hq hf

end CriticalNS.Damped

end Shard_DampedNormOps

section Shard_DampedHeatNorm

/-!
# Physical Norms of Heat-Evolved Pulses

Force and stress may be represented by different controlling measures. Taking the
smaller of the two estimates retains the heat-derivative factor and original
exponential decay without borrowing extra spatial derivatives from transport.
-/

namespace CriticalNS.Damped

open Chart CriticalNS.Fourier Set MeasureTheory
open scoped ENNReal

variable {L d ν t c : ℝ} {μ η : Measure Torus} {G : Slice} {M : TensorField}

/-- Applies time derivatives of arbitrary order followed by ordered physical partial derivatives to the heat potential. -/
theorem physicalPartial_mixed_potential (hd : 0 < d) (hL : 0 < L) (ν t : ℝ)
    (hG : Integrable G μ) (i : ℕ) (l : List Axis) :
    physicalPartial L l (physicalMixed L i [] (physicalPotential L d ν μ G) t) =
      physicalMixed L i l (physicalPotential L d ν μ G) t := by
  have hm := finite_mixedBandSymbol hd hL ν t i []
  rw [physicalPartial, physicalMixed_potential hd hL ν t hG, physicalMixed_potential hd hL ν t hG,
    partialsSlice_smul (smooth_vectorPotential (hm.smooth_vectorDensity hG)),
    partialsSlice_potential (hm.smooth_vectorDensity hG), hm.partials_vectorDensity hG,
    smul_smul, List.length_nil, pow_zero, inv_one, one_mul]
  rfl

@[expose] def impulseSize (d : ℝ) (μ : Measure Torus) (G : Slice) (η : Measure Torus)
    (M : TensorField) : ℝ :=
  min (d * ∫ x, ‖G x‖ ∂μ) (tensorMass η M)

private theorem impulseSize_nonneg (hd : 0 ≤ d) (μ : Measure Torus) (G : Slice) (η : Measure Torus)
    (M : TensorField) : 0 ≤ impulseSize d μ G η M :=
  le_min (mul_nonneg hd (integral_nonneg fun _ => norm_nonneg _))
    (integral_nonneg fun _ => norm_nonneg _)

theorem impulseSize_le {A : ℝ} (hd : 0 < d)
    (hG : (∫ x, ‖G x‖ ∂μ) ≤ A) (hM : tensorMass η M ≤ A) :
    impulseSize d μ G η M ≤ A * d * sigma d := by
  have hA : 0 ≤ A := (integral_nonneg fun _ => norm_nonneg _).trans hG
  rw [sigma, mul_min_of_nonneg _ _ (mul_nonneg hA hd.le), mul_one, mul_inv_cancel_right₀ hd.ne']
  exact min_le_min (by rw [mul_comm A]; exact mul_le_mul_of_nonneg_left hG hd.le) hM

private theorem heatFactor_cancel (hd : 0 < d) (b t c : ℝ) (i j : ℕ) :
    d ^ j * heatFactor d b t c i j = heatFactor d b t c i 0 := by
  simp only [heatFactor, pow_zero, div_one, mul_div_cancel₀ _ (pow_ne_zero j hd.ne')]

private theorem smaller_mass {A B b X y z : ℝ}
    (hA : 0 ≤ A) (hb : 0 ≤ b) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : X ≤ A * (b * y)) (ha' : X ≤ B * (b * z)) :
    X ≤ max A B * (b * min y z) := by
  rw [mul_min_of_nonneg _ _ hb, mul_min_of_nonneg _ _ (hA.trans (le_max_left _ _))]
  exact le_min
    (ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hb hy)))
    (ha'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hb hz)))

/-- The constant at each spatial order depends only on the heat decay rate, the upper bound on the time order, and the spatial order. -/
theorem mixed_order_estimates (hc : c < 1/4) (n j : ℕ) :
    ∃ C > (0 : ℝ), ∀ i ≤ n, ∀ l : List Axis, l.length = j →
      ∀ {L d ν t : ℝ}, 0 < d → 0 < L → 0 ≤ ν*t →
      ∀ {μ η : Measure Torus} [SFinite μ] [SFinite η] {G : Slice} {M : TensorField},
        Integrable G μ → Integrable (tensorValue M) η →
        physicalPotential L d ν μ G = physicalStressPotential L d ν η M →
        d ^ j * physicalL1 L (physicalMixed L i l (physicalPotential L d ν μ G) t) ≤
          C * (heatFactor d (ν/d^2) t c i 0 * impulseSize d μ G η M) ∧
        ∀ x, d ^ j * ‖physicalMixed L i l (physicalPotential L d ν μ G) t x‖ ≤
          C * (heatFactor d (ν/d^2) t c i 0 / d^3 * impulseSize d μ G η M) := by
  obtain ⟨A, hA, h₁⟩ := physicalPotential_estimates hc n j
  obtain ⟨B, _, h₂⟩ := physicalStress_estimates hc n j
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  intro i hi l hl L d ν t hd hL ht μ η _ _ G M hG hM he
  obtain ⟨a, a'⟩ := h₁ i hi l hl hd hL ht hG
  obtain ⟨b, b'⟩ := h₂ i hi l hl hd hL ht hM
  rw [← he] at b b'
  have hy := mul_nonneg hd.le (show 0 ≤ ∫ x, ‖G x‖ ∂μ from integral_nonneg fun _ => norm_nonneg _)
  have hz : 0 ≤ tensorMass η M := integral_nonneg fun _ => norm_nonneg _
  have hh := heatFactor_nonneg hd.le (ν/d^2) t c i 0
  have hp := pow_nonneg hd.le j
  constructor
  · refine smaller_mass hA.le hh hy hz
      ((mul_le_mul_of_nonneg_left a hp).trans_eq ?_)
      ((mul_le_mul_of_nonneg_left b hp).trans_eq ?_)
    all_goals rw [← heatFactor_cancel hd _ _ _ _ j]; ring
  · intro x
    refine smaller_mass hA.le (div_nonneg hh (pow_pos hd _).le) hy hz
      ((mul_le_mul_of_nonneg_left (a' x) hp).trans_eq ?_)
      ((mul_le_mul_of_nonneg_left (b' x) hp).trans_eq ?_)
    all_goals rw [← heatFactor_cancel hd _ _ _ _ j]; ring


/-- After summing over ordered partial derivatives, both endpoints share a single constant. -/
theorem mixed_norm_estimates (hc : c < 1/4) (n k : ℕ) :
    ∃ C > (0 : ℝ), ∀ i ≤ n, ∀ {L d ν t : ℝ}, 0 < d → 0 < L → 0 ≤ ν*t →
      ∀ {μ η : Measure Torus} [SFinite μ] [SFinite η] {G : Slice} {M : TensorField},
        Integrable G μ → Integrable (tensorValue M) η →
        physicalPotential L d ν μ G = physicalStressPotential L d ν η M →
        sliceNorm L d k 1 (physicalMixed L i [] (physicalPotential L d ν μ G) t) ≤
          ENNReal.ofReal (C * (heatFactor d (ν/d^2) t c i 0 * impulseSize d μ G η M)) ∧
        sliceNorm L d k ∞ (physicalMixed L i [] (physicalPotential L d ν μ G) t) ≤
          ENNReal.ofReal (C * (heatFactor d (ν/d^2) t c i 0 / d^3 * impulseSize d μ G η M)) := by
  choose C hC hc' using fun j => mixed_order_estimates hc n j
  refine ⟨∑ l ∈ words k, C l.length, Finset.sum_pos (fun l _ => hC _) ⟨[], by simp⟩, ?_⟩
  intro i hi L d ν t hd hL ht μ η _ _ G M hG hM he
  have hs := smooth_physicalMixed_potential hd hL ν t hG i []
  have hb (l : List Axis) := hc' l.length i hi l rfl hd hL ht hG hM he
  rw [Finset.sum_mul, Finset.sum_mul]
  constructor
  · apply sliceNorm_one_of_orders hL hd.le hs
    intro l _
    rw [physicalPartial_mixed_potential hd hL ν t hG]
    exact (hb l).1
  · apply sliceNorm_top_of_orders L hd.le hs
    intro l _
    rw [physicalPartial_mixed_potential hd hL ν t hG]
    exact (hb l).2

/-- Zeroth order in time with atom size Aτ, retaining the exponential of nonnegative heat age without upper-bounding the evolution time. -/
theorem heat_impulse_bounds (hc : c < 1/4) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ {L d ν t A τ : ℝ}, 0 < d → 0 < L → 0 ≤ ν*t →
      ∀ {μ η : Measure Torus} [SFinite μ] [SFinite η] {G : Slice} {M : TensorField},
        Integrable G μ → Integrable (tensorValue M) η →
        physicalPotential L d ν μ G = physicalStressPotential L d ν η M →
        (∫ x, ‖G x‖ ∂μ) ≤ A * τ → tensorMass η M ≤ A * τ →
        sliceNorm L d k 1 (physicalPotential L d ν μ G t) ≤
          ENNReal.ofReal (C * A * d * sigma d * (τ * Real.exp (-(c * (ν/d^2) * t)))) ∧
        sliceNorm L d k ∞ (physicalPotential L d ν μ G t) ≤
          ENNReal.ofReal (C * A / d^2 * sigma d * (τ * Real.exp (-(c * (ν/d^2) * t)))) := by
  obtain ⟨C, hC, hb⟩ := mixed_norm_estimates hc 0 k
  refine ⟨C, hC, ?_⟩
  intro L d ν t A τ hd hL ht μ η _ _ G M hG hM he hG' hM'
  obtain ⟨h₁, h₂⟩ := hb 0 le_rfl hd hL ht hG hM he
  have hb' := impulseSize_le hd hG' hM'
  simp only [physicalMixed_zero, heatFactor, pow_zero, one_mul, div_one] at h₁ h₂
  constructor
  · refine h₁.trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb' (Real.exp_pos _).le) hC.le).trans_eq ?_
    rw [mul_assoc c]; ring
  · refine h₂.trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb' (div_nonneg (Real.exp_pos _).le (pow_pos hd _).le))
      hC.le).trans_eq ?_
    rw [mul_assoc c]; field_simp

end CriticalNS.Damped

end Shard_DampedHeatNorm
