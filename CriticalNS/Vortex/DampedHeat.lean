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

open MeasureTheory CriticalNS.Fourier Set CriticalNS.Scheme
open scoped Real ENNReal NNReal

namespace CriticalNS.Fourier

/-!
## Prior Bands

Dyadic frequency-band estimates for the old velocity in Section 3, where L is
the physical period and r is the physical wavelength. The physical L¹ norm of
the input Δ is L times its integral over the unit torus, retaining exact
kernel moments and band radii at all orders.
-/

variable {m : (Axis → ℤ) → ℂ} {L r B : ℝ} {v : Slice}

theorem FiniteSymbol.norm_partials_laplacian (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hv : SmoothSlice v) (js : List Axis) (x : Torus) :
    ‖partialsSlice js (vectorMultiplier m v) x‖ =
      ‖vectorMultiplier (derivsSymbol js (greenSymbol m)) (laplacianSlice v) x‖ := by
  have hlap {u : Slice} (hu : SmoothSlice u) (k : Axis → ℤ) :
      sliceCoeff (laplacianSlice u) k = -(frequencySquare k : ℂ) • sliceCoeff u k := funext fun i => by
    simp only [sliceCoeff, laplacianSlice_apply, Pi.smul_apply, smul_eq_mul]; exact mFourierCoeff_laplacianX (hu i) k
  have hcomm : vectorMultiplier (greenSymbol m) (laplacianSlice v) =
      laplacianSlice (vectorMultiplier (greenSymbol m) v) :=
    smoothSlice_ext_of_coeff (hm.green.smooth_vector _) (smooth_laplacianSlice (hm.green.smooth_vector v)) fun k => by
      rw [hm.green.coeff_vector, hlap hv, hlap (hm.green.smooth_vector v), hm.green.coeff_vector, smul_comm]
  rw [show vectorMultiplier m v = (-1 : ℝ) • vectorMultiplier (greenSymbol m) (laplacianSlice v) by
      rw [neg_one_smul, hcomm, hm.laplacian_green hz v, neg_neg],
    partialsSlice_smul (hm.green.smooth_vector _), hm.green.partialSlices_vector, neg_one_smul, Pi.neg_apply, norm_neg]

theorem green_band_kernel_L1 (hr : 0 < r) (js : List Axis) :
    (∫ x, |kernel (derivsSymbol js (greenSymbol (bandSymbol r))) x| ∂dx) ≤
      r ^ 2 * kernelMoment (derivsProfile js (greenProfile bandProfile)) 0 / r ^ js.length := by
  have h := annularSupport_bandProfile; have hm := (finite_bandSymbol hr).green
  simpa only [hm.partialXs_kernel, pow_zero, mul_one, one_mul, abs_of_nonneg (sq_nonneg r)] using
    hm.weighted_partialXs (smooth_greenProfile smooth_bandProfile h) h.green.compact hr
      (greenSymbol_eq hr (bandSymbol_sample r)) 0 js

private theorem priorBand_partials_L1 (hr : 0 < r) (hL : 0 < L) (hv : SmoothSlice v) (js : List Axis) :
    L ^ 3 * (∫ x, ‖(L ^ js.length)⁻¹ • partialsSlice js (vectorMultiplier (bandSymbol (r / L)) v) x‖ ∂dx) ≤
      kernelMoment (derivsProfile js (greenProfile bandProfile)) 0 *
        (L * ∫ x, ‖laplacianSlice v x‖ ∂dx) * r ^ 2 / r ^ js.length := by
  have hs := div_pos hr hL; have h := finite_bandSymbol hs
  simp_rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (L ^ js.length)⁻¹),
    h.norm_partials_laplacian (bandSymbol_zero _) hv, integral_const_mul]
  have h1 := ((h.green.derivs js).integral_norm_vector_le (smooth_laplacianSlice hv).integrable).trans
    (mul_le_mul_of_nonneg_right (green_band_kernel_L1 hs js) (integral_nonneg fun _ => norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)).trans_eq
    (by rw [div_pow, div_pow]; field_simp)

private theorem priorBand_partials_LInf (hr : 0 < r) (hL : 0 < L) (hv : SmoothSlice v)
    (js : List Axis) (x : Torus) :
    ‖(L ^ js.length)⁻¹ • partialsSlice js (vectorMultiplier (bandSymbol (r / L)) v) x‖ ≤
      2 ^ (js.length - 2 + (2 - js.length)) * (3 / π) ^ 3 *
        (L * ∫ y, ‖laplacianSlice v y‖ ∂dx) / r ^ (js.length + 1) := by
  have hs := div_pos hr hL; have h := finite_bandSymbol hs; have hv' := (smooth_laplacianSlice hv).integrable
  have hb := norm_density_of_bound hv' (fun y => by
    have ha := annularSupport_bandProfile
    simpa only [heatSymbol_zero, h.green.partialXs_kernel, zero_div, neg_zero, Real.exp_zero, mul_one,
      one_mul, abs_of_nonneg (sq_nonneg (r / L))] using
      h.green.abs_partial_heat ha.green hs le_rfl (greenSymbol_eq hs (bandSymbol_sample (r / L))) js
        (ha.derivs_green_bound norm_bandProfile_le js) y) x
  rw [(h.green.derivs js).vectorDensity_dx hv'] at hb
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (L ^ js.length)⁻¹),
    h.norm_partials_laplacian (bandSymbol_zero _) hv]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq
    (by rw [div_pow r L 2, div_pow r L js.length, pow_succ]; field_simp; ring)

end CriticalNS.Fourier

namespace CriticalNS.Damped

open Chart

/-!
## Intermediate and Far Ranges of the Envelope

The low-frequency drift uses all bands of physical wavelength at least r₀. The
intermediate range [r₀, r₁) is estimated in physical L¹ and the far range
[r₁, ∞) pointwise, with costs depending only on the fixed kernel mass and two
geometric constants.
-/

section

variable {L r r₀ r₁ c R A D B t : ℝ} {p : ℕ} {W : Vec → ℝ} {v : Velocity} {J : Finset ℕ}

/-! Actual envelope on the unit torus, with wavelengths indexed by integers. -/
@[expose] def sumEnvelope (W : Vec → ℝ) (L : ℝ) (J : Finset ℕ) (v : Velocity) (t : ℝ) (x : Torus) : ℝ :=
  ∑ i ∈ J, physicalEnvelope W L (wavelength L i) v t x

private theorem split_sumEnvelope (W : Vec → ℝ) (L : ℝ) (h₀ : 0 < r₀) (h₁ : r₀ ≤ r₁) (v : Velocity) (t : ℝ) :
    sumEnvelope W L (retained L r₀) v t = sumEnvelope W L (middle L r₀ r₁) v t + sumEnvelope W L (retained L r₁) v t :=
  funext fun x => split_retained L h₀ h₁ fun i => physicalEnvelope W L (wavelength L i) v t x

namespace EuclideanEnvelope

theorem mass_nonneg (hw : EuclideanEnvelope W p c R) : 0 ≤ ∫ z, W z := integral_nonneg hw.nonneg

private theorem sumEnvelope_nonneg (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (J : Finset ℕ)
    (v : Velocity) (t : ℝ) (x : Torus) : 0 ≤ sumEnvelope W L J v t x :=
  Finset.sum_nonneg fun i _ => hw.band_nonneg hL (wavelength_pos hL i) v t x

private theorem sumEnvelope_smooth (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (J : Finset ℕ)
    (v : Velocity) (t : ℝ) : SmoothScalar (sumEnvelope W L J v t) :=
  ContDiff.sum fun i _ => envelope_smooth (hw.finite (div_pos (wavelength_pos hL i) hL)) _ _

end EuclideanEnvelope

/-- Intermediate-range mass constant for the fixed kernel. -/
@[expose] def midConstant : ℝ := 2 * (∫ z, positiveKernel z) * kernelMoment (greenProfile bandProfile) 0

/-- Far-range pointwise constant for the fixed kernel. -/
@[expose] def farConstant : ℝ := 4 / 3 * (∫ z, positiveKernel z) * (4 * (3 / π) ^ 3)

theorem midConstant_nonneg : 0 ≤ midConstant :=
  mul_nonneg (mul_nonneg (by norm_num) actual_kernel.mass_nonneg) (kernelMoment_nonneg _ _)
theorem farConstant_nonneg : 0 ≤ farConstant :=
  mul_nonneg (mul_nonneg (by norm_num) actual_kernel.mass_nonneg) (by positivity)

@[expose] def majorant (L r : ℝ) (v : Velocity) (t : ℝ) : Torus → ℝ := sumEnvelope positiveKernel L (retained L r) v t

theorem majorant_wrap (L r : ℝ) (v : Velocity) (t : ℝ) (x : Vec) :
    majorant L r v t (wrap x) = totalEnvelope positiveKernel L (retained L r) (wavelength L) v t x :=
  (bandEnvelope_apply _ _ _ _).symm
theorem majorant_nonneg (hL : 0 < L) (r : ℝ) (v : Velocity) (t : ℝ) (x : Torus) :
    0 ≤ majorant L r v t x := actual_kernel.sumEnvelope_nonneg hL _ v t x
theorem majorant_smooth (hL : 0 < L) (r : ℝ) (v : Velocity) (t : ℝ) :
    SmoothScalar (majorant L r v t) := actual_kernel.sumEnvelope_smooth hL _ v t

private theorem middle_bound (hL : 0 < L) (h₀ : 0 < r₀) (h₁ : 0 ≤ r₁) (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B) :
    L ^ 3 * (∫ x, sumEnvelope positiveKernel L (middle L r₀ r₁) v t x ∂dx) ≤ midConstant * Real.sqrt B * r₁ := by
  have hi (i : ℕ) (_ : i ∈ middle L r₀ r₁) : Integrable (physicalEnvelope positiveKernel L (wavelength L i) v t) dx :=
    ((envelope_smooth (actual_kernel.finite (div_pos (wavelength_pos hL i) hL)) _ _).memLp 1).integrable le_rfl
  unfold sumEnvelope; rw [integral_finsetSum _ hi, Finset.mul_sum]
  have hterm (i : ℕ) (_ : i ∈ middle L r₀ r₁) :
      L ^ 3 * (∫ x, physicalEnvelope positiveKernel L (wavelength L i) v t x ∂dx) ≤
        (∫ z, positiveKernel z) * (kernelMoment (greenProfile bandProfile) 0 * Real.sqrt B) * wavelength L i := by
    have hr := wavelength_pos hL i
    have h1 := priorBand_partials_L1 hr hL hv []
    simp only [List.length_nil, pow_zero, inv_one, one_smul, partialsSlice_nil, derivsProfile, div_one] at h1
    have hK := kernelMoment_nonneg (greenProfile bandProfile) 0
    have hW := actual_kernel.mass_nonneg
    rw [actual_kernel.mass hL hr]
    calc _ = (∫ z, positiveKernel z) * ((wavelength L i)⁻¹ * (L ^ 3 * ∫ y, ‖velocityBand L (wavelength L i) v t y‖ ∂dx)) := by ring
      _ ≤ (∫ z, positiveKernel z) * ((wavelength L i)⁻¹ * (kernelMoment (greenProfile bandProfile) 0 * Real.sqrt B * wavelength L i ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (inv_pos.mpr hr).le) hW
      _ = _ := by field_simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_middle hL h₀ h₁)
    (mul_nonneg actual_kernel.mass_nonneg (mul_nonneg (kernelMoment_nonneg _ _) (Real.sqrt_nonneg _)))).trans_eq
    (by unfold midConstant; ring)

/-- Setting r = r₁ gives the far-range bound, while r = r₀ gives the pointwise bound for the full envelope. -/
private theorem majorant_bound (hL : 0 < L) (hr : 0 < r) (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B) (x : Torus) :
    majorant L r v t x ≤ farConstant * Real.sqrt B * (r ^ 2)⁻¹ := by
  have hterm (i : ℕ) (_ : i ∈ retained L r) :
      physicalEnvelope positiveKernel L (wavelength L i) v t x ≤
        (∫ z, positiveKernel z) * (4 * (3 / π) ^ 3 * Real.sqrt B) * (wavelength L i ^ 2)⁻¹ := by
    have hw := wavelength_pos hL i
    refine ((le_abs_self _).trans (actual_kernel.sup_le hL hw (B := 4 * (3 / π) ^ 3 * Real.sqrt B / wavelength L i)
      (.of_forall fun y => ?_) x)).trans_eq (by field_simp)
    have h := priorBand_partials_LInf hw hL hv [] y; norm_num [partialsSlice_nil] at h; exact h.trans (by gcongr)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_retained_inv_sq hL hr)
    (mul_nonneg actual_kernel.mass_nonneg (by positivity))).trans_eq (by unfold farConstant; ring)

end

/-!
## Coarse–Fine Drift Decomposition

For mean-zero smooth inputs, the full dyadic sum and its derivatives of all
orders converge in L¹ by low-pass reproduction. Consequently, only finite sums
over short-wavelength bands are needed, without assuming pointwise convergence
of the infinite band expansion.
-/

section

open Filter
open scoped Topology

variable {L r B : ℝ} {v : Slice}

@[expose] def priorBand (L : ℝ) (i : ℕ) (v : Slice) : Slice := vectorMultiplier (bandSymbol (wavelength L i / L)) v
@[expose] def coarseVelocity (L r : ℝ) (v : Slice) : Slice := ∑ i ∈ retained L r, priorBand L i v
@[expose] def fineVelocity (L r : ℝ) (v : Slice) : Slice := v - coarseVelocity L r v
@[expose] def physicalPartial (L : ℝ) (l : List Axis) (v : Slice) : Slice := (L ^ l.length)⁻¹ • partialsSlice l v

theorem coarseDrift_apply (L r : ℝ) (V : Velocity) (t : ℝ) (x : Vec) :
    coarseDrift L (retained L r) (wavelength L) V t x = L⁻¹ • coarseVelocity L r (V t) (wrap x) := by
  simp only [coarseDrift, bandDrift, drift, velocityBand, coarseVelocity, priorBand, Finset.sum_apply, Finset.smul_sum]

theorem smooth_oldBand (hL : 0 < L) (i : ℕ) (v : Slice) : SmoothSlice (priorBand L i v) :=
  (finite_bandSymbol (div_pos (wavelength_pos hL i) hL)).smooth_vector v
theorem smooth_coarse (hL : 0 < L) (r : ℝ) (v : Slice) : SmoothSlice (coarseVelocity L r v) :=
  smoothSlice_sum _ fun i _ => smooth_oldBand hL i v
theorem smooth_fine (hL : 0 < L) (r : ℝ) (hv : SmoothSlice v) : SmoothSlice (fineVelocity L r v) :=
  hv.sub (smooth_coarse hL r v)
theorem physicalPartial_integrable (hv : SmoothSlice v) (L : ℝ) (l : List Axis) :
    Integrable (physicalPartial L l v) dx := ((smooth_partialsSlice hv l).smul _).integrable
@[simp] theorem physicalPartial_nil (L : ℝ) (v : Slice) : physicalPartial L [] v = v := by simp [physicalPartial]

theorem physicalPartial_sum {ι : Type} {J : Finset ι} {u : ι → Slice}
    (hu : ∀ i ∈ J, SmoothSlice (u i)) (L : ℝ) (l : List Axis) :
    physicalPartial L l (∑ i ∈ J, u i) = ∑ i ∈ J, physicalPartial L l (u i) := by
  rw [← Finset.sum_coe_sort J, ← Finset.sum_coe_sort J, physicalPartial,
    partialsSlice_sum (V := fun i : J => u i) (fun i => hu i i.property), Finset.smul_sum]; rfl

theorem physicalPartial_sub {f g : Slice} (hf : SmoothSlice f) (hg : SmoothSlice g) (L : ℝ) (l : List Axis) :
    physicalPartial L l (f - g) = physicalPartial L l f - physicalPartial L l g := by
  rw [physicalPartial, partialsSlice_sub hf hg, smul_sub]; rfl

theorem band_prefix (hL : 0 < L) (v : Slice) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), priorBand L i v = vectorMultiplier (lowPassSymbol ((2 : ℝ) ^ n)⁻¹) v := by
  rw [dyadicVector (r := ((2 : ℝ) ^ n)⁻¹) (by positivity) (n := n) (mul_inv_cancel₀ (by positivity)),
    ← Finset.sum_range_reflect (fun i => priorBand L i v)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [priorBand, wavelength, Nat.add_sub_cancel,
    pow_sub₀ _ (by norm_num) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  congr 2; field_simp

/-! In physical L¹, higher-order derivatives of the full dyadic sum likewise converge to the original derivatives. -/
theorem physicalPartial_limit (hL : 0 < L) (hv : SmoothSlice v) (hz : (∫ x, v x ∂dx) = 0) (l : List Axis) :
    Tendsto (fun n => physicalL1 L
      ((∑ i ∈ Finset.range (n + 1), physicalPartial L l (priorBand L i v)) - physicalPartial L l v)) atTop (𝓝 0) := by
  have hcomm {m : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m) (p : List Axis) :
      partialsSlice p (vectorMultiplier m v) = vectorMultiplier m (partialsSlice p v) := by
    induction p with | nil => rfl | cons i p ih => rw [partialsSlice_cons, ih, ← hm.vector_partialSlice (smooth_partialsSlice hv p)]; rfl
  have hmean : (∫ x, partialsSlice l v x ∂dx) = 0 := by
    cases l with | nil => exact hz | cons j l => exact integral_partialSlice (smooth_partialsSlice hv l) j
  have hpref (n : ℕ) : ∑ i ∈ Finset.range (n + 1), physicalPartial L l (priorBand L i v) =
      (L ^ l.length)⁻¹ • vectorMultiplier (lowSymbol ((2 : ℝ) ^ n)⁻¹) (partialsSlice l v) := by
    rw [← physicalPartial_sum (u := fun i => priorBand L i v) (fun i _ => smooth_oldBand hL i v),
      band_prefix hL, physicalPartial, hcomm (finite_lowPassSymbol (by positivity)),
      vector_lowPass_of_mean_zero (by positivity) (smooth_partialsSlice hv l).integrable hmean]
  have ht : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h := tendsto_integral_norm_low_sub (smooth_partialsSlice hv l).integrable (fun _ => by positivity) ht
  simp_rw [hpref, physicalPartial, ← smul_sub, physicalL1, Pi.smul_apply, norm_smul, integral_const_mul, Pi.sub_apply]
  simpa only [mul_zero] using (h.const_mul ‖(L ^ l.length)⁻¹‖).const_mul (L ^ 3)

/-- Triangle inequality in physical L¹ for finite sums. -/
theorem physicalL1_sum_le {J : Finset ℕ} {f : ℕ → Slice} (hL : 0 < L) (hf : ∀ i ∈ J, Integrable (f i) dx) :
    physicalL1 L (∑ i ∈ J, f i) ≤ ∑ i ∈ J, physicalL1 L (f i) := by
  unfold physicalL1; rw [← Finset.mul_sum, ← integral_finsetSum J fun i hi => (hf i hi).norm]
  exact mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (integrable_finsetSum J fun i hi => (hf i hi).norm)
    (.of_forall fun x => by simp only [Finset.sum_apply]; exact norm_sum_le _ _)) (pow_pos hL _).le

theorem physicalL1_sub_le (hL : 0 < L) {f g h : Slice}
    (hf : Integrable f dx) (hg : Integrable g dx) (hh : Integrable h dx) :
    physicalL1 L (f - g) ≤ physicalL1 L (h - f) + physicalL1 L (h - g) := by
  unfold physicalL1; rw [← mul_add, ← integral_add (hh.sub hf).norm (hh.sub hg).norm]
  refine mul_le_mul_of_nonneg_left (integral_mono (hf.sub hg).norm ((hh.sub hf).norm.add (hh.sub hg).norm) fun x => ?_)
    (pow_pos hL _).le
  simp only [Pi.sub_apply]; rw [norm_sub_rev (h x) (f x)]; simpa only [dist_eq_norm] using dist_triangle (f x) (h x) (g x)

/-- Unified L¹ tail bound for short-wavelength derivatives of order `l.length < 2`. -/
private theorem fine_order_L1 (hL : 0 < L) (hr : 0 < r) (hv : SmoothSlice v) (hz : (∫ x, v x ∂dx) = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) (l : List Axis) (hl : l.length < 2) :
    physicalL1 L (physicalPartial L l (fineVelocity L r v)) ≤
      (2 ^ (2 - l.length) / (2 ^ (2 - l.length) - 1)) *
        kernelMoment (derivsProfile l (greenProfile bandProfile)) 0 * Real.sqrt B * r ^ (2 - l.length) := by
  let f (i : ℕ) := physicalPartial L l (priorBand L i v)
  have hi (i : ℕ) : Integrable (f i) dx := physicalPartial_integrable (smooth_oldBand hL i v) L l
  have hsum (J : Finset ℕ) : Integrable (∑ i ∈ J, f i) dx := integrable_finsetSum' J fun i _ => hi i
  have hC := kernelMoment_nonneg (derivsProfile l (greenProfile bandProfile)) 0
  have hband (i : ℕ) : physicalL1 L (f i) ≤
      kernelMoment (derivsProfile l (greenProfile bandProfile)) 0 * Real.sqrt B * wavelength L i ^ (2 - l.length) := by
    have hw := wavelength_pos hL i
    refine (priorBand_partials_L1 hw hL hv l).trans ?_
    rw [mul_div_assoc, div_eq_mul_inv, ← pow_sub₀ _ hw.ne' (by omega : l.length ≤ 2)]; gcongr
  rw [fineVelocity, physicalPartial_sub hv (smooth_coarse hL r v), coarseVelocity,
    physicalPartial_sum (u := fun i => priorBand L i v) (fun i _ => smooth_oldBand hL i v)]
  refine ge_of_tendsto (by simpa only [zero_add] using (physicalPartial_limit hL hv hz l).add_const _) ?_
  filter_upwards [eventually_ge_atTop ((retained L r).sup id)] with n hn
  have hsub : retained L r ⊆ Finset.range (n + 1) :=
    (retained L r).subset_range_sup_succ.trans (Finset.range_mono (Nat.succ_le_succ hn))
  refine (physicalL1_sub_le hL (physicalPartial_integrable hv L l) (hsum _) (hsum _)).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_sdiff_eq_sub hsub]
  refine ((physicalL1_sum_le hL fun i _ => hi i).trans (Finset.sum_le_sum fun i _ => hband i)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_wavelength_pow_le (by omega) hL hr.le fun i hi =>
    (lt_of_not_ge fun h => (Finset.mem_sdiff.mp hi).2 ((mem_retained hr).mpr h)).le)
    (mul_nonneg hC (Real.sqrt_nonneg _))).trans_eq (by ring)

theorem fine_L1 (hL : 0 < L) (hr : 0 < r) (hv : SmoothSlice v) (hz : (∫ x, v x ∂dx) = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) :
    physicalL1 L (fineVelocity L r v) ≤ 4 / 3 * kernelMoment (greenProfile bandProfile) 0 * Real.sqrt B * r ^ 2 := by
  have h := fine_order_L1 hL hr hv hz hΔ [] (by decide); norm_num [derivsProfile] at h; exact h

theorem fine_gradient_L1 (hL : 0 < L) (hr : 0 < r) (hv : SmoothSlice v) (hz : (∫ x, v x ∂dx) = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) (j : Axis) :
    physicalL1 L (physicalPartial L [j] (fineVelocity L r v)) ≤
      2 * kernelMoment (derivsProfile [j] (greenProfile bandProfile)) 0 * Real.sqrt B * r := by
  have h := fine_order_L1 hL hr hv hz hΔ [j] (by simp); norm_num at h; exact h

theorem sum_retained_inv_pow (hL : 0 < L) (hr : 0 < r) (n : ℕ) :
    ∑ i ∈ retained L r, ((wavelength L i) ^ (n + 1))⁻¹ ≤ (2 ^ (n + 1) / (2 ^ (n + 1) - 1)) * (r ^ (n + 1))⁻¹ :=
  sum_retained_inv_pow_le (Nat.succ_pos n) hL hr

/-- Order j retains j + 1 negative powers of r together with the exact geometric constant. -/
theorem coarse_LInf (hL : 0 < L) (hr : 0 < r) (hv : SmoothSlice v)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ Real.sqrt B) (l : List Axis) (x : Torus) :
    ‖physicalPartial L l (coarseVelocity L r v) x‖ ≤
      (2 ^ (l.length - 2 + (2 - l.length)) * (3 / π) ^ 3 * Real.sqrt B) *
        (2 ^ (l.length + 1) / (2 ^ (l.length + 1) - 1) * (r ^ (l.length + 1))⁻¹) := by
  have hband (i : ℕ) : ‖physicalPartial L l (priorBand L i v) x‖ ≤
      (2 ^ (l.length - 2 + (2 - l.length)) * (3 / π) ^ 3 * Real.sqrt B) * (wavelength L i ^ (l.length + 1))⁻¹ := by
    have hw := wavelength_pos hL i
    refine (priorBand_partials_LInf hw hL hv l x).trans ?_; rw [div_eq_mul_inv]; gcongr
  rw [coarseVelocity, physicalPartial_sum (u := fun i => priorBand L i v) (fun i _ => smooth_oldBand hL i v), Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hband i).trans ?_)
  rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_retained_inv_pow hL hr l.length) (by positivity)

end

/-!
## Single-Term Damping Pairing

The splitting scale between intermediate and far ranges may be any positive
number: when it lies below the minimal wavelength of the coarse drift, the
intermediate range is empty and the far-range estimate still yields the full
bound. This allows optimizing the splitting scale without modifying the drift
or envelope.
-/

section

variable {L r r₀ r₁ A U B t : ℝ} {v : Velocity}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Torus → E}

/-- Balanced envelope cost: z is a free positive parameter adjusting the fixed
constants of the two terms, preserving the exact zero bound whenever either norm
of the input vanishes. -/
theorem pairing_interpolation {z : ℝ} (hz : 0 < z) (hL : 0 < L) (h₀ : 0 < r₀) (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B)
    (hY : Integrable Y dx) (hU : ∀ᵐ x ∂dx, ‖Y x‖ ≤ U) (hA : L ^ 3 * (∫ x, ‖Y x‖ ∂dx) ≤ A) :
    L ^ 3 * (∫ x, ‖majorant L r₀ v t x • Y x‖ ∂dx) ≤
      (midConstant * z + farConstant * (z ^ 2)⁻¹) * Real.sqrt B * (U ^ (2 / 3 : ℝ) * A ^ (1 / 3 : ℝ)) := by
  have hu : 0 ≤ U := let ⟨_, hx⟩ := hU.exists; (norm_nonneg _).trans hx
  have ha : 0 ≤ A := (mul_nonneg (pow_pos hL 3).le (integral_nonneg fun _ => norm_nonneg _)).trans hA
  by_cases hpos : 0 < U ∧ 0 < A
  · set r := (A / U) ^ (1 / 3 : ℝ); set r₁ := z * r
    have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hpos.2 hpos.1) _
    have h₁ : 0 < r₁ := mul_pos hz hr
    let M := sumEnvelope positiveKernel L (middle L r₀ r₁) v t
    let D := farConstant * Real.sqrt B * (r₁ ^ 2)⁻¹
    have hD : 0 ≤ D := mul_nonneg (mul_nonneg farConstant_nonneg (Real.sqrt_nonneg _)) (by positivity)
    have hi : Integrable M dx := ((actual_kernel.sumEnvelope_smooth hL _ _ _).memLp 1).integrable le_rfl
    have hsplit (x : Torus) : majorant L r₀ v t x ≤ M x + majorant L r₁ v t x := by
      rcases le_total r₀ r₁ with h | h
      · exact (congrFun (split_sumEnvelope positiveKernel L h₀ h v t) x).le
      · exact ((show majorant L r₀ v t x ≤ majorant L r₁ v t x by
          unfold majorant; rw [split_sumEnvelope _ _ h₁ h, Pi.add_apply]
          exact le_add_of_nonneg_left (actual_kernel.sumEnvelope_nonneg hL _ _ _ _))).trans
          (le_add_of_nonneg_left (actual_kernel.sumEnvelope_nonneg hL _ _ _ _))
    have hpair : L ^ 3 * (∫ x, ‖majorant L r₀ v t x • Y x‖ ∂dx) ≤
        midConstant * Real.sqrt B * r₁ * U + D * A := by
      have h := integral_mono_ae (hY.smul_of_top_right ((majorant_smooth hL r₀ v t).memLp ∞)).norm
        ((hi.mul_const U).add (hY.norm.const_mul D)) (hU.mono fun x hx => by
          change ‖majorant L r₀ v t x • Y x‖ ≤ M x * U + D * ‖Y x‖
          rw [norm_smul, Real.norm_of_nonneg (majorant_nonneg hL _ _ _ _)]
          refine (mul_le_mul_of_nonneg_right (hsplit x) (norm_nonneg _)).trans ?_
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hx (actual_kernel.sumEnvelope_nonneg hL _ _ _ _))
            (mul_le_mul_of_nonneg_right (majorant_bound hL h₁ hv hΔ x) (norm_nonneg _)))
      simp only [Pi.add_apply] at h
      rw [integral_add (hi.mul_const U) (hY.norm.const_mul D), integral_mul_const, integral_const_mul] at h
      refine (mul_le_mul_of_nonneg_left h (pow_pos hL 3).le).trans ?_
      rw [mul_add, ← mul_assoc, mul_left_comm (L ^ 3) D]
      exact add_le_add (mul_le_mul_of_nonneg_right (middle_bound hL h₀ h₁.le hv hΔ) hu) (mul_le_mul_of_nonneg_left hA hD)
    have hc : r ^ 3 = A / U := by rw [← Real.rpow_mul_natCast (div_pos hpos.2 hpos.1).le]; norm_num
    have hU' : r * U = U ^ (2 / 3 : ℝ) * A ^ (1 / 3 : ℝ) := by
      unfold r; rw [Real.div_rpow hpos.2.le hpos.1.le, div_mul_eq_mul_div, div_eq_iff (Real.rpow_pos_of_pos hpos.1 _).ne']
      calc A ^ (1 / 3 : ℝ) * U = (U ^ (2 / 3 : ℝ) * U ^ (1 / 3 : ℝ)) * A ^ (1 / 3 : ℝ) := by
              rw [← Real.rpow_add hpos.1, mul_comm]; norm_num
        _ = _ := by ring
    have hA' : (r ^ 2)⁻¹ * A = r * U := by
      rw [← div_eq_inv_mul, div_eq_iff (pow_pos hr _).ne']; exact ((div_eq_iff hpos.1.ne').mp hc.symm).trans (by ring)
    refine hpair.trans_eq ?_
    simp only [D, r₁]; rw [← hU', mul_pow, mul_inv, mul_assoc _ _ A, mul_assoc _ _ A, hA']; ring
  · have hzero : ∀ᵐ x ∂dx, ‖Y x‖ = 0 := by
      rcases hu.eq_or_lt with hu' | hu'
      · exact hU.mono fun _ hx => le_antisymm (hx.trans hu'.ge) (norm_nonneg _)
      · have ha' : A = 0 := le_antisymm (not_lt.mp fun h => hpos ⟨hu', h⟩) ha
        exact (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ => norm_nonneg _) hY.norm).mp <|
          le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero]; exact hA.trans ha'.le) (pow_pos hL 3))
            (integral_nonneg fun _ => norm_nonneg _)
    rw [integral_congr_ae (g := (0 : Torus → ℝ)) (hzero.mono fun _ hx => by simp only [norm_smul, hx, mul_zero, Pi.zero_apply])]
    simp only [Pi.zero_apply, integral_zero, mul_zero]
    have := midConstant_nonneg; have := farConstant_nonneg; positivity

end

end CriticalNS.Damped

/-!
## Raw Exponents of the Damping Pairing

The splitting wavelength is taken as B^α d and the time-window length as B^(−β).
Both terms retain separate constants for the envelope and data before
substituting α = 11/20, β = 3/2, and the minimal wavelength exponent γ₂ = 1/100.
-/

section

namespace CriticalNS.Damped

variable {B d : ℝ}

/-! Long-wavelength gain of a single band. -/
@[expose] def sigma (d : ℝ) : ℝ := min 1 d⁻¹

theorem sigma_pos (hd : 0 < d) : 0 < sigma d := lt_min zero_lt_one (inv_pos.mpr hd)
theorem sigma_le_one (d : ℝ) : sigma d ≤ 1 := min_le_left _ _
theorem mul_sigma_le_one (hd : 0 < d) : d * sigma d ≤ 1 :=
  (mul_le_mul_of_nonneg_left (min_le_right _ _) hd.le).trans_eq (mul_inv_cancel₀ hd.ne')

theorem inv_le_of_cutoff {γ : ℝ} (hB : 0 < B) (hd : B ^ (-γ) ≤ d) : d⁻¹ ≤ B ^ γ := by
  rw [Real.rpow_neg hB.le] at hd
  exact (inv_anti₀ (inv_pos.mpr (Real.rpow_pos_of_pos hB _)) hd).trans_eq (inv_inv _)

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

end

namespace CriticalNS.Damped

open Chart

/-!
## Physical Pairing

Section 3: sums the moduli of ordered partial derivatives before pairing
with a shared spatial splitting scale; the total L¹ cost transfers by equality
without multiplying by the number of derivatives.
-/

section

variable {g : List Axis → Slice} {L d r₀ z t U A B : ℝ} {k : ℕ} {v : Velocity}

@[expose] def jetMass (d : ℝ) (k : ℕ) (g : List Axis → Slice) (x : Torus) : ℝ :=
  ∑ j ∈ words k, ‖d ^ j.length • g j x‖

theorem jetMass_nonneg (d : ℝ) (k : ℕ) (g : List Axis → Slice) (x : Torus) : 0 ≤ jetMass d k g x :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem jetMass_integrable (d : ℝ) (hg : ∀ j ∈ words k, Integrable (g j) dx) : Integrable (jetMass d k g) dx :=
  integrable_finsetSum _ fun j hj => ((hg j hj).smul (d ^ j.length)).norm

theorem jetMass_smul (m : Torus → ℝ) (d : ℝ) (k : ℕ) (g : List Axis → Slice) (x : Torus) :
    jetMass d k (fun j y => m y • g j y) x = ‖m x • jetMass d k g x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (jetMass_nonneg _ _ _ _)]; unfold jetMass; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [smul_comm, norm_smul (m x)]

theorem physicalNorm_one_jetMass (hL : 0 < L) (hd : 0 ≤ d) (hg : ∀ j ∈ words k, Integrable (g j) dx) :
    physicalNorm L d k 1 g = ENNReal.ofReal (L ^ 3 * ∫ x, jetMass (d / L) k g x ∂dx) := by
  have hi (j : List Axis) (hj : j ∈ words k) : Integrable (fun x => ‖(d / L) ^ j.length • g j x‖) dx :=
    ((hg j hj).smul ((d / L) ^ j.length)).norm
  rw [physicalNorm_one hL hd, ENNReal.ofReal_pow hL.le, weightedNorm, Finset.mul_sum]
  unfold jetMass
  rw [integral_finsetSum _ hi, Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (pow_nonneg hL.le _) (integral_nonneg fun _ => norm_nonneg _)]
  exact Finset.sum_congr rfl fun j hj => weighted_order_physical (hg j hj) hL.le (div_nonneg hd hL.le) j.length

theorem jetMass_ae_le_top (hL : 0 < L) (hd : 0 ≤ d) (hg : ∀ j ∈ words k, Integrable (g j) dx) :
    ∀ᵐ x ∂dx, ENNReal.ofReal (jetMass (d / L) k g x) ≤ physicalNorm L d k ∞ g := by
  filter_upwards [ae_all_iff.mpr fun j => ae_le_eLpNormEssSup (f := g j)] with x hx
  rw [physicalNorm_top hL hd, weightedNorm, jetMass, ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (div_nonneg hd hL.le) _),
    ENNReal.ofReal_mul (pow_nonneg (div_nonneg hd hL.le) _), ENNReal.ofReal_pow (div_nonneg hd hL.le),
    ofReal_norm, eLpNorm_exponent_top (hg j hj).aestronglyMeasurable]
  exact mul_le_mul_right (hx j) _

/-- Any scalar pairing estimate lifts directly to the sum of moduli of spatial derivatives
without changing the splitting scale across orders. -/
theorem physicalNorm_pair_of_estimate {m : Torus → ℝ} {Q : ℝ}
    (hL : 0 < L) (hd : 0 ≤ d) (hm : MemLp m ∞ dx) (hg : ∀ j ∈ words k, Integrable (g j) dx)
    (hU : 0 ≤ U) (hA : 0 ≤ A)
    (htop : physicalNorm L d k ∞ g ≤ ENNReal.ofReal U) (hone : physicalNorm L d k 1 g ≤ ENNReal.ofReal A)
    (hest : ∀ Y : Torus → ℝ, Integrable Y dx → (∀ᵐ x ∂dx, ‖Y x‖ ≤ U) →
      L ^ 3 * (∫ x, ‖Y x‖ ∂dx) ≤ A → L ^ 3 * (∫ x, ‖m x • Y x‖ ∂dx) ≤ Q) :
    physicalNorm L d k 1 (fun j x => m x • g j x) ≤ ENNReal.ofReal Q := by
  rw [physicalNorm_one_jetMass (g := fun j x => m x • g j x) hL hd fun j hj => (hg j hj).smul_of_top_right hm]
  simp_rw [jetMass_smul]
  refine ENNReal.ofReal_le_ofReal (hest _ (jetMass_integrable _ hg)
    ((jetMass_ae_le_top hL hd hg).mono fun x hx => by
      rw [Real.norm_of_nonneg (jetMass_nonneg _ _ _ _)]; exact (ENNReal.ofReal_le_ofReal_iff hU).mp (hx.trans htop)) ?_)
  simp_rw [Real.norm_of_nonneg (jetMass_nonneg (d / L) k g _)]
  rw [physicalNorm_one_jetMass hL hd hg] at hone
  exact (ENNReal.ofReal_le_ofReal_iff hA).mp hone

theorem physicalNorm_interpolation (hz : 0 < z) (hL : 0 < L) (hd : 0 ≤ d) (h₀ : 0 < r₀) (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B) (hg : ∀ j ∈ words k, Integrable (g j) dx)
    (hU : 0 ≤ U) (hA : 0 ≤ A)
    (htop : physicalNorm L d k ∞ g ≤ ENNReal.ofReal U) (hone : physicalNorm L d k 1 g ≤ ENNReal.ofReal A) :
    physicalNorm L d k 1 (fun j x => majorant L r₀ v t x • g j x) ≤
      ENNReal.ofReal ((midConstant * z + farConstant * (z ^ 2)⁻¹) * Real.sqrt B *
        (U ^ (2 / 3 : ℝ) * A ^ (1 / 3 : ℝ))) :=
  physicalNorm_pair_of_estimate hL hd ((majorant_smooth hL r₀ v t).memLp ∞)
    hg hU hA htop hone fun _ => pairing_interpolation hz hL h₀ hv hΔ

/-!
## Physical Commutator

Section 3: actual low-frequency drift, fixed envelope, and physical diffusion commutator.
-/

open PDE.Analysis
open scoped ContDiff

variable {L d r₀ z t U A B a b s : ℝ} {k : ℕ} {v : Velocity} {f : Slice}

/-- Uses the physical Laplacian L⁻²Δ and the actual fixed damping coefficient. -/
@[expose] def physicalCommutator (L r₀ : ℝ) (v : Velocity) (t : ℝ) (f : Slice) : Slice :=
  (L ^ 2)⁻¹ • diffusionCommutator (coarseDrift L (retained L r₀) (wavelength L) v)
    (fun r y => fixedDamping * totalEnvelope positiveKernel L (retained L r₀) (wavelength L) v r y) t f

@[expose] def commutatorCost (k : ℕ) : ℝ≥0∞ :=
  ∑ l ∈ words k, ENNReal.ofReal (diffusionLoss fixedDamping (envelopeCosts 36 4) (velocityCosts 36 lowerMass) l.length)

theorem commutatorCost_ne_top (k : ℕ) : commutatorCost k ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top

/-- The fixed-time physical commutator bound requires neither time regularity, divergence-freeness, nor norms of the old velocity. -/
theorem physicalCommutator_bound (hL : 0 < L) (hd : 0 < d) (h₀ : d ≤ r₀) (hf : SmoothSlice f)
    (v : Velocity) (t : ℝ) (k : ℕ) :
    SmoothSlice (physicalCommutator L r₀ v t f) ∧
    ENNReal.ofReal d ^ 2 * physicalNorm L d k 1 (fun j => partialsSlice j (physicalCommutator L r₀ v t f)) ≤
    commutatorCost k * physicalNorm L d (2 + k) 1 (fun j y => majorant L r₀ v t y • partialsSlice j f y) := by
  let J := retained L r₀; let u := coarseDrift L J (wavelength L) v; let M := totalEnvelope positiveKernel L J (wavelength L) v
  have hρ (j : ℕ) (hj : j ∈ J) : d ≤ wavelength L j := h₀.trans ((mem_retained (hd.trans_le h₀)).mp hj)
  have hsat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → Vec → E}
      (hF : ContDiff ℝ (⊤ : ℕ∞) (F t)) : SpatiallySmooth F (Icc t t) := fun n =>
    (isSmoothFamilyOn_const (contDiff_infty.mp hF n)).congr fun _ hr => by rw [le_antisymm hr.2 hr.1]
  have hu : SpatiallySmooth u (Icc t t) := hsat <| by
    rw [show u t = fun x => ∑ j ∈ J, drift L (velocityBand L (wavelength L j) v) t x from
      funext fun _ => by simp only [u, coarseDrift, bandDrift, Finset.sum_apply]]
    exact ContDiff.sum fun j hj =>
      (smooth_wrap_slice ((finite_bandSymbol (div_pos (hd.trans_le (hρ j hj)) hL)).smooth_vector _)).const_smul _
  have hM : SpatiallySmooth M (Icc t t) := hsat <|
    (show (majorant L r₀ v t ∘ wrap) = M t from funext (majorant_wrap L r₀ v t)) ▸ smooth_wrap (majorant_smooth hL r₀ v t)
  have hp : PeriodicOn u (Icc t t) := by rw [show u = bandDrift L J _ from rfl, bandDrift_eq]; exact periodic_drift _ _ _
  have hq : PeriodicOn M (Icc t t) := periodic_bandEnvelope _ _ _
  have hb := diffusion_weighted_bound hu hM hp hq ⟨le_rfl, le_rfl⟩ hf (div_pos hd hL).le
    (zero_le_one.trans (dampingCoeff_ge 36 lowerMass 4)) (envelopeCosts_nonneg 36 4)
    (velocityCosts_nonneg 36 lowerMass_pos.le) (actual_kernel.majorized hL hd hρ v (2 + k) t) (n := k) le_rfl (p := 1) le_rfl
  simp_rw [show ∀ y : Torus, M t (rep y) = majorant L r₀ v t y from fun y =>
    (majorant_wrap L r₀ v t (rep y)).symm.trans (congrArg _ (wrap_rep y))] at hb
  have hD := smooth_diffusionCommutator hu (hM.scaled fixedDamping) hp (hq.scaled fixedDamping) ⟨le_rfl, le_rfl⟩ hf
  refine ⟨hD.smul _, ?_⟩
  rw [physicalCommutator, physicalNorm_one hL hd.le, physicalNorm_one hL hd.le,
    show weightedNorm (d / L) k 1 (fun l => partialsSlice l ((L ^ 2)⁻¹ • diffusionCommutator u _ t f)) =
      ‖(L ^ 2)⁻¹‖ₑ * weightedNorm (d / L) k 1 (fun l => partialsSlice l (diffusionCommutator u _ t f)) by
      rw [weightedNorm, weightedNorm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [partialsSlice_smul hD, eLpNorm_const_smul, mul_left_comm],
    mul_left_comm (ENNReal.ofReal d ^ 2), ← mul_assoc (ENNReal.ofReal d ^ 2), ← ofReal_norm,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg L)), ← ENNReal.ofReal_pow hd.le,
    ← ENNReal.ofReal_mul (sq_nonneg d), ← div_eq_mul_inv, ← div_pow, ENNReal.ofReal_pow (div_nonneg hd.le hL.le),
    mul_left_comm (commutatorCost k)]
  exact mul_le_mul_right hb _

private theorem solution_smooth_bound (hL : 0 < L) (hd : 0 < d) (h₀ : d ≤ r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (hvsm : ∀ r ∈ Icc a b, SmoothSlice (v r))
    (hdiv : ∀ r ∈ Icc a b, divergenceX (v r) = 0) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hk : k ≤ 6) {q : ℝ≥0∞} (hq : 1 ≤ q) (hf : SmoothSlice f) :
    SmoothSlice (solution L (retained L r₀) (wavelength L) v a b t s f) ∧
    physicalNorm L d k q (fun l => partialsSlice l (solution L (retained L r₀) (wavelength L) v a b t s f)) ≤
      normCost k * physicalNorm L d k q (fun l => partialsSlice l f) := by
  have hρ (j : ℕ) (hj : j ∈ retained L r₀) : d ≤ wavelength L j := h₀.trans ((mem_retained (hd.trans_le h₀)).mp hj)
  obtain ⟨hu, hm, hpu, hpm, _, hfield, htr⟩ := actual_kernel.regular hL (fun j hj => hd.trans_le (hρ j hj)) hv hvsm hdiv
  have hc : 1 ≤ fixedDamping := dampingCoeff_ge 36 lowerMass 4
  have hc' : 0 < fixedDamping := zero_lt_one.trans_le hc
  refine ⟨smooth_advect hfield hu (hm.scaled fixedDamping) hpu (hpm.scaled fixedDamping) hs ht hf, ?_⟩
  have hb := advect_bound hfield hu hm hpu hpm htr hs ht hst hf (div_pos hd hL).le hc'.le (inv_pos.mpr hc')
    (inv_le_one_of_one_le₀ hc) (envelopeCosts_nonneg 36 4) (velocityCosts_nonneg 36 lowerMass_pos.le) (k := k)
    (by linarith [fixedDamping_reserve hk]) (fun r _ => actual_kernel.majorized hL hd hρ v k r) hq
  rw [physicalNorm_eq hL hd.le, physicalNorm_eq hL hd.le, mul_left_comm (normCost k)]
  rw [factor_eq, inv_inv] at hb; exact mul_le_mul_right hb _

/-- Taking the pairing at intermediate time s as input preserves the same interpolation exponent after applying U(t, s). -/
theorem solution_commutator_bound (hz : 0 < z) (hL : 0 < L) (hd : 0 < d) (h₀ : d ≤ r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (hvsm : ∀ r ∈ Icc a b, SmoothSlice (v r))
    (hdiv : ∀ r ∈ Icc a b, divergenceX (v r) = 0) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hk : k ≤ 6) (hΔ : L * (∫ x, ‖laplacianSlice (v s) x‖ ∂dx) ≤ Real.sqrt B)
    (hf : SmoothSlice f) (hU : 0 ≤ U) (hA : 0 ≤ A)
    (htop : physicalNorm L d (2 + k) ⊤ (fun j => partialsSlice j f) ≤ ENNReal.ofReal U)
    (hone : physicalNorm L d (2 + k) 1 (fun j => partialsSlice j f) ≤ ENNReal.ofReal A) :
    ENNReal.ofReal d ^ 2 * physicalNorm L d k 1
      (fun j => partialsSlice j (solution L (retained L r₀) (wavelength L) v a b t s
        (physicalCommutator L r₀ v s f))) ≤
    normCost k * (commutatorCost k * ENNReal.ofReal
      ((midConstant * z + farConstant * (z ^ 2)⁻¹) * Real.sqrt B * (U ^ (2 / 3 : ℝ) * A ^ (1 / 3 : ℝ)))) := by
  have hcomm := physicalCommutator_bound hL hd h₀ hf v s k
  refine (mul_le_mul_right (solution_smooth_bound hL hd h₀ hv hvsm hdiv hs ht hst hk (le_refl (1 : ℝ≥0∞)) hcomm.1).2 _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (hcomm.2.trans <| mul_le_mul_right
    (physicalNorm_interpolation hz hL hd.le (hd.trans_le h₀) (hvsm s hs) hΔ (g := fun j => partialsSlice j f)
      (fun j _ => (smooth_partialsSlice hf j).integrable) hU hA htop hone) _) _

end

/-!
## Finite-Sum Operations for Physically Weighted Spatial Norms

Signed blocks are combined as needed before taking absolute values. The sum
inequality also applies to L∞, where it is used only to combine distinct blocks
while preserving cancellation within each block.
-/

section

variable {ι : Type} {J : Finset ι} {L d : ℝ} {k : ℕ} {q : ℝ≥0∞} {f : Slice}

/-! Uses the actual partial derivatives for smooth slices. -/
@[expose] def sliceNorm (L d : ℝ) (k : ℕ) (q : ℝ≥0∞) (f : Slice) : ℝ≥0∞ :=
  physicalNorm L d k q (fun l => partialsSlice l f)

theorem sliceNorm_eq (L d : ℝ) (k : ℕ) (q : ℝ≥0∞) (f : Slice) :
    sliceNorm L d k q f = ∑ l ∈ words k, ENNReal.ofReal d ^ l.length * eLpNorm (physicalPartial L l f) q (boxVolume L⁻¹) := by
  simp only [sliceNorm, physicalNorm, physicalPartial, inv_pow]

theorem sliceNorm_smul (L d : ℝ) (k : ℕ) (q : ℝ≥0∞) (hf : SmoothSlice f) (z : ℝ) :
    sliceNorm L d k q (z • f) = ENNReal.ofReal |z| * sliceNorm L d k q f := by
  rw [sliceNorm, sliceNorm, physicalNorm, physicalNorm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [partialsSlice_smul hf, smul_comm _ z, eLpNorm_const_smul z, ← ofReal_norm, Real.norm_eq_abs, mul_left_comm]

theorem sliceNorm_neg (L d : ℝ) (k : ℕ) (q : ℝ≥0∞) (hf : SmoothSlice f) :
    sliceNorm L d k q (-f) = sliceNorm L d k q f := by rw [← neg_one_smul ℝ, sliceNorm_smul _ _ _ _ hf]; simp
theorem smooth_negative (hf : SmoothSlice f) : SmoothSlice (-f) := by rw [← neg_one_smul ℝ]; exact hf.smul _

theorem sliceNorm_sum_le (L d : ℝ) (k : ℕ) (hq : 1 ≤ q) {Z : ι → Slice} (hZ : ∀ i ∈ J, SmoothSlice (Z i)) :
    sliceNorm L d k q (∑ i ∈ J, Z i) ≤ ∑ i ∈ J, sliceNorm L d k q (Z i) := by
  simp only [sliceNorm, physicalNorm]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun _ _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_coe_sort J,
    partialsSlice_sum (V := fun i : J => Z i) (fun i => hZ i i.property), Finset.smul_sum, ← Finset.sum_coe_sort J]
  exact mul_le_mul_right (eLpNorm_sum_le hq) _

theorem sliceNorm_sum_of_bounds (L d : ℝ) (k : ℕ) (hq : 1 ≤ q) {Z : ι → Slice} {A : ι → ℝ}
    (hZ : ∀ i ∈ J, SmoothSlice (Z i)) (hA : ∀ i ∈ J, 0 ≤ A i)
    (hb : ∀ i ∈ J, sliceNorm L d k q (Z i) ≤ ENNReal.ofReal (A i)) :
    sliceNorm L d k q (∑ i ∈ J, Z i) ≤ ENNReal.ofReal (∑ i ∈ J, A i) := by
  rw [ENNReal.ofReal_sum_of_nonneg hA]; exact (sliceNorm_sum_le L d k hq hZ).trans (Finset.sum_le_sum hb)

theorem sliceNorm_one_eq (hL : 0 < L) (hd : 0 ≤ d) (k : ℕ) (hf : SmoothSlice f) :
    sliceNorm L d k 1 f = ENNReal.ofReal (∑ l ∈ words k, d ^ l.length * physicalL1 L (physicalPartial L l f)) := by
  have hnn (l : List Axis) (_ : l ∈ words k) : 0 ≤ d ^ l.length * physicalL1 L (physicalPartial L l f) :=
    mul_nonneg (pow_nonneg hd _) (mul_nonneg (pow_pos hL _).le (integral_nonneg fun _ => norm_nonneg _))
  rw [sliceNorm_eq L, ENNReal.ofReal_sum_of_nonneg hnn]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hi : Integrable (physicalPartial L l f) (boxVolume L⁻¹) := smooth_integrable_finite ((smooth_partialsSlice hf l).smul _)
  rw [physicalL1_boxVolume hL, ENNReal.ofReal_mul (pow_nonneg hd _), ENNReal.ofReal_pow hd,
    eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable, ofReal_integral_norm_eq_lintegral_eNorm hi]

theorem sliceNorm_one_of_orders (hL : 0 < L) (hd : 0 ≤ d) (hf : SmoothSlice f) {A : List Axis → ℝ}
    (hb : ∀ l ∈ words k, d ^ l.length * physicalL1 L (physicalPartial L l f) ≤ A l) :
    sliceNorm L d k 1 f ≤ ENNReal.ofReal (∑ l ∈ words k, A l) := by
  rw [sliceNorm_one_eq hL hd k hf]; exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum hb)

theorem sliceNorm_top_of_orders (L : ℝ) (hd : 0 ≤ d) (hf : SmoothSlice f) {A : List Axis → ℝ}
    (hb : ∀ l ∈ words k, ∀ x, d ^ l.length * ‖physicalPartial L l f x‖ ≤ A l) :
    sliceNorm L d k ∞ f ≤ ENNReal.ofReal (∑ l ∈ words k, A l) := by
  rw [sliceNorm_eq L, ENNReal.ofReal_sum_of_nonneg fun l hl => (mul_nonneg (pow_nonneg hd _) (norm_nonneg _)).trans (hb l hl 0)]
  refine Finset.sum_le_sum fun l hl => ?_
  have hi : AEStronglyMeasurable (d ^ l.length • physicalPartial L l f) (boxVolume L⁻¹) :=
    (((smooth_partialsSlice hf l).smul _).smul _).continuous.aestronglyMeasurable
  rw [← ENNReal.ofReal_pow hd, ← Real.eNorm_of_nonneg (pow_nonneg hd _), ← eLpNorm_const_smul, eLpNorm_exponent_top hi]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x => by
    rw [← ofReal_norm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (pow_nonneg hd _)]
    exact ENNReal.ofReal_le_ofReal (hb l hl x))

theorem sliceNorm_mono (L : ℝ) {d' : ℝ} {k' : ℕ} (hd : d' ≤ d) (hk : k' ≤ k) (q : ℝ≥0∞) (f : Slice) :
    sliceNorm L d' k' q f ≤ sliceNorm L d k q f :=
  (Finset.sum_le_sum fun l _ => mul_le_mul_left (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hd) l.length) _).trans <|
    Finset.sum_le_sum_of_subset fun _ hl => mem_words.mpr ((mem_words.mp hl).trans hk)

variable {r₀ a b s t : ℝ} {v : Velocity}

theorem sliceNorm_solution (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (hvsm : ∀ r ∈ Icc a b, SmoothSlice (v r))
    (hdiv : ∀ r ∈ Icc a b, divergenceX (v r) = 0) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hk : k ≤ 6) (hq : 1 ≤ q) (hf : SmoothSlice f) :
    SmoothSlice (solution L (retained L r₀) (wavelength L) v a b t s f) ∧
    sliceNorm L d k q (solution L (retained L r₀) (wavelength L) v a b t s f) ≤ normCost k * sliceNorm L d k q f :=
  solution_smooth_bound hL hd hr hv hvsm hdiv hs ht hst hk hq hf

/-!
## Physical Norms of Heat-Evolved Pulses

Force and stress may be represented by different controlling measures. Taking the
smaller of the two estimates retains the heat-derivative factor and original
exponential decay without borrowing extra spatial derivatives from transport.
-/

variable {L d ν t c : ℝ} {μ η : Measure Torus} {G : Slice} {M : TensorField}

/-- Applies time derivatives of arbitrary order followed by ordered physical partial derivatives to the heat potential. -/
theorem physicalPartial_mixed_potential (hd : 0 < d) (hL : 0 < L) (ν t : ℝ) (hG : Integrable G μ) (i : ℕ) (l : List Axis) :
    physicalPartial L l (physicalMixed L i [] (physicalPotential L d ν μ G) t) =
      physicalMixed L i l (physicalPotential L d ν μ G) t := by
  have hm := finite_mixedBandSymbol hd hL ν t i []
  rw [physicalPartial, physicalMixed_potential hd hL ν t hG, physicalMixed_potential hd hL ν t hG,
    partialsSlice_smul (smooth_vectorPotential (hm.smooth_vectorDensity hG)),
    partialsSlice_potential (hm.smooth_vectorDensity hG), hm.partials_vectorDensity hG,
    smul_smul, List.length_nil, pow_zero, inv_one, one_mul]; rfl

@[expose] def impulseSize (d : ℝ) (μ : Measure Torus) (G : Slice) (η : Measure Torus) (M : TensorField) : ℝ :=
  min (d * ∫ x, ‖G x‖ ∂μ) (tensorMass η M)

theorem impulseSize_le {A : ℝ} (hd : 0 < d) (hG : (∫ x, ‖G x‖ ∂μ) ≤ A) (hM : tensorMass η M ≤ A) :
    impulseSize d μ G η M ≤ A * d * sigma d := by
  have hA : 0 ≤ A := (integral_nonneg fun _ => norm_nonneg _).trans hG
  rw [sigma, mul_min_of_nonneg _ _ (mul_nonneg hA hd.le), mul_one, mul_inv_cancel_right₀ hd.ne']
  exact min_le_min (by rw [mul_comm A]; exact mul_le_mul_of_nonneg_left hG hd.le) hM

/-- The constant at each spatial order depends only on the heat decay rate, the upper bound on the time order, and the spatial order. -/
theorem mixed_order_estimates (hc : c < 1 / 4) (n j : ℕ) :
    ∃ C > (0 : ℝ), ∀ i ≤ n, ∀ l : List Axis, l.length = j →
      ∀ {L d ν t : ℝ}, 0 < d → 0 < L → 0 ≤ ν * t →
      ∀ {μ η : Measure Torus} [SFinite μ] [SFinite η] {G : Slice} {M : TensorField},
        Integrable G μ → Integrable (tensorValue M) η →
        physicalPotential L d ν μ G = physicalStressPotential L d ν η M →
        d ^ j * physicalL1 L (physicalMixed L i l (physicalPotential L d ν μ G) t) ≤
          C * (heatFactor d (ν / d ^ 2) t c i 0 * impulseSize d μ G η M) ∧
        ∀ x, d ^ j * ‖physicalMixed L i l (physicalPotential L d ν μ G) t x‖ ≤
          C * (heatFactor d (ν / d ^ 2) t c i 0 / d ^ 3 * impulseSize d μ G η M) := by
  obtain ⟨A, hA, h₁⟩ := physicalPotential_estimates hc n j; obtain ⟨B, _, h₂⟩ := physicalStress_estimates hc n j
  refine ⟨max A B, hA.trans_le (le_max_left _ _), fun i hi l hl L d ν t hd hL ht μ η _ _ G M hG hM he => ?_⟩
  obtain ⟨a, a'⟩ := h₁ i hi l hl hd hL ht hG; obtain ⟨b, b'⟩ := h₂ i hi l hl hd hL ht hM; rw [← he] at b b'
  have hcan : d ^ j * heatFactor d (ν / d ^ 2) t c i j = heatFactor d (ν / d ^ 2) t c i 0 := by
    simp only [heatFactor, pow_zero, div_one, mul_div_cancel₀ _ (pow_ne_zero j hd.ne')]
  have hpair {s X : ℝ} (hs : 0 ≤ s) (ha : X ≤ A * (s * heatFactor d (ν / d ^ 2) t c i j) * (d * ∫ x, ‖G x‖ ∂μ))
      (hb : X ≤ B * (s * heatFactor d (ν / d ^ 2) t c i j) * tensorMass η M) :
      d ^ j * X ≤ max A B * (s * heatFactor d (ν / d ^ 2) t c i 0 * impulseSize d μ G η M) := by
    have hf : 0 ≤ s * heatFactor d (ν / d ^ 2) t c i 0 := mul_nonneg hs (heatFactor_nonneg hd.le _ t c i 0)
    rw [impulseSize, mul_min_of_nonneg _ _ hf, mul_min_of_nonneg _ _ (hA.le.trans (le_max_left _ _))]
    refine le_min ((mul_le_mul_of_nonneg_left ha (pow_nonneg hd.le j)).trans <|
        (le_of_eq (by rw [← hcan]; ring)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg hf (mul_nonneg hd.le (integral_nonneg fun _ => norm_nonneg _)))))
      ((mul_le_mul_of_nonneg_left hb (pow_nonneg hd.le j)).trans <|
        (le_of_eq (by rw [← hcan]; ring)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg hf (integral_nonneg fun _ => norm_nonneg _))))
  refine ⟨by simpa only [one_mul] using hpair zero_le_one (a.trans_eq (by ring)) (b.trans_eq (by ring)),
    fun x => by
      simpa only [div_eq_inv_mul] using hpair (by positivity : 0 ≤ (d ^ 3)⁻¹)
        ((a' x).trans_eq (by rw [div_eq_inv_mul]; ring)) ((b' x).trans_eq (by rw [div_eq_inv_mul]; ring))⟩

/-- After summing over ordered partial derivatives, both endpoints share a single constant. -/
theorem mixed_norm_estimates (hc : c < 1 / 4) (n k : ℕ) :
    ∃ C > (0 : ℝ), ∀ i ≤ n, ∀ {L d ν t : ℝ}, 0 < d → 0 < L → 0 ≤ ν * t →
      ∀ {μ η : Measure Torus} [SFinite μ] [SFinite η] {G : Slice} {M : TensorField},
        Integrable G μ → Integrable (tensorValue M) η →
        physicalPotential L d ν μ G = physicalStressPotential L d ν η M →
        sliceNorm L d k 1 (physicalMixed L i [] (physicalPotential L d ν μ G) t) ≤
          ENNReal.ofReal (C * (heatFactor d (ν / d ^ 2) t c i 0 * impulseSize d μ G η M)) ∧
        sliceNorm L d k ∞ (physicalMixed L i [] (physicalPotential L d ν μ G) t) ≤
          ENNReal.ofReal (C * (heatFactor d (ν / d ^ 2) t c i 0 / d ^ 3 * impulseSize d μ G η M)) := by
  choose C hC hc' using fun j => mixed_order_estimates hc n j
  refine ⟨∑ l ∈ words k, C l.length, Finset.sum_pos (fun _ _ => hC _) ⟨[], by simp⟩,
    fun i hi L d ν t hd hL ht μ η _ _ G M hG hM he => ?_⟩
  have hs := smooth_physicalMixed_potential hd hL ν t hG i []
  have hb (l : List Axis) := hc' l.length i hi l rfl hd hL ht hG hM he
  rw [Finset.sum_mul, Finset.sum_mul]
  exact ⟨sliceNorm_one_of_orders hL hd.le hs fun l _ => by rw [physicalPartial_mixed_potential hd hL ν t hG]; exact (hb l).1,
    sliceNorm_top_of_orders L hd.le hs fun l _ => by rw [physicalPartial_mixed_potential hd hL ν t hG]; exact (hb l).2⟩

/-- Zeroth order in time with atom size Aτ, retaining the exponential of nonnegative heat age without upper-bounding the evolution time. -/
theorem heat_impulse_bounds (hc : c < 1 / 4) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ {L d ν t A τ : ℝ}, 0 < d → 0 < L → 0 ≤ ν * t →
      ∀ {μ η : Measure Torus} [SFinite μ] [SFinite η] {G : Slice} {M : TensorField},
        Integrable G μ → Integrable (tensorValue M) η →
        physicalPotential L d ν μ G = physicalStressPotential L d ν η M →
        (∫ x, ‖G x‖ ∂μ) ≤ A * τ → tensorMass η M ≤ A * τ →
        sliceNorm L d k 1 (physicalPotential L d ν μ G t) ≤
          ENNReal.ofReal (C * A * d * sigma d * (τ * Real.exp (-(c * (ν / d ^ 2) * t)))) ∧
        sliceNorm L d k ∞ (physicalPotential L d ν μ G t) ≤
          ENNReal.ofReal (C * A / d ^ 2 * sigma d * (τ * Real.exp (-(c * (ν / d ^ 2) * t)))) := by
  obtain ⟨C, hC, hb⟩ := mixed_norm_estimates hc 0 k
  refine ⟨C, hC, fun {L d ν t A τ} hd hL ht μ η _ _ G M hG hM he hG' hM' => ?_⟩
  obtain ⟨h₁, h₂⟩ := hb 0 le_rfl hd hL ht hG hM he; have hb' := impulseSize_le hd hG' hM'
  simp only [physicalMixed_zero, heatFactor, pow_zero, one_mul, div_one] at h₁ h₂
  refine ⟨h₁.trans (ENNReal.ofReal_le_ofReal <| (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb' (Real.exp_pos _).le) hC.le).trans_eq (by rw [mul_assoc c]; ring)),
    h₂.trans (ENNReal.ofReal_le_ofReal <| (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb' (div_nonneg (Real.exp_pos _).le (pow_pos hd _).le)) hC.le).trans_eq
      (by rw [mul_assoc c]; field_simp))⟩

end

end CriticalNS.Damped
