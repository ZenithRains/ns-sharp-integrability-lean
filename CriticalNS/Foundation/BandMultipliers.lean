module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Fourier.FourierTransform
public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Foundation.VectorCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Spectral Multipliers, Dyadic Frequency Bands, and Band Vector Potentials

Monograph chapter `CriticalNS.Foundation.BandMultipliers` consolidating 4 topological layer sections.
-/

public section
noncomputable section

section Shard_FiniteMultiplier

/-!
Finite Fourier multipliers from Section 2.2. Complex symbols are permitted, retaining the
conjugate symmetry required for real-valued functions. Convolutions use the unit-volume
Haar measure `dx`, and spatial derivatives act in unit-torus coordinates.
-/

namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Rotations
open scoped Real ComplexConjugate

@[expose] def FiniteSymbol (m : (Axis → ℤ) → ℂ) : Prop :=
  (Function.support m).Finite ∧ ∀ k, m (-k) = conj (m k)

@[expose] def kernel (m : (Axis → ℤ) → ℂ) : Torus → ℝ := realSynthesis m

@[expose] def scalarMultiplier (m : (Axis → ℤ) → ℂ) (f : Torus → ℝ) : Torus → ℝ :=
  realSynthesis (fun k => m k * mFourierCoeff (fun x => (f x : ℂ)) k)

@[expose] def vectorMultiplier (m : (Axis → ℤ) → ℂ) (u : Slice) : Slice :=
  fun x => WithLp.toLp 2 fun i => scalarMultiplier m (fun y => u y i) x

@[expose] def derivSymbol (j : Axis) (m : (Axis → ℤ) → ℂ) (k : Axis → ℤ) : ℂ :=
  2 * (π : ℂ) * Complex.I * k j * m k

variable {m n : (Axis → ℤ) → ℂ} {f g : Torus → ℝ} {u v : Slice}

private theorem summableMoments_of_finite (h : (Function.support m).Finite) : SummableMoments m := by
  intro p
  refine summable_of_ne_finset_zero (s := h.toFinset) (fun k hk => ?_)
  have hz : m k = 0 := by simpa only [h.mem_toFinset, Function.mem_support, not_not] using hk
  rw [hz, norm_zero, mul_zero]

theorem FiniteSymbol.moments (hm : FiniteSymbol m) : SummableMoments m :=
  summableMoments_of_finite hm.1

theorem FiniteSymbol.sub (hm : FiniteSymbol m) (hn : FiniteSymbol n) :
    FiniteSymbol (fun k => m k - n k) :=
  ⟨(hm.1.union hn.1).subset (Function.support_sub m n),
    fun k => by simp only [hm.2, hn.2, map_sub]⟩

theorem FiniteSymbol.mul (hm : FiniteSymbol m) (hn : FiniteSymbol n) :
    FiniteSymbol (fun k => m k * n k) :=
  ⟨hm.1.subset (Function.support_mul_subset_left m n), fun k => by simp only [hm.2, hn.2, map_mul]⟩

theorem FiniteSymbol.sum {ι : Type*} (s : Finset ι) {a : ι → (Axis → ℤ) → ℂ}
    (ha : ∀ i ∈ s, FiniteSymbol (a i)) : FiniteSymbol (fun k => ∑ i ∈ s, a i k) := by
  constructor
  · refine (s.finite_toSet.biUnion (t := fun i => Function.support (a i))
      (fun i hi => (ha i hi).1)).subset ?_
    intro k hk
    by_contra h
    apply hk
    exact Finset.sum_eq_zero fun i hi => by
      by_contra hne
      exact h (Set.mem_biUnion hi hne)
  · intro k
    rw [map_sum]
    exact Finset.sum_congr rfl fun i hi => (ha i hi).2 k

theorem FiniteSymbol.deriv (hm : FiniteSymbol m) (j : Axis) : FiniteSymbol (derivSymbol j m) := by
  refine ⟨hm.1.subset (Function.support_mul_subset_right
    (fun k : Axis → ℤ => 2 * (π : ℂ) * Complex.I * k j) m), ?_⟩
  intro k
  simp [derivSymbol, hm.2, map_ofNat]

theorem FiniteSymbol.apply_real (hm : FiniteSymbol m) (f : Torus → ℝ) :
    FiniteSymbol (fun k => m k * mFourierCoeff (fun x => (f x : ℂ)) k) :=
  ⟨hm.1.subset (Function.support_mul_subset_left _ _),
    fun k => by simp only [hm.2, mFourierCoeff_real_neg, map_mul]⟩

theorem FiniteSymbol.ofReal_kernel (hm : FiniteSymbol m) (x : Torus) :
    (kernel m x : ℂ) = synthesis m x := ofReal_realSynthesis hm.2 x

theorem FiniteSymbol.smooth_kernel (hm : FiniteSymbol m) : SmoothScalar (kernel m) :=
  smooth_realSynthesis hm.moments

theorem FiniteSymbol.coeff_kernel (hm : FiniteSymbol m) (k : Axis → ℤ) :
    mFourierCoeff (fun x => (kernel m x : ℂ)) k = m k :=
  mFourierCoeff_realSynthesis hm.moments.summable hm.2 k

theorem FiniteSymbol.smooth_scalar (hm : FiniteSymbol m) (f : Torus → ℝ) :
    SmoothScalar (scalarMultiplier m f) :=
  (hm.apply_real f).smooth_kernel

theorem FiniteSymbol.coeff_scalar (hm : FiniteSymbol m) (f : Torus → ℝ) (k : Axis → ℤ) :
    mFourierCoeff (fun x => (scalarMultiplier m f x : ℂ)) k =
      m k * mFourierCoeff (fun x => (f x : ℂ)) k :=
  (hm.apply_real f).coeff_kernel k

private theorem FiniteSymbol.scalar_eq_self (hm : FiniteSymbol m) (hf : SmoothScalar f)
    (h : ∀ k : Axis → ℤ, mFourierCoeff (fun x => (f x : ℂ)) k ≠ 0 → m k = 1) :
    scalarMultiplier m f = f := by
  apply smooth_ext_of_mFourierCoeff (hm.smooth_scalar f) hf
  intro k
  rw [hm.coeff_scalar]
  by_cases hk : mFourierCoeff (fun x => (f x : ℂ)) k = 0
  · rw [hk, mul_zero]
  · rw [h k hk, one_mul]

private theorem FiniteSymbol.scalar_comp (hm : FiniteSymbol m) (hn : FiniteSymbol n) (f : Torus → ℝ) :
    scalarMultiplier m (scalarMultiplier n f) = scalarMultiplier (fun k => m k * n k) f := by
  apply smooth_ext_of_mFourierCoeff (hm.smooth_scalar _) ((hm.mul hn).smooth_scalar _)
  intro k
  rw [hm.coeff_scalar, hn.coeff_scalar, (hm.mul hn).coeff_scalar, mul_assoc]

theorem FiniteSymbol.partialX_kernel (hm : FiniteSymbol m) (j : Axis) :
    partialX j (kernel m) = kernel (derivSymbol j m) :=
  partialX_realSynthesis hm.moments hm.2 j

theorem FiniteSymbol.partialX_scalar (hm : FiniteSymbol m) (f : Torus → ℝ) (j : Axis) :
    partialX j (scalarMultiplier m f) = scalarMultiplier (derivSymbol j m) f := by
  apply smooth_ext_of_mFourierCoeff ((hm.smooth_scalar f).partialX j) ((hm.deriv j).smooth_scalar f)
  intro k
  rw [mFourierCoeff_partialX (hm.smooth_scalar f), hm.coeff_scalar,
    (hm.deriv j).coeff_scalar, derivSymbol, ← mul_assoc]

theorem FiniteSymbol.scalar_partialX (hm : FiniteSymbol m) (hf : SmoothScalar f) (j : Axis) :
    scalarMultiplier m (partialX j f) = partialX j (scalarMultiplier m f) := by
  apply smooth_ext_of_mFourierCoeff (hm.smooth_scalar _) ((hm.smooth_scalar f).partialX j)
  intro k
  rw [hm.coeff_scalar, mFourierCoeff_partialX hf, mFourierCoeff_partialX (hm.smooth_scalar f),
    hm.coeff_scalar, mul_left_comm]

theorem mFourier_sub (k : Axis → ℤ) (x y : Torus) :
    mFourier k (x - y) = mFourier k x * mFourier (-k) y := by
  rw [sub_eq_add_neg, mFourier_translation]
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply, smul_neg, neg_smul]

theorem FiniteSymbol.kernel_sum (hm : FiniteSymbol m) {s : Finset (Axis → ℤ)}
    (hs : ∀ k ∉ s, m k = 0) (x : Torus) :
    (kernel m x : ℂ) = ∑ k ∈ s, m k * mFourier k x := by
  rw [hm.ofReal_kernel, synthesis]
  exact tsum_eq_sum fun k hk => by rw [hs k hk, zero_mul]

theorem FiniteSymbol.abs_kernel_le (hm : FiniteSymbol m) (x : Torus) :
    |kernel m x| ≤ ∑' k, ‖m k‖ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hm.ofReal_kernel, synthesis]
  have h := (summable_synthesis hm.moments.summable x).norm
  simpa only [norm_mul, norm_mFourier_apply, mul_one] using norm_tsum_le_tsum_norm h

/-! Convolution integration is formulated for an arbitrary measure `μ`, allowing weighted point sources. -/
theorem FiniteSymbol.integral_eq_synthesis (hm : FiniteSymbol m)
    {μ : Measure Torus} (hf : Integrable f μ) (x : Torus) :
    ((∫ y, kernel m (x - y) * f y ∂μ : ℝ) : ℂ) =
      synthesis (fun k => m k * ∫ y, (f y : ℂ) * mFourier (-k) y ∂μ) x := by
  let s := hm.1.toFinset
  have hs (k : Axis → ℤ) (hk : k ∉ s) : m k = 0 := by
    simpa only [s, hm.1.mem_toFinset, Function.mem_support, not_not] using hk
  let F := fun (k : Axis → ℤ) y => (m k * mFourier k x) * ((f y : ℂ) * mFourier (-k) y)
  have hi (k) : Integrable (F k) μ := by
    refine Integrable.const_mul ?_ _
    exact (Complex.ofRealCLM.integrable_comp hf).mul_bdd
      (mFourier (-k)).continuous.aestronglyMeasurable
      (ae_of_all _ fun y => (mFourier (-k)).norm_coe_le_norm y)
  have he (y) : ((kernel m (x - y) * f y : ℝ) : ℂ) = ∑ k ∈ s, F k y := by
    rw [Complex.ofReal_mul, hm.kernel_sum hs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mFourier_sub]
    unfold F
    ring
  rw [← integral_complex_ofReal, synthesis, tsum_eq_sum (s := s) (fun k hk => by
    rw [hs k hk, zero_mul, zero_mul])]
  simp_rw [he]
  rw [integral_finsetSum s (fun k _ => hi k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold F
  rw [integral_const_mul]
  ring

theorem FiniteSymbol.scalar_eq_integral (hm : FiniteSymbol m)
    (hf : Integrable f dx) (x : Torus) :
    scalarMultiplier m f x = ∫ y, kernel m (x - y) * f y ∂dx := by
  apply Complex.ofReal_inj.mp
  rw [hm.integral_eq_synthesis hf]
  simp_rw [← mFourierCoeff_eq_integral_dx]
  exact (hm.apply_real f).ofReal_kernel x

theorem FiniteSymbol.integral_kernel (hm : FiniteSymbol m) :
    ((∫ x, kernel m x ∂dx : ℝ) : ℂ) = m 0 :=
  (mFourierCoeff_zero_frequency _).symm.trans (hm.coeff_kernel 0)

private theorem FiniteSymbol.scalar_sub (hm : FiniteSymbol m) (hf : SmoothScalar f)
    (hg : SmoothScalar g) :
    scalarMultiplier m (fun x => f x - g x) = fun x => scalarMultiplier m f x - scalarMultiplier m g x := by
  refine smooth_ext_of_mFourierCoeff (hm.smooth_scalar _)
    (ContDiff.sub (hm.smooth_scalar f) (hm.smooth_scalar g)) ?_
  intro k
  rw [hm.coeff_scalar, mFourierCoeff_real_sub hf hg,
    mFourierCoeff_real_sub (hm.smooth_scalar f) (hm.smooth_scalar g),
    hm.coeff_scalar, hm.coeff_scalar, mul_sub]

theorem scalarMultiplier_sum {ι : Type*} (s : Finset ι) {a : ι → (Axis → ℤ) → ℂ}
    (ha : ∀ i ∈ s, FiniteSymbol (a i)) (f : Torus → ℝ) :
    scalarMultiplier (fun k => ∑ i ∈ s, a i k) f = fun x => ∑ i ∈ s, scalarMultiplier (a i) f x := by
  refine smooth_ext_of_mFourierCoeff ((FiniteSymbol.sum s ha).smooth_scalar f)
    (ContDiff.sum (fun i hi => (ha i hi).smooth_scalar f)) ?_
  intro k
  rw [(FiniteSymbol.sum s ha).coeff_scalar, Finset.sum_mul]
  simp_rw [mFourierCoeff_eq_integral_dx, Complex.ofReal_sum, Finset.sum_mul]
  rw [integral_finsetSum s (f := fun i x =>
    (scalarMultiplier (a i) f x : ℂ) * mFourier (-k) x)
    (fun i hi => integrable_mul_mFourier (((ha i hi).smooth_scalar f).memLp 1 |>.integrable le_rfl) _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← mFourierCoeff_eq_integral_dx, ← mFourierCoeff_eq_integral_dx, (ha i hi).coeff_scalar]

theorem vectorMultiplier_apply (m : (Axis → ℤ) → ℂ) (u : Slice) (x : Torus) (i : Axis) :
    vectorMultiplier m u x i = scalarMultiplier m (fun y => u y i) x := rfl

theorem FiniteSymbol.smooth_vector (hm : FiniteSymbol m) (u : Slice) :
    SmoothSlice (vectorMultiplier m u) := fun i => hm.smooth_scalar (fun x => u x i)

theorem FiniteSymbol.coeff_vector (hm : FiniteSymbol m) (u : Slice) (k : Axis → ℤ) :
    sliceCoeff (vectorMultiplier m u) k = m k • sliceCoeff u k := by
  funext i
  exact hm.coeff_scalar (fun x => u x i) k

theorem FiniteSymbol.vector_eq_integral (hm : FiniteSymbol m)
    (hu : Integrable u dx) (x : Torus) :
    vectorMultiplier m u x = ∫ y, kernel m (x - y) • u y ∂dx := by
  have hc : Continuous (fun y => kernel m (x - y)) :=
    hm.smooth_kernel.continuous.comp (continuous_const.sub continuous_id)
  have hi : Integrable (fun y => kernel m (x - y) • u y) dx :=
    hu.smul_of_top_right (hc.memLp_of_hasCompactSupport (isClosed_tsupport _).isCompact)
  ext i
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change scalarMultiplier m (fun y => L (u y)) x = L (∫ y, kernel m (x - y) • u y ∂dx)
  rw [hm.scalar_eq_integral (L.integrable_comp hu), ← L.integral_comp_comm hi]
  simp only [map_smul, smul_eq_mul]

theorem FiniteSymbol.integral_vector_zero (hm : FiniteSymbol m) (hz : m 0 = 0) (u : Slice) :
    (∫ x, vectorMultiplier m u x ∂dx) = 0 := by
  ext i
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (∫ x, vectorMultiplier m u x ∂dx) = 0
  rw [← L.integral_comp_comm (hm.smooth_vector u).integrable, ← Complex.ofReal_eq_zero,
    ← mFourierCoeff_zero_frequency]
  change sliceCoeff (vectorMultiplier m u) 0 i = 0
  rw [hm.coeff_vector, hz, zero_smul, Pi.zero_apply]

theorem FiniteSymbol.partialSlice_vector (hm : FiniteSymbol m) (u : Slice) (j : Axis) :
    partialSlice j (vectorMultiplier m u) = vectorMultiplier (derivSymbol j m) u := by
  ext x i
  exact congrFun (hm.partialX_scalar (fun y => u y i) j) x

theorem FiniteSymbol.vector_partialSlice (hm : FiniteSymbol m) (hu : SmoothSlice u) (j : Axis) :
    vectorMultiplier m (partialSlice j u) = partialSlice j (vectorMultiplier m u) := by
  ext x i
  exact congrFun (hm.scalar_partialX (hu i) j) x

theorem vectorMultiplier_sum {ι : Type*} (s : Finset ι) {a : ι → (Axis → ℤ) → ℂ}
    (ha : ∀ i ∈ s, FiniteSymbol (a i)) (u : Slice) :
    vectorMultiplier (fun k => ∑ i ∈ s, a i k) u = ∑ i ∈ s, vectorMultiplier (a i) u := by
  ext x i
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change scalarMultiplier (fun k => ∑ j ∈ s, a j k) (fun y => u y i) x =
    L ((∑ j ∈ s, vectorMultiplier (a j) u) x)
  rw [scalarMultiplier_sum s ha, Finset.sum_apply, map_sum]
  rfl

theorem smoothSlice_ext_of_coeff (hu : SmoothSlice u) (hv : SmoothSlice v)
    (he : ∀ k, sliceCoeff u k = sliceCoeff v k) : u = v := by
  ext x i
  exact congrFun (smooth_ext_of_mFourierCoeff (hu i) (hv i) (fun k => congrFun (he k) i)) x

theorem FiniteSymbol.leray_vector (hm : FiniteSymbol m) (hu : SmoothSlice u) :
    leray (vectorMultiplier m u) = vectorMultiplier m (leray u) := by
  refine smoothSlice_ext_of_coeff (smooth_leray (hm.smooth_vector u)) (hm.smooth_vector _) ?_
  intro k
  funext i
  simp only [sliceCoeff, vectorMultiplier_apply, mFourierCoeff_leray (hm.smooth_vector u),
    hm.coeff_scalar, mFourierCoeff_leray hu]
  by_cases hk : k = 0
  · simp [hk]
  rw [ite_eq_right hk, ite_eq_right hk]
  simp_rw [mul_left_comm _ (m k), ← Finset.mul_sum]
  ring

private theorem FiniteSymbol.curlX_vector (hm : FiniteSymbol m) (hu : SmoothSlice u) :
    curlX (vectorMultiplier m u) = vectorMultiplier m (curlX u) := by
  refine smoothSlice_ext_of_coeff (smooth_curlX (hm.smooth_vector u)) (hm.smooth_vector _) ?_
  intro k
  rw [sliceCoeff_curlX (hm.smooth_vector u), hm.coeff_vector, hm.coeff_vector,
    sliceCoeff_curlX hu, map_smul, smul_comm]

theorem FiniteSymbol.vectorPotential_vector (hm : FiniteSymbol m) (hu : SmoothSlice u) :
    vectorPotential (vectorMultiplier m u) = vectorMultiplier m (vectorPotential u) := by
  refine smoothSlice_ext_of_coeff (smooth_vectorPotential (hm.smooth_vector u)) (hm.smooth_vector _) ?_
  intro k
  rw [sliceCoeff_vectorPotential (hm.smooth_vector u), hm.coeff_vector, hm.coeff_vector,
    sliceCoeff_vectorPotential hu, map_smul, smul_comm]

theorem mFourierCoeff_translate (F : Torus → ℂ) (a : Torus) (k : Axis → ℤ) :
    mFourierCoeff (fun x => F (x + a)) k = mFourier k a * mFourierCoeff F k := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  rw [mFourierCoeff_eq_integral_dx, mFourierCoeff_eq_integral_dx,
    ← integral_sub_right_eq_self (fun x => F (x + a) * mFourier (-k) x) a,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [sub_add_cancel, mFourier_sub, neg_neg]
  ring

private theorem FiniteSymbol.scalar_translate (hm : FiniteSymbol m)
    (f : Torus → ℝ) (a : Torus) :
    scalarMultiplier m (fun x => f (x + a)) = fun x => scalarMultiplier m f (x + a) := by
  refine smooth_ext_of_mFourierCoeff (hm.smooth_scalar _) (smooth_translate (hm.smooth_scalar f) a) ?_
  intro k
  rw [hm.coeff_scalar, mFourierCoeff_translate (fun x => (f x : ℂ)),
    mFourierCoeff_translate (fun x => (scalarMultiplier m f x : ℂ)), hm.coeff_scalar, mul_left_comm]

private theorem FiniteSymbol.vector_translate (hm : FiniteSymbol m) (u : Slice) (a : Torus) :
    vectorMultiplier m (fun x => u (x + a)) = fun x => vectorMultiplier m u (x + a) := by
  ext x i
  exact congrFun (hm.scalar_translate (fun y => u y i) a) x

theorem FiniteSymbol.scalar_const_mul (hm : FiniteSymbol m) (f : Torus → ℝ) (c : ℝ) :
    scalarMultiplier m (fun x => c * f x) = fun x => c * scalarMultiplier m f x := by
  refine smooth_ext_of_mFourierCoeff (hm.smooth_scalar _)
    (ContDiff.mul contDiff_const (hm.smooth_scalar f)) ?_
  intro k
  rw [hm.coeff_scalar, mFourierCoeff_real_const_mul, mFourierCoeff_real_const_mul,
    hm.coeff_scalar, mul_left_comm]

theorem FiniteSymbol.scalar_act_inv (hm : FiniteSymbol m) (g : Gamma)
    (he : ∀ k : Axis → ℤ, m (act g k) = m k) (f : Torus → ℝ) :
    scalarMultiplier m (fun x => f (act g⁻¹ x)) = fun x => scalarMultiplier m f (act g⁻¹ x) := by
  refine smooth_ext_of_mFourierCoeff (hm.smooth_scalar _) (smooth_act (hm.smooth_scalar f) g⁻¹) ?_
  intro l
  obtain ⟨k, rfl⟩ := (actEquiv (A := ℤ) g).surjective l
  change mFourierCoeff _ (act g k) = mFourierCoeff _ (act g k)
  rw [hm.coeff_scalar, he, mFourierCoeff_act_inv g (fun x => (f x : ℂ)),
    mFourierCoeff_act_inv g (fun x => (scalarMultiplier m f x : ℂ)), hm.coeff_scalar]

theorem FiniteSymbol.vector_push (hm : FiniteSymbol m) (g : Gamma)
    (he : ∀ k : Axis → ℤ, m (act g k) = m k) (u : Slice) :
    vectorMultiplier m (push g u) = push g (vectorMultiplier m u) := by
  ext x i
  simp only [vectorMultiplier_apply, push, rotate_apply]
  rw [hm.scalar_const_mul, hm.scalar_act_inv g he (fun y => u y (g.perm i))]

theorem FiniteSymbol.modeEnergy_vector (hm : FiniteSymbol m) (u : Slice) (k : Axis → ℤ) :
    modeEnergy (vectorMultiplier m u) k = ‖m k‖ ^ 2 * modeEnergy u k := by
  simp only [modeEnergy, hm.coeff_vector, Pi.smul_apply, norm_smul, mul_pow, Finset.mul_sum]

private theorem FiniteSymbol.integral_vector_sq_le (hm : FiniteSymbol m) (hu : MemLp u 2 dx)
    {C : ℝ} (hc : ∀ k, ‖m k‖ ≤ C) :
    (∫ x, ‖vectorMultiplier m u x‖ ^ 2 ∂dx) ≤ C ^ 2 * ∫ x, ‖u x‖ ^ 2 ∂dx := by
  refine hasSum_le (fun k => ?_) (hasSum_modeEnergy ((hm.smooth_vector u).memLp 2))
    ((hasSum_modeEnergy hu).mul_left _)
  rw [hm.modeEnergy_vector]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc k) _)
    (modeEnergy_nonneg _ _)

end CriticalNS.Fourier

end Shard_FiniteMultiplier

section Shard_DyadicBands

/-!
Radial cutoffs and finite dyadic decompositions from Section 2.2. The unit-torus scale `r`
corresponds to `d / D`. `lowSymbol` retains the zero mode so it reproduces band-limited functions,
whereas `lowPassSymbol` removes the mean as in the paper's low-pass filter.
-/

namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Rotations Set
open scoped Real ContDiff ComplexConjugate

@[expose] def cutoff (x : Vec) : ℝ := (ContDiffBumpBase.ofInnerProductSpace Vec).toFun 2 x

theorem cutoff_eq (x : Vec) : cutoff x = Real.smoothTransition (2 - ‖x‖) := by
  norm_num [cutoff, ContDiffBumpBase.ofInnerProductSpace]

theorem smooth_cutoff : ContDiff ℝ ∞ cutoff := by
  have h := (ContDiffBumpBase.ofInnerProductSpace Vec).smooth
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have hg : ContDiff ℝ ∞ (fun z : Vec => ((2:ℝ), z)) := contDiff_const.prodMk contDiff_id
  exact (h.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
    (show ((2:ℝ), x) ∈ Ioi 1 ×ˢ (univ : Set Vec) from
      ⟨by norm_num, mem_univ _⟩))).comp (f := fun z : Vec => ((2:ℝ), z)) x hg.contDiffAt

private theorem support_cutoff : Function.support cutoff = Metric.ball 0 2 :=
  (ContDiffBumpBase.ofInnerProductSpace Vec).support 2 (by norm_num)

theorem compactSupport_cutoff : HasCompactSupport cutoff := by
  rw [HasCompactSupport, tsupport, support_cutoff, closure_ball _ (by norm_num)]
  exact isCompact_closedBall _ _

theorem cutoff_nonneg (x : Vec) : 0 ≤ cutoff x := Real.smoothTransition.nonneg _

theorem cutoff_le_one (x : Vec) : cutoff x ≤ 1 := Real.smoothTransition.le_one _

theorem cutoff_eq_one_iff (x : Vec) : cutoff x = 1 ↔ ‖x‖ ≤ 1 := by
  rw [cutoff_eq, Real.smoothTransition.eq_one_iff_one_le]
  constructor <;> intro h <;> linarith

theorem cutoff_eq_zero_iff (x : Vec) : cutoff x = 0 ↔ 2 ≤ ‖x‖ := by
  rw [cutoff_eq, Real.smoothTransition.zero_iff_nonpos, sub_nonpos]

private theorem cutoff_antitone {x y : Vec} (h : ‖x‖ ≤ ‖y‖) : cutoff y ≤ cutoff x := by
  rw [cutoff_eq, cutoff_eq]
  exact Real.smoothTransition.monotone (sub_le_sub_left h _)

@[expose] def annular (x : Vec) : ℝ := cutoff x - cutoff ((2 : ℝ) • x)

theorem smooth_annular : ContDiff ℝ ∞ annular :=
  smooth_cutoff.sub (smooth_cutoff.comp (contDiff_id.const_smul (2 : ℝ)))

private theorem norm_two_smul_vec (x : Vec) : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]

theorem annular_nonneg (x : Vec) : 0 ≤ annular x := by
  refine sub_nonneg.mpr (cutoff_antitone ?_)
  rw [norm_two_smul_vec]
  linarith [norm_nonneg x]

theorem annular_le_one (x : Vec) : annular x ≤ 1 :=
  (sub_le_self _ (cutoff_nonneg _)).trans (cutoff_le_one x)

theorem annular_ne_zero_iff (x : Vec) : annular x ≠ 0 ↔ 1/2 < ‖x‖ ∧ ‖x‖ < 2 := by
  unfold annular
  by_cases h : ‖x‖ ≤ 1
  · rw [(cutoff_eq_one_iff x).mpr h, Ne, sub_eq_zero, eq_comm, cutoff_eq_one_iff,
      norm_two_smul_vec, not_le]
    constructor
    · intro h₁
      constructor <;> linarith
    · intro h₁
      linarith [h₁.1]
  · rw [(cutoff_eq_zero_iff ((2:ℝ) • x)).mpr (by rw [norm_two_smul_vec]; linarith), sub_zero,
      Ne, cutoff_eq_zero_iff, not_le]
    exact ⟨fun h₂ => ⟨by linarith, h₂⟩, And.right⟩

theorem compactSupport_annular : HasCompactSupport annular := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:Vec) 2)
  intro x hx
  exact not_ne_iff.mp (fun h => hx (mem_closedBall_zero_iff.mpr
    ((annular_ne_zero_iff x).mp h).2.le))

theorem frequency_neg (k : Axis → ℤ) : frequency (-k) = -frequency k := by
  ext i
  simp [frequency]

private theorem frequency_zero : frequency 0 = 0 := by
  ext i
  simp [frequency]

theorem norm_le_frequency (k : Axis → ℤ) : ‖k‖ ≤ ‖frequency k‖ := by
  refine (pi_norm_le_iff_of_nonempty _).mpr fun i => ?_
  rw [← Int.norm_cast_real]
  exact PiLp.norm_apply_le (frequency k) i

private theorem frequencySquare_norm (k : Axis → ℤ) :
    frequencySquare k = (2 * π * ‖frequency k‖) ^ 2 := by
  rw [frequencySquare_eq, mul_pow (2*π) ‖frequency k‖, EuclideanSpace.norm_sq_eq]
  simp only [frequency, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]

@[expose] def scaledFrequency (r : ℝ) (k : Axis → ℤ) : Vec := (2 * π * r) • frequency k

theorem scaledFrequency_zero (r : ℝ) : scaledFrequency r 0 = 0 := by
  rw [scaledFrequency, frequency_zero, smul_zero]

theorem scaledFrequency_neg (r : ℝ) (k : Axis → ℤ) :
    scaledFrequency r (-k) = -scaledFrequency r k := by
  rw [scaledFrequency, frequency_neg, smul_neg]; rfl

private theorem scaledFrequency_double (r : ℝ) (k : Axis → ℤ) :
    scaledFrequency (2*r) k = (2 : ℝ) • scaledFrequency r k := by
  rw [scaledFrequency, scaledFrequency, smul_smul]
  congr 1
  ring

private theorem scaledFrequency_act (r : ℝ) (g : Gamma) (k : Axis → ℤ) :
    scaledFrequency r (act g k) = rotate g (scaledFrequency r k) := by
  rw [scaledFrequency, frequency_act, scaledFrequency, map_smul]

theorem norm_scaledFrequency {r : ℝ} (hr : 0 ≤ r) (k : Axis → ℤ) :
    ‖scaledFrequency r k‖ = 2 * π * r * ‖frequency k‖ := by
  rw [scaledFrequency, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * π * r)]

theorem norm_scaledFrequency_sq (r : ℝ) (k : Axis → ℤ) :
    ‖scaledFrequency r k‖ ^ 2 = r ^ 2 * frequencySquare k := by
  rw [scaledFrequency, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, frequencySquare_norm]
  ring


private theorem mem_frequencyCube_floor {k : Axis → ℤ} {R : ℝ} (h : ‖k‖ ≤ R) :
    k ∈ frequencyCube ⌊R⌋₊ := by
  refine mem_frequencyCube.mpr ((pi_norm_le_iff_of_nonempty k).mpr fun i => ?_)
  have hi : ‖k i‖ ≤ R := (norm_le_pi_norm k i).trans h
  have he : ‖k i‖ = ((k i).natAbs : ℝ) := by
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [he] at hi ⊢
  exact Nat.cast_le.mpr (Nat.le_floor hi)

theorem cube_of_radius {k : Axis → ℤ} {r R : ℝ} (hr : 0 < r)
    (h : ‖scaledFrequency r k‖ ≤ R) :
    k ∈ frequencyCube ⌊R / (2 * π * r)⌋₊ := by
  rw [norm_scaledFrequency hr.le, mul_comm] at h
  exact mem_frequencyCube_floor ((norm_le_frequency k).trans
    ((le_div_iff₀ (by positivity : 0 < 2*π*r)).mpr h))

theorem FiniteSymbol.of_radius {m : (Axis → ℤ) → ℂ} {r R : ℝ} (hr : 0 < r)
    (h : ∀ k, m k ≠ 0 → ‖scaledFrequency r k‖ ≤ R)
    (hsym : ∀ k, m (-k) = conj (m k)) : FiniteSymbol m :=
  ⟨(frequencyCube ⌊R / (2 * π * r)⌋₊).finite_toSet.subset
    (fun k hk => cube_of_radius hr (h k hk)), hsym⟩

@[expose] def lowSymbol (r : ℝ) (k : Axis → ℤ) : ℂ := cutoff (scaledFrequency r k)

@[expose] def bandSymbol (r : ℝ) (k : Axis → ℤ) : ℂ := lowSymbol r k - lowSymbol (2*r) k

@[expose] def lowPassSymbol (r : ℝ) (k : Axis → ℤ) : ℂ := if k = 0 then 0 else lowSymbol r k

theorem lowSymbol_zero (r : ℝ) : lowSymbol r 0 = 1 := by
  rw [lowSymbol, scaledFrequency_zero, (cutoff_eq_one_iff _).mpr (by simp), Complex.ofReal_one]

theorem bandSymbol_zero (r : ℝ) : bandSymbol r 0 = 0 := by
  rw [bandSymbol, lowSymbol_zero, lowSymbol_zero, sub_self]

theorem lowPassSymbol_zero (r : ℝ) : lowPassSymbol r 0 = 0 := ite_eq_left rfl

private theorem lowSymbol_eq_one_iff (r : ℝ) (k : Axis → ℤ) :
    lowSymbol r k = 1 ↔ ‖scaledFrequency r k‖ ≤ 1 := by
  rw [lowSymbol, Complex.ofReal_eq_one, cutoff_eq_one_iff]

theorem lowSymbol_eq_zero_iff (r : ℝ) (k : Axis → ℤ) :
    lowSymbol r k = 0 ↔ 2 ≤ ‖scaledFrequency r k‖ := by
  rw [lowSymbol, Complex.ofReal_eq_zero, cutoff_eq_zero_iff]

private theorem norm_lowSymbol (r : ℝ) (k : Axis → ℤ) :
    ‖lowSymbol r k‖ = cutoff (scaledFrequency r k) :=
  Complex.norm_of_nonneg (cutoff_nonneg _)

private theorem norm_lowSymbol_le (r : ℝ) (k : Axis → ℤ) : ‖lowSymbol r k‖ ≤ 1 :=
  (norm_lowSymbol r k).le.trans (cutoff_le_one _)

theorem lowSymbol_act (r : ℝ) (g : Gamma) (k : Axis → ℤ) :
    lowSymbol r (act g k) = lowSymbol r k := by
  simp only [lowSymbol, scaledFrequency_act, cutoff_eq, LinearIsometryEquiv.norm_map]

theorem finite_lowSymbol {r : ℝ} (hr : 0 < r) : FiniteSymbol (lowSymbol r) := by
  refine FiniteSymbol.of_radius (R := 2) hr (fun k hk =>
    (lt_of_not_ge (mt (lowSymbol_eq_zero_iff r k).mpr hk)).le) ?_
  intro k
  simp only [lowSymbol, scaledFrequency_neg, cutoff_eq, norm_neg, Complex.conj_ofReal]

theorem lowSymbol_reproduces {r : ℝ} (hr : 0 < r) {f : Torus → ℝ} (hf : SmoothScalar f)
    (h : ∀ k, 1 < ‖scaledFrequency r k‖ → mFourierCoeff (fun x => (f x : ℂ)) k = 0) :
    scalarMultiplier (lowSymbol r) f = f :=
  (finite_lowSymbol hr).scalar_eq_self hf fun k hk =>
    (lowSymbol_eq_one_iff r k).mpr (le_of_not_gt (fun ht => hk (h k ht)))

theorem bandSymbol_eq (r : ℝ) (k : Axis → ℤ) :
    bandSymbol r k = (annular (scaledFrequency r k) : ℂ) := by
  rw [bandSymbol, lowSymbol, lowSymbol, scaledFrequency_double, annular, Complex.ofReal_sub]

theorem bandSymbol_ne_zero_iff (r : ℝ) (k : Axis → ℤ) :
    bandSymbol r k ≠ 0 ↔ 1/2 < ‖scaledFrequency r k‖ ∧ ‖scaledFrequency r k‖ < 2 := by
  rw [bandSymbol_eq, Ne, Complex.ofReal_eq_zero, ← Ne, annular_ne_zero_iff]

private theorem norm_bandSymbol (r : ℝ) (k : Axis → ℤ) :
    ‖bandSymbol r k‖ = annular (scaledFrequency r k) := by
  rw [bandSymbol_eq, Complex.norm_of_nonneg (annular_nonneg _)]

private theorem norm_bandSymbol_le (r : ℝ) (k : Axis → ℤ) : ‖bandSymbol r k‖ ≤ 1 :=
  (norm_bandSymbol r k).le.trans (annular_le_one _)

theorem bandSymbol_act (r : ℝ) (g : Gamma) (k : Axis → ℤ) :
    bandSymbol r (act g k) = bandSymbol r k := by
  simp only [bandSymbol, lowSymbol_act]

theorem finite_bandSymbol {r : ℝ} (hr : 0 < r) : FiniteSymbol (bandSymbol r) :=
  (finite_lowSymbol hr).sub (finite_lowSymbol (by positivity : 0 < 2*r))

private theorem lowPassSymbol_ne_zero_iff (r : ℝ) (k : Axis → ℤ) :
    lowPassSymbol r k ≠ 0 ↔ k ≠ 0 ∧ ‖scaledFrequency r k‖ < 2 := by
  by_cases hk : k = 0
  · simp [hk, lowPassSymbol_zero]
  rw [lowPassSymbol, ite_eq_right hk, Ne, lowSymbol_eq_zero_iff, not_le, and_iff_right hk]

private theorem norm_lowPassSymbol_le (r : ℝ) (k : Axis → ℤ) : ‖lowPassSymbol r k‖ ≤ 1 := by
  rw [lowPassSymbol]
  split
  · simp
  · exact norm_lowSymbol_le r k

theorem lowPassSymbol_act (r : ℝ) (g : Gamma) (k : Axis → ℤ) :
    lowPassSymbol r (act g k) = lowPassSymbol r k := by
  have h : act g k = 0 ↔ k = 0 := (actEquiv (A := ℤ) g).map_eq_zero_iff
  simp only [lowPassSymbol, lowSymbol_act, h]

theorem finite_lowPassSymbol {r : ℝ} (hr : 0 < r) : FiniteSymbol (lowPassSymbol r) := by
  refine FiniteSymbol.of_radius (R := 2) hr (fun k hk =>
    ((lowPassSymbol_ne_zero_iff r k).mp hk).2.le) ?_
  intro k
  by_cases hk : k = 0
  · simp [hk, lowPassSymbol_zero]
  simp only [lowPassSymbol, neg_eq_zero, ite_eq_right hk, (finite_lowSymbol hr).2]



private theorem norm_scaledFrequency_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (k : Axis → ℤ) :
    ‖scaledFrequency r k‖ ≤ ‖scaledFrequency s k‖ := by
  rw [norm_scaledFrequency hr, norm_scaledFrequency (hr.trans hrs)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs (by positivity)) (norm_nonneg _)

private theorem bandSymbol_disjoint {r s : ℝ} (hr : 0 ≤ r) (hrs : 4*r ≤ s) (k : Axis → ℤ) :
    bandSymbol r k * bandSymbol s k = 0 := by
  by_cases hk : bandSymbol r k = 0
  · rw [hk, zero_mul]
  refine mul_eq_zero.mpr (Or.inr (not_ne_iff.mp fun h => ?_))
  have h₁ := ((bandSymbol_ne_zero_iff r k).mp hk).1
  have h₂ := ((bandSymbol_ne_zero_iff s k).mp h).2
  have hi := norm_scaledFrequency_mono (by positivity) hrs k
  rw [show (4:ℝ)*r = 2*(2*r) by ring, scaledFrequency_double, norm_two_smul_vec,
    scaledFrequency_double, norm_two_smul_vec] at hi
  linarith

private theorem lowSymbol_eq_mean {r : ℝ} (hr : 1 ≤ π*r) (k : Axis → ℤ) :
    lowSymbol r k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · rw [ite_eq_left hk, hk, lowSymbol_zero]
  rw [ite_eq_right hk, lowSymbol_eq_zero_iff]
  have h : 0 ≤ r := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ π*r) Real.pi_pos
  rw [norm_scaledFrequency h]
  exact (show 2 ≤ 2*π*r by linarith).trans (le_mul_of_one_le_right (by positivity)
    ((one_le_frequency_norm hk).trans (norm_le_frequency k)))

theorem bandSymbol_empty {r : ℝ} (hr : 1 ≤ π*r) : bandSymbol r = 0 := by
  funext k
  rw [bandSymbol, lowSymbol_eq_mean hr, lowSymbol_eq_mean (by linarith : 1 ≤ π*(2*r)), sub_self]
  rfl

/-! Simultaneous dyadic choice from (2.25) with `a = B ^ (-γ₂)`. -/
theorem exists_dyadic_cutoff {a D : ℝ} (ha : 0 < a) (had : a ≤ D) :
    ∃ ℓ > 0, ∃ n : ℕ, a ≤ ℓ ∧ ℓ < 2*a ∧ 2^n * ℓ = D := by
  obtain ⟨n, hl, hu⟩ := exists_nat_pow_near ((one_le_div ha).mpr had) (one_lt_two : (1:ℝ) < 2)
  have hD := ha.trans_le had
  refine ⟨D / 2^n, by positivity, n, ?_, ?_, mul_div_cancel₀ _ (by positivity)⟩
  · rw [le_div_iff₀ (by positivity), mul_comm]
    exact (le_div_iff₀ ha).mp hl
  · rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ ha, pow_succ] at hu
    linarith

private theorem sum_bandSymbol (r : ℝ) (n : ℕ) (k : Axis → ℤ) :
    ∑ j ∈ Finset.range n, bandSymbol (2^j * r) k = lowSymbol r k - lowSymbol (2^n * r) k := by
  simpa only [bandSymbol, pow_succ', mul_assoc, pow_zero, one_mul] using
    Finset.sum_range_sub' (fun j => lowSymbol (2^j * r) k) n

private theorem dyadicSymbol {r : ℝ} {n : ℕ} (h : 2^n * r = 1) :
    (fun k => ∑ j ∈ Finset.range (n+1), bandSymbol (2^j * r) k) = lowPassSymbol r := by
  funext k
  rw [sum_bandSymbol, pow_succ', mul_assoc, h, mul_one,
    lowSymbol_eq_mean (by linarith [Real.two_le_pi] : 1 ≤ π*2), lowPassSymbol]
  by_cases hk : k = 0
  · rw [ite_eq_left hk, ite_eq_left hk, hk, lowSymbol_zero, sub_self]
  rw [ite_eq_right hk, ite_eq_right hk, sub_zero]

private theorem dyadicScalar {r : ℝ} (hr : 0 < r) {n : ℕ} (h : 2^n * r = 1) (f : Torus → ℝ) :
    scalarMultiplier (lowPassSymbol r) f =
      fun x => ∑ j ∈ Finset.range (n+1), scalarMultiplier (bandSymbol (2^j * r)) f x := by
  rw [← dyadicSymbol h]
  exact scalarMultiplier_sum _ (a := fun j => bandSymbol (2^j * r))
    (fun _ _ => finite_bandSymbol (by positivity)) _

theorem dyadicVector {r : ℝ} (hr : 0 < r) {n : ℕ} (h : 2^n * r = 1) (u : Slice) :
    vectorMultiplier (lowPassSymbol r) u =
      ∑ j ∈ Finset.range (n+1), vectorMultiplier (bandSymbol (2^j * r)) u := by
  rw [← dyadicSymbol h]
  exact vectorMultiplier_sum _ (a := fun j => bandSymbol (2^j * r))
    (fun _ _ => finite_bandSymbol (by positivity)) _


end CriticalNS.Fourier

end Shard_DyadicBands

section Shard_KernelTransfer

/-!
Periodization transfer from Section 2.2. Uniqueness of Fourier coefficients against continuous
test functions replaces pointwise periodization sums, requiring only integrability of the
Euclidean kernel. Weights pull back along the quotient map with constant `1`.
-/

namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Rotations Chart Set
open scoped Real FourierTransform RealInnerProductSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : α → ℂ}
  {p : α → Torus} {m : (Axis → ℤ) → ℂ}

theorem integrable_test_push (hK : Integrable K μ) (hp : Measurable p) (f : C(Torus, ℂ)) :
    Integrable (fun x => K x * f (p x)) μ :=
  hK.mul_bdd (f.continuous.measurable.comp hp).aestronglyMeasurable
    (ae_of_all _ fun x => f.norm_coe_le_norm (p x))

@[expose] def testPush (hK : Integrable K μ) (hp : Measurable p) : C(Torus, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, K x * f (p x) ∂μ
      map_add' := by
        intro f g
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (integrable_test_push hK hp f) (integrable_test_push hK hp g)
      map_smul' := by
        intro c f
        simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul,
          mul_left_comm (K _) c, integral_const_mul] }
    (∫ x, ‖K x‖ ∂μ) fun f => by
      change ‖∫ x, K x * f (p x) ∂μ‖ ≤ _
      rw [← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono (integrable_test_push hK hp f).norm (hK.norm.mul_const _) ?_)
      intro x
      change ‖K x * f (p x)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

theorem FiniteSymbol.integral_test_eq (hm : FiniteSymbol m) (hK : Integrable K μ)
    (hp : Measurable p)
    (hs : ∀ k, (∫ y, K y * mFourier (-k) (p y) ∂μ) = m k) (f : C(Torus, ℂ)) :
    (∫ x, (kernel m x : ℂ) * f x ∂dx) = ∫ y, K y * f (p y) ∂μ := by
  have hi := Complex.ofRealCLM.integrable_comp ((hm.smooth_kernel.memLp 1).integrable le_rfl)
  have he : testPush hi (measurable_id (α := Torus)) = testPush hK hp := by
    refine ContinuousLinearMap.ext_on (s := Set.range (mFourier (d := Axis))) ?_ ?_
    · rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
        span_mFourier_closure_eq_top]
      rfl
    · rintro _ ⟨k, rfl⟩
      change (∫ x, (kernel m x : ℂ) * mFourier k x ∂dx) = ∫ y, K y * mFourier k (p y) ∂μ
      simpa only [mFourierCoeff_eq_integral_dx, neg_neg] using
        (hm.coeff_kernel (-k)).trans (hs (-k)).symm
  exact DFunLike.congr_fun he f

private theorem FiniteSymbol.integral_test_le (hm : FiniteSymbol m) (hK : Integrable K μ)
    (hp : Measurable p)
    (hs : ∀ k, (∫ y, K y * mFourier (-k) (p y) ∂μ) = m k)
    {f : Torus → ℝ} (hf : Continuous f) {g : α → ℝ} (hg : Integrable g μ)
    (hle : ∀ y, ‖K y‖ * |f (p y)| ≤ g y) :
    (∫ x, kernel m x * f x ∂dx) ≤ ∫ y, g y ∂μ := by
  let F : C(Torus, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp hf⟩
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← integral_complex_ofReal]
  simp_rw [Complex.ofReal_mul]
  change ‖∫ x, (kernel m x : ℂ) * F x ∂dx‖ ≤ _
  rw [hm.integral_test_eq hK hp hs F]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (integrable_test_push hK hp F).norm hg ?_)
  intro y
  change ‖K y * (f (p y) : ℂ)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact hle y

/-! Regularized sign function; the `ε` term in the denominator yields an explicit pointwise error. -/
private theorem integral_weighted_of_tests {u w : Torus → ℝ} {B : ℝ}
    (hu : Continuous u) (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    (ht : ∀ f : Torus → ℝ, Continuous f → (∀ x, |f x| ≤ w x) →
      (∫ x, u x * f x ∂dx) ≤ B) :
    (∫ x, |u x| * w x ∂dx) ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let f := fun x => w x * (u x * w x) / (|u x| * w x + ε)
  have hp (x) : 0 < |u x| * w x + ε := add_pos_of_nonneg_of_pos
    (mul_nonneg (abs_nonneg _) (hw0 _)) hε
  have hf : Continuous f :=
    (hw.mul (hu.mul hw)).div ((hu.abs.mul hw).add continuous_const) (fun x => (hp x).ne')
  have hb (x) : |f x| ≤ w x := by
    unfold f
    rw [abs_div, abs_of_pos (hp x), abs_mul, abs_mul,
      abs_of_nonneg (hw0 x), div_le_iff₀ (hp x)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) (hw0 x)
  have hi : Integrable (fun x => u x * f x) dx :=
    (hu.mul hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc : Integrable (fun _ : Torus => ε) dx := integrable_const _
  calc
    (∫ x, |u x| * w x ∂dx) ≤ ∫ x, u x * f x + ε ∂dx := by
      refine integral_mono ((hu.abs.mul hw).integrable_of_hasCompactSupport
        (.of_compactSpace _)) (hi.add hc) fun x => ?_
      change |u x| * w x ≤ u x * (w x * (u x * w x) / (|u x| * w x + ε)) + ε
      rw [← sub_le_iff_le_add, ← mul_div_assoc, le_div_iff₀ (hp x),
        mul_comm (_ - ε), ← sq_sub_sq, mul_pow, sq_abs]
      exact (sub_le_self _ (sq_nonneg ε)).trans_eq (by ring)
    _ ≤ B + ε := by
      rw [integral_add hi hc, integral_const, probReal_univ, one_smul]
      exact add_le_add_left (ht f hf hb) _

private theorem FiniteSymbol.integral_weighted_le (hm : FiniteSymbol m) (hK : Integrable K μ)
    (hp : Measurable p)
    (hs : ∀ k, (∫ y, K y * mFourier (-k) (p y) ∂μ) = m k)
    {w : Torus → ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    {g : α → ℝ} (hg : Integrable g μ) (hle : ∀ y, ‖K y‖ * w (p y) ≤ g y) :
    (∫ x, |kernel m x| * w x ∂dx) ≤ ∫ y, g y ∂μ := by
  refine integral_weighted_of_tests hm.smooth_kernel.continuous hw hw0
    (fun _ hf hfw => hm.integral_test_le hK hp hs hf hg fun y => ?_)
  exact (mul_le_mul_of_nonneg_left (hfw _) (norm_nonneg _)).trans (hle _)

theorem mFourier_scaled_wrap (a : ℝ) (x : Vec) (k : Axis → ℤ) :
    mFourier (-k) (wrap (a • x)) =
      Complex.exp ((↑(-2 * π * ⟪x, a • frequency k⟫) * Complex.I)) := by
  rw [wrap, mFourier_project, PiLp.inner_apply]
  simp only [Pi.neg_apply, Int.cast_neg, PiLp.smul_apply, smul_eq_mul, frequency,
    RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_intCast, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem fourier_scaled_wrap (K : Vec → ℂ) (a : ℝ) (k : Axis → ℤ) :
    (∫ x, K x * mFourier (-k) (wrap (a • x))) = 𝓕 K (a • frequency k) := by
  simp only [mFourier_scaled_wrap, Real.fourier_eq', smul_eq_mul, mul_comm (K _)]

theorem FiniteSymbol.weighted_transfer (hm : FiniteSymbol m)
    {K : Vec → ℂ} (hK : Integrable K) {a : ℝ}
    (hs : ∀ k, 𝓕 K (a • frequency k) = m k)
    {w : Torus → ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    {g : Vec → ℝ} (hg : Integrable g) (hle : ∀ y, ‖K y‖ * w (wrap (a • y)) ≤ g y) :
    (∫ x, |kernel m x| * w x ∂dx) ≤ ∫ y, g y :=
  hm.integral_weighted_le hK (p := fun y => wrap (a • y))
    (wrap_continuous.comp (continuous_id.const_smul a)).measurable
    (fun k => (fourier_scaled_wrap K a k).trans (hs k)) hw hw0 hg hle

private theorem FiniteSymbol.integral_abs_le_fourier (hm : FiniteSymbol m)
    {K : Vec → ℂ} (hK : Integrable K)
    (hs : ∀ k, 𝓕 K (frequency k) = m k) :
    (∫ x, |kernel m x| ∂dx) ≤ ∫ y, ‖K y‖ := by
  simpa only [mul_one] using hm.weighted_transfer hK (a := 1)
    (fun k => by rw [one_smul, hs k]) (w := fun _ => 1) continuous_const (fun _ => zero_le_one) hK.norm (fun _ => (mul_one _).le)

end CriticalNS.Fourier

end Shard_KernelTransfer

section Shard_BandPotential

/-!
Band-limited vector potential from Section 2.2 for physical period `D` and wavelength `d`, with
kernels expressed in unit-torus coordinates. Since the physical curl is `D⁻¹ • curlX`, the vector
potential carries a factor `D`; applying the band multiplier first allows arbitrary inputs.
-/

namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Rotations
open scoped Real ComplexConjugate

@[expose] def greenSymbol (m : (Axis → ℤ) → ℂ) (k : Axis → ℤ) : ℂ :=
  m k / (frequencySquare k : ℂ)

variable {m : (Axis → ℤ) → ℂ} {u : Slice} {D d : ℝ}

theorem FiniteSymbol.green (hm : FiniteSymbol m) : FiniteSymbol (greenSymbol m) := by
  refine ⟨hm.1.subset (fun k hk => ?_), fun k => by
    simp only [greenSymbol, hm.2, frequencySquare_neg, map_div₀, Complex.conj_ofReal]⟩
  exact fun hz => hk (by rw [greenSymbol, hz, zero_div])

theorem FiniteSymbol.potential_eq_curl (hm : FiniteSymbol m) (u : Slice) :
    vectorPotential (vectorMultiplier m u) = curlX (vectorMultiplier (greenSymbol m) u) := by
  refine smoothSlice_ext_of_coeff (smooth_vectorPotential (hm.smooth_vector u))
    (smooth_curlX (hm.green.smooth_vector u)) ?_
  intro k
  rw [sliceCoeff_vectorPotential (hm.smooth_vector u), sliceCoeff_curlX (hm.green.smooth_vector u),
    hm.coeff_vector, hm.green.coeff_vector, map_smul, map_smul, smul_smul, smul_smul, greenSymbol,
    div_mul_eq_mul_div, mul_div_assoc]

private theorem FiniteSymbol.potential_apply (hm : FiniteSymbol m) (u : Slice) (x : Torus) (i : Axis) :
    vectorPotential (vectorMultiplier m u) x i =
      scalarMultiplier (derivSymbol (i+1) (greenSymbol m)) (fun y => u y (i+2)) x -
      scalarMultiplier (derivSymbol (i+2) (greenSymbol m)) (fun y => u y (i+1)) x := by
  rw [hm.potential_eq_curl, curlX_apply]
  simp only [vectorMultiplier_apply, hm.green.partialX_scalar]

@[expose] def bandPotential (D d : ℝ) (u : Slice) : Slice :=
  D • vectorPotential (vectorMultiplier (bandSymbol (d/D)) u)

theorem smooth_bandPotential (hd : 0 < d) (hD : 0 < D) (u : Slice) :
    SmoothSlice (bandPotential D d u) :=
  (smooth_vectorPotential ((finite_bandSymbol (div_pos hd hD)).smooth_vector u)).smul D

theorem integral_bandPotential (hd : 0 < d) (hD : 0 < D) (u : Slice) :
    (∫ x, bandPotential D d u x ∂dx) = 0 := by
  simp only [bandPotential, Pi.smul_apply, integral_smul,
    integral_vectorPotential ((finite_bandSymbol (div_pos hd hD)).smooth_vector u), smul_zero]

private theorem divergenceX_bandPotential (hd : 0 < d) (hD : 0 < D) (u : Slice) :
    divergenceX (bandPotential D d u) = 0 := by
  have h := (finite_bandSymbol (div_pos hd hD)).smooth_vector u
  rw [bandPotential, divergenceX_smul (smooth_vectorPotential h), divergenceX_vectorPotential h]
  funext x
  exact mul_zero D

private theorem leray_bandPotential (hd : 0 < d) (hD : 0 < D) (u : Slice) :
    leray (bandPotential D d u) = bandPotential D d u :=
  leray_eq_self (integral_bandPotential hd hD u) (divergenceX_bandPotential hd hD u)

/-- Identity `K_d P = K_d` from Section 2.2 under the zero-mean Leray projection convention. -/
private theorem bandPotential_leray (hd : 0 < d) (hD : 0 < D) (hu : SmoothSlice u) :
    bandPotential D d (leray u) = bandPotential D d u := by
  have h := finite_bandSymbol (div_pos hd hD)
  rw [bandPotential, ← h.leray_vector hu, vectorPotential_leray (h.smooth_vector _)]
  rfl

/-- Applying the physical curl to `K_d` yields `P P_d`. -/
private theorem curlX_bandPotential (hd : 0 < d) (hD : 0 < D) (u : Slice) :
    D⁻¹ • curlX (bandPotential D d u) = leray (vectorMultiplier (bandSymbol (d/D)) u) := by
  have h := (finite_bandSymbol (div_pos hd hD)).smooth_vector u
  rw [bandPotential, curlX_smul (smooth_vectorPotential h), curlX_vectorPotential h,
    inv_smul_smul₀ hD.ne']

private theorem bandPotential_curlX (hd : 0 < d) (hD : 0 < D) (hu : SmoothSlice u) :
    D⁻¹ • bandPotential D d (curlX u) = leray (vectorMultiplier (bandSymbol (d/D)) u) := by
  have h := finite_bandSymbol (div_pos hd hD)
  rw [bandPotential, ← h.curlX_vector hu, vectorPotential_curlX (h.smooth_vector _),
    inv_smul_smul₀ hD.ne']

private theorem bandPotential_push (hd : 0 < d) (hD : 0 < D) (g : Gamma) (u : Slice) :
    bandPotential D d (push g u) = push g (bandPotential D d u) := by
  have h := finite_bandSymbol (div_pos hd hD)
  rw [bandPotential, h.vector_push g (bandSymbol_act _ _), vectorPotential_push (h.smooth_vector _)]
  funext x
  simp only [push, bandPotential, Pi.smul_apply, map_smul]

private theorem bandPotential_translate (hd : 0 < d) (hD : 0 < D) (u : Slice) (a : Torus) :
    bandPotential D d (fun x => u (x+a)) = fun x => bandPotential D d u (x+a) := by
  have h := finite_bandSymbol (div_pos hd hD)
  rw [bandPotential, h.vector_translate u, vectorPotential_translate (h.smooth_vector _)]
  rfl

theorem partialSlice_smul (hu : SmoothSlice u) (c : ℝ) (j : Axis) :
    partialSlice j (c • u) = c • partialSlice j u := by
  ext x i
  simp only [partialSlice_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
    partialX_const_mul (hu _)]

private theorem bandPotential_partialSlice (hd : 0 < d) (hD : 0 < D) (hu : SmoothSlice u) (j : Axis) :
    bandPotential D d (partialSlice j u) = partialSlice j (bandPotential D d u) := by
  have h := finite_bandSymbol (div_pos hd hD)
  rw [bandPotential, h.vector_partialSlice hu, vectorPotential_partialSlice (h.smooth_vector _),
    bandPotential, partialSlice_smul (smooth_vectorPotential (h.smooth_vector _))]

private theorem modeEnergy_smul (u : Slice) (c : ℝ) (k : Axis → ℤ) :
    modeEnergy (c • u) k = c^2 * modeEnergy u k := by
  simp only [modeEnergy, sliceCoeff_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

private theorem modeEnergy_bandPotential (hd : 0 < d) (hD : 0 < D) (u : Slice) (k : Axis → ℤ) :
    modeEnergy (bandPotential D d u) k =
      D^2 / frequencySquare k * modeEnergy (leray (vectorMultiplier (bandSymbol (d/D)) u)) k := by
  rw [bandPotential, modeEnergy_smul, modeEnergy_vectorPotential
    ((finite_bandSymbol (div_pos hd hD)).smooth_vector _), norm_poissonSymbol, div_eq_mul_inv (D^2) (frequencySquare k),
    mul_assoc]


private theorem band_frequency_gap {k : Axis → ℤ}
    (hk : bandSymbol (d/D) k ≠ 0) :
    D^2 / frequencySquare k < (2*d)^2 := by
  have hD : D ≠ 0 := fun he => hk (by rw [he, div_zero, bandSymbol, mul_zero, sub_self])
  have hne : k ≠ 0 := fun h => hk (by rw [h, bandSymbol_zero])
  have h := ((bandSymbol_ne_zero_iff _ _).mp hk).1
  have hs := pow_lt_pow_left₀ h (by norm_num) (by decide : (2:ℕ) ≠ 0)
  rw [norm_scaledFrequency_sq] at hs
  rw [div_lt_iff₀ (frequencySquare_pos hne)]
  have hD2 := sq_pos_of_ne_zero hD
  field_simp at hs
  rw [one_lt_div hD2] at hs
  linarith

private theorem modeEnergy_bandPotential_le (hd : 0 < d) (hD : 0 < D) (u : Slice) (k : Axis → ℤ) :
    modeEnergy (bandPotential D d u) k ≤
      (2*d)^2 * modeEnergy (vectorMultiplier (bandSymbol (d/D)) u) k := by
  have h := finite_bandSymbol (div_pos hd hD)
  rw [modeEnergy_bandPotential hd hD]
  refine (mul_le_mul_of_nonneg_left (modeEnergy_leray_le (h.smooth_vector u) k)
    (div_nonneg (sq_nonneg D) (frequencySquare_nonneg k))).trans ?_
  by_cases hk : bandSymbol (d/D) k = 0
  · simp only [h.modeEnergy_vector, hk, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_mul, mul_zero, le_refl]
  exact mul_le_mul_of_nonneg_right (band_frequency_gap hk).le (modeEnergy_nonneg _ _)

private theorem integral_bandPotential_sq_le_band (hd : 0 < d) (hD : 0 < D) (u : Slice) :
    (∫ x, ‖bandPotential D d u x‖ ^ 2 ∂dx) ≤
      (2*d)^2 * ∫ x, ‖vectorMultiplier (bandSymbol (d/D)) u x‖ ^ 2 ∂dx :=
  hasSum_le (modeEnergy_bandPotential_le hd hD u)
    (hasSum_modeEnergy ((smooth_bandPotential hd hD u).memLp 2))
    ((hasSum_modeEnergy (((finite_bandSymbol (div_pos hd hD)).smooth_vector u).memLp 2)).mul_left _)

private theorem integral_bandPotential_sq_le (hd : 0 < d) (hD : 0 < D) (hu : MemLp u 2 dx) :
    (∫ x, ‖bandPotential D d u x‖ ^ 2 ∂dx) ≤ (2*d)^2 * ∫ x, ‖u x‖ ^ 2 ∂dx := by
  refine (integral_bandPotential_sq_le_band hd hD u).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  simpa only [one_pow, one_mul] using
    (finite_bandSymbol (div_pos hd hD)).integral_vector_sq_le hu (norm_bandSymbol_le _)



theorem smooth_laplacianSlice (hu : SmoothSlice u) : SmoothSlice (laplacianSlice u) :=
  smoothSlice_sum _ (w := fun j => partialSlice j (partialSlice j u))
    (fun j _ => smooth_partialSlice (smooth_partialSlice hu j) j)

theorem FiniteSymbol.laplacian_green (hm : FiniteSymbol m) (hz : m 0 = 0) (u : Slice) :
    laplacianSlice (vectorMultiplier (greenSymbol m) u) = -vectorMultiplier m u := by
  have h := hm.green.smooth_vector u
  refine smoothSlice_ext_of_coeff (smooth_laplacianSlice h)
    (fun i => ContDiff.neg (hm.smooth_vector u i)) ?_
  intro k
  rw [← neg_one_smul ℝ (vectorMultiplier m u), sliceCoeff_smul, hm.coeff_vector]
  funext i
  simp only [sliceCoeff, laplacianSlice_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_neg, Complex.ofReal_one]
  rw [mFourierCoeff_laplacianX (h i), ← frequencySquare]
  simp only [vectorMultiplier_apply, hm.green.coeff_scalar, greenSymbol]
  by_cases hk : k = 0
  · simp [hk, hz]
  have hne := Complex.ofReal_ne_zero.mpr (frequencySquare_pos hk).ne'
  field_simp

theorem FiniteSymbol.leray_apply (hm : FiniteSymbol m) (hz : m 0 = 0)
    (u : Slice) (x : Torus) (i : Axis) :
    leray (vectorMultiplier m u) x i =
      scalarMultiplier m (fun y => u y i) x +
      ∑ j, scalarMultiplier (derivSymbol i (derivSymbol j (greenSymbol m))) (fun y => u y j) x := by
  rw [← curlX_vectorPotential (hm.smooth_vector u), hm.potential_eq_curl,
    curlX_curlX (hm.green.smooth_vector u), hm.laplacian_green hz u, sub_neg_eq_add, add_comm]
  have h := hm.green.smooth_vector u
  simp only [Pi.add_apply, PiLp.add_apply, gradientX]
  unfold divergenceX
  rw [partialX_sum _ (g := fun j => partialX j (fun y => vectorMultiplier (greenSymbol m) u y j))
    (fun j _ => (h j).partialX j)]
  simp only [vectorMultiplier_apply, hm.green.partialX_scalar, (hm.green.deriv _).partialX_scalar]


end CriticalNS.Fourier

end Shard_BandPotential
