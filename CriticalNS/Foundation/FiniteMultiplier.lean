module

public import CriticalNS.Foundation.VectorPotential
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
第 2.2 节的有限 Fourier 乘子。允许复符号，保留实函数所需的共轭对称。
卷积使用单位体积 dx，空间导数作用在单位环面坐标上。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Rotations
open scoped Real ComplexConjugate

def FiniteSymbol (m : (Axis → ℤ) → ℂ) : Prop :=
  (Function.support m).Finite ∧ ∀ k, m (-k) = conj (m k)

def kernel (m : (Axis → ℤ) → ℂ) : Torus → ℝ := realSynthesis m

def scalarMultiplier (m : (Axis → ℤ) → ℂ) (f : Torus → ℝ) : Torus → ℝ :=
  realSynthesis (fun k => m k * mFourierCoeff (fun x => (f x : ℂ)) k)

def vectorMultiplier (m : (Axis → ℤ) → ℂ) (u : Slice) : Slice :=
  fun x => WithLp.toLp 2 fun i => scalarMultiplier m (fun y => u y i) x

def derivSymbol (j : Axis) (m : (Axis → ℤ) → ℂ) (k : Axis → ℤ) : ℂ :=
  2 * (π : ℂ) * Complex.I * k j * m k

variable {m n : (Axis → ℤ) → ℂ} {f g : Torus → ℝ} {u v : Slice}

theorem summableMoments_of_finite (h : (Function.support m).Finite) : SummableMoments m := by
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

theorem FiniteSymbol.scalar_eq_self (hm : FiniteSymbol m) (hf : SmoothScalar f)
    (h : ∀ k : Axis → ℤ, mFourierCoeff (fun x => (f x : ℂ)) k ≠ 0 → m k = 1) :
    scalarMultiplier m f = f := by
  apply smooth_ext_of_mFourierCoeff (hm.smooth_scalar f) hf
  intro k
  rw [hm.coeff_scalar]
  by_cases hk : mFourierCoeff (fun x => (f x : ℂ)) k = 0
  · rw [hk, mul_zero]
  · rw [h k hk, one_mul]

theorem FiniteSymbol.scalar_comp (hm : FiniteSymbol m) (hn : FiniteSymbol n) (f : Torus → ℝ) :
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

/-- 卷积积分可用任意测度，因而也可处理带权点源。 -/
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

theorem FiniteSymbol.scalar_sub (hm : FiniteSymbol m) (hf : SmoothScalar f)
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

theorem FiniteSymbol.curlX_vector (hm : FiniteSymbol m) (hu : SmoothSlice u) :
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

theorem FiniteSymbol.scalar_translate (hm : FiniteSymbol m)
    (f : Torus → ℝ) (a : Torus) :
    scalarMultiplier m (fun x => f (x + a)) = fun x => scalarMultiplier m f (x + a) := by
  refine smooth_ext_of_mFourierCoeff (hm.smooth_scalar _) (smooth_translate (hm.smooth_scalar f) a) ?_
  intro k
  rw [hm.coeff_scalar, mFourierCoeff_translate (fun x => (f x : ℂ)),
    mFourierCoeff_translate (fun x => (scalarMultiplier m f x : ℂ)), hm.coeff_scalar, mul_left_comm]

theorem FiniteSymbol.vector_translate (hm : FiniteSymbol m) (u : Slice) (a : Torus) :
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

theorem FiniteSymbol.integral_vector_sq_le (hm : FiniteSymbol m) (hu : MemLp u 2 dx)
    {C : ℝ} (hc : ∀ k, ‖m k‖ ≤ C) :
    (∫ x, ‖vectorMultiplier m u x‖ ^ 2 ∂dx) ≤ C ^ 2 * ∫ x, ‖u x‖ ^ 2 ∂dx := by
  refine hasSum_le (fun k => ?_) (hasSum_modeEnergy ((hm.smooth_vector u).memLp 2))
    ((hasSum_modeEnergy hu).mul_left _)
  rw [hm.modeEnergy_vector]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc k) _)
    (modeEnergy_nonneg _ _)

end CriticalNS.Fourier
