module

public import CriticalNS.Foundation.FourierSynthesis
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Poisson equation and zero-mean Leray projection on the three-dimensional unit torus `𝕋³`.
The inverse Laplacian is constructed from the negative eigenvalues of `Δ`, annihilating
the zero frequency mode; the Leray projector subtracts both the irrotational gradient
and the spatial mean.
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus
open scoped Real ContDiff ComplexConjugate RealInnerProductSpace

def frequencySquare (k : Axis → ℤ) : ℝ := ∑ j, (2 * π * (k j : ℝ)) ^ 2

theorem frequencySquare_neg (k : Axis → ℤ) : frequencySquare (-k) = frequencySquare k := by
  simp only [frequencySquare, Pi.neg_apply, Int.cast_neg, mul_neg, neg_sq]

theorem frequencySquare_zero : frequencySquare 0 = 0 := by
  simp [frequencySquare]

theorem frequencySquare_nonneg (k : Axis → ℤ) : 0 ≤ frequencySquare k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frequencySquare_eq (k : Axis → ℤ) :
    frequencySquare k = (2 * π) ^ 2 * ∑ j, (k j : ℝ) ^ 2 := by
  simp only [frequencySquare, mul_pow, Finset.mul_sum]

theorem frequencySquare_lower (k : Axis → ℤ) : (2 * π * ‖k‖) ^ 2 ≤ frequencySquare k := by
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun i => ‖k i‖) Finset.univ_nonempty
  have he : ‖k‖ = ‖k j‖ := le_antisymm
    ((pi_norm_le_iff_of_nonempty k).mpr fun i => hj i (Finset.mem_univ _)) (norm_le_pi_norm k j)
  rw [frequencySquare_eq, mul_pow, he, Int.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => sq_nonneg (k i : ℝ))
    (Finset.mem_univ j)) (sq_nonneg _)

theorem one_le_frequency_norm {k : Axis → ℤ} (hk : k ≠ 0) : 1 ≤ ‖k‖ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
  refine le_trans ?_ (norm_le_pi_norm k j)
  rw [Int.norm_eq_abs, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (show k j ≠ 0 from hj)

theorem frequencySquare_gap {k : Axis → ℤ} (hk : k ≠ 0) : (2 * π) ^ 2 ≤ frequencySquare k := by
  apply le_trans _ (frequencySquare_lower k)
  exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity)
    (one_le_frequency_norm hk)) _

theorem frequencySquare_pos {k : Axis → ℤ} (hk : k ≠ 0) : 0 < frequencySquare k :=
  lt_of_lt_of_le (by positivity) (frequencySquare_gap hk)

/-- Fourier symbol `-(4π²|k|²)⁻¹` of `Δ⁻¹`, vanishing at zero frequency via `0⁻¹ = 0`. -/
def poissonSymbol (k : Axis → ℤ) : ℂ := (-(frequencySquare k : ℂ))⁻¹

theorem poissonSymbol_zero : poissonSymbol 0 = 0 := by
  simp [poissonSymbol, frequencySquare_zero]

theorem poissonSymbol_conj (k : Axis → ℤ) : poissonSymbol (-k) = conj (poissonSymbol k) := by
  simp only [poissonSymbol, frequencySquare_neg, map_inv₀, map_neg, Complex.conj_ofReal]

theorem norm_poissonSymbol (k : Axis → ℤ) : ‖poissonSymbol k‖ = (frequencySquare k)⁻¹ := by
  rw [poissonSymbol, norm_inv, norm_neg, Complex.norm_of_nonneg (frequencySquare_nonneg k)]

theorem norm_poissonSymbol_le (k : Axis → ℤ) : ‖poissonSymbol k‖ ≤ ((2 * π) ^ 2)⁻¹ := by
  by_cases hk : k = 0
  · rw [hk, poissonSymbol_zero, norm_zero]
    positivity
  rw [norm_poissonSymbol]
  exact (inv_le_inv₀ (frequencySquare_pos hk) (by positivity)).mpr (frequencySquare_gap hk)

theorem weighted_poissonSymbol_le (k : Axis → ℤ) :
    (1 + ‖k‖) ^ 2 * ‖poissonSymbol k‖ ≤ (π ^ 2)⁻¹ := by
  by_cases hk : k = 0
  · rw [hk, poissonSymbol_zero, norm_zero, norm_zero, mul_zero]
    positivity
  rw [norm_poissonSymbol, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (frequencySquare_pos hk) (by positivity), one_mul, ← mul_pow]
  apply le_trans _ (frequencySquare_lower k)
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [one_le_frequency_norm hk, Real.pi_pos]

def solvePoisson (f : Torus → ℝ) : Torus → ℝ :=
  realSynthesis (fun k => poissonSymbol k * mFourierCoeff (fun x => (f x : ℂ)) k)

variable {f g : Torus → ℝ}

theorem summableMoments_poisson (hf : SmoothScalar f) :
    SummableMoments (fun k => poissonSymbol k * mFourierCoeff (fun x => (f x : ℂ)) k) := by
  refine (summableMoments_mFourierCoeff hf).mul_of_norm_le
    (C := ((2 * π) ^ 2)⁻¹) (q := 0) (fun k => ?_)
  simpa only [pow_zero, mul_one] using norm_poissonSymbol_le k

theorem smooth_solvePoisson (hf : SmoothScalar f) : SmoothScalar (solvePoisson f) :=
  smooth_realSynthesis (summableMoments_poisson hf)

theorem mFourierCoeff_solvePoisson (hf : SmoothScalar f) (k : Axis → ℤ) :
    mFourierCoeff (fun x => (solvePoisson f x : ℂ)) k =
      poissonSymbol k * mFourierCoeff (fun x => (f x : ℂ)) k := by
  refine mFourierCoeff_realSynthesis (summableMoments_poisson hf).summable (fun l => ?_) k
  rw [poissonSymbol_conj, mFourierCoeff_real_neg, map_mul]

theorem tsum_weighted_solvePoisson_le (hf : SmoothScalar f) (p : ℕ) :
    (∑' k, (1 + ‖k‖) ^ (p + 2) * ‖mFourierCoeff (fun x => (solvePoisson f x : ℂ)) k‖) ≤
      (π ^ 2)⁻¹ * ∑' k, (1 + ‖k‖) ^ p * ‖mFourierCoeff (fun x => (f x : ℂ)) k‖ := by
  rw [← tsum_mul_left]
  refine (summable_weighted_mFourierCoeff (smooth_solvePoisson hf) (p + 2)).tsum_le_tsum
    (fun k => ?_) ((summable_weighted_mFourierCoeff hf p).mul_left _)
  rw [mFourierCoeff_solvePoisson hf, norm_mul, pow_add]
  calc
    _ = ((1 + ‖k‖) ^ 2 * ‖poissonSymbol k‖) *
        ((1 + ‖k‖) ^ p * ‖mFourierCoeff (fun x => (f x : ℂ)) k‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (weighted_poissonSymbol_le k) (by positivity)

theorem mFourierCoeff_zero_frequency (f : Torus → ℝ) :
    mFourierCoeff (fun x => (f x : ℂ)) 0 = (∫ x, f x ∂dx : ℝ) := by
  rw [mFourierCoeff_eq_integral_dx]
  simp only [neg_zero, mFourier_zero, ContinuousMap.one_apply, mul_one, integral_complex_ofReal]

theorem mFourierCoeff_real_const (c : ℝ) (k : Axis → ℤ) :
    mFourierCoeff (fun _ : Torus => (c : ℂ)) k = if k = 0 then (c : ℂ) else 0 := by
  have h := mFourierCoeff_mFourier 0 k
  rw [mFourierCoeff_eq_integral_dx] at h ⊢
  simp only [mFourier_zero, ContinuousMap.one_apply, one_mul] at h
  rw [integral_const_mul, h, mul_ite, mul_one, mul_zero]

theorem mFourierCoeff_real_sub (hf : SmoothScalar f) (hg : SmoothScalar g) (k : Axis → ℤ) :
    mFourierCoeff (fun x => ((f x - g x : ℝ) : ℂ)) k =
      mFourierCoeff (fun x => (f x : ℂ)) k - mFourierCoeff (fun x => (g x : ℂ)) k := by
  simp_rw [mFourierCoeff_eq_integral_dx, Complex.ofReal_sub, sub_mul]
  exact integral_sub (integrable_mul_mFourier ((hf.memLp 1).integrable le_rfl) _)
    (integrable_mul_mFourier ((hg.memLp 1).integrable le_rfl) _)

theorem smooth_ext_of_mFourierCoeff (hf : SmoothScalar f) (hg : SmoothScalar g)
    (he : ∀ k : Axis → ℤ, mFourierCoeff (fun x => (f x : ℂ)) k =
      mFourierCoeff (fun x => (g x : ℂ)) k) : f = g := by
  have h := congrArg realSynthesis (funext he)
  rw [realSynthesis_mFourierCoeff hf, realSynthesis_mFourierCoeff hg] at h
  exact h

theorem integral_solvePoisson (hf : SmoothScalar f) : (∫ x, solvePoisson f x ∂dx) = 0 := by
  apply Complex.ofReal_eq_zero.mp
  rw [← mFourierCoeff_zero_frequency, mFourierCoeff_solvePoisson hf, poissonSymbol_zero, zero_mul]

theorem smooth_laplacianX (hf : SmoothScalar f) : SmoothScalar (laplacianX f) :=
  ContDiff.sum fun j _ => (hf.partialX j).partialX j

theorem laplacianX_solvePoisson (hf : SmoothScalar f) :
    laplacianX (solvePoisson f) = fun x => f x - ∫ y, f y ∂dx := by
  have hc : SmoothScalar (fun _ => ∫ y, f y ∂dx) := contDiff_const
  refine smooth_ext_of_mFourierCoeff (smooth_laplacianX (smooth_solvePoisson hf))
    (ContDiff.sub hf hc) ?_
  intro k
  rw [mFourierCoeff_laplacianX (smooth_solvePoisson hf),
    mFourierCoeff_solvePoisson hf, mFourierCoeff_real_sub hf hc, mFourierCoeff_real_const]
  by_cases hk : k = 0
  · rw [ite_eq_left hk, hk, poissonSymbol_zero, zero_mul, mul_zero, mFourierCoeff_zero_frequency,
      sub_self]
  have hne : -(frequencySquare k : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (frequencySquare_pos hk).ne')
  rw [ite_eq_right hk, sub_zero, ← frequencySquare, poissonSymbol, ← mul_assoc,
    mul_inv_cancel₀ hne, one_mul]

theorem solvePoisson_laplacianX (hf : SmoothScalar f) :
    solvePoisson (laplacianX f) = fun x => f x - ∫ y, f y ∂dx := by
  rw [← laplacianX_solvePoisson hf]
  apply smooth_ext_of_mFourierCoeff (smooth_solvePoisson (smooth_laplacianX hf))
    (smooth_laplacianX (smooth_solvePoisson hf))
  intro k
  rw [mFourierCoeff_solvePoisson (smooth_laplacianX hf), mFourierCoeff_laplacianX hf,
    mFourierCoeff_laplacianX (smooth_solvePoisson hf), mFourierCoeff_solvePoisson hf, mul_left_comm]

theorem solvePoisson_zero : solvePoisson 0 = 0 := by
  ext x
  simp [solvePoisson, realSynthesis, synthesis, mFourierCoeff_eq_integral_dx]

theorem solvePoisson_unique (hf : SmoothScalar f) (hg : SmoothScalar g)
    (hm : (∫ x, g x ∂dx) = 0) (hd : laplacianX g = fun x => f x - ∫ y, f y ∂dx) :
    g = solvePoisson f := by
  have h := solvePoisson_laplacianX hg
  rw [hd, ← laplacianX_solvePoisson hf, solvePoisson_laplacianX (smooth_solvePoisson hf),
    integral_solvePoisson hf, hm] at h
  simpa only [sub_zero] using h.symm

theorem partialX_sub (hf : SmoothScalar f) (hg : SmoothScalar g) (j : Axis) :
    partialX j (fun x => f x - g x) = fun x => partialX j f x - partialX j g x := by
  funext x
  have h := ((hasDerivAt_shift hf j x 0).sub (hasDerivAt_shift hg j x 0)).deriv
  have hzero : project 0 = 0 := by ext i; rfl
  simpa only [Pi.single_zero, hzero, add_zero] using! h

theorem partialX_sub_const (f : Torus → ℝ) (c : ℝ) (j : Axis) :
    partialX j (fun x => f x - c) = partialX j f := by
  funext x
  simp only [partialX, deriv_sub_const]

theorem solvePoisson_partialX (hf : SmoothScalar f) (j : Axis) :
    solvePoisson (partialX j f) = partialX j (solvePoisson f) := by
  apply smooth_ext_of_mFourierCoeff (smooth_solvePoisson (hf.partialX j))
    ((smooth_solvePoisson hf).partialX j)
  intro k
  rw [mFourierCoeff_solvePoisson (hf.partialX j), mFourierCoeff_partialX hf,
    mFourierCoeff_partialX (smooth_solvePoisson hf), mFourierCoeff_solvePoisson hf, mul_left_comm]

/-- Mixed second-order partial derivatives of smooth periodic scalars commute via Fourier multipliers. -/
theorem partialX_comm (hf : SmoothScalar f) (i j : Axis) :
    partialX i (partialX j f) = partialX j (partialX i f) := by
  apply smooth_ext_of_mFourierCoeff ((hf.partialX j).partialX i) ((hf.partialX i).partialX j)
  intro k
  rw [mFourierCoeff_partialX (hf.partialX j), mFourierCoeff_partialX (hf.partialX i),
    mFourierCoeff_partialX hf, mFourierCoeff_partialX hf, mul_left_comm]

def SmoothSlice (u : Slice) : Prop := ∀ i, SmoothScalar (fun x => u x i)

def gradientX (f : Torus → ℝ) : Slice := fun x => WithLp.toLp 2 (fun i => partialX i f x)

def divergenceX (u : Slice) (x : Torus) : ℝ := ∑ i, partialX i (fun y => u y i) x

/-- Zero-mean Leray projector `ℙ u = u - ∫ u - ∇Δ⁻¹(div u)`, annihilating constant fields
and agreeing with `u - ∇Δ⁻¹(div u)` on zero-mean inputs. -/
def leray (u : Slice) : Slice :=
  fun x => u x - (∫ y, u y ∂dx) - gradientX (solvePoisson (divergenceX u)) x

variable {u v : Slice}

theorem leray_eq_sub_gradientX_sub_mean (u : Slice) (x : Torus) :
    leray u x = u x - gradientX (solvePoisson (divergenceX u)) x - ∫ y, u y ∂dx :=
  sub_right_comm _ _ _

theorem leray_eq_sub_gradientX (hm : (∫ y, u y ∂dx) = 0) (x : Torus) :
    leray u x = u x - gradientX (solvePoisson (divergenceX u)) x := by
  rw [leray_eq_sub_gradientX_sub_mean, hm, sub_zero]

theorem SmoothSlice.contDiff (hu : SmoothSlice u) :
    ContDiff ℝ ∞ (fun y => u (project y)) :=
  (contDiff_piLp 2).mpr hu

theorem SmoothSlice.continuous (hu : SmoothSlice u) : Continuous u :=
  project_quotient.continuous_iff.mpr hu.contDiff.continuous

theorem SmoothSlice.integrable (hu : SmoothSlice u) : Integrable u dx :=
  hu.continuous.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem smooth_gradientX (hf : SmoothScalar f) : SmoothSlice (gradientX f) :=
  fun i => hf.partialX i

theorem smooth_divergenceX (hu : SmoothSlice u) : SmoothScalar (divergenceX u) :=
  ContDiff.sum fun i _ => (hu i).partialX i

theorem gradientX_sub_const (f : Torus → ℝ) (c : ℝ) :
    gradientX (fun x => f x - c) = gradientX f := by
  ext x i
  exact congrFun (partialX_sub_const f c i) x

theorem gradientX_zero : gradientX 0 = 0 := by
  ext x i
  simp [gradientX, partialX]

theorem divergenceX_gradientX (f : Torus → ℝ) :
    divergenceX (gradientX f) = laplacianX f := rfl

theorem integral_gradientX (hf : SmoothScalar f) : (∫ x, gradientX f x ∂dx) = 0 := by
  ext i
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (∫ x, gradientX f x ∂dx) = 0
  rw [← L.integral_comp_comm (smooth_gradientX hf).integrable]
  exact integral_partialX_zero hf i

theorem integral_divergenceX (hu : SmoothSlice u) : (∫ x, divergenceX u x ∂dx) = 0 := by
  unfold divergenceX
  rw [integral_finsetSum _ (fun i _ => (((hu i).partialX i).memLp 1).integrable le_rfl)]
  exact Finset.sum_eq_zero fun i _ => integral_partialX_zero (hu i) i

theorem smooth_leray (hu : SmoothSlice u) : SmoothSlice (leray u) := by
  intro i
  exact ((ContDiff.sub (hu i) contDiff_const).sub
    ((smooth_solvePoisson (smooth_divergenceX hu)).partialX i))

theorem integral_leray (hu : SmoothSlice u) : (∫ x, leray u x ∂dx) = 0 := by
  have hp := smooth_solvePoisson (smooth_divergenceX hu)
  have h : Integrable (fun x => u x - ∫ y, u y ∂dx) dx := hu.integrable.sub (integrable_const _)
  unfold leray
  rw [integral_sub h (smooth_gradientX hp).integrable,
    integral_sub hu.integrable (integrable_const _), integral_gradientX hp,
    integral_const, volume_one, one_smul, sub_self, sub_zero]

theorem divergenceX_leray (hu : SmoothSlice u) : divergenceX (leray u) = 0 := by
  let w := solvePoisson (divergenceX u)
  have hw : SmoothScalar w := smooth_solvePoisson (smooth_divergenceX hu)
  have hd (i : Axis) : partialX i (fun y => leray u y i) =
      fun x => partialX i (fun y => u y i) x - partialX i (partialX i w) x := by
    have hi : SmoothScalar (fun y => u y i - (∫ z, u z ∂dx) i) :=
      ContDiff.sub (hu i) contDiff_const
    change partialX i (fun y => u y i - (∫ z, u z ∂dx) i - partialX i w y) = _
    rw [partialX_sub hi (hw.partialX i), partialX_sub_const]
  have he : laplacianX w = divergenceX u := by
    dsimp only [w]
    rw [laplacianX_solvePoisson (smooth_divergenceX hu), integral_divergenceX hu]
    simp only [sub_zero]
  funext x
  simp only [divergenceX, hd, Finset.sum_sub_distrib, Pi.zero_apply]
  exact sub_eq_zero.mpr (congrFun he x).symm

theorem leray_eq_self (hm : (∫ x, u x ∂dx) = 0) (hd : divergenceX u = 0) : leray u = u := by
  funext x
  simp only [leray, hm, hd, solvePoisson_zero, gradientX_zero, Pi.zero_apply, sub_zero]

theorem leray_idempotent (hu : SmoothSlice u) : leray (leray u) = leray u :=
  leray_eq_self (integral_leray hu) (divergenceX_leray hu)

theorem leray_gradientX (hf : SmoothScalar f) : leray (gradientX f) = 0 := by
  funext x
  rw [leray, integral_gradientX hf, divergenceX_gradientX, solvePoisson_laplacianX hf,
    gradientX_sub_const, sub_zero, sub_self]
  rfl

theorem poissonSymbol_gradient_divergence (k : Axis → ℤ) (i : Axis) (z : ℂ) :
    2 * (π : ℂ) * Complex.I * k i * (poissonSymbol k * (2 * (π : ℂ) * Complex.I * z)) =
      k i * z / (∑ j, (k j : ℂ) ^ 2) := by
  let c := 2 * (π : ℂ) * Complex.I
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have he : -(frequencySquare k : ℂ) = c ^ 2 * ∑ j, (k j : ℂ) ^ 2 := by
    rw [frequencySquare_eq]
    unfold c
    push_cast
    rw [mul_pow (2 * (π : ℂ)) Complex.I, Complex.I_sq]
    ring
  rw [poissonSymbol, he, mul_inv_rev, div_eq_mul_inv]
  change c * k i * (_ * (c * z)) = _
  calc
    _ = (c ^ 2 * (c ^ 2)⁻¹) * (k i * z * (∑ j, (k j : ℂ) ^ 2)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hc), one_mul]

/-- Exact Fourier multiplier formula for the zero-mean Leray projection on each frequency mode. -/
theorem mFourierCoeff_leray (hu : SmoothSlice u) (i : Axis) (k : Axis → ℤ) :
    mFourierCoeff (fun x => (leray u x i : ℂ)) k =
      if k = 0 then 0 else
        mFourierCoeff (fun x => (u x i : ℂ)) k -
          k i * (∑ j, (k j : ℂ) * mFourierCoeff (fun x => (u x j : ℂ)) k) /
            (∑ j, (k j : ℂ) ^ 2) := by
  by_cases hk : k = 0
  · rw [ite_eq_left hk, hk, mFourierCoeff_zero_frequency]
    let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
    change ((∫ x, L (leray u x) ∂dx : ℝ) : ℂ) = 0
    rw [L.integral_comp_comm (smooth_leray hu).integrable, integral_leray hu, map_zero,
      Complex.ofReal_zero]
  have hc : SmoothScalar (fun _ => (∫ y, u y ∂dx) i) := contDiff_const
  have hi : SmoothScalar (fun x => u x i - (∫ y, u y ∂dx) i) := ContDiff.sub (hu i) hc
  have hd := smooth_divergenceX hu
  have hp := smooth_solvePoisson hd
  change mFourierCoeff (fun x => ((u x i - (∫ y, u y ∂dx) i -
    partialX i (solvePoisson (divergenceX u)) x : ℝ) : ℂ)) k = _
  rw [ite_eq_right hk, mFourierCoeff_real_sub hi (hp.partialX i),
    mFourierCoeff_real_sub (hu i) hc, mFourierCoeff_real_const, ite_eq_right hk, sub_zero,
    mFourierCoeff_partialX hp, mFourierCoeff_solvePoisson hd]
  unfold divergenceX
  rw [mFourierCoeff_divergence hu, poissonSymbol_gradient_divergence]

theorem integral_inner_gradientX (hf : SmoothScalar f) (hu : SmoothSlice u) :
    (∫ x, ⟪gradientX f x, u x⟫ ∂dx) = -(∫ x, f x * divergenceX u x ∂dx) := by
  have h₁ (i : Axis) : SmoothScalar (fun x => partialX i f x * u x i) :=
    ContDiff.mul (hf.partialX i) (hu i)
  have h₂ (i : Axis) : SmoothScalar (fun x => f x * partialX i (fun y => u y i) x) :=
    ContDiff.mul hf ((hu i).partialX i)
  simp only [PiLp.inner_apply, Real.inner_apply, gradientX,
    divergenceX, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => ((h₁ i).memLp 1).integrable le_rfl),
    integral_finsetSum _ (fun i _ => ((h₂ i).memLp 1).integrable le_rfl), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => integral_partialX_mul hf (hu i) i

theorem integrable_inner_slice (hu : SmoothSlice u) (hv : SmoothSlice v) :
    Integrable (fun x => ⟪u x, v x⟫) dx :=
  (hu.continuous.inner hv.continuous).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem integral_inner_leray_eq (hu : SmoothSlice u) (hv : SmoothSlice v)
    (hm : (∫ x, v x ∂dx) = 0) (hd : divergenceX v = 0) :
    (∫ x, ⟪leray u x, v x⟫ ∂dx) = ∫ x, ⟪u x, v x⟫ ∂dx := by
  have hp := smooth_solvePoisson (smooth_divergenceX hu)
  have hc : SmoothSlice (fun _ => ∫ y, u y ∂dx) := fun _ => contDiff_const
  have h : Integrable (fun x => ⟪u x, v x⟫ - ⟪∫ y, u y ∂dx, v x⟫) dx :=
    (integrable_inner_slice hu hv).sub (integrable_inner_slice hc hv)
  simp only [leray, inner_sub_left]
  rw [integral_sub h (integrable_inner_slice (smooth_gradientX hp) hv),
    integral_sub (integrable_inner_slice hu hv) (integrable_inner_slice hc hv),
    integral_inner hv.integrable, hm, inner_zero_right, integral_inner_gradientX hp hv, hd]
  simp

theorem integral_inner_leray_self_adjoint (hu : SmoothSlice u) (hv : SmoothSlice v) :
    (∫ x, ⟪leray u x, v x⟫ ∂dx) = ∫ x, ⟪u x, leray v x⟫ ∂dx := by
  rw [← integral_inner_leray_eq hu (smooth_leray hv) (integral_leray hv) (divergenceX_leray hv)]
  simp_rw [real_inner_comm _ (leray u _)]
  exact (integral_inner_leray_eq hv (smooth_leray hu) (integral_leray hu)
    (divergenceX_leray hu)).symm

theorem integrable_norm_sq_slice (hu : SmoothSlice u) :
    Integrable (fun x => ‖u x‖ ^ 2) dx := by
  simpa only [real_inner_self_eq_norm_sq] using integrable_inner_slice hu hu

theorem leray_pythagoras (hu : SmoothSlice u) :
    (∫ x, ‖leray u x‖ ^ 2 ∂dx) + (∫ x, ‖u x - leray u x‖ ^ 2 ∂dx) =
      ∫ x, ‖u x‖ ^ 2 ∂dx := by
  have hp := smooth_leray hu
  have he := integral_inner_leray_eq hu hp (integral_leray hu) (divergenceX_leray hu)
  simp only [real_inner_self_eq_norm_sq] at he
  have h : Integrable (fun x => ‖u x‖ ^ 2 - 2 * ⟪u x, leray u x⟫) dx :=
    (integrable_norm_sq_slice hu).sub ((integrable_inner_slice hu hp).const_mul 2)
  simp_rw [norm_sub_sq_real]
  rw [integral_add h (integrable_norm_sq_slice hp),
    integral_sub (integrable_norm_sq_slice hu) ((integrable_inner_slice hu hp).const_mul 2),
    integral_const_mul, ← he]
  ring

theorem integral_norm_sq_leray_le (hu : SmoothSlice u) :
    (∫ x, ‖leray u x‖ ^ 2 ∂dx) ≤ ∫ x, ‖u x‖ ^ 2 ∂dx := by
  rw [← leray_pythagoras hu]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

/-- Integration by parts of the Leray projection against a partial derivative yields a Hessian pairing. -/
theorem integral_leray_mul_partialX (hu : SmoothSlice u) (hf : SmoothScalar f)
    (i j : Axis) :
    (∫ x, leray u x j * partialX i f x ∂dx) =
      (∫ x, u x j * partialX i f x ∂dx) +
        ∫ x, solvePoisson (divergenceX u) x * partialX j (partialX i f) x ∂dx := by
  let c := (∫ y, u y ∂dx) j
  let w := solvePoisson (divergenceX u)
  have hw : SmoothScalar w := smooth_solvePoisson (smooth_divergenceX hu)
  have h₁ : SmoothScalar (fun x => u x j * partialX i f x) :=
    ContDiff.mul (hu j) (hf.partialX i)
  have h₂ : SmoothScalar (fun x => c * partialX i f x) :=
    ContDiff.mul contDiff_const (hf.partialX i)
  have h₃ : SmoothScalar (fun x => partialX j w x * partialX i f x) :=
    ContDiff.mul (hw.partialX j) (hf.partialX i)
  have h : Integrable (fun x => u x j * partialX i f x - c * partialX i f x) dx :=
    ((h₁.memLp 1).integrable le_rfl).sub ((h₂.memLp 1).integrable le_rfl)
  change (∫ x, (u x j - c - partialX j w x) * partialX i f x ∂dx) = _
  simp_rw [sub_mul]
  rw [integral_sub h ((h₃.memLp 1).integrable le_rfl),
    integral_sub ((h₁.memLp 1).integrable le_rfl) ((h₂.memLp 1).integrable le_rfl),
    integral_const_mul, integral_partialX_zero hf i, mul_zero, sub_zero,
    integral_partialX_mul hw (hf.partialX i), sub_neg_eq_add]

theorem curlPair_leray_iff (hu : SmoothSlice u) (hf : SmoothScalar f) (i j : Axis) :
    (∫ x, leray u x j * partialX i f x ∂dx) = (∫ x, leray u x i * partialX j f x ∂dx) ↔
      (∫ x, u x j * partialX i f x ∂dx) = (∫ x, u x i * partialX j f x ∂dx) := by
  rw [integral_leray_mul_partialX hu hf, integral_leray_mul_partialX hu hf,
    partialX_comm hf j i, add_left_inj]

/-- The zero-mean Leray projector preserves distributional vorticity support on smooth slices. -/
theorem curlSupport_leray (hu : SmoothSlice u) : curlSupport (leray u) = curlSupport u := by
  ext x
  simp only [curlSupport, Set.mem_ofPred_eq]
  apply not_congr
  refine exists_congr fun U => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall_congr' fun ψ => forall_congr' fun hψ => forall_congr' fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun j => curlPair_leray_iff hu hψ i j

theorem mFourierCoeff_real_const_mul (f : Torus → ℝ) (c : ℝ) (k : Axis → ℤ) :
    mFourierCoeff (fun x => ((c * f x : ℝ) : ℂ)) k =
      c * mFourierCoeff (fun x => (f x : ℂ)) k := by
  simp only [mFourierCoeff_eq_integral_dx, Complex.ofReal_mul, mul_assoc, integral_const_mul]

theorem partialX_const_mul (hf : SmoothScalar f) (c : ℝ) (j : Axis) :
    partialX j (fun x => c * f x) = fun x => c * partialX j f x := by
  funext x
  have h := ((hasDerivAt_shift hf j x 0).const_mul c).deriv
  have hzero : project 0 = 0 := by ext i; rfl
  simpa only [Pi.single_zero, hzero, add_zero] using! h

theorem solvePoisson_sub (hf : SmoothScalar f) (hg : SmoothScalar g) :
    solvePoisson (fun x => f x - g x) = fun x => solvePoisson f x - solvePoisson g x := by
  have hs : SmoothScalar (fun x => f x - g x) := ContDiff.sub hf hg
  refine smooth_ext_of_mFourierCoeff (smooth_solvePoisson hs)
    (ContDiff.sub (smooth_solvePoisson hf) (smooth_solvePoisson hg)) ?_
  intro k
  rw [mFourierCoeff_solvePoisson hs, mFourierCoeff_real_sub hf hg,
    mFourierCoeff_real_sub (smooth_solvePoisson hf) (smooth_solvePoisson hg),
    mFourierCoeff_solvePoisson hf, mFourierCoeff_solvePoisson hg, mul_sub]

theorem solvePoisson_const_mul (hf : SmoothScalar f) (c : ℝ) :
    solvePoisson (fun x => c * f x) = fun x => c * solvePoisson f x := by
  have hs : SmoothScalar (fun x => c * f x) := ContDiff.mul contDiff_const hf
  refine smooth_ext_of_mFourierCoeff (smooth_solvePoisson hs)
    (ContDiff.mul contDiff_const (smooth_solvePoisson hf)) ?_
  intro k
  rw [mFourierCoeff_solvePoisson hs, mFourierCoeff_real_const_mul,
    mFourierCoeff_real_const_mul, mFourierCoeff_solvePoisson hf, mul_left_comm]

theorem gradientX_sub (hf : SmoothScalar f) (hg : SmoothScalar g) :
    gradientX (fun x => f x - g x) = gradientX f - gradientX g := by
  ext x i
  exact congrFun (partialX_sub hf hg i) x

theorem gradientX_const_mul (hf : SmoothScalar f) (c : ℝ) :
    gradientX (fun x => c * f x) = c • gradientX f := by
  ext x i
  exact congrFun (partialX_const_mul hf c i) x

theorem SmoothSlice.sub (hu : SmoothSlice u) (hv : SmoothSlice v) : SmoothSlice (u - v) :=
  fun i => ContDiff.sub (hu i) (hv i)

theorem SmoothSlice.add (hu : SmoothSlice u) (hv : SmoothSlice v) : SmoothSlice (u + v) :=
  fun i => ContDiff.add (hu i) (hv i)

theorem SmoothSlice.smul (hu : SmoothSlice u) (c : ℝ) : SmoothSlice (c • u) :=
  fun i => ContDiff.mul contDiff_const (hu i)

theorem divergenceX_sub (hu : SmoothSlice u) (hv : SmoothSlice v) :
    divergenceX (u - v) = fun x => divergenceX u x - divergenceX v x := by
  funext x
  simp only [divergenceX, Pi.sub_apply, PiLp.sub_apply, partialX_sub (hu _) (hv _),
    Finset.sum_sub_distrib]

theorem divergenceX_smul (hu : SmoothSlice u) (c : ℝ) :
    divergenceX (c • u) = fun x => c * divergenceX u x := by
  funext x
  simp only [divergenceX, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
    partialX_const_mul (hu _), Finset.mul_sum]

theorem leray_sub (hu : SmoothSlice u) (hv : SmoothSlice v) :
    leray (u - v) = leray u - leray v := by
  funext x
  simp only [leray, Pi.sub_apply, integral_sub hu.integrable hv.integrable,
    divergenceX_sub hu hv, solvePoisson_sub (smooth_divergenceX hu) (smooth_divergenceX hv),
    gradientX_sub (smooth_solvePoisson (smooth_divergenceX hu))
      (smooth_solvePoisson (smooth_divergenceX hv))]
  abel

theorem leray_add (hu : SmoothSlice u) (hv : SmoothSlice v) :
    leray (u + v) = leray u + leray v := by
  have h := leray_sub (hu.add hv) hv
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

theorem leray_smul (hu : SmoothSlice u) (c : ℝ) : leray (c • u) = c • leray u := by
  funext x
  simp only [leray, Pi.smul_apply, integral_smul, divergenceX_smul hu,
    solvePoisson_const_mul (smooth_divergenceX hu),
    gradientX_const_mul (smooth_solvePoisson (smooth_divergenceX hu)), smul_sub]

theorem leray_const (c : Vec) : leray (fun _ => c) = 0 := by
  have h : divergenceX (fun _ => c) = 0 := by
    ext x
    simp [divergenceX, partialX]
  funext x
  simp only [leray, integral_const, volume_one, one_smul, sub_self, h, solvePoisson_zero,
    gradientX_zero, Pi.zero_apply]

end CriticalNS.Fourier
