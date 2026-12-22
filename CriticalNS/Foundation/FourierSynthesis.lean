module

public import CriticalNS.Foundation.FourierDecay
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
环面上的 Fourier 合成。绝对可和保证取回指定的系数，各阶绝对矩可和保证周期提升光滑。
共轭对称保证合成的复函数实际取实值。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus
open scoped Real ContDiff ComplexConjugate

/-- 频率矩取上确界范数，零阶恰为绝对可和。 -/
def SummableMoments (a : (Axis → ℤ) → ℂ) : Prop :=
  ∀ p : ℕ, Summable (fun k => (1 + ‖k‖) ^ p * ‖a k‖)

def synthesis (a : (Axis → ℤ) → ℂ) (x : Torus) : ℂ :=
  ∑' k, a k * mFourier k x

def realSynthesis (a : (Axis → ℤ) → ℂ) (x : Torus) : ℝ :=
  (synthesis a x).re

variable {a : (Axis → ℤ) → ℂ}

theorem SummableMoments.summable (ha : SummableMoments a) : Summable a := by
  apply Summable.of_norm
  simpa only [pow_zero, one_mul] using ha 0

theorem summableMoments_mFourierCoeff {f : Torus → ℝ} (hf : SmoothScalar f) :
    SummableMoments (mFourierCoeff (fun x => (f x : ℂ))) :=
  summable_weighted_mFourierCoeff hf

theorem norm_mFourier_apply (k : Axis → ℤ) (x : Torus) : ‖mFourier k x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, norm_prod, Circle.norm_coe,
    Finset.prod_const_one]

theorem mFourierCoeff_mFourier (k l : Axis → ℤ) :
    mFourierCoeff (mFourier k) l = if l = k then 1 else 0 := by
  rw [← mFourierCoeff_toLp, ← mFourierBasis_repr, HilbertBasis.repr_apply_apply,
    coe_mFourierBasis]
  exact orthonormal_iff_ite.mp orthonormal_mFourier l k

theorem summable_synthesis (ha : Summable a) (x : Torus) :
    Summable (fun k => a k * mFourier k x) := by
  apply Summable.of_norm
  simpa only [norm_mul, norm_mFourier_apply, mul_one] using ha.norm

theorem continuous_synthesis (ha : Summable a) : Continuous (synthesis a) := by
  exact continuous_tsum (fun k => continuous_const.mul (mFourier k).continuous)
    ha.norm (fun k x => by simp only [norm_mul, norm_mFourier_apply, mul_one, le_rfl])

theorem mFourierCoeff_synthesis (ha : Summable a) (l : Axis → ℤ) :
    mFourierCoeff (synthesis a) l = a l := by
  let F : (Axis → ℤ) → Torus → ℂ := fun k x => a k * mFourier k x * mFourier (-l) x
  have hi (k) : Integrable (F k) dx := by
    have h : Continuous (F k) :=
      (continuous_const.mul (mFourier k).continuous).mul (mFourier (-l)).continuous
    exact h.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hs : Summable (fun k => ∫ x, ‖F k x‖ ∂dx) := by
    simpa only [F, norm_mul, norm_mFourier_apply, mul_one, integral_const, volume_one,
      one_smul] using ha.norm
  rw [mFourierCoeff_eq_integral_dx]
  simp_rw [synthesis, ← tsum_mul_right]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  have h (k) : (∫ x, F k x ∂dx) = if l = k then a k else 0 := by
    simp only [F, mul_assoc, integral_const_mul, ← mFourierCoeff_eq_integral_dx,
      mFourierCoeff_mFourier, mul_ite, mul_one, mul_zero]
  simp_rw [h]
  exact tsum_ite_eq' l a

theorem mFourierCoeff_real_neg (f : Torus → ℝ) (k : Axis → ℤ) :
    mFourierCoeff (fun x => (f x : ℂ)) (-k) = conj (mFourierCoeff (fun x => (f x : ℂ)) k) := by
  rw [mFourierCoeff_eq_integral_dx, mFourierCoeff_eq_integral_dx, ← integral_conj]
  simp only [neg_neg, mFourier_neg, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]

theorem ofReal_realSynthesis (hc : ∀ k, a (-k) = conj (a k)) (x : Torus) :
    (realSynthesis a x : ℂ) = synthesis a x := by
  apply Complex.conj_eq_iff_re.mp
  rw [synthesis, Complex.conj_tsum]
  simpa only [Equiv.neg_apply, hc, mFourier_neg, map_mul] using
    (Equiv.neg (Axis → ℤ)).tsum_eq (fun k => a k * mFourier k x)

theorem mFourierCoeff_realSynthesis (ha : Summable a) (hc : ∀ k, a (-k) = conj (a k))
    (k : Axis → ℤ) :
    mFourierCoeff (fun x => (realSynthesis a x : ℂ)) k = a k := by
  simp_rw [ofReal_realSynthesis hc]
  exact mFourierCoeff_synthesis ha k

/-- 周期提升中复指数的线性相位。 -/
def phase (k : Axis → ℤ) : (Axis → ℝ) →L[ℝ] ℂ :=
  ∑ j, (2 * (π : ℂ) * Complex.I * k j) • (Complex.ofRealCLM.comp
    (ContinuousLinearMap.proj (φ := fun _ : Axis => ℝ) j))

theorem phase_apply (k : Axis → ℤ) (y : Axis → ℝ) :
    phase k y = ∑ j, 2 * (π : ℂ) * Complex.I * k j * y j := by
  simp only [phase, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]

theorem norm_phase_le (k : Axis → ℤ) : ‖phase k‖ ≤ 6 * π * ‖k‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  rw [phase_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Axis, 2 * π * ‖k‖ * ‖y‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
        Complex.norm_intCast, ← Int.norm_eq_abs, Real.norm_of_nonneg Real.pi_pos.le]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_pi_norm k j) (by positivity))
        (norm_le_pi_norm y j) (norm_nonneg _) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Axis, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

theorem contDiff_mFourier_project (k : Axis → ℤ) :
    ContDiff ℝ ∞ (fun y => mFourier k (project y)) := by
  simp_rw [mFourier_project, ← phase_apply]
  exact (phase k).contDiff.cexp

theorem fderiv_mFourier_project (k : Axis → ℤ) :
    fderiv ℝ (fun y => mFourier k (project y)) =
      fun y => mFourier k (project y) • phase k := by
  simp_rw [mFourier_project, ← phase_apply]
  exact funext fun y => ((phase k).hasFDerivAt.cexp (x := y)).fderiv

theorem norm_iteratedFDeriv_mFourier (k : Axis → ℤ) (p : ℕ) (y : Axis → ℝ) :
    ‖iteratedFDeriv ℝ p (fun z => mFourier k (project z)) y‖ ≤ (6 * π * ‖k‖) ^ p := by
  induction p with
  | zero => rw [norm_iteratedFDeriv_zero, norm_mFourier_apply, pow_zero]
  | succ p ih =>
    have h : ‖(ContinuousLinearMap.id ℝ ℂ).smulRight (phase k)‖ ≤ ‖phase k‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro z
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul,
        mul_comm]
    have hd : ContDiff ℝ p (fun z => mFourier k (project z)) :=
      (contDiff_mFourier_project k).of_le (by simp)
    rw [← norm_iteratedFDeriv_fderiv, fderiv_mFourier_project,
      iteratedFDeriv_smul_const_apply hd.contDiffAt, pow_succ']
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_mul (h.trans (norm_phase_le k)) ih (norm_nonneg _) (by positivity))

theorem norm_iteratedFDeriv_term (k : Axis → ℤ) (p : ℕ) (z : ℂ) (y : Axis → ℝ) :
    ‖iteratedFDeriv ℝ p (fun w => z * mFourier k (project w)) y‖ ≤
      (6 * π) ^ p * ((1 + ‖k‖) ^ p * ‖z‖) := by
  have hd : ContDiff ℝ p (fun w => mFourier k (project w)) :=
    (contDiff_mFourier_project k).of_le (by simp)
  change ‖iteratedFDeriv ℝ p (fun w => z • mFourier k (project w)) y‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' hd.contDiffAt, norm_smul, mul_comm]
  refine (mul_le_mul_of_nonneg_right (norm_iteratedFDeriv_mFourier k p y) (norm_nonneg z)).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left
      zero_le_one) p) (norm_nonneg z)) (by positivity)

theorem contDiff_synthesis (ha : SummableMoments a) :
    ContDiff ℝ ∞ (fun y => synthesis a (project y)) := by
  exact contDiff_tsum (N := ⊤) (f := fun k y => a k * mFourier k (project y))
    (v := fun p k => (6 * π) ^ p * ((1 + ‖k‖) ^ p * ‖a k‖))
    (fun k => contDiff_const.mul (contDiff_mFourier_project k))
    (fun p _ => (ha p).mul_left _) (fun p k y _ => norm_iteratedFDeriv_term k p (a k) y)

theorem smooth_realSynthesis (ha : SummableMoments a) : SmoothScalar (realSynthesis a) :=
  Complex.reCLM.contDiff.comp (contDiff_synthesis ha)

/-- 合成后的每阶导数有与位置无关的绝对矩上界。 -/
theorem norm_iteratedFDeriv_synthesis_le (ha : SummableMoments a) (p : ℕ) (y : Axis → ℝ) :
    ‖iteratedFDeriv ℝ p (fun w => synthesis a (project w)) y‖ ≤
      (6 * π) ^ p * ∑' k, (1 + ‖k‖) ^ p * ‖a k‖ := by
  let F := fun (k : Axis → ℤ) w => a k * mFourier k (project w)
  let v := fun (m : ℕ) (k : Axis → ℤ) => (6 * π) ^ m * ((1 + ‖k‖) ^ m * ‖a k‖)
  have hs (m : ℕ) : Summable (v m) := (ha m).mul_left _
  have hb (m : ℕ) (k : Axis → ℤ) (w : Axis → ℝ) :
      ‖iteratedFDeriv ℝ m (F k) w‖ ≤ v m k := norm_iteratedFDeriv_term k m (a k) w
  have hd (k : Axis → ℤ) : ContDiff ℝ ∞ (F k) :=
    contDiff_const.mul (contDiff_mFourier_project k)
  change ‖iteratedFDeriv ℝ p (fun w => ∑' k, F k w) y‖ ≤ _
  rw [iteratedFDeriv_tsum_apply (N := ⊤) hd (fun m _ => hs m)
    (fun m k w _ => hb m k w) le_top, ← tsum_mul_left]
  have ht := (hs p).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hb p k y)
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum (fun k => hb p k y) (hs p))

theorem synthesis_mFourierCoeff {f : Torus → ℝ} (hf : SmoothScalar f) (x : Torus) :
    synthesis (mFourierCoeff (fun y => (f y : ℂ))) x = f x :=
  (hasSum_mFourier_apply hf x).tsum_eq

theorem realSynthesis_mFourierCoeff {f : Torus → ℝ} (hf : SmoothScalar f) :
    realSynthesis (mFourierCoeff (fun y => (f y : ℂ))) = f := by
  ext x
  rw [realSynthesis, synthesis_mFourierCoeff hf, Complex.ofReal_re]

theorem smoothScalar_iff_summableMoments {f : Torus → ℝ} (hf : Continuous f) :
    SmoothScalar f ↔ SummableMoments (mFourierCoeff (fun x => (f x : ℂ))) := by
  refine ⟨summableMoments_mFourierCoeff, fun ha => ?_⟩
  let F : C(Torus, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp hf⟩
  have he : realSynthesis (mFourierCoeff (fun x => (f x : ℂ))) = f := by
    ext x
    exact congrArg Complex.re (hasSum_mFourier_series_apply_of_summable
      (f := F) ha.summable x).tsum_eq
  exact he ▸ smooth_realSynthesis ha

theorem partialX_realSynthesis (ha : SummableMoments a) (hc : ∀ k, a (-k) = conj (a k))
    (j : Axis) :
    partialX j (realSynthesis a) =
      realSynthesis (fun k => 2 * (π : ℂ) * Complex.I * k j * a k) := by
  rw [← realSynthesis_mFourierCoeff ((smooth_realSynthesis ha).partialX j)]
  congr 1
  funext k
  rw [mFourierCoeff_partialX (smooth_realSynthesis ha), mFourierCoeff_realSynthesis ha.summable hc]

theorem laplacianX_realSynthesis (ha : SummableMoments a) (hc : ∀ k, a (-k) = conj (a k)) :
    laplacianX (realSynthesis a) =
      realSynthesis (fun k => -((∑ j, (2 * π * (k j : ℝ)) ^ 2 : ℝ) : ℂ) * a k) := by
  have hs : SmoothScalar (laplacianX (realSynthesis a)) :=
    ContDiff.sum fun j _ => ((smooth_realSynthesis ha).partialX j).partialX j
  rw [← realSynthesis_mFourierCoeff hs]
  congr 1
  funext k
  rw [mFourierCoeff_laplacianX (smooth_realSynthesis ha),
    mFourierCoeff_realSynthesis ha.summable hc]

theorem SummableMoments.of_le {b : (Axis → ℤ) → ℂ} (ha : SummableMoments a)
    {C : ℝ} {q : ℕ} (hb : ∀ k, ‖b k‖ ≤ C * (1 + ‖k‖) ^ q * ‖a k‖) :
    SummableMoments b := by
  intro p
  refine ((ha (p + q)).mul_left C).of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
  refine (mul_le_mul_of_nonneg_left (hb k) (by positivity : 0 ≤ (1 + ‖k‖) ^ p)).trans_eq ?_
  rw [pow_add]
  ring

/-- 多项式增长的乘子保持各阶绝对矩的可和性。 -/
theorem SummableMoments.mul_of_norm_le {m : (Axis → ℤ) → ℂ} (ha : SummableMoments a)
    {C : ℝ} {q : ℕ} (hm : ∀ k, ‖m k‖ ≤ C * (1 + ‖k‖) ^ q) :
    SummableMoments (fun k => m k * a k) := by
  apply ha.of_le (C := C) (q := q)
  intro k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _)

theorem SummableMoments.sub {b : (Axis → ℤ) → ℂ} (ha : SummableMoments a)
    (hb : SummableMoments b) : SummableMoments (fun k => a k - b k) := by
  intro p
  refine ((ha p).add (hb p)).of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)

theorem SummableMoments.sum {ι : Type*} {b : ι → (Axis → ℤ) → ℂ}
    (s : Finset ι) (hb : ∀ i ∈ s, SummableMoments (b i)) :
    SummableMoments (fun k => ∑ i ∈ s, b i k) := by
  intro p
  refine (summable_sum (fun i hi => hb i hi p)).of_nonneg_of_le
    (fun _ => by positivity) (fun k => ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

end CriticalNS.Fourier
