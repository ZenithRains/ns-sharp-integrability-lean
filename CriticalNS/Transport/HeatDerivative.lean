module

public import CriticalNS.Transport.AnnularHeat
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
对有限 Fourier 级数逐项求时间导数，允许任意自然数阶。
b 表示时间缩放 ν/d²，故 τ = b t。先验证实际导数，再估计其核。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Rotations
open scoped Real ContDiff FourierTransform ComplexConjugate

def timeProfile (i : ℕ) (χ : Vec → ℂ) (ξ : Vec) : ℂ := (-‖ξ‖^2)^i • χ ξ

def timeSymbol (r b : ℝ) (i : ℕ) (m : (Axis → ℤ) → ℂ) (k : Axis → ℤ) : ℂ :=
  (-(‖scaledFrequency r k‖^2 * b))^i • m k

variable {χ : Vec → ℂ} {m : (Axis → ℤ) → ℂ} {r b t A c : ℝ}

theorem timeProfile_zero (χ : Vec → ℂ) : timeProfile 0 χ = χ := by
  funext ξ
  simp [timeProfile]

theorem timeSymbol_zero (r b : ℝ) (m : (Axis → ℤ) → ℂ) :
    timeSymbol r b 0 m = m := by
  funext k
  simp [timeSymbol]

theorem smooth_timeProfile (hχ : ContDiff ℝ ∞ χ) (i : ℕ) :
    ContDiff ℝ ∞ (timeProfile i χ) :=
  ((contDiff_norm_sq ℝ).neg.pow i).smul hχ

theorem AnnularSupport.time (h : AnnularSupport χ) (i : ℕ) :
    AnnularSupport (timeProfile i χ) :=
  fun ξ hξ => h ξ fun hz => hξ (by rw [timeProfile, hz, smul_zero])

theorem FiniteSymbol.time (hm : FiniteSymbol m) (r b : ℝ) (i : ℕ) :
    FiniteSymbol (timeSymbol r b i m) := by
  refine ⟨hm.1.subset (fun k hk hz => hk (by rw [timeSymbol, hz, smul_zero])), ?_⟩
  intro k
  simp only [timeSymbol, scaledFrequency_neg, norm_neg, hm.2, Complex.real_smul,
    map_mul, Complex.conj_ofReal]

theorem timeSymbol_eq (hs : ∀ k, m k = A • χ (scaledFrequency r k))
    (b : ℝ) (i : ℕ) (k : Axis → ℤ) :
    timeSymbol r b i m k = (A * b^i) • timeProfile i χ (scaledFrequency r k) := by
  rw [timeSymbol, hs k, timeProfile, ← neg_mul, mul_pow, smul_smul, smul_smul]
  congr 1
  ring

theorem timeSymbol_derivs (r b : ℝ) (i : ℕ) (js : List Axis) (m : (Axis → ℤ) → ℂ) :
    timeSymbol r b i (derivsSymbol js m) = derivsSymbol js (timeSymbol r b i m) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [derivsSymbol, derivsSymbol, ← ih]
    funext k
    rw [timeSymbol, derivSymbol, derivSymbol, timeSymbol, mul_smul_comm]

theorem timeSymbol_green (r b : ℝ) (i : ℕ) (m : (Axis → ℤ) → ℂ) :
    timeSymbol r b i (greenSymbol m) = greenSymbol (timeSymbol r b i m) := by
  funext k
  rw [timeSymbol, greenSymbol, greenSymbol, timeSymbol, smul_div_assoc]

theorem FiniteSymbol.heat_time_sum (hm : FiniteSymbol m) (r b t : ℝ) (i : ℕ) (x : Torus) :
    kernel (heatSymbol r (b*t) (timeSymbol r b i m)) x =
      ∑ k ∈ hm.1.toFinset, Real.exp (-(‖scaledFrequency r k‖^2 * b) * t) *
        (-(‖scaledFrequency r k‖^2 * b))^i * (m k * mFourier k x).re := by
  have hs (k) (hk : k ∉ hm.1.toFinset) : heatSymbol r (b*t) (timeSymbol r b i m) k = 0 := by
    have hz : m k = 0 := by
      simpa only [hm.1.mem_toFinset, Function.mem_support, not_not] using hk
    rw [heatSymbol, timeSymbol, hz, smul_zero, smul_zero]
  have h := congrArg Complex.re (((hm.time r b i).heat r (b*t)).kernel_sum hs x)
  rw [Complex.ofReal_re, Complex.re_sum] at h
  refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [heatSymbol, timeSymbol, ← mul_assoc, ← neg_mul, smul_smul, smul_mul_assoc,
    Complex.smul_re, smul_eq_mul]

theorem FiniteSymbol.hasDerivAt_heat_time (hm : FiniteSymbol m)
    (r b t : ℝ) (i : ℕ) (x : Torus) :
    HasDerivAt (fun s => kernel (heatSymbol r (b*s) (timeSymbol r b i m)) x)
      (kernel (heatSymbol r (b*t) (timeSymbol r b (i+1) m)) x) t := by
  simp_rw [hm.heat_time_sum]
  refine HasDerivAt.fun_sum fun k _ => ?_
  let a := -(‖scaledFrequency r k‖^2 * b)
  have h := ((((hasDerivAt_id' t).const_mul a).exp).mul_const (a^i)).mul_const
    (m k * mFourier k x).re
  simpa only [a, mul_one, pow_succ', mul_assoc] using h

theorem FiniteSymbol.iteratedDeriv_heat (hm : FiniteSymbol m)
    (r b : ℝ) (i : ℕ) (x : Torus) :
    iteratedDeriv i (fun s : ℝ => kernel (heatSymbol r (b*s) m) x) =
      fun t => kernel (heatSymbol r (b*t) (timeSymbol r b i m)) x := by
  induction i with
  | zero => rw [iteratedDeriv_zero, timeSymbol_zero]
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => (hm.hasDerivAt_heat_time r b t i x).deriv

theorem FiniteSymbol.iteratedDeriv_heat_partials (hm : FiniteSymbol m)
    (r b : ℝ) (i : ℕ) (js : List Axis) (x : Torus) (t : ℝ) :
    iteratedDeriv i (fun s : ℝ => partials js (kernel (heatSymbol r (b*s) m)) x) t =
      partials js (kernel (heatSymbol r (b*t) (timeSymbol r b i m))) x := by
  simp_rw [(hm.heat _ _).partialXs_kernel, ((hm.time _ _ _).heat _ _).partialXs_kernel,
    ← heatSymbol_derivs, (hm.derivs _).iteratedDeriv_heat, timeSymbol_derivs]



theorem FiniteSymbol.heat_time_laplacian (hm : FiniteSymbol m) (r b t : ℝ) :
    kernel (heatSymbol r (b*t) (timeSymbol r b 1 m)) =
      fun x => (r^2 * b) * laplacianX (kernel (heatSymbol r (b*t) m)) x := by
  have h := hm.heat r (b*t)
  have h' := (hm.time r b 1).heat r (b*t)
  refine smooth_ext_of_mFourierCoeff h'.smooth_kernel
    (ContDiff.mul contDiff_const (smooth_laplacianX h.smooth_kernel)) ?_
  intro k
  rw [h'.coeff_kernel, mFourierCoeff_real_const_mul, mFourierCoeff_laplacianX h.smooth_kernel,
    h.coeff_kernel, ← frequencySquare, heatSymbol, heatSymbol, timeSymbol, pow_one,
    norm_scaledFrequency_sq, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

theorem FiniteSymbol.heat_equation (hm : FiniteSymbol m) (r b t : ℝ) (x : Torus) :
    HasDerivAt (fun s => kernel (heatSymbol r (b*s) m) x)
      (r^2 * b * laplacianX (kernel (heatSymbol r (b*t) m)) x) t := by
  have h := hm.hasDerivAt_heat_time r b t 0 x
  rw [timeSymbol_zero, zero_add, hm.heat_time_laplacian] at h
  exact h

theorem FiniteSymbol.physical_heat_equation (hm : FiniteSymbol m)
    (d D ν t : ℝ) (hd : d ≠ 0) (x : Torus) :
    HasDerivAt (fun s => kernel (heatSymbol (d/D) ((ν/d^2)*s) m) x)
      (ν/D^2 * laplacianX (kernel (heatSymbol (d/D) ((ν/d^2)*t) m)) x) t := by
  have h := hm.heat_equation (d/D) (ν/d^2) t x
  have he : (d/D)^2 * (ν/d^2) = ν/D^2 := by
    rw [div_pow, div_mul_div_comm, mul_comm (D^2), mul_div_mul_left _ _ (pow_ne_zero _ hd)]
  rw [he] at h
  exact h

theorem AnnularSupport.exists_heat_deriv_L1 (h : AnnularSupport χ) (hχ : ContDiff ℝ ∞ χ)
    (hc : c < 1/4) (i : ℕ) (js : List Axis) :
    ∃ C > (0 : ℝ), ∀ {r b t A : ℝ} {m : (Axis → ℤ) → ℂ},
      FiniteSymbol m → 0 < r → 0 ≤ b*t → (∀ k, m k = A • χ (scaledFrequency r k)) →
      (∫ x, |iteratedDeriv i (fun s : ℝ => partials js (kernel (heatSymbol r (b*s) m)) x) t| ∂dx)
        ≤ |A| * |b|^i * (C * Real.exp (-(c * (b*t)))) / r ^ js.length := by
  obtain ⟨C, hC, hL⟩ := (h.time i).exists_heat_L1 (smooth_timeProfile hχ i) hc js
  refine ⟨C, hC, ?_⟩
  intro r b t A m hm hr ht hs
  simp_rw [hm.iteratedDeriv_heat_partials]
  simpa only [abs_mul, abs_pow] using hL (hm.time r b i) hr ht (timeSymbol_eq hs b i)

theorem FiniteSymbol.abs_heat_deriv (hm : FiniteSymbol m) (h : AnnularSupport χ)
    (hr : 0 < r) (ht : 0 ≤ b*t) (hs : ∀ k, m k = A • χ (scaledFrequency r k))
    (i : ℕ) (js : List Axis) {M : ℝ} (hb : ∀ ξ, ‖derivsProfile js (timeProfile i χ) ξ‖ ≤ M)
    (x : Torus) :
    |iteratedDeriv i (fun s : ℝ => partials js (kernel (heatSymbol r (b*s) m)) x) t| ≤
      (3/(π*r))^3 * (|A| * |b|^i / r^js.length * (M * Real.exp (-(b*t/4)))) := by
  rw [hm.iteratedDeriv_heat_partials]
  simpa only [abs_mul, abs_pow] using (hm.time r b i).abs_partial_heat
    (h.time i) hr ht (timeSymbol_eq hs b i) js hb x

theorem norm_timeProfile (i : ℕ) (χ : Vec → ℂ) (ξ : Vec) :
    ‖timeProfile i χ ξ‖ = ‖ξ‖^(2*i) * ‖χ ξ‖ := by
  rw [timeProfile, norm_smul, norm_pow, norm_neg, Real.norm_of_nonneg (sq_nonneg _), pow_mul]

theorem AnnularSupport.time_bound (h : AnnularSupport χ)
    {M : ℝ} (hb : ∀ ξ, ‖χ ξ‖ ≤ M) (i : ℕ) (ξ : Vec) :
    ‖timeProfile i χ ξ‖ ≤ 2^(2*i) * M := by
  by_cases hz : χ ξ = 0
  · rw [norm_timeProfile, hz, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) ((norm_nonneg _).trans (hb ξ))
  rw [norm_timeProfile]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h ξ hz).2.le _) (hb ξ)
    (norm_nonneg _) (by positivity)


theorem derivsProfile_neg (js : List Axis) (χ : Vec → ℂ) :
    derivsProfile js (-χ) = -derivsProfile js χ := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    funext ξ
    simp only [derivsProfile, ih, Pi.neg_apply, mul_neg]

theorem AnnularSupport.time_green_succ (h : AnnularSupport χ) (i : ℕ) :
    timeProfile (i+1) (greenProfile χ) = -timeProfile i χ := by
  funext ξ
  by_cases hz : χ ξ = 0
  · simp [timeProfile, greenProfile, hz]
  have hp : 0 < ‖ξ‖ := lt_trans (by norm_num) (h ξ hz).1
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [Pi.neg_apply, timeProfile, timeProfile, pow_succ, greenProfile,
    Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp

theorem AnnularSupport.derivs_time_bound (h : AnnularSupport χ)
    {M : ℝ} (hb : ∀ ξ, ‖χ ξ‖ ≤ M) (i : ℕ) (js : List Axis) (ξ : Vec) :
    ‖derivsProfile js (timeProfile i χ) ξ‖ ≤ 2^(js.length + 2*i) * M := by
  rw [pow_add, mul_assoc]
  exact (h.time i).derivs_bound (h.time_bound hb i) js ξ

theorem AnnularSupport.derivs_time_green_bound (h : AnnularSupport χ)
    {M : ℝ} (hb : ∀ ξ, ‖χ ξ‖ ≤ M) (i : ℕ) (js : List Axis) (ξ : Vec) :
    ‖derivsProfile js (timeProfile i (greenProfile χ)) ξ‖ ≤
      2^((js.length + 2*i) - 2 + (2 - (js.length + 2*i))) * M := by
  cases i with
  | zero =>
    rw [timeProfile_zero, mul_zero, add_zero]
    exact h.derivs_green_bound hb js ξ
  | succ i =>
    rw [h.time_green_succ, derivsProfile_neg, Pi.neg_apply, norm_neg,
      show js.length + 2*(i+1) - 2 + (2 - (js.length + 2*(i+1))) = js.length + 2*i by omega]
    exact h.derivs_time_bound hb i js ξ

end CriticalNS.Fourier
