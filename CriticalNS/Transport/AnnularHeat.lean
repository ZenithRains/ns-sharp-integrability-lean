module

public import CriticalNS.Foundation.BandPotential
public import CriticalNS.Foundation.LowKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
第 2.2 节的归一化频带热核。变量 ξ = 2π(d/D)k 与 τ = νt/d²。
先对任意环带符号证明估计，再分别代入带通、Leray、向量势及各阶导数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Rotations
open scoped Real ContDiff FourierTransform ComplexConjugate

def AnnularSupport (χ : Vec → ℂ) : Prop :=
  ∀ ξ, χ ξ ≠ 0 → 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 2

def greenProfile (χ : Vec → ℂ) (ξ : Vec) : ℂ := χ ξ / ((‖ξ‖^2 : ℝ) : ℂ)

def dampedProfile (τ : ℝ) (χ : Vec → ℂ) (ξ : Vec) : ℂ :=
  Real.exp (-(‖ξ‖^2 * τ)) • χ ξ

def heatSymbol (r τ : ℝ) (m : (Axis → ℤ) → ℂ) (k : Axis → ℤ) : ℂ :=
  Real.exp (-(‖scaledFrequency r k‖^2 * τ)) • m k

variable {χ : Vec → ℂ} {m : (Axis → ℤ) → ℂ} {r τ A c : ℝ}

theorem annularSupport_bandProfile : AnnularSupport bandProfile :=
  fun ξ => (bandProfile_ne_zero_iff ξ).mp

theorem AnnularSupport.closed (h : AnnularSupport χ) :
    tsupport χ ⊆ {ξ | 1/2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2} :=
  closure_minimal (fun ξ hξ => ⟨(h ξ hξ).1.le, (h ξ hξ).2.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))

theorem AnnularSupport.compact (h : AnnularSupport χ) : HasCompactSupport χ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec) 2)
    (fun ξ hξ => mem_closedBall_zero_iff.mpr (h ξ hξ).2.le)

theorem AnnularSupport.derivs (h : AnnularSupport χ) (js : List Axis) :
    AnnularSupport (derivsProfile js χ) :=
  fun ξ hξ => h ξ (fun hz => hξ (derivsProfile_zero js hz))

theorem AnnularSupport.green (h : AnnularSupport χ) : AnnularSupport (greenProfile χ) :=
  fun ξ hξ => h ξ fun hz => hξ (by rw [greenProfile, hz, zero_div])

theorem AnnularSupport.damped (h : AnnularSupport χ) (τ : ℝ) :
    AnnularSupport (dampedProfile τ χ) :=
  fun ξ hξ => h ξ fun hz => hξ (by rw [dampedProfile, hz, smul_zero])

theorem smooth_greenProfile (hχ : ContDiff ℝ ∞ χ) (h : AnnularSupport χ) :
    ContDiff ℝ ∞ (greenProfile χ) := by
  refine contDiff_iff_contDiffAt.mpr fun ξ => ?_
  by_cases hξ : ξ ∈ tsupport χ
  · have hp : 0 < ‖ξ‖ := lt_of_lt_of_le (by norm_num) (h.closed hξ).1
    have he : greenProfile χ = fun y => (‖y‖^2)⁻¹ • χ y := by
      funext y
      rw [greenProfile, Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
    rw [he]
    exact ((contDiff_norm_sq ℝ).contDiffAt.inv (pow_ne_zero _ hp.ne')).smul hχ.contDiffAt
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hξ] with x hx
    exact (show greenProfile χ x = 0 by rw [greenProfile, hx, Pi.zero_apply, zero_div])

theorem smooth_dampedProfile (hχ : ContDiff ℝ ∞ χ) (τ : ℝ) :
    ContDiff ℝ ∞ (dampedProfile τ χ) :=
  ((contDiff_norm_sq ℝ).mul contDiff_const).neg.exp.smul hχ

theorem derivsProfile_damped (js : List Axis) (τ : ℝ) (χ : Vec → ℂ) :
    derivsProfile js (dampedProfile τ χ) = dampedProfile τ (derivsProfile js χ) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    funext ξ
    simp only [derivsProfile, ih, dampedProfile, mul_smul_comm]

theorem FiniteSymbol.heat (hm : FiniteSymbol m) (r τ : ℝ) :
    FiniteSymbol (heatSymbol r τ m) := by
  refine ⟨hm.1.subset (fun k hk hz => hk (by rw [heatSymbol, hz, smul_zero])), ?_⟩
  intro k
  simp only [heatSymbol, scaledFrequency_neg, norm_neg, hm.2, Complex.real_smul, map_mul,
    Complex.conj_ofReal]

theorem heatSymbol_zero (r : ℝ) (m : (Axis → ℤ) → ℂ) : heatSymbol r 0 m = m := by
  funext k
  simp [heatSymbol]

theorem heatSymbol_add (r τ s : ℝ) (m : (Axis → ℤ) → ℂ) :
    heatSymbol r (τ+s) m = heatSymbol r τ (heatSymbol r s m) := by
  funext k
  simp only [heatSymbol, mul_add, neg_add, Real.exp_add, mul_smul]

theorem heatSymbol_physical (m : (Axis → ℤ) → ℂ) (d D ν t : ℝ) (hd : d ≠ 0) (k : Axis → ℤ) :
    heatSymbol (d/D) (ν*t/d^2) m k =
      Real.exp (-(frequencySquare k * (ν*t/D^2))) • m k := by
  rw [heatSymbol, norm_scaledFrequency_sq]
  have he : (d/D)^2 * frequencySquare k * (ν*t/d^2) = frequencySquare k * (ν*t/D^2) := by
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    calc
      _ = (d^2 * (d^2)⁻¹) * (frequencySquare k * (ν*t*(D^2)⁻¹)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hd), one_mul]
  rw [he]

theorem heatSymbol_eq (hs : ∀ k, m k = A • χ (scaledFrequency r k)) (τ : ℝ) (k : Axis → ℤ) :
    heatSymbol r τ m k = A • dampedProfile τ χ (scaledFrequency r k) := by
  rw [heatSymbol, hs k, dampedProfile, smul_comm]

theorem greenSymbol_eq (hr : 0 < r) (hs : ∀ k, m k = A • χ (scaledFrequency r k))
    (k : Axis → ℤ) :
    greenSymbol m k = (A * r^2) • greenProfile χ (scaledFrequency r k) := by
  rw [greenSymbol, hs k, greenProfile, norm_scaledFrequency_sq, Complex.real_smul,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  have hne := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  field_simp

theorem heatSymbol_green (r τ : ℝ) (m : (Axis → ℤ) → ℂ) :
    heatSymbol r τ (greenSymbol m) = greenSymbol (heatSymbol r τ m) := by
  funext k
  rw [heatSymbol, greenSymbol, greenSymbol, heatSymbol, smul_div_assoc]

theorem heatSymbol_derivs (r τ : ℝ) (js : List Axis) (m : (Axis → ℤ) → ℂ) :
    heatSymbol r τ (derivsSymbol js m) = derivsSymbol js (heatSymbol r τ m) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [derivsSymbol, derivsSymbol, ← ih]
    funext k
    rw [heatSymbol, derivSymbol, derivSymbol, heatSymbol, mul_smul_comm]

theorem AnnularSupport.gap (h : AnnularSupport χ) (hc : c < 1/4) :
    ∀ ξ ∈ tsupport χ, c < ‖ξ‖^2 := by
  intro ξ hξ
  have h₁ := (h.closed hξ).1
  nlinarith

/-- 保留全部严格小于内半径平方的衰减率，时间可取零。 -/
theorem AnnularSupport.integral_damped (h : AnnularSupport χ)
    (hχ : ContDiff ℝ ∞ χ) (hc : c < 1/4) :
    ∃ C > (0 : ℝ), ∀ τ : ℝ, 0 ≤ τ →
      (∫ y, ‖𝓕⁻ (dampedProfile τ χ) y‖) ≤ C * Real.exp (-(c * τ)) :=
  Kernel.integral_norm_fourierInv_damped hχ h.compact (contDiff_norm_sq ℝ) (h.gap hc)

theorem FiniteSymbol.integral_abs_heat (hm : FiniteSymbol m) (h : AnnularSupport χ)
    (hχ : ContDiff ℝ ∞ χ) (hr : 0 < r) (hs : ∀ k, m k = A • χ (scaledFrequency r k))
    (τ : ℝ) (js : List Axis) :
    (∫ x, |partials js (kernel (heatSymbol r τ m)) x| ∂dx)
      ≤ |A| * (∫ y, ‖𝓕⁻ (dampedProfile τ (derivsProfile js χ)) y‖) / r ^ js.length := by
  simpa only [kernelMoment, pow_zero, mul_one, derivsProfile_damped] using
    (hm.heat r τ).weighted_partialXs (smooth_dampedProfile hχ τ) (h.damped τ).compact hr
      (heatSymbol_eq hs τ) 0 js

theorem AnnularSupport.exists_heat_L1 (h : AnnularSupport χ) (hχ : ContDiff ℝ ∞ χ)
    (hc : c < 1/4) (js : List Axis) :
    ∃ C > (0 : ℝ), ∀ {r τ A : ℝ} {m : (Axis → ℤ) → ℂ},
      FiniteSymbol m → 0 < r → 0 ≤ τ → (∀ k, m k = A • χ (scaledFrequency r k)) →
      (∫ x, |partials js (kernel (heatSymbol r τ m)) x| ∂dx)
        ≤ |A| * (C * Real.exp (-(c * τ))) / r ^ js.length := by
  obtain ⟨C, hC, hk⟩ := (h.derivs js).integral_damped (smooth_derivsProfile hχ js) hc
  refine ⟨C, hC, ?_⟩
  intro r τ A m hm hr hτ hs
  refine (hm.integral_abs_heat h hχ hr hs τ js).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hk τ hτ) (abs_nonneg _))
    (pow_nonneg hr.le _)

theorem FiniteSymbol.abs_kernel_of_radius (hm : FiniteSymbol m) (hr : 0 < r) {R M : ℝ}
    (hs : ∀ k, m k ≠ 0 → ‖scaledFrequency r k‖ ≤ R) (hb : ∀ k, ‖m k‖ ≤ M) (x : Torus) :
    |kernel m x| ≤ (2 * (⌊R/(2*π*r)⌋₊ : ℝ) + 1)^3 * M := by
  let n := ⌊R/(2*π*r)⌋₊
  have hu (k) (hk : k ∉ frequencyCube n) : m k = 0 :=
    not_ne_iff.mp (fun hz => hk (cube_of_radius hr (hs k hz)))
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hm.kernel_sum hu]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ frequencyCube n, M := Finset.sum_le_sum fun k _ => by
      rw [norm_mul, norm_mFourier_apply, mul_one]
      exact hb k
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_frequencyCube]; push_cast; rfl

theorem AnnularSupport.damped_bound (h : AnnularSupport χ)
    {M : ℝ} (hb : ∀ ξ, ‖χ ξ‖ ≤ M) (hτ : 0 ≤ τ) (ξ : Vec) :
    ‖dampedProfile τ χ ξ‖ ≤ M * Real.exp (-(τ/4)) := by
  by_cases hz : χ ξ = 0
  · rw [dampedProfile, hz, smul_zero, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans (hb ξ)) (Real.exp_pos _).le
  have he : 1/4 ≤ ‖ξ‖^2 := by nlinarith [(h ξ hz).1]
  rw [dampedProfile, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  refine mul_le_mul (hb _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    ((norm_nonneg _).trans (hb ξ))
  linarith [mul_le_mul_of_nonneg_right he hτ]

theorem norm_derivsProfile_le (js : List Axis) (χ : Vec → ℂ) (ξ : Vec) :
    ‖derivsProfile js χ ξ‖ ≤ ‖ξ‖ ^ js.length * ‖χ ξ‖ := by
  induction js with
  | nil => simp [derivsProfile]
  | cons j js ih =>
    simp only [derivsProfile, List.length_cons, pow_succ', norm_mul, Complex.norm_I,
      Complex.norm_real, one_mul, mul_assoc]
    exact mul_le_mul (PiLp.norm_apply_le ξ j) ih (norm_nonneg _) (norm_nonneg _)

theorem AnnularSupport.derivs_bound (h : AnnularSupport χ)
    {M : ℝ} (hb : ∀ ξ, ‖χ ξ‖ ≤ M) (js : List Axis) (ξ : Vec) :
    ‖derivsProfile js χ ξ‖ ≤ 2 ^ js.length * M := by
  by_cases hz : χ ξ = 0
  · rw [derivsProfile_zero js hz, norm_zero]
    exact mul_nonneg (by positivity) ((norm_nonneg _).trans (hb ξ))
  exact (norm_derivsProfile_le js χ ξ).trans (mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) (h ξ hz).2.le _) (hb ξ) (norm_nonneg _) (by positivity))

theorem FiniteSymbol.abs_kernel_of_annulus (hm : FiniteSymbol m) (hr : 0 < r) {M : ℝ}
    (hs : ∀ k, m k ≠ 0 → 1/2 < ‖scaledFrequency r k‖ ∧ ‖scaledFrequency r k‖ < 2)
    (hb : ∀ k, ‖m k‖ ≤ M) (x : Torus) :
    |kernel m x| ≤ (3/(π*r))^3 * M := by
  have hM := (norm_nonneg _).trans (hb 0)
  by_cases hz : ∀ k, m k = 0
  · have h0 : kernel m x = 0 := by
      rw [← Complex.ofReal_eq_zero, hm.kernel_sum (s := ∅) (fun k _ => hz k), Finset.sum_empty]
    rw [h0, abs_zero]
    positivity
  obtain ⟨k, hk⟩ := not_forall.mp hz
  have h := hs k hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    norm_num [scaledFrequency_zero] at h
  have hr' : π*r ≤ 1 := by
    obtain ⟨_, hu⟩ := h
    rw [norm_scaledFrequency hr.le] at hu
    have hl : 2*π*r ≤ 2*π*r*‖frequency k‖ :=
      le_mul_of_one_le_right (by positivity) ((one_le_frequency_norm hk0).trans (norm_le_frequency k))
    linarith
  refine (hm.abs_kernel_of_radius hr (fun l hl => (hs l hl).2.le) hb x).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hM)
  have hn := Nat.floor_le (by positivity : (0:ℝ) ≤ 2/(2*π*r))
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)) 1).trans ?_
  field_simp
  linarith

theorem FiniteSymbol.abs_partial_heat (hm : FiniteSymbol m) (h : AnnularSupport χ)
    (hr : 0 < r) (hτ : 0 ≤ τ) (hs : ∀ k, m k = A • χ (scaledFrequency r k))
    (js : List Axis) {M : ℝ} (hb : ∀ ξ, ‖derivsProfile js χ ξ‖ ≤ M) (x : Torus) :
    |partials js (kernel (heatSymbol r τ m)) x| ≤
      (3/(π*r))^3 * (|A| / r ^ js.length * (M * Real.exp (-(τ/4)))) := by
  have he (k) : derivsSymbol js (heatSymbol r τ m) k =
      (A / r ^ js.length) • dampedProfile τ (derivsProfile js χ) (scaledFrequency r k) := by
    rw [derivsSymbol_eq hr (heatSymbol_eq hs τ), derivsProfile_damped]
  rw [(hm.heat r τ).partialXs_kernel]
  apply ((hm.heat r τ).derivs js).abs_kernel_of_annulus hr
  · intro k hk
    exact (h.derivs js).damped τ _ fun hz => hk (by rw [he, hz, smul_zero])
  · intro k
    rw [he, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hr _)]
    exact mul_le_mul_of_nonneg_left ((h.derivs js).damped_bound hb hτ _)
      (div_nonneg (abs_nonneg _) (pow_nonneg hr.le _))

theorem FiniteSymbol.abs_partial_heat_of_bound (hm : FiniteSymbol m) (h : AnnularSupport χ)
    (hr : 0 < r) (hτ : 0 ≤ τ) (hs : ∀ k, m k = A • χ (scaledFrequency r k))
    (js : List Axis) {M : ℝ} (hb : ∀ ξ, ‖χ ξ‖ ≤ M) (x : Torus) :
    |partials js (kernel (heatSymbol r τ m)) x| ≤
      (3/(π*r))^3 * (|A| / r ^ js.length * (2^js.length * M * Real.exp (-(τ/4)))) :=
  hm.abs_partial_heat h hr hτ hs js (h.derivs_bound hb js) x

theorem norm_bandProfile_le (ξ : Vec) : ‖bandProfile ξ‖ ≤ 1 := by
  rw [bandProfile, Complex.norm_of_nonneg (annular_nonneg _)]
  exact annular_le_one _

theorem norm_greenProfile (χ : Vec → ℂ) (ξ : Vec) :
    ‖greenProfile χ ξ‖ = ‖χ ξ‖ / ‖ξ‖^2 := by
  rw [greenProfile, norm_div, Complex.norm_of_nonneg (sq_nonneg _)]

theorem AnnularSupport.derivs_green_bound (h : AnnularSupport χ)
    {M : ℝ} (hb : ∀ ξ, ‖χ ξ‖ ≤ M) (js : List Axis) (ξ : Vec) :
    ‖derivsProfile js (greenProfile χ) ξ‖ ≤ 2 ^ (js.length - 2 + (2 - js.length)) * M := by
  by_cases hz : χ ξ = 0
  · rw [derivsProfile_zero js (show greenProfile χ ξ = 0 by rw [greenProfile, hz, zero_div]),
      norm_zero]
    exact mul_nonneg (by positivity) ((norm_nonneg _).trans (hb ξ))
  obtain ⟨hl, hu⟩ := h ξ hz
  have hp : 0 < ‖ξ‖ := by linarith
  refine (norm_derivsProfile_le js (greenProfile χ) ξ).trans ?_
  rw [norm_greenProfile, ← mul_div_assoc, mul_div_right_comm]
  refine mul_le_mul ?_ (hb ξ) (norm_nonneg _) (by positivity)
  by_cases hj : 2 ≤ js.length
  · rw [Nat.sub_eq_zero_of_le hj, add_zero, div_eq_mul_inv, ← pow_sub₀ _ hp.ne' hj]
    exact pow_le_pow_left₀ hp.le hu.le _
  · have hj' : js.length ≤ 2 := Nat.le_of_not_ge hj
    rw [Nat.sub_eq_zero_of_le hj', zero_add, ← inv_div, div_eq_mul_inv, ← pow_sub₀ _ hp.ne' hj',
      ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hp.le) ((inv_le_iff_one_le_mul₀ hp).mpr
      (by linarith)) _

end CriticalNS.Fourier
