module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import CriticalNS.Foundation.BandMultipliers
public import CriticalNS.Foundation.HeatSobolev
public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Scales.Exponents
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pulse Energy Windows, Primary Amplitudes, and Inter-Pulse Separation Bounds

Monograph chapter `CriticalNS.Transport.PulseInteraction` consolidating 9 topological layer sections.
-/

public section
noncomputable section

section Shard_AmplitudeRate

/-! Controls global difference quotients of amplitudes using distinct rates of change for the target energy and the old gap. -/

namespace CriticalNS.Energy

open Set Filter
open scoped Topology ContDiff


variable {η e f d d' p q K : ℝ}

theorem transition_lip : ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ,
    |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s-t| := by
  have hc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ := (hc.contDiffOn (s := Icc (0 : ℝ) 1)).exists_lipschitzOnWith
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  let clip (s : ℝ) := min (max s 0) 1
  have hmem (s : ℝ) : clip s ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have heq (s : ℝ) : Real.smoothTransition (clip s) = Real.smoothTransition s := by
    unfold clip
    rcases le_total s 0 with h | h
    · simp [max_eq_right h, Real.smoothTransition.zero_of_nonpos h]
    rw [max_eq_left h]
    rcases le_total s 1 with h | h
    · rw [min_eq_left h]
    · simp [min_eq_right h, Real.smoothTransition.one_of_one_le h]
  refine ⟨C, C.coe_nonneg, fun s t => ?_⟩
  have hh := hC.dist_le_mul _ (hmem s) _ (hmem t)
  rw [heq, heq, Real.dist_eq, Real.dist_eq] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  exact (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (abs_max_sub_max_le_abs s t 0) (by simp))

private theorem cutoff_lip (hη : 0 < η) (hK : ∀ s t : ℝ,
    |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s-t|) (e f : ℝ) :
    |cutoff η e - cutoff η f| ≤ K * |e-f| / (2 * η) := by
  refine (hK ((e/η-6)/2) ((f/η-6)/2)).trans (le_of_eq ?_)
  rw [show (e/η-6)/2 - (f/η-6)/2 = (e-f)/(2*η) by ring, abs_div,
    abs_of_pos (show 0 < 2 * η by positivity), mul_div_assoc]

/-! Truncation of the target function in the low-energy regime, ensuring a uniform positive lower bound inside the square root. -/
@[expose] def lowRoot (η e : ℝ) := √(max (min e 1 - 2*η) η)
@[expose] def lowPart (η e : ℝ) := cutoff η e * lowRoot η e
@[expose] def highRoot (η d : ℝ) := √(max (d - 2*η) (1-2*η))

private theorem target_split (hη : 0 < η) (hsmall : η ≤ 1/16) (hl : min e 1 ≤ d)
    (ho : e ≤ 1 → d = e) :
    target η e d = lowPart η e + highRoot η d - √(1-2*η) := by
  unfold lowPart lowRoot highRoot
  rcases le_total e 1 with h | h
  · rw [ho h, min_eq_left h, max_eq_right (by linarith : e-2*η ≤ 1-2*η),
      add_sub_cancel_right]
    rcases le_total e (6*η) with h' | h'
    · rw [target_zero hη h', cutoff_zero hη h', zero_mul]
    · rw [target, max_eq_left (by linarith : 0 ≤ e-2*η),
        max_eq_left (by linarith : η ≤ e-2*η)]
  · rw [min_eq_right h] at hl ⊢
    rw [target, cutoff_one hη (by linarith), one_mul, one_mul,
      max_eq_left (by linarith : 0 ≤ d-2*η), max_eq_left (by linarith : η ≤ 1-2*η),
      max_eq_left (by linarith : 1-2*η ≤ d-2*η), add_sub_cancel_left]

private theorem highRoot_lip (hsmall : η ≤ 1/16) (d d' : ℝ) :
    |highRoot η d - highRoot η d'| ≤ |d-d'| := by
  have h (x : ℝ) : (1/2 : ℝ)^2 ≤ max (x-2*η) (1-2*η) :=
    le_trans (by linarith) (le_max_right _ _)
  refine (sqrt_lip_above (by norm_num : (0:ℝ) < 1/2) (h d) (h d')).trans ?_
  norm_num
  simpa using abs_max_sub_max_le_abs (d-2*η) (d'-2*η) (1-2*η)

private theorem lowRoot_lip (hη : 0 < η) (e f : ℝ) :
    |lowRoot η e - lowRoot η f| ≤ |e-f| / (2*√η) := by
  have h (x : ℝ) : √η ^ 2 ≤ max (min x 1 - 2*η) η := by
    rw [Real.sq_sqrt hη.le]
    exact le_max_right _ _
  refine (sqrt_lip_above (by positivity) (h e) (h f)).trans
    (div_le_div_of_nonneg_right ((abs_max_sub_max_le_abs _ _ _).trans ?_) (by positivity))
  simpa [max_eq_left (abs_nonneg (e-f))] using abs_min_sub_min_le_max e (1:ℝ) f 1

private theorem lowRoot_small (hη : 0 < η) (he : e ≤ 8 * η) : lowRoot η e ≤ 3 * √η := by
  have h : max (min e 1 - 2*η) η ≤ (3 * √η)^2 := by
    rw [mul_pow, Real.sq_sqrt hη.le]
    exact max_le (by linarith [min_le_left e (1:ℝ)]) (by linarith)
  exact (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq (by positivity)).le

private theorem lowPart_lip_of_le (hη : 0 < η) (hk : 0 ≤ K)
    (hK : ∀ s t : ℝ, |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s-t|)
    (hef : e ≤ f) :
    |lowPart η e - lowPart η f| ≤ (3*K+1) * |e-f| / (2*√η) := by
  have hprod : |cutoff η e - cutoff η f| * lowRoot η e ≤
      3*K * |e-f| / (2*√η) := by
    rcases le_total e (8*η) with h | h
    · refine (mul_le_mul (cutoff_lip hη hK e f) (lowRoot_small hη h)
        (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq ?_)
      have hs : 0 < √η := by positivity
      field_simp
      simp [Real.sq_sqrt hη.le]
    · rw [cutoff_one hη h, cutoff_one hη (h.trans hef), sub_self, abs_zero, zero_mul]
      positivity
  have h₀ := cutoff_nonneg η f
  have h₁ := cutoff_le_one η f
  have h₂ : 0 ≤ lowRoot η e := Real.sqrt_nonneg _
  rw [lowPart, lowPart, show cutoff η e * lowRoot η e - cutoff η f * lowRoot η f =
    (cutoff η e - cutoff η f) * lowRoot η e + cutoff η f * (lowRoot η e - lowRoot η f) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h₂, abs_of_nonneg h₀]
  exact (add_le_add hprod ((mul_le_of_le_one_left (abs_nonneg _) h₁).trans
    (lowRoot_lip hη e f))).trans (le_of_eq (by ring))

private theorem lowPart_lip (hη : 0 < η) (hk : 0 ≤ K)
    (hK : ∀ s t : ℝ, |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s-t|)
    (e f : ℝ) :
    |lowPart η e - lowPart η f| ≤ (3*K+1) * |e-f| / (2*√η) := by
  rcases le_total e f with hef | hef
  · exact lowPart_lip_of_le hη hk hK hef
  · rw [abs_sub_comm, abs_sub_comm e f]
    exact lowPart_lip_of_le hη hk hK hef

private theorem target_lip (hη : 0 < η) (hsmall : η ≤ 1/16) (hk : 0 ≤ K)
    (hK : ∀ s t : ℝ, |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s-t|)
    (hl : min e 1 ≤ d) (ho : e ≤ 1 → d = e) (hl' : min f 1 ≤ d') (ho' : f ≤ 1 → d' = f) :
    |target η e d - target η f d'| ≤ (3*K+1) * |e-f| / (2*√η) + |d-d'| := by
  rw [target_split hη hsmall hl ho, target_split hη hsmall hl' ho',
    sub_sub_sub_cancel_right, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (lowPart_lip hη hk hK e f) (highRoot_lip hsmall d d'))

private theorem fill_lip (hη : 0 < η) (hsmall : η ≤ 1/16)
    (hl : min e 1 ≤ d) (hu : d ≤ 10) (hl' : min f 1 ≤ d') (hu' : d' ≤ 10)
    (hp : 0 ≤ p) (hp' : p ≤ 1/16) (hs : p = 0 ∨ 1 ≤ e)
    (hq : 0 ≤ q) (hq' : q ≤ 1/16) (hs' : q = 0 ∨ 1 ≤ f) :
    |fill η e d p - fill η f d' q| ≤ 9 * |target η e d - target η f d'| + |p-q| := by
  have hr : √10 ≤ 4 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]
  have hh := sqrt_residual_lip (by norm_num : (0:ℝ) < 1/2)
    (target_nonneg η e d) (target_nonneg η f d')
    ((target_le hη hu e).trans hr) ((target_le hη hu' f).trans hr)
    hp hq (residual_clearance hη hsmall hl hp' hs) (residual_clearance hη hsmall hl' hq' hs')
  exact hh.trans (le_of_eq (by ring))


/-- Incurs only a half-power loss in η for the rate of change of the target energy, while the old gap and primary pulse energy retain their original rates. -/
theorem fill_rate {I : Set ℝ} {E D P : ℝ → ℝ} {Lₑ L₀ Lₚ : ℝ}
    (hη : 0 < η) (hsmall : η ≤ 1/16) (hk : 0 ≤ K)
    (hK : ∀ s t : ℝ, |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s-t|)
    (hg : ∀ t ∈ I, min (E t) 1 ≤ D t ∧ D t ≤ 10 ∧ (E t ≤ 1 → D t = E t))
    (hp : ∀ t ∈ I, 0 ≤ P t ∧ P t ≤ 1/16 ∧ (P t = 0 ∨ 1 ≤ E t))
    (he : ∀ s ∈ I, ∀ t ∈ I, |E s - E t| ≤ Lₑ * |s-t|)
    (hd : ∀ s ∈ I, ∀ t ∈ I, |D s - D t| ≤ L₀ * |s-t|)
    (hp' : ∀ s ∈ I, ∀ t ∈ I, |P s - P t| ≤ Lₚ * |s-t|)
    (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) :
    |fill η (E s) (D s) (P s) - fill η (E t) (D t) (P t)| ≤
      (9 * ((3*K+1) * Lₑ / (2*√η) + L₀) + Lₚ) * |s-t| := by
  obtain ⟨hs₁, hs₂, hs₃⟩ := hg s hs
  obtain ⟨ht₁, ht₂, ht₃⟩ := hg t ht
  obtain ⟨ps₁, ps₂, ps₃⟩ := hp s hs
  obtain ⟨pt₁, pt₂, pt₃⟩ := hp t ht
  have h₁ := fill_lip hη hsmall hs₁ hs₂ ht₁ ht₂ ps₁ ps₂ ps₃ pt₁ pt₂ pt₃
  have h₂ := target_lip hη hsmall hk hK hs₁ hs₃ ht₁ ht₃
  have h₃ := h₂.trans (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (he s hs t ht) (by positivity)) (by positivity)) (hd s hs t ht))
  exact h₁.trans ((add_le_add (mul_le_mul_of_nonneg_left h₃ (by norm_num))
    (hp' s hs t ht)).trans (le_of_eq (by ring)))


end CriticalNS.Energy

end Shard_AmplitudeRate

section Shard_AnnularHeat

/-!
Normalized band-limited heat kernel of Section 2.2, with variables
ξ = 2π(d/D)k and τ = νt/d². Estimates are first proved for arbitrary annular
symbols and then specialized to band-pass, Leray, vector potential, and
derivatives of all orders.
-/

namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Rotations
open scoped Real ContDiff FourierTransform ComplexConjugate

@[expose] def AnnularSupport (χ : Vec → ℂ) : Prop :=
  ∀ ξ, χ ξ ≠ 0 → 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 2

@[expose] def greenProfile (χ : Vec → ℂ) (ξ : Vec) : ℂ := χ ξ / ((‖ξ‖^2 : ℝ) : ℂ)

@[expose] def dampedProfile (τ : ℝ) (χ : Vec → ℂ) (ξ : Vec) : ℂ :=
  Real.exp (-(‖ξ‖^2 * τ)) • χ ξ

@[expose] def heatSymbol (r τ : ℝ) (m : (Axis → ℤ) → ℂ) (k : Axis → ℤ) : ℂ :=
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

private theorem smooth_dampedProfile (hχ : ContDiff ℝ ∞ χ) (τ : ℝ) :
    ContDiff ℝ ∞ (dampedProfile τ χ) :=
  ((contDiff_norm_sq ℝ).mul contDiff_const).neg.exp.smul hχ

private theorem derivsProfile_damped (js : List Axis) (τ : ℝ) (χ : Vec → ℂ) :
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

private theorem heatSymbol_add (r τ s : ℝ) (m : (Axis → ℤ) → ℂ) :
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

private theorem heatSymbol_eq (hs : ∀ k, m k = A • χ (scaledFrequency r k)) (τ : ℝ) (k : Axis → ℤ) :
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

/-! Retains all decay rates strictly smaller than the square of the inner radius; time zero is allowed. -/
private theorem AnnularSupport.integral_damped (h : AnnularSupport χ)
    (hχ : ContDiff ℝ ∞ χ) (hc : c < 1/4) :
    ∃ C > (0 : ℝ), ∀ τ : ℝ, 0 ≤ τ →
      (∫ y, ‖𝓕⁻ (dampedProfile τ χ) y‖) ≤ C * Real.exp (-(c * τ)) :=
  Kernel.integral_norm_fourierInv_damped hχ h.compact (contDiff_norm_sq ℝ) (h.gap hc)

private theorem FiniteSymbol.integral_abs_heat (hm : FiniteSymbol m) (h : AnnularSupport χ)
    (hχ : ContDiff ℝ ∞ χ) (hr : 0 < r) (hs : ∀ k, m k = A • χ (scaledFrequency r k))
    (τ : ℝ) (js : List Axis) :
    (∫ x, |partials js (kernel (heatSymbol r τ m)) x| ∂dx)
      ≤ |A| * (∫ y, ‖𝓕⁻ (dampedProfile τ (derivsProfile js χ)) y‖) / r ^ js.length := by
  simpa only [kernelMoment, pow_zero, mul_one, derivsProfile_damped] using
    (hm.heat r τ).weighted_partialXs (smooth_dampedProfile hχ τ) (h.damped τ).compact hr
      (heatSymbol_eq hs τ) 0 js

private theorem AnnularSupport.exists_heat_L1 (h : AnnularSupport χ) (hχ : ContDiff ℝ ∞ χ)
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

private theorem FiniteSymbol.abs_kernel_of_radius (hm : FiniteSymbol m) (hr : 0 < r) {R M : ℝ}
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

private theorem AnnularSupport.damped_bound (h : AnnularSupport χ)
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

private theorem norm_derivsProfile_le (js : List Axis) (χ : Vec → ℂ) (ξ : Vec) :
    ‖derivsProfile js χ ξ‖ ≤ ‖ξ‖ ^ js.length * ‖χ ξ‖ := by
  induction js with
  | nil => simp [derivsProfile]
  | cons j js ih =>
    simp only [derivsProfile, List.length_cons, pow_succ', norm_mul, Complex.norm_I,
      Complex.norm_real, one_mul, mul_assoc]
    exact mul_le_mul (PiLp.norm_apply_le ξ j) ih (norm_nonneg _) (norm_nonneg _)

private theorem AnnularSupport.derivs_bound (h : AnnularSupport χ)
    {M : ℝ} (hb : ∀ ξ, ‖χ ξ‖ ≤ M) (js : List Axis) (ξ : Vec) :
    ‖derivsProfile js χ ξ‖ ≤ 2 ^ js.length * M := by
  by_cases hz : χ ξ = 0
  · rw [derivsProfile_zero js hz, norm_zero]
    exact mul_nonneg (by positivity) ((norm_nonneg _).trans (hb ξ))
  exact (norm_derivsProfile_le js χ ξ).trans (mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) (h ξ hz).2.le _) (hb ξ) (norm_nonneg _) (by positivity))

private theorem FiniteSymbol.abs_kernel_of_annulus (hm : FiniteSymbol m) (hr : 0 < r) {M : ℝ}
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

private theorem FiniteSymbol.abs_partial_heat_of_bound (hm : FiniteSymbol m) (h : AnnularSupport χ)
    (hr : 0 < r) (hτ : 0 ≤ τ) (hs : ∀ k, m k = A • χ (scaledFrequency r k))
    (js : List Axis) {M : ℝ} (hb : ∀ ξ, ‖χ ξ‖ ≤ M) (x : Torus) :
    |partials js (kernel (heatSymbol r τ m)) x| ≤
      (3/(π*r))^3 * (|A| / r ^ js.length * (2^js.length * M * Real.exp (-(τ/4)))) :=
  hm.abs_partial_heat h hr hτ hs js (h.derivs_bound hb js) x

theorem norm_bandProfile_le (ξ : Vec) : ‖bandProfile ξ‖ ≤ 1 := by
  rw [bandProfile, Complex.norm_of_nonneg (annular_nonneg _)]
  exact annular_le_one _

private theorem norm_greenProfile (χ : Vec → ℂ) (ξ : Vec) :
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

end Shard_AnnularHeat

section Shard_DampedComparison

/-!
# Comparison Between the Euclidean Reproducing Kernel and Lower Envelope

Writing h for the physical bandwidth on the unit torus, the low-pass symbol has
radius h/2, so πh appears in the Euclidean scale of the inverse transform.
Comparison against a positive kernel of scale h introduces a volume factor of π³.
-/

namespace CriticalNS.Damped

open CriticalNS.Fourier
open scoped Real FourierTransform SchwartzMap

@[expose] def lowSchwartz : 𝓢(Vec, ℂ) := 𝓕⁻ (compactSupport_lowProfile.toSchwartzMap smooth_lowProfile)

@[expose] def lowDecay (p : ℕ) : ℝ :=
  2 ^ p * (Finset.Iic (p, 0)).sup (fun n => SchwartzMap.seminorm ℝ n.1 n.2) lowSchwartz

theorem low_decay (p : ℕ) (z : Vec) :
    (1 + ‖z‖) ^ p * ‖𝓕⁻ lowProfile z‖ ≤ lowDecay p := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (p, 0))
    (k := p) (n := 0) le_rfl le_rfl lowSchwartz z
  rw [norm_iteratedFDeriv_zero] at h
  have he : (lowSchwartz : Vec → ℂ) = 𝓕⁻ lowProfile := by
    unfold lowSchwartz
    rw [SchwartzMap.fourierInv_coe]
    rfl
  rw [he] at h
  exact h

theorem lowDecay_nonneg (p : ℕ) : 0 ≤ lowDecay p :=
  (show 0 ≤ (1 + ‖(0 : Vec)‖) ^ p * ‖𝓕⁻ lowProfile 0‖ by positivity).trans (low_decay p 0)

/-! Here c is the algebraic lower-bound constant of the spatial positive kernel. -/
@[expose] def comparisonCost (p : ℕ) (c : ℝ) : ℝ := π ^ p * lowDecay p / (π ^ 3 * c)

theorem comparisonCost_nonneg (p : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ comparisonCost p c :=
  div_nonneg (mul_nonneg (by positivity) (lowDecay_nonneg _)) (by positivity)

theorem low_dominated {p : ℕ} {c : ℝ} {W : Vec → ℝ} (hc : 0 < c)
    (hW : ∀ z, c / (1 + ‖z‖) ^ p ≤ W z) (z : Vec) :
    ‖𝓕⁻ lowProfile z‖ ≤ comparisonCost p c * (π ^ 3 * W (π • z)) := by
  have hπ : 1 ≤ π := by linarith [Real.two_le_pi]
  have hs : 1 + ‖π • z‖ ≤ π * (1 + ‖z‖) := by
    rw [norm_smul, Real.norm_of_nonneg Real.pi_pos.le]
    linarith
  calc
    _ ≤ (π ^ p * lowDecay p) / (1 + ‖π • z‖) ^ p := by
      rw [le_div_iff₀' (by positivity)]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs p)
        (norm_nonneg _)).trans ?_
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (low_decay p z) (by positivity)
    _ = comparisonCost p c * (π ^ 3 * (c / (1 + ‖π • z‖) ^ p)) := by
      unfold comparisonCost
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hW _) (by positivity)) (comparisonCost_nonneg p hc.le)

end CriticalNS.Damped

end Shard_DampedComparison

section Shard_PulseEnergy

/-! Energies of the primary and compensating pulses, handling both single copies and multiplicity-weighted trajectories. -/

namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


open Energy

variable {m : ℕ} {C τ r A u ℓ γ η e d p s : ℝ} {J : Finset ℤ} {ψ : ℝ → ℝ}

/-! A window carries m equal-amplitude copies, allowing multiplicity weighting. -/
@[expose] def coefficient (m : ℕ) (C : ℝ) : ℝ := (√(m * C))⁻¹

@[expose] def compAmp (m : ℕ) (C τ u : ℝ) (ψ : ℝ → ℝ) (s : ℝ) (j : ℤ) : ℝ :=
  coefficient m C / τ * ψ (s-j) * u

@[expose] def primaryAmp (ℓ τ z : ℝ) := ℓ / τ * z
@[expose] def primaryRadius (γ τ ℓ : ℝ) := (γ * τ^2 / ℓ) ^ (1/3 : ℝ)
@[expose] def nominal (m : ℕ) (C r A : ℝ) : ℝ := m * C * r^3 * A^2

theorem coefficient_pos (hm : 0 < m) (hC : 0 < C) : 0 < coefficient m C := by
  unfold coefficient
  positivity

private theorem coefficient_identity (hm : 0 < m) (hC : 0 < C) :
    (m:ℝ) * C * (coefficient m C)^2 = 1 := by
  rw [coefficient, inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]

theorem compAmp_nonneg (hm : 0 < m) (hC : 0 < C) (ht : 0 < τ) (hu : 0 ≤ u)
    (hn : ∀ t : ℝ, 0 ≤ ψ t) (s : ℝ) (j : ℤ) : 0 ≤ compAmp m C τ u ψ s j :=
  mul_nonneg (mul_nonneg (div_nonneg (coefficient_pos hm hC).le ht.le) (hn _)) hu

private theorem comp_nominal (hm : 0 < m) (hC : 0 < C) (ht : 0 < τ) (hr : r^3 = τ^2)
    (u : ℝ) (ψ : ℝ → ℝ) (s : ℝ) (j : ℤ) :
    nominal m C r (compAmp m C τ u ψ s j) = ψ (s-j)^2 * u^2 := by
  rw [nominal, compAmp, hr]
  calc
    _ = m * C * (coefficient m C)^2 * (ψ (s-j)^2 * u^2) := by field_simp
    _ = _ := by rw [coefficient_identity hm hC, one_mul]

theorem sum_comp (hm : 0 < m) (hC : 0 < C) (ht : 0 < τ) (hr : r^3 = τ^2)
    (hz : ∀ t : ℝ, 1 ≤ |t| → ψ t = 0)
    (hp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ψ t^2 + ψ (t-1)^2 = 1)
    (hg : u ≠ 0 → adjacent s ⊆ J) :
    ∑ j ∈ J, nominal m C r (compAmp m C τ u ψ s j) = u^2 := by
  simp_rw [comp_nominal hm hC ht hr]
  rw [← Finset.sum_mul]
  by_cases hu : u = 0
  · simp [hu]
  have hs := shift_finite (fun t => ψ t^2) (fun t h => by simp [hz t h]) hp (hg hu)
  rw [hs, one_mul]

private theorem total_nominal (hm : 0 < m) (hC : 0 < C) (ht : 0 < τ) (hr : r^3 = τ^2)
    (hz : ∀ t : ℝ, 1 ≤ |t| → ψ t = 0)
    (hp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ψ t^2 + ψ (t-1)^2 = 1)
    (hη : 0 < η) (hs : η ≤ 1/16) (hl : min e 1 ≤ d)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1/16) (hP : p = 0 ∨ 1 ≤ e)
    (hg : 6*η < e → adjacent s ⊆ J) :
    p + ∑ j ∈ J, nominal m C r (compAmp m C τ (fill η e d p) ψ s j) =
      target η e d ^ 2 := by
  have h : fill η e d p ≠ 0 → adjacent s ⊆ J :=
    fun hn => hg (lt_of_not_ge (fun he => hn (fill_zero hp₀ hη he d)))
  rw [sum_comp hm hC ht hr hz hp h, fill_balance hη hs hl hp₁ hP]

theorem comp_large (hm : 0 < m) (hC : 0 < C) (ht : 0 < τ)
    (hn : ∀ t : ℝ, 0 ≤ ψ t)
    (hp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ψ t^2 + ψ (t-1)^2 = 1)
    (hη : 0 < η) (hs : η ≤ 1/16) (hl : min e 1 ≤ d)
    (he : 1 ≤ e) (hp₁ : p ≤ 1/16) (hg : adjacent s ⊆ J) :
    ∃ j ∈ J, coefficient m C / 4 * τ⁻¹ ≤ compAmp m C τ (fill η e d p) ψ s j := by
  obtain ⟨j, hj, hu⟩ := adjacent_lower hn hp s
  have hf : 1/2 ≤ fill η e d p := by
    have h₁ : 0 ≤ fill η e d p := Real.sqrt_nonneg _
    nlinarith [fill_large hη hs hl he hp₁]
  have hc := coefficient_pos hm hC
  refine ⟨j, hg hj, ?_⟩
  rw [compAmp, show coefficient m C / 4 * τ⁻¹ =
    coefficient m C / τ * (1/2) * (1/2) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) hf (by norm_num)
    (mul_nonneg (by positivity) (hn _))

theorem primary_cube (hγ : 0 < γ) (ht : 0 < τ) (hl : 0 < ℓ) :
    primaryRadius γ τ ℓ ^ 3 = γ * τ^2 / ℓ := by
  rw [primaryRadius, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

private theorem primary_nominal (hγ : 0 < γ) (ht : 0 < τ) (hl : 0 < ℓ)
    (m : ℕ) (C z : ℝ) :
    nominal m C (primaryRadius γ τ ℓ) (primaryAmp ℓ τ z) =
      m * C * γ * ℓ * z^2 := by
  rw [nominal, primary_cube hγ ht hl, primaryAmp]
  field_simp

theorem primary_mass (hγ : 0 < γ) (ht : 0 < τ) (hl : 0 < ℓ) (z : ℝ) :
    primaryAmp ℓ τ z * primaryRadius γ τ ℓ ^ 3 = γ * τ * z := by
  rw [primaryAmp, primary_cube hγ ht hl]
  field_simp


end CriticalNS.Pulse

end Shard_PulseEnergy

section Shard_Window

/-! Compactly supported smooth partition of unity of squares via complementary angles; two windows suffice, avoiding infinite-sum normalization. -/

namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


@[expose] def wing (t : ℝ) : ℝ :=
  Real.cos (Real.pi / 2 * Real.smoothTransition (4 * t - 3/2))

@[expose] def window (t : ℝ) : ℝ := wing t * wing (-t)

private theorem smoothTransition_one_sub (x : ℝ) :
    Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
  have hp := Real.smoothTransition.pos_denom x
  unfold Real.smoothTransition
  rw [sub_sub_cancel, add_comm (expNegInvGlue (1 - x)), eq_sub_iff_add_eq,
    ← add_div, add_comm (expNegInvGlue (1-x)), div_self hp.ne']

private theorem wing_smooth : ContDiff ℝ ∞ wing := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => 4 * t - 3/2) :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  exact Real.contDiff_cos.comp (contDiff_const.mul (Real.smoothTransition.contDiff.comp h))

private theorem wing_nonneg (t : ℝ) : 0 ≤ wing t := by
  have hπ : 0 ≤ Real.pi / 2 := by positivity
  apply Real.cos_nonneg_of_mem_Icc
  exact ⟨le_trans (by linarith) (mul_nonneg hπ (Real.smoothTransition.nonneg _)),
    mul_le_of_le_one_right hπ (Real.smoothTransition.le_one _)⟩

private theorem wing_one {t : ℝ} (ht : t ≤ 3/8) : wing t = 1 := by
  rw [wing, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * t - 3/2 ≤ 0),
    mul_zero, Real.cos_zero]

private theorem wing_zero {t : ℝ} (ht : 5/8 ≤ t) : wing t = 0 := by
  rw [wing, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * t - 3/2),
    mul_one, Real.cos_pi_div_two]

theorem window_smooth : ContDiff ℝ ∞ window :=
  wing_smooth.mul (wing_smooth.comp contDiff_id.neg)

theorem window_nonneg (t : ℝ) : 0 ≤ window t :=
  mul_nonneg (wing_nonneg t) (wing_nonneg (-t))

theorem window_le_one (t : ℝ) : window t ≤ 1 :=
  (mul_le_of_le_one_right (wing_nonneg t) (Real.cos_le_one _)).trans (Real.cos_le_one _)

private theorem window_one {t : ℝ} (ht : |t| ≤ 3/8) : window t = 1 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  rw [window, wing_one h₂, wing_one (by linarith), mul_one]

theorem window_zero {t : ℝ} (ht : 5/8 ≤ |t|) : window t = 0 := by
  rcases le_abs.mp ht with h | h
  · rw [window, wing_zero h, zero_mul]
  · rw [window, wing_zero h, mul_zero]

theorem window_pair {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    window t ^ 2 + window (t - 1) ^ 2 = 1 := by
  rw [window, window, wing_one (by linarith : -t ≤ 3/8), mul_one,
    wing_one (by linarith : t - 1 ≤ 3/8), one_mul, neg_sub, wing, wing,
    show 4 * (1 - t) - 3/2 = 1 - (4 * t - 3/2) by ring, smoothTransition_one_sub,
    mul_sub, mul_one, Real.cos_pi_div_two_sub]
  exact Real.cos_sq_add_sin_sq _

private theorem window_support : tsupport window ⊆ Icc (-(5/8:ℝ)) (5/8) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  exact abs_le.mp (lt_of_not_ge (fun h => ht (window_zero h))).le

private theorem window_compact : HasCompactSupport window :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) window_support

theorem window_lipschitz : ∃ C, LipschitzWith C window :=
  ContDiff.lipschitzWith_of_hasCompactSupport window_compact window_smooth (by simp)

private theorem window_partition (s : ℝ) : ∑' j : ℤ, window (s-j)^2 = 1 :=
  shift_partition (fun t => window t^2) (fun t h => by simp [window_zero (by linarith : 5/8 ≤ |t|)])
    (fun _ => window_pair) s

/-! Rescaling the same window yields the primary pulse with support radius 5/24 < 1/4. -/
@[expose] def primaryWindow (t : ℝ) := window (3 * t)

theorem primaryWindow_smooth : ContDiff ℝ ∞ primaryWindow :=
  window_smooth.comp (contDiff_const.mul contDiff_id)

theorem primaryWindow_support : tsupport primaryWindow ⊆ Icc (-(5/24:ℝ)) (5/24) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  apply abs_le.mp
  refine (lt_of_not_ge (fun h => ht (window_zero ?_))).le
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

theorem primaryWindow_compact : HasCompactSupport primaryWindow :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) primaryWindow_support

theorem primaryWindow_zero {t : ℝ} (ht : 1/4 ≤ |t|) : primaryWindow t = 0 := by
  apply window_zero
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith


theorem window_off {t : ℝ} (ht : 2/3 ≤ |t|) : window t = 0 :=
  window_zero (by linarith)

private theorem window_flat {t : ℝ} (ht : |t| ≤ 1/3) : window t = 1 :=
  window_one (by linarith)

private theorem window_disjoint {s : ℝ} {i j : ℤ} (hij : i ≠ j) (hi : |s-i| ≤ 2/3) :
    primaryWindow (s-j) = 0 :=
  primaryWindow_zero (le_of_not_gt (fun h => hij (same_cell hi h.le)))

private theorem window_on_grid {s S : ℝ} (hs : |s| ≤ S) :
    ∑ j ∈ grid S, window (s-j)^2 = 1 :=
  shift_finite (fun t => window t^2)
    (fun t h => by simp [window_zero (by linarith : 5/8 ≤ |t|)])
    (fun _ => window_pair) (adjacent_grid hs)

private theorem primaryWindow_lipschitz : ∃ C, LipschitzWith C primaryWindow :=
  ContDiff.lipschitzWith_of_hasCompactSupport primaryWindow_compact primaryWindow_smooth (by simp)

theorem primaryWindow_sq_lipschitz : ∃ C, LipschitzWith C (fun t => primaryWindow t ^ 2) :=
  ContDiff.lipschitzWith_of_hasCompactSupport
    (by simp only [sq]; exact primaryWindow_compact.mul_right (f' := primaryWindow))
    (primaryWindow_smooth.pow 2) (by simp)


end CriticalNS.Pulse

end Shard_Window

section Shard_HeatDerivative

/-!
Termwise time differentiation of finite Fourier series to arbitrary
natural-number order. Here b denotes the time scaling ν/d², so τ = b t;
the actual derivative is verified first and its kernel is estimated next.
-/

namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Rotations
open scoped Real ContDiff FourierTransform ComplexConjugate

@[expose] def timeProfile (i : ℕ) (χ : Vec → ℂ) (ξ : Vec) : ℂ := (-‖ξ‖^2)^i • χ ξ

@[expose] def timeSymbol (r b : ℝ) (i : ℕ) (m : (Axis → ℤ) → ℂ) (k : Axis → ℤ) : ℂ :=
  (-(‖scaledFrequency r k‖^2 * b))^i • m k

variable {χ : Vec → ℂ} {m : (Axis → ℤ) → ℂ} {r b t A c : ℝ}

private theorem timeProfile_zero (χ : Vec → ℂ) : timeProfile 0 χ = χ := by
  funext ξ
  simp [timeProfile]

theorem timeSymbol_zero (r b : ℝ) (m : (Axis → ℤ) → ℂ) :
    timeSymbol r b 0 m = m := by
  funext k
  simp [timeSymbol]

private theorem smooth_timeProfile (hχ : ContDiff ℝ ∞ χ) (i : ℕ) :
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

private theorem timeSymbol_eq (hs : ∀ k, m k = A • χ (scaledFrequency r k))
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

private theorem FiniteSymbol.heat_time_sum (hm : FiniteSymbol m) (r b t : ℝ) (i : ℕ) (x : Torus) :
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

private theorem FiniteSymbol.hasDerivAt_heat_time (hm : FiniteSymbol m)
    (r b t : ℝ) (i : ℕ) (x : Torus) :
    HasDerivAt (fun s => kernel (heatSymbol r (b*s) (timeSymbol r b i m)) x)
      (kernel (heatSymbol r (b*t) (timeSymbol r b (i+1) m)) x) t := by
  simp_rw [hm.heat_time_sum]
  refine HasDerivAt.fun_sum fun k _ => ?_
  let a := -(‖scaledFrequency r k‖^2 * b)
  have h := ((((hasDerivAt_id' t).const_mul a).exp).mul_const (a^i)).mul_const
    (m k * mFourier k x).re
  simpa only [a, mul_one, pow_succ', mul_assoc] using h

private theorem FiniteSymbol.iteratedDeriv_heat (hm : FiniteSymbol m)
    (r b : ℝ) (i : ℕ) (x : Torus) :
    iteratedDeriv i (fun s : ℝ => kernel (heatSymbol r (b*s) m) x) =
      fun t => kernel (heatSymbol r (b*t) (timeSymbol r b i m)) x := by
  induction i with
  | zero => rw [iteratedDeriv_zero, timeSymbol_zero]
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => (hm.hasDerivAt_heat_time r b t i x).deriv

private theorem FiniteSymbol.iteratedDeriv_heat_partials (hm : FiniteSymbol m)
    (r b : ℝ) (i : ℕ) (js : List Axis) (x : Torus) (t : ℝ) :
    iteratedDeriv i (fun s : ℝ => partials js (kernel (heatSymbol r (b*s) m)) x) t =
      partials js (kernel (heatSymbol r (b*t) (timeSymbol r b i m))) x := by
  simp_rw [(hm.heat _ _).partialXs_kernel, ((hm.time _ _ _).heat _ _).partialXs_kernel,
    ← heatSymbol_derivs, (hm.derivs _).iteratedDeriv_heat, timeSymbol_derivs]



private theorem FiniteSymbol.heat_time_laplacian (hm : FiniteSymbol m) (r b t : ℝ) :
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

private theorem FiniteSymbol.heat_equation (hm : FiniteSymbol m) (r b t : ℝ) (x : Torus) :
    HasDerivAt (fun s => kernel (heatSymbol r (b*s) m) x)
      (r^2 * b * laplacianX (kernel (heatSymbol r (b*t) m)) x) t := by
  have h := hm.hasDerivAt_heat_time r b t 0 x
  rw [timeSymbol_zero, zero_add, hm.heat_time_laplacian] at h
  exact h

private theorem FiniteSymbol.physical_heat_equation (hm : FiniteSymbol m)
    (d D ν t : ℝ) (hd : d ≠ 0) (x : Torus) :
    HasDerivAt (fun s => kernel (heatSymbol (d/D) ((ν/d^2)*s) m) x)
      (ν/D^2 * laplacianX (kernel (heatSymbol (d/D) ((ν/d^2)*t) m)) x) t := by
  have h := hm.heat_equation (d/D) (ν/d^2) t x
  have he : (d/D)^2 * (ν/d^2) = ν/D^2 := by
    rw [div_pow, div_mul_div_comm, mul_comm (D^2), mul_div_mul_left _ _ (pow_ne_zero _ hd)]
  rw [he] at h
  exact h

private theorem AnnularSupport.exists_heat_deriv_L1 (h : AnnularSupport χ) (hχ : ContDiff ℝ ∞ χ)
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

private theorem FiniteSymbol.abs_heat_deriv (hm : FiniteSymbol m) (h : AnnularSupport χ)
    (hr : 0 < r) (ht : 0 ≤ b*t) (hs : ∀ k, m k = A • χ (scaledFrequency r k))
    (i : ℕ) (js : List Axis) {M : ℝ} (hb : ∀ ξ, ‖derivsProfile js (timeProfile i χ) ξ‖ ≤ M)
    (x : Torus) :
    |iteratedDeriv i (fun s : ℝ => partials js (kernel (heatSymbol r (b*s) m)) x) t| ≤
      (3/(π*r))^3 * (|A| * |b|^i / r^js.length * (M * Real.exp (-(b*t/4)))) := by
  rw [hm.iteratedDeriv_heat_partials]
  simpa only [abs_mul, abs_pow] using (hm.time r b i).abs_partial_heat
    (h.time i) hr ht (timeSymbol_eq hs b i) js hb x

private theorem norm_timeProfile (i : ℕ) (χ : Vec → ℂ) (ξ : Vec) :
    ‖timeProfile i χ ξ‖ = ‖ξ‖^(2*i) * ‖χ ξ‖ := by
  rw [timeProfile, norm_smul, norm_pow, norm_neg, Real.norm_of_nonneg (sq_nonneg _), pow_mul]

private theorem AnnularSupport.time_bound (h : AnnularSupport χ)
    {M : ℝ} (hb : ∀ ξ, ‖χ ξ‖ ≤ M) (i : ℕ) (ξ : Vec) :
    ‖timeProfile i χ ξ‖ ≤ 2^(2*i) * M := by
  by_cases hz : χ ξ = 0
  · rw [norm_timeProfile, hz, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) ((norm_nonneg _).trans (hb ξ))
  rw [norm_timeProfile]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h ξ hz).2.le _) (hb ξ)
    (norm_nonneg _) (by positivity)


private theorem derivsProfile_neg (js : List Axis) (χ : Vec → ℂ) :
    derivsProfile js (-χ) = -derivsProfile js χ := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    funext ξ
    simp only [derivsProfile, ih, Pi.neg_apply, mul_neg]

private theorem AnnularSupport.time_green_succ (h : AnnularSupport χ) (i : ℕ) :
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

end Shard_HeatDerivative

section Shard_PrimaryEnergy

/-! Primary pulse energies on distinct time cells; non-overlapping supports make the difference-quotient constant independent of the number of cells. -/

namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


@[expose] def weight (m : ℕ) (C γ ℓ : ℝ) := m * C * γ * ℓ

@[expose] def primary (J : Finset ℤ) (w : ℤ → ℝ) (s : ℝ) : ℝ :=
  ∑ j ∈ J, w j * primaryWindow (s-j)^2

variable {J : Finset ℤ} {w : ℤ → ℝ} {s t C γ ℓ : ℝ} {j : ℤ} {m : ℕ}

theorem small_weight (hm : m ≤ 24) (hC : 0 < C) (hl : ℓ ∈ Icc (0:ℝ) 1)
    (hγ : γ ∈ Icc (0:ℝ) (1 / (384 * C))) : weight m C γ ℓ ∈ Icc (0:ℝ) (1/16) := by
  have hn := hγ.1
  have hl' := hl.1
  have hm' : (m:ℝ) ≤ 24 := by exact_mod_cast hm
  unfold weight
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (24:ℝ) * C * (1 / (384 * C)) * 1 := by
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hm' hC.le) hγ.2 hn
          (by positivity)) hl.2 hl' (by positivity)
    _ = _ := by field_simp; norm_num

theorem primary_local (hj : j ∈ J) (h : |s-j| ≤ 2/3) (w : ℤ → ℝ) :
    primary J w s = w j * primaryWindow (s-j)^2 := by
  refine Finset.sum_eq_single_of_mem j hj (fun k _ hk => ?_)
  simp [window_disjoint (Ne.symm hk) h]

private theorem primary_active (ha : primary J w s ≠ 0) :
    ∃ j ∈ J, w j ≠ 0 ∧ |s-j| < 1/4 := by
  by_contra! h
  apply ha
  refine Finset.sum_eq_zero (fun j hj => ?_)
  by_cases hw : w j = 0
  · rw [hw, zero_mul]
  · simp [primaryWindow_zero (h j hj hw)]

private theorem primary_nonneg (hw : ∀ j ∈ J, 0 ≤ w j) (s : ℝ) : 0 ≤ primary J w s :=
  Finset.sum_nonneg (fun j hj => mul_nonneg (hw j hj) (sq_nonneg _))

theorem primary_small (hw : ∀ j ∈ J, w j ∈ Icc (0:ℝ) (1/16)) (s : ℝ) :
    primary J w s ∈ Icc (0:ℝ) (1/16) := by
  refine ⟨primary_nonneg (fun j hj => (hw j hj).1) s, ?_⟩
  by_cases ha : primary J w s = 0
  · rw [ha]; norm_num
  obtain ⟨j, hj, _, h⟩ := primary_active ha
  rw [primary_local hj (by linarith : |s-j| ≤ 2/3), primaryWindow]
  refine (mul_le_of_le_one_right (hw j hj).1 ?_).trans (hw j hj).2
  nlinarith [window_nonneg (3*(s-j)), window_le_one (3*(s-j))]

private theorem primary_lip_upper (hw : ∀ j ∈ J, w j ∈ Icc (0:ℝ) (1/16))
    {L : NNReal} (hL : LipschitzWith L (fun s => primaryWindow s ^ 2)) (s t : ℝ) :
    primary J w s - primary J w t ≤ (L:ℝ) / 16 * |s-t| := by
  by_cases ha : primary J w s = 0
  · rw [ha]
    exact le_trans (sub_nonpos.mpr (primary_nonneg (fun j hj => (hw j hj).1) _)) (by positivity)
  obtain ⟨j, hj, _, h⟩ := primary_active ha
  rw [primary_local hj (by linarith : |s-j| ≤ 2/3)]
  have ht : w j * primaryWindow (t-j)^2 ≤ primary J w t :=
    Finset.single_le_sum (f := fun k : ℤ => w k * primaryWindow (t-k)^2)
      (fun k hk => mul_nonneg (hw k hk).1 (sq_nonneg _)) hj
  have hle := hL.dist_le_mul (s-j) (t-j)
  simp only [Real.dist_eq, sub_sub_sub_cancel_right] at hle
  refine (sub_le_sub_left ht _).trans ?_
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hle) (hw j hj).1).trans ?_
  calc
    _ ≤ 1/16 * (L * |s-t|) := mul_le_mul_of_nonneg_right (hw j hj).2 (by positivity)
    _ = _ := by ring

private theorem primary_lip (hw : ∀ j ∈ J, w j ∈ Icc (0:ℝ) (1/16))
    {L : NNReal} (hL : LipschitzWith L (fun s => primaryWindow s ^ 2)) (s t : ℝ) :
    |primary J w s - primary J w t| ≤ (L:ℝ) / 16 * |s-t| := by
  refine abs_sub_le_iff.mpr ⟨primary_lip_upper hw hL s t, ?_⟩
  rw [abs_sub_comm s t]
  exact primary_lip_upper hw hL t s

/-! Each cell with positive weight needs only one high-energy point. -/
private theorem primary_clearance {e : ℝ → ℝ}
    (he : ∀ s t, |e s - e t| ≤ (1/4) * |s-t|)
    (hj : ∀ j ∈ J, w j ≠ 0 → ∃ t : ℝ, |t-j| ≤ 1/2 ∧ 2 < e t)
    (hs : primary J w s ≠ 0) : 3/2 ≤ e s := by
  obtain ⟨j, hj', hw, h⟩ := primary_active hs
  obtain ⟨t, ht, ht'⟩ := hj j hj' hw
  have hst := abs_sub_le s (j:ℝ) t
  rw [abs_sub_comm (j:ℝ) t] at hst
  linarith [abs_le.mp (he s t)]


theorem primary_conditions {e : ℝ → ℝ} (hw : ∀ j ∈ J, w j ∈ Icc (0:ℝ) (1/16))
    (he : ∀ s t, |e s - e t| ≤ (1/4) * |s-t|)
    (hj : ∀ j ∈ J, w j ≠ 0 → ∃ t : ℝ, |t-j| ≤ 1/2 ∧ 2 < e t) (s : ℝ) :
    0 ≤ primary J w s ∧ primary J w s ≤ 1/16 ∧ (primary J w s = 0 ∨ 1 ≤ e s) := by
  have h := primary_small hw s
  exact ⟨h.1, h.2, or_iff_not_imp_left.mpr (fun hs => by linarith [primary_clearance he hj hs])⟩

theorem primary_summed (hm : 0 < γ) {τ : ℝ} (ht : 0 < τ) (m : ℕ) (C : ℝ)
    (J : Finset ℤ) (ℓ : ℤ → ℝ) (hl : ∀ j ∈ J, 0 ≤ ℓ j) (s : ℝ) :
    ∑ j ∈ J, nominal m C (primaryRadius γ τ (ℓ j))
      (primaryAmp (ℓ j) τ (primaryWindow (s-j))) =
      primary J (fun j => weight m C γ (ℓ j)) s := by
  apply Finset.sum_congr rfl
  intro j hj
  rcases (hl j hj).eq_or_lt with h | h
  · simp [← h, nominal, primaryAmp, weight]
  · exact primary_nominal hm ht h m C _

@[expose] def fillValue (η : ℝ) (e d : ℝ → ℝ) (J : Finset ℤ) (w : ℤ → ℝ) (s : ℝ) :=
  Energy.fill η (e s) (d s) (primary J w s)

/-- Here s is measured in cell-length units; assuming e has rate of change O(√η) suffices for a uniform low-regime bound. -/
private theorem fillValue_lip {η K L₀ : ℝ} {e d : ℝ → ℝ} {L : NNReal}
    (hη : 0 < η) (hsmall : η ≤ 1/16)
    (hK₀ : 0 ≤ K)
    (hK : ∀ a b : ℝ, |Real.smoothTransition a - Real.smoothTransition b| ≤ K * |a-b|)
    (hL : LipschitzWith L (fun s => primaryWindow s ^ 2))
    (hw : ∀ j ∈ J, w j ∈ Icc (0:ℝ) (1/16))
    (hg : ∀ s, min (e s) 1 ≤ d s ∧ d s ≤ 10 ∧ (e s ≤ 1 → d s = e s))
    (he : ∀ s t, |e s - e t| ≤ √η * |s-t|)
    (hd : ∀ s t, |d s - d t| ≤ L₀ * |s-t|)
    (hj : ∀ j ∈ J, w j ≠ 0 → ∃ t : ℝ, |t-j| ≤ 1/2 ∧ 2 < e t) (s t : ℝ) :
    |fillValue η e d J w s - fillValue η e d J w t| ≤
      (9 * ((3*K+1)/2 + L₀) + L/16) * |s-t| := by
  have hr : √η ≤ 1/4 := by nlinarith [Real.sq_sqrt hη.le]
  have he' (s t : ℝ) := (he s t).trans (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
  have h := Energy.fill_rate (I := univ) hη hsmall hK₀ hK (fun s _ => hg s)
    (fun s _ => primary_conditions hw he' hj s) (fun s _ t _ => he s t)
    (fun s _ t _ => hd s t) (fun s _ t _ => primary_lip hw hL s t) s trivial t trivial
  rw [show (3*K+1)*√η/(2*√η) = (3*K+1)/2 by field_simp] at h
  exact h


end CriticalNS.Pulse

end Shard_PrimaryEnergy

section Shard_HeatDensity

/-!
Action of the band-limited heat operator on measures with density.
Differentiation is performed on the finite spectrum without requiring temporal
or spatial smoothness of the source; the source is fixed and t ∈ ℝ is the heat
evolution time.
-/

namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus
open scoped Real ContDiff FourierTransform

variable {m : (Axis → ℤ) → ℂ} {μ : Measure Torus} {f : Torus → ℝ} {u : Slice}
  {χ : Vec → ℂ} {r b t A c : ℝ}

private theorem densitySymbol_heat (μ : Measure Torus) (f : Torus → ℝ) (r τ : ℝ)
    (m : (Axis → ℤ) → ℂ) :
    densitySymbol μ f (heatSymbol r τ m) = heatSymbol r τ (densitySymbol μ f m) := by
  funext k
  rw [densitySymbol, heatSymbol, heatSymbol, densitySymbol, smul_mul_assoc]

private theorem densitySymbol_time (μ : Measure Torus) (f : Torus → ℝ) (r b : ℝ)
    (i : ℕ) (m : (Axis → ℤ) → ℂ) :
    densitySymbol μ f (timeSymbol r b i m) = timeSymbol r b i (densitySymbol μ f m) := by
  funext k
  rw [densitySymbol, timeSymbol, timeSymbol, densitySymbol, smul_mul_assoc]

theorem FiniteSymbol.hasDerivAt_scalarDensity (hm : FiniteSymbol m) (hf : Integrable f μ)
    (r b t : ℝ) (i : ℕ) (x : Torus) :
    HasDerivAt (fun s => scalarDensity (heatSymbol r (b*s) (timeSymbol r b i m)) μ f x)
      (scalarDensity (heatSymbol r (b*t) (timeSymbol r b (i+1) m)) μ f x) t := by
  simp_rw [((hm.time _ _ _).heat _ _).scalarDensity_eq hf, densitySymbol_heat, densitySymbol_time]
  exact (hm.density μ f).hasDerivAt_heat_time r b t i x

theorem FiniteSymbol.hasDerivAt_vectorDensity (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b t : ℝ) (i : ℕ) (x : Torus) :
    HasDerivAt (fun s => vectorDensity (heatSymbol r (b*s) (timeSymbol r b i m)) μ u x)
      (vectorDensity (heatSymbol r (b*t) (timeSymbol r b (i+1) m)) μ u x) t := by
  apply hasDerivAt_vec
  intro j
  simp_rw [((hm.time _ _ _).heat _ _).vectorDensity_apply hu]
  exact hm.hasDerivAt_scalarDensity (integrable_coord hu j) r b t i x

private theorem FiniteSymbol.iteratedDeriv_scalarDensity (hm : FiniteSymbol m) (hf : Integrable f μ)
    (r b : ℝ) (i : ℕ) (x : Torus) :
    iteratedDeriv i (fun s : ℝ => scalarDensity (heatSymbol r (b*s) m) μ f x) =
      fun t => scalarDensity (heatSymbol r (b*t) (timeSymbol r b i m)) μ f x := by
  induction i with
  | zero => rw [iteratedDeriv_zero, timeSymbol_zero]
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => (hm.hasDerivAt_scalarDensity hf r b t i x).deriv

private theorem FiniteSymbol.iteratedDeriv_vectorDensity (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b : ℝ) (i : ℕ) (x : Torus) :
    iteratedDeriv i (fun s : ℝ => vectorDensity (heatSymbol r (b*s) m) μ u x) =
      fun t => vectorDensity (heatSymbol r (b*t) (timeSymbol r b i m)) μ u x := by
  induction i with
  | zero => rw [iteratedDeriv_zero, timeSymbol_zero]
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => (hm.hasDerivAt_vectorDensity hu r b t i x).deriv

private theorem FiniteSymbol.mixed_scalarDensity (hm : FiniteSymbol m) (hf : Integrable f μ)
    (r b : ℝ) (i : ℕ) (js : List Axis) (x : Torus) (t : ℝ) :
    iteratedDeriv i (fun s : ℝ => partials js (scalarDensity (heatSymbol r (b*s) m) μ f) x) t =
      scalarDensity (derivsSymbol js (heatSymbol r (b*t) (timeSymbol r b i m))) μ f x := by
  simp_rw [(hm.heat _ _).partials_scalarDensity hf, ← heatSymbol_derivs,
    (hm.derivs _).iteratedDeriv_scalarDensity hf, timeSymbol_derivs]

private theorem FiniteSymbol.mixed_vectorDensity (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b : ℝ) (i : ℕ) (js : List Axis) (x : Torus) (t : ℝ) :
    iteratedDeriv i (fun s : ℝ => partialsSlice js (vectorDensity (heatSymbol r (b*s) m) μ u) x) t =
      vectorDensity (derivsSymbol js (heatSymbol r (b*t) (timeSymbol r b i m))) μ u x := by
  simp_rw [(hm.heat _ _).partials_vectorDensity hu, ← heatSymbol_derivs,
    (hm.derivs _).iteratedDeriv_vectorDensity hu, timeSymbol_derivs]

private theorem FiniteSymbol.smooth_mixed_vectorDensity (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b : ℝ) (i : ℕ) (js : List Axis) (t : ℝ) :
    SmoothSlice (fun x => iteratedDeriv i
      (fun s : ℝ => partialsSlice js (vectorDensity (heatSymbol r (b*s) m) μ u) x) t) := by
  simp_rw [hm.mixed_vectorDensity hu]
  exact (((hm.time _ _ _).heat _ _).derivs _).smooth_vectorDensity hu



private theorem FiniteSymbol.heat_equation_scalarDensity (hm : FiniteSymbol m) (hf : Integrable f μ)
    (r b t : ℝ) (x : Torus) :
    HasDerivAt (fun s => scalarDensity (heatSymbol r (b*s) m) μ f x)
      (r^2 * b * laplacianX (scalarDensity (heatSymbol r (b*t) m) μ f) x) t := by
  simp_rw [(hm.heat _ _).scalarDensity_eq hf, densitySymbol_heat]
  exact (hm.density μ f).heat_equation r b t x

theorem FiniteSymbol.heat_equation_vectorDensity (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b t : ℝ) (x : Torus) :
    HasDerivAt (fun s => vectorDensity (heatSymbol r (b*s) m) μ u x)
      ((r^2 * b) • laplacianSlice (vectorDensity (heatSymbol r (b*t) m) μ u) x) t := by
  apply hasDerivAt_vec
  intro j
  simp only [PiLp.smul_apply, smul_eq_mul, laplacianSlice_apply,
    (hm.heat _ _).vectorDensity_apply hu]
  exact hm.heat_equation_scalarDensity (integrable_coord hu j) r b t x

@[expose] def mixedHeatSymbol (r b t : ℝ) (i : ℕ) (js : List Axis) (m : (Axis → ℤ) → ℂ) :
    (Axis → ℤ) → ℂ := derivsSymbol js (heatSymbol r (b*t) (timeSymbol r b i m))

theorem FiniteSymbol.mixed (hm : FiniteSymbol m) (r b t : ℝ) (i : ℕ) (js : List Axis) :
    FiniteSymbol (mixedHeatSymbol r b t i js m) :=
  ((hm.time r b i).heat r (b*t)).derivs js

private theorem FiniteSymbol.kernel_mixed (hm : FiniteSymbol m) (r b t : ℝ)
    (i : ℕ) (js : List Axis) (x : Torus) :
    kernel (mixedHeatSymbol r b t i js m) x =
      iteratedDeriv i (fun s : ℝ => partials js (kernel (heatSymbol r (b*s) m)) x) t := by
  rw [hm.iteratedDeriv_heat_partials, ((hm.time _ _ _).heat _ _).partialXs_kernel]
  rfl

theorem AnnularSupport.exists_mixed_L1 (h : AnnularSupport χ) (hχ : ContDiff ℝ ∞ χ)
    (hc : c < 1/4) (i : ℕ) (js : List Axis) :
    ∃ C > (0 : ℝ), ∀ {r b t A : ℝ} {m : (Axis → ℤ) → ℂ},
      FiniteSymbol m → 0 < r → 0 ≤ b*t → (∀ k, m k = A • χ (scaledFrequency r k)) →
      (∫ x, |kernel (mixedHeatSymbol r b t i js m) x| ∂dx)
        ≤ |A| * |b|^i * (C * Real.exp (-(c * (b*t)))) / r ^ js.length := by
  obtain ⟨C, hC, hL⟩ := h.exists_heat_deriv_L1 hχ hc i js
  refine ⟨C, hC, ?_⟩
  intro r b t A m hm hr ht hs
  simp_rw [hm.kernel_mixed]
  exact hL hm hr ht hs

private theorem AnnularSupport.exists_density_L1 (h : AnnularSupport χ) (hχ : ContDiff ℝ ∞ χ)
    (hc : c < 1/4) (i : ℕ) (js : List Axis) :
    ∃ C > (0 : ℝ), ∀ {r b t A : ℝ} {m : (Axis → ℤ) → ℂ},
      FiniteSymbol m → 0 < r → 0 ≤ b*t → (∀ k, m k = A • χ (scaledFrequency r k)) →
      ∀ {μ : Measure Torus} [SFinite μ] {u : Slice}, Integrable u μ →
      (∫ x, ‖vectorDensity (mixedHeatSymbol r b t i js m) μ u x‖ ∂dx) ≤
        |A| * |b|^i * (C * Real.exp (-(c * (b*t)))) / r ^ js.length * ∫ y, ‖u y‖ ∂μ := by
  obtain ⟨C, hC, hL⟩ := h.exists_mixed_L1 hχ hc i js
  refine ⟨C, hC, ?_⟩
  intro r b t A m hm hr ht hs μ _ u hu
  exact ((hm.mixed _ _ _ _ _).integral_norm_density hu).trans
    (mul_le_mul_of_nonneg_right (hL hm hr ht hs) (integral_nonneg fun _ => norm_nonneg _))

theorem FiniteSymbol.abs_kernel_mixed (hm : FiniteSymbol m) (h : AnnularSupport χ)
    (hr : 0 < r) (ht : 0 ≤ b*t) (hs : ∀ k, m k = A • χ (scaledFrequency r k))
    (i : ℕ) (js : List Axis) {M : ℝ} (hb : ∀ ξ, ‖derivsProfile js (timeProfile i χ) ξ‖ ≤ M)
    (x : Torus) :
    |kernel (mixedHeatSymbol r b t i js m) x| ≤
      (3/(π*r))^3 * (|A| * |b|^i / r^js.length * (M * Real.exp (-(b*t/4)))) := by
  rw [hm.kernel_mixed]
  exact hm.abs_heat_deriv h hr ht hs i js hb x

private theorem FiniteSymbol.norm_density_mixed (hm : FiniteSymbol m) (h : AnnularSupport χ)
    (hr : 0 < r) (ht : 0 ≤ b*t) (hs : ∀ k, m k = A • χ (scaledFrequency r k))
    (i : ℕ) (js : List Axis) {M : ℝ} (hb : ∀ ξ, ‖derivsProfile js (timeProfile i χ) ξ‖ ≤ M)
    (hu : Integrable u μ) (x : Torus) :
    ‖vectorDensity (mixedHeatSymbol r b t i js m) μ u x‖ ≤
      (3/(π*r))^3 * (|A| * |b|^i / r^js.length * (M * Real.exp (-(b*t/4)))) * ∫ y, ‖u y‖ ∂μ :=
  norm_density_of_bound hu (hm.abs_kernel_mixed h hr ht hs i js hb) x

end CriticalNS.Fourier

end Shard_HeatDensity

section Shard_EnergyStep

/-! Links cell energies, normalized gaps, and step-by-step energies on the original torus by induction. -/

namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Pulse Energy

variable {E : ℝ → ℝ} {g d t b a r v v' η' : ℝ} {N n : ℕ}

theorem le_supEnergy (hE : LipEnergy E) (t : ℝ) : E t ≤ supEnergy E := by
  obtain ⟨_,hl⟩ := hE.lipschitz
  obtain ⟨C,hC⟩ := hE.compact_support.exists_bound_of_continuous hl.continuous
  have hb : BddAbove (range (fun s => |E s|)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (Real.norm_eq_abs _).symm.le.trans (hC s)
  exact (le_abs_self _).trans (le_ciSup hb t)

theorem start_pos (hE : LipEnergy E) : 0 < 1 + supEnergy E := by
  linarith [le_supEnergy hE 0, hE.nonneg 0]

theorem support_bound (hE : LipEnergy E) : ∃ T : ℝ, 1 ≤ T ∧ ∀ t, E t ≠ 0 → |t| ≤ T-1 := by
  obtain ⟨R,hR⟩ := hE.compact_support.isBounded.subset_closedBall 0
  refine ⟨1 + max R 0, by linarith [le_max_right R (0:ℝ)], ?_⟩
  intro t ht
  have hs : t ∈ tsupport E := subset_closure (show t ∈ Function.support E from ht)
  have hb := hR hs
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
  linarith [le_max_left R (0:ℝ)]

private theorem active_grid {T : ℝ} (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hb : 0 < b) (ha : 0 < a) {s : ℝ} (he : 0 < energyAt E b a s) :
    adjacent s ⊆ grid (T / spacing b a) := by
  have ht := spacing_pos hb ha
  have hv : E (spacing b a * s) ≠ 0 := by
    intro h
    simp [energyAt, h] at he
  have hl := hT _ hv
  rw [abs_mul, abs_of_pos ht] at hl
  exact adjacent_grid ((le_div_iff₀ ht).mpr (by linarith))

/-- Here v records only the energy of the actual velocity; pointwise vanishing of the velocity in the low-energy regime is proved separately in the construction. -/
@[expose] def gap (r a v : ℝ) : Prop :=
  (r ≤ 2*a → v = 0) ∧ min r a ≤ r-v ∧ r-v ≤ 10*a

theorem initial_gap (hE : LipEnergy E) (t : ℝ) : gap (E t) (1 + supEnergy E) 0 := by
  exact ⟨fun _ => rfl, by simp,
    by linarith [le_supEnergy hE t, hE.nonneg t]⟩

theorem gap_scaled (ha : 0 < a) (h : gap r a v) :
    min (r/a) 1 ≤ (r-v)/a ∧ (r-v)/a ≤ 10 ∧ (r/a ≤ 2 → (r-v)/a = r/a) := by
  have hmin : min (r/a) 1 = min r a / a := by
    rw [← min_div_div_right ha.le, div_self ha.ne']
  rw [hmin]
  refine ⟨div_le_div_of_nonneg_right h.2.1 ha.le, (div_le_iff₀ ha).mpr h.2.2, ?_⟩
  intro he
  rw [h.1 ((div_le_iff₀ ha).mp he), sub_zero]

theorem gap_next (ha : 0 < a) (hη : 0 < η') (hs : η' ≤ 1/16)
    (h : gap r a v) (hz : r ≤ 2*(a*η') → v' = 0)
    (herr : 2*(a*η') < r → |(v'-v)/a - target η' (r/a) ((r-v)/a)^2| ≤ η'/10) :
    gap r (a * η') v' := by
  obtain ⟨hl, _, ho⟩ := gap_scaled ha h
  have hz' (he : r/a ≤ 2*η') : v'/a = 0 := by
    rw [hz (by linarith [(div_le_iff₀ ha).mp he]), zero_div]
  have h' := next_gap hη hs hl ho hz' (fun he => by
    rw [show v'/a - (r/a - (r-v)/a) = (v'-v)/a by ring]
    exact herr (by linarith [(lt_div_iff₀ ha).mp he]))
  rw [← sub_div, show min (r/a) η' = min r (a*η') / a by
    rw [← min_div_div_right ha.le, mul_div_cancel_left₀ _ ha.ne']] at h'
  refine ⟨hz, (div_le_div_iff_of_pos_right ha).mp h'.1, ?_⟩
  linarith [(div_le_iff₀ ha).mp h'.2]

private theorem scaled_gap_all (hE : LipEnergy E) (hstart : d = 1 + supEnergy E)
    (hs : ∀ n, η (B N n) g ≤ 1/16) {A : ℕ → ℝ → ℝ}
    (h₀ : ∀ t, A 0 t = 0)
    (hz : ∀ n t, E t ≤ 2*δ d g N (n+1) → A (n+1) t = 0)
    (herr : ∀ n t, 2*δ d g N (n+1) < E t →
      |(A (n+1) t-A n t)/δ d g N n -
        target (η (B N n) g) (E t/δ d g N n) ((E t-A n t)/δ d g N n)^2| ≤
        η (B N n) g/10) (n : ℕ) (t : ℝ) : gap (E t) (δ d g N n) (A n t) := by
  have hd := hstart.symm ▸ start_pos hE
  induction n with
  | zero => rw [δ_zero, hstart, h₀]; exact initial_gap hE t
  | succ n ih =>
    rw [δ_succ]
    apply gap_next (δ_pos hd g N n) (η_pos (B_pos N n) g) (hs n) ih
    · simpa only [δ_succ, η] using hz n t
    · simpa only [δ_succ, η] using herr n t

private theorem gap_to_closure (hE : LipEnergy E) (hd : 0 < d) {u : Velocity}
    (h : gap (E t) (δ d g N n) (energy u t)) :
    0 ≤ E t - energy u t ∧ E t - energy u t ≤ 10 * (B N n * L d g N n) := by
  rw [B_mul_L]
  exact ⟨(le_min (hE.nonneg t) (δ_pos hd g N n).le).trans h.2.1, h.2.2⟩


/-- Arbitrary s, including outside the retained time interval; primary and compensating terms use the same time grid.
    Here d₀ is the actual energy of the old velocity at that time, and w is the energy coefficient of the primary pulse on each cell. -/
theorem cell_balance {T C d₀ s e₀ : ℝ} {M : ℕ} {w : ℤ → ℝ}
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hb : 0 < b) (ha : 0 < a)
    (hm : 0 < M) (hC : 0 < C) (hs : η b g ≤ 1/16)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ (1/4) * |s-t|)
    (hg : gap (E (spacing b a * s)) a d₀)
    (he₀ : e₀ = (E (spacing b a * s)-d₀)/a)
    (hw : ∀ j ∈ grid (T / spacing b a), w j ∈ Icc (0:ℝ) (1/16))
    (hj : ∀ j ∈ grid (T / spacing b a), w j ≠ 0 →
      ∃ t : ℝ, |t-j| ≤ 1/2 ∧ 2 < energyAt E b a t) :
    let J := grid (T / spacing b a)
    let p := primary J w s
    let u := fill (η b g) (energyAt E b a s) e₀ p
    p + ∑ j ∈ J, nominal M C b⁻¹ (compAmp M C (τ b) u window s j) =
      target (η b g) (energyAt E b a s) e₀ ^ 2 := by
  obtain ⟨hp,hp',hs'⟩ := primary_conditions hw he hj s
  have hl : min (energyAt E b a s) 1 ≤ e₀ := he₀.symm ▸ (gap_scaled ha hg).1
  exact total_nominal hm hC (τ_pos hb) (τ_sq hb)
    (fun _ ht => window_off (by linarith)) (fun _ => window_pair)
    (η_pos hb g) hs hl hp hp' hs' (fun hh => active_grid hT hb ha
      (lt_trans (mul_pos (by norm_num) (η_pos hb g)) hh))

theorem active_compensation {T C p s e₀ : ℝ} {M : ℕ}
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hb : 0 < b) (ha : 0 < a)
    (hm : 0 < M) (hC : 0 < C) (hs : η b g ≤ 1/16)
    (hl : min (energyAt E b a s) 1 ≤ e₀) (he : 1 ≤ energyAt E b a s) (hp : p ≤ 1/16) :
    ∃ j ∈ grid (T / spacing b a),
      coefficient M C / 4 * (τ b)⁻¹ ≤
        compAmp M C (τ b) (fill (η b g) (energyAt E b a s) e₀ p) window s j :=
  comp_large hm hC (τ_pos hb) window_nonneg (fun _ => window_pair)
    (η_pos hb g) hs hl he hp (active_grid hT hb ha (zero_lt_one.trans_le he))


end CriticalNS.Scale

end Shard_EnergyStep
