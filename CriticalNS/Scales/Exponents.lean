module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Data.Int.Interval
public import CriticalNS.Foundation.BandMultipliers
public import CriticalNS.Foundation.TestSpace
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symbolic Step-Exponent Cone, Physical Grid Units, and Subcritical Interpolation Scales

Monograph chapter `CriticalNS.Scales.Exponents` consolidating 11 topological layer sections.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace CriticalNS.Energy

/-!
## Amplitude

Compensating amplitude; where the principal-pulse energy vanishes, the square roots cancel cleanly.
-/

open scoped ContDiff

variable {a b p q c M : ℝ}

theorem sqrt_lip_above (hc : 0 < c) (ha : c^2 ≤ a) (hb : c^2 ≤ b) :
    |√a - √b| ≤ |a - b| / (2 * c) := by
  have h1 : c ≤ √a := (Real.sqrt_sq hc.le).symm.le.trans (Real.sqrt_le_sqrt ha)
  have h2 : c ≤ √b := (Real.sqrt_sq hc.le).symm.le.trans (Real.sqrt_le_sqrt hb)
  have he : (√a - √b) * (√a + √b) = a - b := by
    nlinarith [Real.sq_sqrt ((sq_nonneg _).trans ha), Real.sq_sqrt ((sq_nonneg _).trans hb)]
  rw [le_div_iff₀ (by positivity : 0 < 2 * c), ← he, abs_mul, abs_of_nonneg
      (show 0 ≤ √a + √b by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

private theorem sqrt_residual_eq (hc : 0 < c) (ha : 0 ≤ a) (hp0 : 0 ≤ p)
    (hp : p = 0 ∨ c^2 ≤ a^2 - p) :
    √(a^2 - p) = √(max (a^2 - p) (c^2)) - max (c-a) 0 := by
  rcases le_total a c with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    rcases hp with rfl | hp
    · rw [sub_zero, max_eq_right (by nlinarith), Real.sqrt_sq ha, Real.sqrt_sq hc.le]
      ring
    · rw [max_eq_left hp]
      have : a = c := by nlinarith
      rw [this]
      ring
  · rw [max_eq_right (sub_nonpos.mpr h), sub_zero, max_eq_left]
    rcases hp with rfl | hp
    · nlinarith
    · exact hp

private theorem sq_sub_le (ha : 0 ≤ a) (hb : 0 ≤ b) (haM : a ≤ M) (hbM : b ≤ M) :
    |a^2 - b^2| ≤ 2 * M * |a-b| := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-! Lipschitz estimate for the residual square-root amplitude without decomposing the time support into connected components. -/
theorem sqrt_residual_lip (hc : 0 < c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haM : a ≤ M) (hbM : b ≤ M)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha' : p = 0 ∨ c^2 ≤ a^2-p) (hb' : q = 0 ∨ c^2 ≤ b^2-q) :
    |√(a^2-p) - √(b^2-q)| ≤
      |a-b| + (2*M*|a-b| + |p-q|)/(2*c) := by
  have hadd : |a^2-p-(b^2-q)| ≤ 2*M*|a-b| + |p-q| := by
    rw [show a^2-p-(b^2-q) = (a^2-b^2)-(p-q) by ring]
    exact (abs_sub _ _).trans (add_le_add (sq_sub_le ha hb haM hbM) le_rfl)
  have hdiff := (sqrt_lip_above hc (le_max_right (a^2-p) _) (le_max_right (b^2-q) _)).trans
    (div_le_div_of_nonneg_right ((abs_max_sub_max_le_abs _ _ _).trans hadd) (by positivity))
  have hmax := abs_max_sub_max_le_abs (c-a) (c-b) 0
  rw [show c-a-(c-b) = b-a by ring, abs_sub_comm b a] at hmax
  rw [sqrt_residual_eq hc ha hp ha', sqrt_residual_eq hc hb hq hb', sub_sub_sub_comm,
    add_comm |a-b|]
  exact (abs_sub _ _).trans (add_le_add hdiff hmax)

/-- Smooth energy cutoff, target amplitude, and residual fill amplitude, where `e` is the target energy, `d` the previous energy gap, and `p` the nominal principal-pulse energy. -/
@[expose] def cutoff (η e : ℝ) := Real.smoothTransition ((e / η - 6) / 2)
@[expose] def target (η e d : ℝ) := cutoff η e * √(max (d - 2 * η) 0)
@[expose] def fill (η e d p : ℝ) := √(target η e d ^ 2 - p)

variable {η e d : ℝ}

theorem cutoff_nonneg (η e : ℝ) : 0 ≤ cutoff η e := Real.smoothTransition.nonneg _
theorem cutoff_le_one (η e : ℝ) : cutoff η e ≤ 1 := Real.smoothTransition.le_one _

theorem cutoff_zero (hη : 0 < η) (he : e ≤ 6 * η) : cutoff η e = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith [(div_le_iff₀ hη).mpr he])

theorem cutoff_one (hη : 0 < η) (he : 8 * η ≤ e) : cutoff η e = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith [(le_div_iff₀ hη).mpr he])

theorem target_nonneg (η e d : ℝ) : 0 ≤ target η e d :=
  mul_nonneg (cutoff_nonneg _ _) (Real.sqrt_nonneg _)

theorem target_le (hη : 0 < η) (hd : d ≤ 10) (e : ℝ) : target η e d ≤ √10 := by
  refine (mul_le_of_le_one_left (Real.sqrt_nonneg _) (cutoff_le_one η e)).trans ?_
  exact Real.sqrt_le_sqrt (max_le (by linarith) (by norm_num))

theorem target_zero (hη : 0 < η) (he : e ≤ 6 * η) (d : ℝ) : target η e d = 0 := by
  rw [target, cutoff_zero hη he, zero_mul]

private theorem target_sq (hsmall : η ≤ 1/16) (hl : min e 1 ≤ d)
    (he : 2 * η ≤ e) : target η e d ^ 2 = cutoff η e ^ 2 * (d - 2 * η) := by
  have hd := (le_min he (by linarith : 2 * η ≤ 1)).trans hl
  rw [target, mul_pow, max_eq_left (sub_nonneg.mpr hd), Real.sq_sqrt (sub_nonneg.mpr hd)]

private theorem target_high (hη : 0 < η) (hsmall : η ≤ 1/16) (hl : min e 1 ≤ d)
    (he : 8 * η ≤ e) : target η e d ^ 2 = d - 2 * η := by
  rw [target_sq hsmall hl (by linarith), cutoff_one hη he, one_pow, one_mul]

private theorem residual_lower (hη : 0 < η) (hsmall : η ≤ 1/16) (hl : min e 1 ≤ d)
    (he : 1 ≤ e) (hp : p ≤ 1/16) : 1 - 2*η - 1/16 ≤ target η e d ^ 2 - p := by
  rw [target_high hη hsmall hl (by linarith)]
  rw [min_eq_right he] at hl
  linarith

theorem residual_clearance (hη : 0 < η) (hsmall : η ≤ 1/16) (hl : min e 1 ≤ d)
    (hp : p ≤ 1/16) (hs : p = 0 ∨ 1 ≤ e) :
    p = 0 ∨ (1/2 : ℝ)^2 ≤ target η e d ^ 2 - p := by
  refine hs.imp id (fun he => ?_)
  linarith [residual_lower hη hsmall hl he hp]

theorem fill_balance (hη : 0 < η) (hsmall : η ≤ 1/16) (hl : min e 1 ≤ d)
    (hp : p ≤ 1/16) (hs : p = 0 ∨ 1 ≤ e) :
    p + fill η e d p ^ 2 = target η e d ^ 2 := by
  have h : 0 ≤ target η e d ^ 2 - p := by
    rcases residual_clearance hη hsmall hl hp hs with h | h
    · rw [h, sub_zero]; exact sq_nonneg _
    · exact (sq_nonneg _).trans h
  rw [fill, Real.sq_sqrt h, add_sub_cancel]

theorem fill_large (hη : 0 < η) (hsmall : η ≤ 1/16) (hl : min e 1 ≤ d)
    (he : 1 ≤ e) (hp : p ≤ 1/16) : 1/2 ≤ fill η e d p ^ 2 := by
  linarith [fill_balance hη hsmall hl hp (Or.inr he), residual_lower hη hsmall hl he hp]

theorem fill_le (hp : 0 ≤ p) (η e d : ℝ) : fill η e d p ≤ target η e d :=
  (Real.sqrt_le_sqrt (sub_le_self _ hp)).trans (Real.sqrt_sq (target_nonneg η e d)).le

theorem fill_zero (hp : 0 ≤ p) (hη : 0 < η) (he : e ≤ 6 * η) (d : ℝ) :
    fill η e d p = 0 :=
  le_antisymm ((fill_le hp η e d).trans (target_zero hη he d).le) (Real.sqrt_nonneg _)

private theorem remaining_gap (hη : 0 < η) (hsmall : η ≤ 1/16) (hl : min e 1 ≤ d)
    (ho : e ≤ 2 → d = e) (he : 2 * η ≤ e) :
    2 * η ≤ d - target η e d ^ 2 ∧ d - target η e d ^ 2 ≤ 8 * η := by
  rcases le_total (8 * η) e with h | h
  · rw [target_high hη hsmall hl h]
    constructor <;> linarith
  rw [target_sq hsmall hl he, ho (by linarith)]
  have hc := cutoff_nonneg η e
  have hc' := cutoff_le_one η e
  have hc2 : cutoff η e ^ 2 ≤ 1 := by nlinarith
  constructor
  · linarith [mul_le_mul_of_nonneg_right hc2 (sub_nonneg.mpr he)]
  · linarith [mul_nonneg (sq_nonneg (cutoff η e)) (sub_nonneg.mpr he)]

theorem next_gap (hη : 0 < η) (hsmall : η ≤ 1/16) (hl : min e 1 ≤ d)
    (ho : e ≤ 2 → d = e) {v : ℝ} (hz : e ≤ 2 * η → v = 0)
    (herror : 2 * η < e → |v - (e-d) - target η e d ^ 2| ≤ η / 10) :
    min e η ≤ e - v ∧ e - v ≤ 10 * η := by
  rcases le_or_gt e (2 * η) with h | h
  · rw [hz h, sub_zero]
    exact ⟨min_le_left _ _, by linarith⟩
  have hg := remaining_gap hη hsmall hl ho h.le
  have herr := abs_le.mp (herror h)
  exact ⟨(min_le_right _ _).trans (by linarith), by linarith⟩

end CriticalNS.Energy

namespace CriticalNS

/-!
## Peaks

Published estimates (4.26) and (4.27); the measure-theoretic core is independent of vortex implementation and time scales.
-/

/-! Squared `L²` approximation error between two velocity slices. -/
@[expose] def sqError (u v : Slice) : ℝ := ∫ x, ‖u x - v x‖ ^ 2 ∂dx

private theorem error_chebyshev {u v : Slice} (h : MemLp (u - v) 2 dx) (r : ℝ) (hr : 0 ≤ r) :
    r ^ 2 * dx.real {x | r ≤ ‖u x - v x‖} ≤ sqError u v := by
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg r))
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all dx (fun x => sq_nonneg _)) hi (r ^ 2))
  intro x hx
  exact pow_le_pow_left₀ hr hx 2

/-- Exact relation between measure loss on a peak region `A` and the `L²` approximation error. -/
private theorem peak_measure {u v : Slice} {r : ℝ} {A : Set Torus} (hr : 0 < r)
    (h : MemLp (u - v) 2 dx) (hp : ∀ x ∈ A, 3 * r ≤ ‖v x‖) :
    (2 * r) ^ 2 * (dx.real A - superlevel u r) ≤ sqError u v := by
  have hs : A ⊆ {x | r < ‖u x‖} ∪ {x | 2 * r ≤ ‖u x - v x‖} := by
    intro x hx
    by_cases hu : r < ‖u x‖
    · exact Or.inl hu
    · right
      change 2 * r ≤ ‖u x - v x‖
      rw [norm_sub_rev]
      linarith [hp x hx, norm_sub_norm_le (v x) (u x)]
  have hm := (measureReal_mono (μ := dx) hs).trans (measureReal_union_le _ _)
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hm)
    (sq_nonneg (2 * r))).trans (error_chebyshev h _ (by positivity))

/-- Half-measure survival estimate preceding (4.27), using the strict superlevel set. -/
private theorem half_survives {u v : Slice} {r : ℝ} {A : Set Torus} (hr : 0 < r)
    (h : MemLp (u - v) 2 dx) (hp : ∀ x ∈ A, 3 * r ≤ ‖v x‖)
    (he : sqError u v ≤ 2 * r ^ 2 * dx.real A) :
    dx.real A / 2 ≤ superlevel u r := by
  apply le_of_mul_le_mul_left _ (show 0 < (2 * r) ^ 2 by positivity)
  linarith [peak_measure hr h hp]

/-- Arbitrary-threshold cubic superlevel upper bound for Proposition 4.2. -/
private theorem cubic_upper {u v : Slice} {r : ℝ} (hr : 0 < r)
    (h : MemLp (u - v) 2 dx) (hv : ∀ x, ‖v x‖ ≤ r / 2) :
    r ^ 3 * superlevel u r ≤ 4 * r * sqError u v := by
  have hs : {x | r < ‖u x‖} ⊆ {x | r / 2 ≤ ‖u x - v x‖} := by
    intro x hx
    change r < ‖u x‖ at hx
    change r / 2 ≤ ‖u x - v x‖
    linarith [norm_sub_norm_le (u x) (v x), hv x]
  have ht := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := dx) hs)
    (sq_nonneg (r / 2))).trans (error_chebyshev h _ (by positivity))
  unfold superlevel
  linarith [mul_le_mul_of_nonneg_left ht hr.le]

private theorem not_weakThree_of_divergence {u : Slice} {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 < r n)
    (hd : Tendsto (fun n => r n ^ 3 * superlevel u (r n)) atTop atTop) :
    ¬ WeakThree u := by
  rintro ⟨_, C, hC⟩
  obtain ⟨n, hn, hbig⟩ := (hr.and (hd.eventually (eventually_gt_atTop C))).exists
  exact (not_lt_of_ge (hC (r n) hn)) hbig

/-- Scaling identities relating peak amplitude, core volume, and next-stage energy gap. -/
private theorem peak_scale {a b B L : ℝ} (hB : 0 < B) (hL : 0 < L) :
    2 * (a * B ^ 2 / L) ^ 2 * (b * (L / B) ^ 3) = 2 * a ^ 2 * b * (B * L) ∧
    (a * B ^ 2 / L) ^ 3 * (b * (L / B) ^ 3 / 2) = a ^ 3 * b / 2 * B ^ 3 := by
  constructor <;> field_simp

/-- Single-stage superlevel lower bound with scales `B` and `L`. -/
theorem cubic_lower {u v : Slice} {a b B L : ℝ} {A : Set Torus}
    (ha : 0 < a) (hB : 0 < B) (hL : 0 < L)
    (h : MemLp (u - v) 2 dx) (hp : ∀ x ∈ A, 3 * (a * B ^ 2 / L) ≤ ‖v x‖)
    (hm : b * (L / B) ^ 3 ≤ dx.real A)
    (he : sqError u v ≤ 2 * a ^ 2 * b * (B * L)) :
    a ^ 3 * b / 2 * B ^ 3 ≤ (a * B ^ 2 / L) ^ 3 * superlevel u (a * B ^ 2 / L) := by
  obtain ⟨hs, ht⟩ := peak_scale (a := a) (b := b) hB hL
  rw [← hs] at he
  rw [← ht]
  have hl := half_survives (by positivity) h hp
    (he.trans (mul_le_mul_of_nonneg_left hm (by positivity)))
  exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hm (by norm_num)).trans hl)
    (by positivity)

/-- Divergence of the cubic superlevel budget at a fixed positive-energy time for concentration
parameter `B` and box scale `L`; the peak sets `A` may be chosen stagewise without time measurability. -/
private theorem cubic_diverges_of_peaks {u : Slice} {v : ℕ → Slice} {B L : ℕ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hB : Tendsto B atTop atTop)
    (hL : ∀ᶠ n in atTop, 0 < L n)
    (h : ∀ᶠ n in atTop, MemLp (u - v n) 2 dx)
    (hp : ∀ᶠ n in atTop, ∃ A : Set Torus,
      b * (L n / B n) ^ 3 ≤ dx.real A ∧
      ∀ x ∈ A, 3 * (a * B n ^ 2 / L n) ≤ ‖v n x‖)
    (he : Tendsto (fun n => sqError u (v n) / (B n * L n)) atTop (𝓝 0)) :
    Tendsto (fun n => (a * B n ^ 2 / L n) ^ 3 * superlevel u (a * B n ^ 2 / L n))
      atTop atTop ∧ ¬ WeakThree u := by
  have hB' := hB.eventually (eventually_gt_atTop 0)
  have hsmall := he.eventually (gt_mem_nhds (show (0 : ℝ) < 2 * a ^ 2 * b by positivity))
  have hbase : Tendsto (fun n => a ^ 3 * b / 2 * B n ^ 3) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hB)
  have hbound : Tendsto
      (fun n => (a * B n ^ 2 / L n) ^ 3 * superlevel u (a * B n ^ 2 / L n))
      atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hbase
    filter_upwards [hB', hL, h, hp, hsmall] with n hBn hLn hn hpn hen
    obtain ⟨A, hm, hpeak⟩ := hpn
    exact cubic_lower ha hBn hLn hn hpeak hm
      (le_of_lt ((div_lt_iff₀ (mul_pos hBn hLn)).mp hen))
  refine ⟨hbound, not_weakThree_of_divergence ?_ hbound⟩
  filter_upwards [hB', hL] with n hBn hLn
  exact div_pos (mul_pos ha (pow_pos hBn 2)) hLn

/-- Cubic upper bound in `B³` obtained from the `L²` tail error at the threshold step of Proposition 4.2. -/
theorem cubic_upper_scale {u v : Slice} {r B L C D : ℝ}
    (hr : 0 < r) (hL : 0 < L) (hB : 0 < B) (hD : 0 ≤ D)
    (h : MemLp (u - v) 2 dx) (hv : ∀ x, ‖v x‖ ≤ r / 2)
    (he : sqError u v ≤ D * (B * L)) (ht : r ≤ C * B ^ 2 / L) :
    r ^ 3 * superlevel u r ≤ 4 * C * D * B ^ 3 := by
  calc
    _ ≤ 4 * r * sqError u v := cubic_upper hr h hv
    _ ≤ 4 * r * (D * (B * L)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ 4 * (C * B ^ 2 / L) * (D * (B * L)) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (by norm_num)) (by positivity)
    _ = _ := by field_simp

/-- Telescoping tail bound controlled by a nonnegative majorant `w` without specifying a closed-form recurrence. -/
theorem dist_le_remaining {X : Type*} [PseudoMetricSpace X] {x : ℕ → X} {u : X}
    {w : ℕ → ℝ} {n : ℕ} (ht : Tendsto x atTop (𝓝 u))
    (hw : ∀ k ≥ n, 0 ≤ w k)
    (hd : ∀ k ≥ n, dist (x k) (x (k + 1)) ≤ w k - w (k + 1)) :
    dist (x n) u ≤ w n := by
  have hf (k : ℕ) (hk : n ≤ k) : dist (x n) (x k) ≤ w n - w k := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih => linarith [dist_triangle (x n) (x k) (x (k + 1)), hd k hk]
  apply le_of_tendsto (tendsto_const_nhds.dist ht)
  filter_upwards [eventually_ge_atTop n] with k hk
  exact (hf k hk).trans (sub_le_self _ (hw k hk))

/-- If `δ_{n+1}/δ_n → 0`, then `√(δ_{n+1}) ≤ √(δ_n)/2` eventually, with no restriction on finitely many initial stages. -/
private theorem sqrt_ratio_half {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hr : Tendsto (fun n => δ (n + 1) / δ n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Real.sqrt (δ (n + 1)) ≤ Real.sqrt (δ n) / 2 := by
  filter_upwards [hδ, hr.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))]
    with n hn h
  have h' : δ (n + 1) < 1 / 4 * δ n := (div_lt_iff₀ hn).mp h
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [Real.sq_sqrt hn.le]⟩

private theorem dist_sq_tail {X : Type*} [PseudoMetricSpace X] {x : ℕ → X} {u : X}
    {δ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (ht : Tendsto x atTop (𝓝 u))
    (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hr : Tendsto (fun n => δ (n + 1) / δ n) atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, dist (x n) (x (n + 1)) ≤ C * Real.sqrt (δ n)) :
    ∀ᶠ n in atTop, dist (x n) u ^ 2 ≤ 4 * C ^ 2 * δ n := by
  have hh := sqrt_ratio_half hδ hr
  filter_upwards [hδ, eventually_forall_ge_atTop.mpr (hh.and hi)] with n hn h
  have hs : dist (x n) u ≤ 2 * C * Real.sqrt (δ n) := by
    refine dist_le_remaining (w := fun k => 2 * C * Real.sqrt (δ k)) ht
      (fun k _ => by positivity) ?_
    intro k hk
    obtain ⟨h1, h2⟩ := h k hk
    linarith [mul_le_mul_of_nonneg_left h1 hC]
  calc
    _ ≤ (2 * C * Real.sqrt (δ n)) ^ 2 := pow_le_pow_left₀ dist_nonneg hs _
    _ = _ := by rw [mul_pow, Real.sq_sqrt hn.le]; ring

theorem relative_tail {X : Type*} [PseudoMetricSpace X] {x : ℕ → X} {u : X}
    {δ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (ht : Tendsto x atTop (𝓝 u))
    (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hr : Tendsto (fun n => δ (n + 1) / δ n) atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, dist (x n) (x (n + 1)) ≤ C * Real.sqrt (δ n)) :
    Tendsto (fun n => dist (x (n + 1)) u ^ 2 / δ n) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => 4 * C ^ 2 * (δ (n + 1) / δ n)) atTop (𝓝 0) := by
    simpa using hr.const_mul (4 * C ^ 2)
  refine squeeze_zero' ?_ ?_ hm
  · filter_upwards [hδ] with n hn
    exact div_nonneg (sq_nonneg _) hn.le
  · filter_upwards [hδ, (tendsto_add_atTop_nat 1).eventually (dist_sq_tail hC ht hδ hr hi)]
      with n hn h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hn.le

theorem sqError_eq_dist_sq {u v : Slice} (hu : MemLp u 2 dx) (hv : MemLp v 2 dx) :
    sqError u v = dist (hv.toLp v) (hu.toLp u) ^ 2 := by
  rw [dist_comm, dist_eq_norm, ← hu.toLp_sub hv, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hu.sub hv).coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]
  rfl

/-- `L²` tail error bound for (4.27) derived from the `q = 2` case of (4.23). -/
private theorem relative_L2_tail {u : Slice} {v : ℕ → Slice} {δ : ℕ → ℝ} {C : ℝ}
    (hu : MemLp u 2 dx) (hv : ∀ n, MemLp (v n) 2 dx)
    (hC : 0 ≤ C) (ht : Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 (hu.toLp u)))
    (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hr : Tendsto (fun n => δ (n + 1) / δ n) atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, dist ((hv n).toLp (v n)) ((hv (n + 1)).toLp (v (n + 1)))
      ≤ C * Real.sqrt (δ n)) :
    Tendsto (fun n => sqError u (v (n + 1)) / δ n) atTop (𝓝 0) := by
  simp_rw [fun n => sqError_eq_dist_sq hu (hv (n + 1))]
  exact relative_tail (X := Lp Vec 2 dx) (x := fun n => (hv n).toLp (v n))
    (u := hu.toLp u) (δ := δ) hC ht hδ hr hi

end CriticalNS

namespace CriticalNS.Scale

/-!
## Scales

Physical iteration scales, keeping the energy-decay parameter `g` symbolic before specializing to the paper's numerical value.
-/

/-! Admissible 6-parameter convex-integration and radial-localization exponent regime
`(α, γ₁, γ₂, σ, ρ_s, shellDecay)` over the sharp Regime III linear-programming cone:
- `1/2 < α ≤ 2/3 + γ₂/3` (coarse/fine damped-advection split up to transport-commutator balance),
- `0 < γ₁ < γ₂` and `γ₁ + 2 γ₂ < 2 α - 1` (yielding `3 γ₁ + 4 γ₂ < 1`, hence `γ₁ < 1/7`),
- `3 γ₂ < 2 σ` and `σ < 1/2` (3D octahedral orbit exclusion and pulse-pair separation),
- `γ₂ + 3 σ < 2 ρ_s`, `γ₁ + 2 ρ_s < 1`, `1/4 < ρ_s` (broad/small prior-wave split and shell floor),
- `0 < shellDecay ≤ 1` (telescoping radial shell width `ζ_n asymp m_n^{-(1 + shellDecay)}`). -/
class Exponents where
  α : ℝ
  γ₁ : ℝ
  γ₂ : ℝ
  σ : ℝ
  ρ_s : ℝ
  shellDecay : ℝ
  half_lt_α : 1 / 2 < α
  α_le_commutator : α ≤ 2 / 3 + γ₂ / 3
  γ₁_pos : 0 < γ₁
  γ₁_lt_γ₂ : γ₁ < γ₂
  three_γ₂_lt_two_σ : 3 * γ₂ < 2 * σ
  cone_lt : γ₁ + 2 * γ₂ < 2 * α - 1
  σ_lt_half : σ < 1 / 2
  γ₂_add_three_σ_lt : γ₂ + 3 * σ < 2 * ρ_s
  γ₁_add_two_ρ_s_lt : γ₁ + 2 * ρ_s < 1
  quarter_lt_ρ_s : 1 / 4 < ρ_s
  shellDecay_pos : 0 < shellDecay
  shellDecay_le_one : shellDecay ≤ 1

@[expose] def α [e : Exponents] : ℝ := e.α
@[expose] def γ₁ [e : Exponents] : ℝ := e.γ₁
@[expose] def γ₂ [e : Exponents] : ℝ := e.γ₂
@[expose] def σ [e : Exponents] : ℝ := e.σ
@[expose] def ρ_s [e : Exponents] : ℝ := e.ρ_s
@[expose] def shellDecay [e : Exponents] : ℝ := e.shellDecay

/-- Canonical concrete witness `(α, γ₁, γ₂, σ, ρ_s, shellDecay) = (2/3, 1/1000, 1/100, 1/10, 9/20, 1)`. -/
@[expose, instance_reducible]
def Exponents.canonical : Exponents where
  α := 2 / 3
  γ₁ := 1 / 1000
  γ₂ := 1 / 100
  σ := 1 / 10
  ρ_s := 9 / 20
  shellDecay := 1
  half_lt_α := by norm_num
  α_le_commutator := by norm_num
  γ₁_pos := by norm_num
  γ₁_lt_γ₂ := by norm_num
  three_γ₂_lt_two_σ := by norm_num
  cone_lt := by norm_num
  σ_lt_half := by norm_num
  γ₂_add_three_σ_lt := by norm_num
  γ₁_add_two_ρ_s_lt := by norm_num
  quarter_lt_ρ_s := by norm_num
  shellDecay_pos := by norm_num
  shellDecay_le_one := by norm_num

/-- Centralized linear-programming step exponents, radial shell growth exponents, and polynomial
degree budgets derived from `[Exponents]`. -/
abbrev separationExp [Exponents] : ℝ := σ
@[expose] def driftVelExp [Exponents] : ℝ := 1 / 2 + ρ_s
@[expose] def driftGradExp [Exponents] : ℝ := 1 / 2 + 2 * ρ_s
@[expose] def driftEnergyDecay [Exponents] : ℝ := 1 - ρ_s
@[expose] def driftForceDecay [Exponents] : ℝ := 1 - 2 * ρ_s
@[expose] def driftSepDecay [Exponents] : ℝ := 1 - ρ_s - σ
@[expose] def smallMassDecay [Exponents] : ℝ := 2 * ρ_s - 1 / 2
@[expose] def smallSlopeExp [Exponents] : ℝ := 1 / 2 - ρ_s
@[expose] def smallCoreExp [Exponents] : ℝ := 1 / 2 - 2 * ρ_s + 3 * σ
@[expose] def smallCoreGradExp [Exponents] : ℝ := 1 / 2 - 2 * ρ_s + 4 * σ
@[expose] def smallPriorDecay [Exponents] : ℝ := 2 * ρ_s - 3 * σ
@[expose] def smallPriorVelDecay [Exponents] : ℝ := 1 + 2 * ρ_s - 3 * σ
@[expose] def smallPriorGradDecay [Exponents] : ℝ := 1 + 2 * ρ_s - 4 * σ
@[expose] def smallPriorSlopeDecay [Exponents] : ℝ := 1 + ρ_s - 3 * σ
@[expose] def farDecay [Exponents] : ℝ := 3 / 2 - 3 * σ
@[expose] def farGradDecay [Exponents] : ℝ := 3 / 2 - 4 * σ
@[expose] def pairValueDecay [Exponents] : ℝ := 3 - 3 * σ
@[expose] def pairFarGradDecay [Exponents] : ℝ := 3 - 4 * σ
@[expose] def pairDecay [Exponents] : ℝ := 2 - 3 * σ
@[expose] def coreGapExp [Exponents] : ℝ := 1 - σ - γ₂ / 3
@[expose] def mixStressDecay [Exponents] : ℝ := min (1 / 2) smallPriorDecay
@[expose] def mixForceDecay [Exponents] : ℝ := min driftForceDecay smallPriorDecay
@[expose] def shellExp [Exponents] : ℝ := 1 + shellDecay
@[expose] def zetaFactor [Exponents] : ℝ := 80 / shellDecay
@[expose] def refLayerScale [Exponents] : ℝ := 20 / shellDecay
@[expose] def cellLayerScale [Exponents] : ℝ := 160 / shellDecay
@[expose] def zetaInvScale [Exponents] : ℝ := 320 / shellDecay
@[expose] def patchWeightExp [Exponents] : ℝ := 6 + 4 * shellExp
@[expose] def occupationExp [Exponents] : ℝ := 8 + 4 * shellExp
abbrev timeStepExp : ℝ := 3 / 2
section SymbolicExponents
variable [Exponents]

theorem half_lt_α : 1 / 2 < α := Exponents.half_lt_α
theorem α_le_commutator : α ≤ 2 / 3 + γ₂ / 3 := Exponents.α_le_commutator
theorem γ₁_pos : 0 < γ₁ := Exponents.γ₁_pos
theorem γ₁_lt_γ₂ : γ₁ < γ₂ := Exponents.γ₁_lt_γ₂
theorem three_γ₂_lt_two_σ : 3 * γ₂ < 2 * σ := Exponents.three_γ₂_lt_two_σ
theorem cone_lt : γ₁ + 2 * γ₂ < 2 * α - 1 := Exponents.cone_lt
theorem σ_lt_half : σ < 1 / 2 := Exponents.σ_lt_half
theorem γ₂_add_three_σ_lt : γ₂ + 3 * σ < 2 * ρ_s := Exponents.γ₂_add_three_σ_lt
theorem γ₁_add_two_ρ_s_lt : γ₁ + 2 * ρ_s < 1 := Exponents.γ₁_add_two_ρ_s_lt
theorem quarter_lt_ρ_s : 1 / 4 < ρ_s := Exponents.quarter_lt_ρ_s
theorem shellDecay_pos : 0 < shellDecay := Exponents.shellDecay_pos
theorem shellDecay_le_one : shellDecay ≤ 1 := Exponents.shellDecay_le_one
theorem γ₂_pos : 0 < γ₂ := lt_trans γ₁_pos γ₁_lt_γ₂
theorem γ₂_nonneg : 0 ≤ γ₂ := γ₂_pos.le

theorem γ₁_lt_one_seventh : γ₁ < 1 / 7 := by
  linarith [γ₁_lt_γ₂, cone_lt, α_le_commutator]

theorem four_γ₂_lt_one : 4 * γ₂ < 1 := by
  linarith [γ₁_pos, cone_lt, α_le_commutator]

theorem γ₂_lt_quarter : γ₂ < 1 / 4 := by
  linarith [four_γ₂_lt_one]

theorem α_lt_one : α < 1 := by
  linarith [α_le_commutator, γ₂_lt_quarter]

theorem σ_pos : 0 < σ := by
  linarith [γ₂_pos, three_γ₂_lt_two_σ]

theorem γ₂_lt_σ : γ₂ < σ := by
  linarith [γ₂_pos, three_γ₂_lt_two_σ]

theorem ρ_s_pos : 0 < ρ_s := by linarith [quarter_lt_ρ_s]

theorem α_pos : 0 < α := lt_trans (by norm_num) half_lt_α

theorem ρ_s_lt_half : ρ_s < 1 / 2 := by
  linarith [γ₁_pos, γ₁_add_two_ρ_s_lt]

theorem one_lt_shellExp : 1 < shellExp := by
  unfold shellExp; linarith [shellDecay_pos]

theorem shellExp_le_two : shellExp ≤ 2 := by
  unfold shellExp; linarith [shellDecay_le_one]

theorem shellExp_pos : 0 < shellExp := lt_trans zero_lt_one one_lt_shellExp

theorem zetaFactor_pos : 0 < zetaFactor := div_pos (by norm_num) shellDecay_pos
theorem refLayerScale_pos : 0 < refLayerScale := div_pos (by norm_num) shellDecay_pos
theorem cellLayerScale_pos : 0 < cellLayerScale := div_pos (by norm_num) shellDecay_pos
theorem zetaInvScale_pos : 0 < zetaInvScale := div_pos (by norm_num) shellDecay_pos

/-- Symbolic decay rates derived linearly from `(α, γ₁, γ₂, σ, ρ_s)` across the damped-transport and grid layers. -/
@[expose] def stressDecay : ℝ := (2 * α - 1) - γ₂
@[expose] def forceDecay : ℝ := (2 * α - 1) - 2 * γ₂
@[expose] def placementStressDecay : ℝ := separationExp - γ₂
@[expose] def placementForceDecay : ℝ := separationExp - 2 * γ₂
@[expose] def commutatorDecay : ℝ := 1 / 3 - γ₂ / 3
@[expose] def commutatorForceDecay : ℝ := 1 / 3 - 4 * γ₂ / 3
@[expose] def fineSlopeDecay : ℝ := α - 2 * γ₂
@[expose] def squareMassDecay : ℝ := 1 - γ₂
@[expose] def squareForceDecay : ℝ := 1 - 2 * γ₂
@[expose] def gradEnergyDecay : ℝ := 1 - 3 * γ₂
@[expose] def peakTopDecay : ℝ := 3 / 2 - 3 * γ₂
@[expose] def peakGradDecay : ℝ := 3 / 2 - 4 * γ₂
@[expose] def selfForceDecay : ℝ := 5 - γ₂
@[expose] def selfStressDecay : ℝ := 6 - γ₂
@[expose] def radiusExp : ℝ := 1 - γ₁ / 2
@[expose] def linearStressDecay : ℝ := 1 / 2 + radiusExp / 4
@[expose] def pairExclusionDecay : ℝ := 2 * separationExp - 3 * γ₂
@[expose] def tripleExclusionDecay : ℝ := 3 * separationExp - 3 * γ₂
theorem forceDecay_pos : 0 < forceDecay := by
  unfold forceDecay; linarith [γ₁_pos, cone_lt]

theorem commutatorDecay_pos : 0 < commutatorDecay := by
  unfold commutatorDecay; linarith [γ₂_lt_quarter]

theorem placementStressDecay_pos : 0 < placementStressDecay := by
  unfold placementStressDecay separationExp; linarith [γ₂_pos, three_γ₂_lt_two_σ]

theorem γ₁_lt_forceDecay : γ₁ < forceDecay := by
  unfold forceDecay; linarith [cone_lt]

theorem forceDecay_lt_stressDecay : forceDecay < stressDecay := by
  unfold forceDecay stressDecay; linarith [γ₂_pos]

theorem γ₂_lt_stressDecay : γ₂ < stressDecay := by
  unfold stressDecay; linarith [γ₁_pos, cone_lt]

theorem stressDecay_le_commutatorDecay : stressDecay ≤ commutatorDecay := by
  unfold stressDecay commutatorDecay; linarith [α_le_commutator]

theorem forceDecay_le_commutatorForceDecay : forceDecay ≤ commutatorForceDecay := by
  unfold forceDecay commutatorForceDecay; linarith [α_le_commutator]

theorem forceDecay_lt_commutatorDecay : forceDecay < commutatorDecay :=
  lt_of_lt_of_le forceDecay_lt_stressDecay stressDecay_le_commutatorDecay

theorem forceDecay_lt_fineSlopeDecay : forceDecay < fineSlopeDecay := by
  unfold forceDecay fineSlopeDecay; linarith [α_lt_one]

theorem forceDecay_lt_squareForceDecay : forceDecay < squareForceDecay := by
  unfold forceDecay squareForceDecay; linarith [α_lt_one]

theorem forceDecay_lt_squareMassDecay : forceDecay < squareMassDecay := by
  unfold forceDecay squareMassDecay; linarith [α_lt_one, γ₂_pos]

theorem stressDecay_lt_squareMassDecay : stressDecay < squareMassDecay := by
  unfold stressDecay squareMassDecay; linarith [α_lt_one]

theorem stressDecay_lt_half : stressDecay < 1 / 2 := by
  unfold stressDecay; linarith [α_le_commutator, γ₂_pos]

theorem squareMassDecay_pos : 0 < squareMassDecay := by
  unfold squareMassDecay; linarith [γ₂_lt_quarter]

theorem peakTopDecay_pos : 0 < peakTopDecay := by
  unfold peakTopDecay; linarith [γ₂_lt_quarter]

theorem peakGradDecay_pos : 0 < peakGradDecay := by
  unfold peakGradDecay; linarith [four_γ₂_lt_one]

theorem selfForceDecay_pos : 0 < selfForceDecay := by
  unfold selfForceDecay; linarith [γ₂_lt_quarter]

theorem γ₂_lt_selfStressDecay : γ₂ < selfStressDecay := by
  unfold selfStressDecay; linarith [γ₂_lt_quarter]

theorem selfStressDecay_le_eight : selfStressDecay ≤ 8 := by
  unfold selfStressDecay; linarith [γ₂_pos]

theorem radiusExp_pos : 0 < radiusExp := by
  unfold radiusExp; linarith [γ₁_lt_one_seventh]

theorem driftVelExp_lt_radiusExp : driftVelExp < radiusExp := by
  unfold driftVelExp radiusExp; linarith [γ₁_add_two_ρ_s_lt]

theorem half_lt_radiusExp : 1 / 2 < radiusExp := by
  unfold radiusExp; linarith [γ₁_lt_one_seventh]

theorem half_lt_linearStressDecay : 1 / 2 < linearStressDecay := by
  unfold linearStressDecay; linarith [radiusExp_pos]

theorem pairExclusionDecay_pos : 0 < pairExclusionDecay := by
  unfold pairExclusionDecay separationExp; linarith [three_γ₂_lt_two_σ]

theorem tripleExclusionDecay_pos : 0 < tripleExclusionDecay := by
  unfold tripleExclusionDecay separationExp; linarith [σ_pos, three_γ₂_lt_two_σ]

theorem γ₁_lt_driftEnergyDecay : γ₁ < driftEnergyDecay := by
  unfold driftEnergyDecay; linarith [γ₁_add_two_ρ_s_lt, quarter_lt_ρ_s]

theorem half_lt_driftEnergyDecay : 1 / 2 < driftEnergyDecay := by
  unfold driftEnergyDecay; linarith [ρ_s_lt_half]

theorem driftEnergyDecay_pos : 0 < driftEnergyDecay :=
  lt_trans (by norm_num) half_lt_driftEnergyDecay

theorem driftEnergyDecay_le_eight : driftEnergyDecay ≤ 8 := by
  unfold driftEnergyDecay; linarith [quarter_lt_ρ_s]

theorem driftEnergyDecay_le_six_sub_γ₂ : driftEnergyDecay ≤ 6 - γ₂ := by
  unfold driftEnergyDecay; linarith [quarter_lt_ρ_s, γ₂_lt_quarter]

theorem driftEnergyDecay_le_three_halves : driftEnergyDecay ≤ 3 / 2 := by
  unfold driftEnergyDecay; linarith [quarter_lt_ρ_s]

theorem driftEnergyDecay_le_smallPriorVelDecay : driftEnergyDecay ≤ smallPriorVelDecay := by
  unfold driftEnergyDecay smallPriorVelDecay
  linarith [γ₂_pos, quarter_lt_ρ_s, γ₂_add_three_σ_lt]

theorem driftEnergyDecay_le_pairValueDecay : driftEnergyDecay ≤ pairValueDecay := by
  unfold driftEnergyDecay pairValueDecay; linarith [quarter_lt_ρ_s, σ_lt_half]

theorem driftForceDecay_pos : 0 < driftForceDecay := by
  unfold driftForceDecay; linarith [ρ_s_lt_half]

theorem driftForceDecay_lt_half : driftForceDecay < 1 / 2 := by
  unfold driftForceDecay; linarith [quarter_lt_ρ_s]

theorem driftSepDecay_pos : 0 < driftSepDecay := by
  unfold driftSepDecay; linarith [ρ_s_lt_half, σ_lt_half]

theorem smallMassDecay_pos : 0 < smallMassDecay := by
  unfold smallMassDecay; linarith [quarter_lt_ρ_s]

theorem smallSlopeExp_pos : 0 < smallSlopeExp := by
  unfold smallSlopeExp; linarith [ρ_s_lt_half]

theorem γ₂_lt_smallPriorDecay : γ₂ < smallPriorDecay := by
  unfold smallPriorDecay; linarith [γ₂_add_three_σ_lt]

theorem smallPriorDecay_pos : 0 < smallPriorDecay :=
  lt_trans γ₂_pos γ₂_lt_smallPriorDecay

theorem smallPriorDecay_le_velDecay : smallPriorDecay ≤ smallPriorVelDecay := by
  unfold smallPriorDecay smallPriorVelDecay; linarith

theorem smallPriorDecay_le_gradDecay : smallPriorDecay ≤ smallPriorGradDecay := by
  unfold smallPriorDecay smallPriorGradDecay; linarith [σ_lt_half]

theorem smallPriorDecay_le_slopeDecay : smallPriorDecay ≤ smallPriorSlopeDecay := by
  unfold smallPriorDecay smallPriorSlopeDecay; linarith [ρ_s_lt_half]

theorem farDecay_pos : 0 < farDecay := by
  unfold farDecay; linarith [σ_lt_half]

theorem half_lt_pairDecay : 1 / 2 < pairDecay := by
  unfold pairDecay; linarith [σ_lt_half]

theorem pairDecay_le_pairFarGradDecay : pairDecay ≤ pairFarGradDecay := by
  unfold pairDecay pairFarGradDecay; linarith [σ_lt_half]

theorem pairDecay_le_pairValueDecay : pairDecay ≤ pairValueDecay := by
  unfold pairDecay pairValueDecay; linarith

theorem coreGapExp_pos : 0 < coreGapExp := by
  unfold coreGapExp; linarith [σ_lt_half, γ₂_lt_quarter]

theorem γ₂_lt_eleven_mul_driftVelExp : γ₂ < 11 * driftVelExp := by
  unfold driftVelExp; linarith [γ₂_lt_quarter, quarter_lt_ρ_s]

theorem γ₂_lt_twelve_mul_driftVelExp : γ₂ < 12 * driftVelExp := by
  unfold driftVelExp; linarith [γ₂_lt_quarter, quarter_lt_ρ_s]

theorem γ₂_lt_mixStressDecay : γ₂ < mixStressDecay :=
  lt_min (by linarith [γ₂_lt_quarter]) γ₂_lt_smallPriorDecay

theorem mixStressDecay_le_half : mixStressDecay ≤ 1 / 2 := min_le_left _ _
theorem mixStressDecay_le_smallPriorDecay : mixStressDecay ≤ smallPriorDecay := min_le_right _ _

theorem mixStressDecay_le_driftEnergyDecay : mixStressDecay ≤ driftEnergyDecay :=
  le_trans mixStressDecay_le_half half_lt_driftEnergyDecay.le

theorem mixStressDecay_le_pairDecay : mixStressDecay ≤ pairDecay :=
  le_trans mixStressDecay_le_half half_lt_pairDecay.le

theorem mixForceDecay_pos : 0 < mixForceDecay :=
  lt_min driftForceDecay_pos smallPriorDecay_pos

theorem mixForceDecay_le_driftForceDecay : mixForceDecay ≤ driftForceDecay := min_le_left _ _
theorem mixForceDecay_le_smallPriorDecay : mixForceDecay ≤ smallPriorDecay := min_le_right _ _

theorem mixForceDecay_le_half : mixForceDecay ≤ 1 / 2 :=
  le_trans mixForceDecay_le_driftForceDecay driftForceDecay_lt_half.le

theorem mixForceDecay_le_pairDecay : mixForceDecay ≤ pairDecay :=
  le_trans mixForceDecay_le_half half_lt_pairDecay.le

end SymbolicExponents

/-- Unfolds derived `[Exponents]` symbolic linear-programming rate definitions and closes
linear inequalities directly from the 12 core `[Exponents]` constraints. -/
macro "scale_lp" : tactic =>
  `(tactic| (
    try simp only [
      CriticalNS.Scale.separationExp, CriticalNS.Scale.timeStepExp,
      CriticalNS.Scale.driftVelExp, CriticalNS.Scale.driftGradExp,
      CriticalNS.Scale.driftEnergyDecay, CriticalNS.Scale.driftForceDecay,
      CriticalNS.Scale.driftSepDecay, CriticalNS.Scale.smallMassDecay,
      CriticalNS.Scale.smallSlopeExp, CriticalNS.Scale.smallCoreExp,
      CriticalNS.Scale.smallCoreGradExp, CriticalNS.Scale.smallPriorDecay,
      CriticalNS.Scale.smallPriorVelDecay, CriticalNS.Scale.smallPriorGradDecay,
      CriticalNS.Scale.smallPriorSlopeDecay, CriticalNS.Scale.farDecay,
      CriticalNS.Scale.farGradDecay, CriticalNS.Scale.pairValueDecay,
      CriticalNS.Scale.pairFarGradDecay, CriticalNS.Scale.pairDecay,
      CriticalNS.Scale.coreGapExp, CriticalNS.Scale.shellExp,
      CriticalNS.Scale.stressDecay, CriticalNS.Scale.forceDecay,
      CriticalNS.Scale.placementStressDecay, CriticalNS.Scale.placementForceDecay,
      CriticalNS.Scale.commutatorDecay, CriticalNS.Scale.commutatorForceDecay,
      CriticalNS.Scale.fineSlopeDecay, CriticalNS.Scale.squareMassDecay,
      CriticalNS.Scale.squareForceDecay, CriticalNS.Scale.gradEnergyDecay,
      CriticalNS.Scale.peakTopDecay, CriticalNS.Scale.peakGradDecay,
      CriticalNS.Scale.selfForceDecay, CriticalNS.Scale.selfStressDecay,
      CriticalNS.Scale.radiusExp, CriticalNS.Scale.linearStressDecay,
      CriticalNS.Scale.patchWeightExp, CriticalNS.Scale.occupationExp]
    linarith [
      CriticalNS.Scale.half_lt_α, CriticalNS.Scale.α_le_commutator,
      CriticalNS.Scale.γ₁_pos, CriticalNS.Scale.γ₁_lt_γ₂,
      CriticalNS.Scale.three_γ₂_lt_two_σ, CriticalNS.Scale.cone_lt,
      CriticalNS.Scale.σ_lt_half, CriticalNS.Scale.γ₂_add_three_σ_lt,
      CriticalNS.Scale.γ₁_add_two_ρ_s_lt, CriticalNS.Scale.quarter_lt_ρ_s,
      CriticalNS.Scale.shellDecay_pos, CriticalNS.Scale.shellDecay_le_one]))

/-- Normalizes products, quotients, powers, reciprocals, and square roots of a positive base `b`
(`hb : 0 < b`) into a single `b ^ (...)` expression and closes matching exponent equalities
via ring normalization. -/
macro "scale_rpow " hb:term : tactic =>
  `(tactic| (
    have _hb_pos : (0 : ℝ) < _ := $hb
    repeat first
      | rw [Real.sqrt_eq_rpow]
      | rw [← Real.rpow_natCast]
      | rw [← Real.rpow_mul _hb_pos.le]
      | rw [← Real.rpow_mul_natCast _hb_pos.le]
      | rw [← Real.rpow_neg _hb_pos.le]
      | rw [div_eq_mul_inv]
      | rw [← Real.rpow_sub _hb_pos]
      | rw [← Real.rpow_add _hb_pos]
    try (congr 1; push_cast; ring)))

/-- Normalizes real-power inequalities over a base `b ≥ 1` (`hb1 : 1 ≤ b`) into exponent
comparisons via `Real.rpow_le_rpow_of_exponent_le` and closes the resulting linear exponent
inequality using `scale_lp` or `linarith`. -/
macro "scale_rpow_le " hb1:term : tactic =>
  `(tactic| (
    have _hb_ge1 : (1 : ℝ) ≤ _ := $hb1
    have _hb_pos : (0 : ℝ) < _ := lt_of_lt_of_le zero_lt_one _hb_ge1
    repeat first
      | rw [Real.sqrt_eq_rpow]
      | rw [← Real.rpow_natCast]
      | rw [← Real.rpow_mul _hb_pos.le]
      | rw [← Real.rpow_mul_natCast _hb_pos.le]
      | rw [← Real.rpow_neg _hb_pos.le]
      | rw [div_eq_mul_inv]
      | rw [← Real.rpow_sub _hb_pos]
      | rw [← Real.rpow_add _hb_pos]
    first
      | exact Real.rpow_le_rpow_of_exponent_le _hb_ge1 (by first | scale_lp | linarith)
      | exact Real.rpow_le_one_of_one_le_of_nonpos _hb_ge1 (by first | scale_lp | linarith)
      | exact Real.one_le_rpow _hb_ge1 (by first | scale_lp | linarith)))

@[expose] def m (N n : ℕ) : ℝ := (N : ℝ) + n
@[expose] def B (N n : ℕ) : ℝ := Real.exp (m N n ^ 3)
@[expose] def ρ (N n : ℕ) : ℝ := Real.exp (-m N n)

/-- Sum of cubes `(m(m-1)/2)²` up to `m - 1`, avoiding explicit summation via telescoping differences. -/
@[expose] def P (x : ℝ) : ℝ := (x * (x - 1) / 2) ^ 2

@[expose] def δ (d g : ℝ) (N n : ℕ) : ℝ :=
  d * Real.exp (-g * (P (m N n) - P N))

@[expose] def L (d g : ℝ) (N n : ℕ) : ℝ := δ d g N n / B N n

def step (x : ℝ) : ℝ := 3 * x ^ 2 + 3 * x + 1

variable {d g : ℝ} {N n : ℕ}

theorem m_nonneg (N n : ℕ) : 0 ≤ m N n := by unfold m; positivity
theorem m_succ (N n : ℕ) : m N (n + 1) = m N n + 1 := by simp [m, add_assoc]
theorem m_tendsto (N : ℕ) : Tendsto (m N) atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro n
  exact le_add_of_nonneg_left (Nat.cast_nonneg N)

theorem B_pos (N n : ℕ) : 0 < B N n := Real.exp_pos _
theorem B_ge_one (N n : ℕ) : 1 ≤ B N n := Real.one_le_exp (pow_nonneg (m_nonneg N n) 3)

theorem B_tendsto (N : ℕ) : Tendsto (B N) atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (m_tendsto N))

theorem ρ_pos (N n : ℕ) : 0 < ρ N n := Real.exp_pos _
theorem ρ_le_one (N n : ℕ) : ρ N n ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (m_nonneg N n))

theorem P_succ (x : ℝ) : P (x + 1) - P x = x ^ 3 := by unfold P; ring

theorem δ_pos (hd : 0 < d) (g : ℝ) (N n : ℕ) : 0 < δ d g N n :=
  mul_pos hd (Real.exp_pos _)

theorem L_pos (hd : 0 < d) (g : ℝ) (N n : ℕ) : 0 < L d g N n :=
  div_pos (δ_pos hd g N n) (B_pos _ _)

theorem B_mul_L (d g : ℝ) (N n : ℕ) : B N n * L d g N n = δ d g N n :=
  mul_div_cancel₀ _ (B_pos N n).ne'

theorem δ_zero (d g : ℝ) (N : ℕ) : δ d g N 0 = d := by simp [δ, m]

theorem δ_succ (d g : ℝ) (N n : ℕ) :
    δ d g N (n + 1) = δ d g N n * B N n ^ (-g) := by
  unfold δ B
  rw [m_succ, ← Real.exp_mul, mul_assoc, ← Real.exp_add]
  congr 2
  linear_combination -g * P_succ (m N n)

private theorem step_eq (x : ℝ) : (x + 1) ^ 3 - x ^ 3 = step x := by unfold step; ring

theorem B_ratio (N n : ℕ) :
    B N (n + 1) / B N n = Real.exp (step (m N n)) := by
  rw [B, B, m_succ, ← Real.exp_sub, step_eq]

private theorem δ_ratio (hd : 0 < d) (g : ℝ) (N n : ℕ) :
    δ d g N (n + 1) / δ d g N n = Real.exp (-(g * m N n ^ 3)) := by
  rw [δ_succ, mul_div_cancel_left₀ _ (δ_pos hd g N n).ne', B, ← Real.exp_mul]
  congr 1
  ring

theorem δ_ratio_zero (hd : 0 < d) (hg : 0 < g) (N : ℕ) :
    Tendsto (fun n => B N (n + 1) * L d g N (n + 1) / (B N n * L d g N n))
      atTop (𝓝 0) := by
  simp_rw [B_mul_L, δ_ratio hd]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop hg ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (m_tendsto N)))

theorem log_domain (hd : 0 < d) (g : ℝ) (N n : ℕ) :
    Real.log (1 / L d g N n) = m N n ^ 3 - Real.log d + g * (P (m N n) - P N) := by
  rw [one_div, Real.log_inv, L, Real.log_div (δ_pos hd _ _ _).ne' (B_pos _ _).ne',
    δ, Real.log_mul hd.ne' (Real.exp_pos _).ne', B, Real.log_exp, Real.log_exp]
  ring

/-- Weighted scale gain `B^a L^θ`, allowing arbitrary powers of `B` to absorb polynomial losses. -/
def gain (d g a θ : ℝ) (N n : ℕ) : ℝ := B N n ^ a * L d g N n ^ θ

private theorem gain_pos (hd : 0 < d) (g a θ : ℝ) (N n : ℕ) : 0 < gain d g a θ N n :=
  mul_pos (Real.rpow_pos_of_pos (B_pos N n) a) (Real.rpow_pos_of_pos (L_pos hd g N n) θ)

private theorem gain_log (hd : 0 < d) (g a θ : ℝ) (N n : ℕ) :
    Real.log (gain d g a θ N n) =
    (a - θ) * m N n ^ 3 + θ * Real.log d - (g * θ) * (P (m N n) - P N) := by
  have hlog := log_domain hd g N n
  rw [one_div, Real.log_inv] at hlog
  rw [gain, Real.log_mul (Real.rpow_pos_of_pos (B_pos N n) a).ne'
    (Real.rpow_pos_of_pos (L_pos hd g N n) θ).ne',
    Real.log_rpow (B_pos N n), Real.log_rpow (L_pos hd g N n), B, Real.log_exp]
  linear_combination -θ * hlog

private theorem gain_ratio (hd : 0 < d) (g a θ : ℝ) (N n : ℕ) :
    gain d g a θ N (n + 1) / gain d g a θ N n =
      Real.exp ((a - θ) * step (m N n) - (g * θ) * m N n ^ 3) := by
  rw [← Real.log_injOn_pos.eq_iff (div_pos (gain_pos hd _ _ _ _ _) (gain_pos hd _ _ _ _ _))
    (Real.exp_pos _), Real.log_div (gain_pos hd _ _ _ _ _).ne' (gain_pos hd _ _ _ _ _).ne',
    Real.log_exp, gain_log hd, gain_log hd, m_succ]
  linear_combination (a - θ) * step_eq (m N n) - (g * θ) * P_succ (m N n)

private theorem step_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ step x := by
  unfold step
  positivity

private theorem step_bound {x : ℝ} (hx : 1 ≤ x) : step x ≤ 7 * x ^ 2 := by
  unfold step
  nlinarith

/-- Explicit threshold where cubic decay dominates quadratic loss with linear margin `-x`. -/
theorem decay {x a b : ℝ} (hb : 0 < b) (hx : 1 ≤ x)
    (hl : (7 * |a| + 1) / b ≤ x) :
    a * step x - b * x ^ 3 ≤ -x := by
  have h1 := mul_le_mul (le_abs_self a) (step_bound hx) (step_nonneg (by linarith)) (abs_nonneg a)
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hl) (sq_nonneg x)
  nlinarith

private theorem gain_ratio_zero (hd : 0 < d) (hg : 0 < g) (a : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (N : ℕ) :
    Tendsto (fun n => gain d g a θ N (n + 1) / gain d g a θ N n) atTop (𝓝 0) := by
  simp_rw [gain_ratio hd]
  refine squeeze_zero' (Eventually.of_forall fun _ => (Real.exp_pos _).le) ?_
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (m_tendsto N))
  filter_upwards [(m_tendsto N).eventually (eventually_ge_atTop 1),
    (m_tendsto N).eventually (eventually_ge_atTop ((7 * |a - θ| + 1) / (g * θ)))]
    with n hn hl
  exact Real.exp_le_exp.mpr (decay (mul_pos hg hθ) hn hl)

theorem gain_summable (hd : 0 < d) (hg : 0 < g) (a : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (N : ℕ) : Summable (gain d g a θ N) := by
  apply summable_of_ratio_test_tendsto_lt_one (l := (0 : ℝ)) zero_lt_one
    (Eventually.of_forall fun _ => (gain_pos hd _ _ _ _ _).ne')
  simp_rw [fun n => Real.norm_of_nonneg (gain_pos hd g a θ N n).le]
  exact gain_ratio_zero hd hg a hθ N

theorem m_le_B (N n : ℕ) : m N n ≤ B N n := by
  rcases le_total (m N n) 1 with h | h
  · exact h.trans (B_ge_one N n)
  have h2 : 1 ≤ m N n ^ 2 := one_le_pow₀ h
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left h2 (m_nonneg N n)])
    (Real.add_one_le_exp (m N n ^ 3))

/-- Summability of `m^k B^a L^θ` for any real `a`, `k ≥ 0`, and `θ > 0`. -/
private theorem polynomial_gain_summable (hd : 0 < d) (hg : 0 < g) (a : ℝ)
    {θ k : ℝ} (hθ : 0 < θ) (hk : 0 ≤ k) (N : ℕ) :
    Summable (fun n => m N n ^ k * gain d g a θ N n) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg
    (Real.rpow_nonneg (m_nonneg N n) _) (gain_pos hd g a θ N n).le)
    (fun n => ?_) (gain_summable hd hg (k + a) hθ N)
  have hb := Real.rpow_le_rpow (m_nonneg N n) (m_le_B N n) hk
  rw [gain, gain, Real.rpow_add (B_pos N n), mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (gain_pos hd g a θ N n).le

theorem θ_velocity {q : ℝ} (h2 : 2 ≤ q) (h3 : q < 3) : 0 < 3 / q - 1 := by
  rw [sub_pos, lt_div_iff₀ (by linarith : 0 < q)]
  linarith

theorem θ_gradient {p : ℝ} (h1 : 1 ≤ p) (h3 : p < 3 / 2) : 0 < 3 / p - 2 := by
  rw [sub_pos, lt_div_iff₀ (by linarith : 0 < p)]
  linarith

theorem velocity_summable (hd : 0 < d) (hg : 0 < g) (N : ℕ) {q : ℝ}
    (h2 : 2 ≤ q) (h3 : q < 3) :
    Summable (fun n => B N n ^ (2 - 3 / q) * L d g N n ^ (3 / q - 1)) :=
  gain_summable hd hg _ (θ_velocity h2 h3) N

theorem gradient_summable (hd : 0 < d) (hg : 0 < g) (N : ℕ) {k p : ℝ}
    (hk : 0 ≤ k) (h1 : 1 ≤ p) (h3 : p < 3 / 2) :
    Summable (fun n => m N n ^ k * (B N n * L d g N n ^ (3 / p - 2))) := by
  simpa only [gain, Real.rpow_one] using
    polynomial_gain_summable hd hg 1 (θ_gradient h1 h3) hk N

end CriticalNS.Scale

namespace CriticalNS.Pulse

/-!
## Grid

Grid selection in rescaled time `s`, where at most two adjacent temporal windows overlap at any instant.
-/

open scoped ContDiff

@[expose] def adjacent (s : ℝ) : Finset ℤ := {⌊s⌋, ⌊s⌋ + 1}

theorem adjacent_card (s : ℝ) : (adjacent s).card = 2 :=
  Finset.card_pair (by omega)

theorem mem_adjacent {s : ℝ} {j : ℤ} (h : |s - j| < 1) : j ∈ adjacent s := by
  have hl := (abs_lt.mp h).1
  have hu := (abs_lt.mp h).2
  have h1 : j - 1 ≤ ⌊s⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have h2 : ⌊s⌋ < j + 1 := Int.floor_lt.mpr (by push_cast; linarith)
  simp only [adjacent, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem same_cell {s : ℝ} {i j : ℤ} (hi : |s - i| ≤ 2/3) (hj : |s - j| ≤ 1/4) :
    i = j := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hi
  obtain ⟨h₃,h₄⟩ := abs_le.mp hj
  have ha : (i:ℝ) < ((j+1:ℤ):ℝ) := by push_cast; linarith
  have hb : (j:ℝ) < ((i+1:ℤ):ℝ) := by push_cast; linarith
  have ha' := Int.cast_lt.mp ha
  have hb' := Int.cast_lt.mp hb
  omega

theorem two_windows {s : ℝ} (J : Finset ℤ) :
    (J.filter (fun j : ℤ => |s - (j:ℝ)| ≤ 2/3)).card ≤ 2 := by
  refine le_trans (Finset.card_le_card ?_) (adjacent_card s).le
  intro j hj
  exact mem_adjacent (by linarith [(Finset.mem_filter.mp hj).2])

private theorem shift_pair (g : ℝ → ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → g t + g (t-1) = 1) (s : ℝ) :
    ∑ j ∈ adjacent s, g (s - j) = 1 := by
  rw [adjacent, Finset.sum_pair (by omega)]
  push_cast
  rw [← sub_sub]
  exact h _ (sub_nonneg.mpr (Int.floor_le _)) (by linarith [Int.lt_floor_add_one s])

theorem shift_partition (g : ℝ → ℝ) (hz : ∀ t : ℝ, 1 ≤ |t| → g t = 0)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → g t + g (t-1) = 1) (s : ℝ) :
    ∑' j : ℤ, g (s - j) = 1 := by
  rw [tsum_eq_sum (s := adjacent s) (fun j hj => hz _ (le_of_not_gt
    (fun h' => hj (mem_adjacent h'))))]
  exact shift_pair g h s

theorem shift_finite (g : ℝ → ℝ) (hz : ∀ t : ℝ, 1 ≤ |t| → g t = 0)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → g t + g (t-1) = 1)
    {s : ℝ} {J : Finset ℤ} (hj : adjacent s ⊆ J) :
    ∑ j ∈ J, g (s - j) = 1 := by
  rw [← Finset.sum_subset hj (fun j _ h' => hz _ (le_of_not_gt (fun hl =>
    h' (mem_adjacent hl))))]
  exact shift_pair g h s

theorem adjacent_lower {ψ : ℝ → ℝ} (hn : ∀ t, 0 ≤ ψ t)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ψ t^2 + ψ (t-1)^2 = 1) (s : ℝ) :
    ∃ j ∈ adjacent s, 1/2 ≤ ψ (s-j) := by
  have hp := shift_pair (fun t => ψ t^2) h s
  rw [adjacent, Finset.sum_pair (by omega)] at hp
  by_contra! hbad
  have ha := hbad ⌊s⌋ (by simp [adjacent])
  have hb := hbad (⌊s⌋ + 1) (by simp [adjacent])
  nlinarith [hn (s-⌊s⌋), hn (s-((⌊s⌋+1:ℤ):ℝ))]

/-! Integer temporal grid covering the padded support of half-length ratio `S`. -/
@[expose] def grid (S : ℝ) : Finset ℤ := Finset.Icc (-⌈S⌉ - 2) (⌈S⌉ + 2)

theorem grid_card {S : ℝ} (hS : 0 ≤ S) : ((grid S).card : ℝ) ≤ 2*S+7 := by
  have hc := Int.ceil_nonneg hS
  have he : ((grid S).card : ℤ) = ⌈S⌉ + 2 + 1 - (-⌈S⌉ - 2) :=
    Int.card_Icc_of_le _ _ (by omega)
  have hr := congrArg (Int.cast (R := ℝ)) he
  push_cast at hr
  linarith [Int.ceil_lt_add_one S]

theorem grid_buffer {s S : ℝ} {j : ℤ} (hs : |s| ≤ S) (hj : |s-j| ≤ 2) :
    j ∈ grid S := by
  have hr := hs.trans (Int.le_ceil S)
  rw [grid, Finset.mem_Icc, ← Int.cast_le (R := ℝ), ← Int.cast_le (R := ℝ)]
  push_cast
  constructor <;> linarith [abs_le.mp hr, abs_le.mp hj]

theorem adjacent_grid {s S : ℝ} (hs : |s| ≤ S) : adjacent s ⊆ grid S := by
  intro j hj
  simp only [adjacent, Finset.mem_insert, Finset.mem_singleton] at hj
  apply grid_buffer hs
  rcases hj with rfl | rfl <;> push_cast <;>
    exact abs_le.mpr (by constructor <;> linarith [Int.floor_le s, Int.lt_floor_add_one s])

theorem grid_covers {t T τ : ℝ} (hτ : 0 < τ) (ht : |t| ≤ T) :
    adjacent (t/τ) ⊆ grid (T/τ) := by
  apply adjacent_grid
  rw [abs_div, abs_of_pos hτ]
  exact div_le_div_of_nonneg_right ht hτ.le

end CriticalNS.Pulse

namespace CriticalNS

/-!
## Space Time

Passage from slice-wise `L²` convergence and an integrable energy bound to spacetime `L²` convergence.
-/

open scoped ENNReal

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → Vec}

theorem integral_sq_eq_norm_sq (h : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖h.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private theorem integral_sub_sq_eq_dist_sq (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x - g x‖ ^ 2 ∂μ) = dist (hf.toLp f) (hg.toLp g) ^ 2 := by
  rw [dist_eq_norm, ← hf.toLp_sub hg]
  exact integral_sq_eq_norm_sq (hf.sub hg)

private theorem StrongLimit.integral_sq {v : ℕ → X → Vec} (h : StrongLimit μ 2 v f) :
    Tendsto (fun n => ∫ x, ‖v n x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  simp_rw [fun n => integral_sq_eq_norm_sq (h.1 n), integral_sq_eq_norm_sq h.2.1]
  exact h.tendsto.norm.pow 2

private theorem StrongLimit.integral_sub_sq {v : ℕ → X → Vec} (h : StrongLimit μ 2 v f) :
    Tendsto (fun n => ∫ x, ‖v n x - f x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  simp_rw [fun n => integral_sub_sq_eq_dist_sq (h.1 n) h.2.1]
  simpa using (tendsto_iff_dist_tendsto_zero.mp h.tendsto).pow 2

private theorem strongLimit_of_integral_sub_sq {v : ℕ → X → Vec} (hv : ∀ n, MemLp (v n) 2 μ)
    (hf : MemLp f 2 μ)
    (h : Tendsto (fun n => ∫ x, ‖v n x - f x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    StrongLimit μ 2 v f := by
  simp_rw [fun n => integral_sub_sq_eq_dist_sq (hv n) hf] at h
  have ht : Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 (hf.toLp f)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using h.sqrt
  refine ⟨hv, hf, ?_⟩
  simpa only [Lp.edist_toLp_toLp] using tendsto_iff_edist_tendsto_0.mp ht

private theorem integral_sub_sq_le {a : ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h1 : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ a) (h2 : (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ a) :
    (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ 4 * a := by
  rw [integral_sq_eq_norm_sq hf] at h1
  rw [integral_sq_eq_norm_sq hg] at h2
  rw [integral_sub_sq_eq_dist_sq hf hg]
  refine (pow_le_pow_left₀ dist_nonneg (dist_le_norm_add_norm _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖hf.toLp f‖ - ‖hg.toLp g‖)]

end

variable {v : ℕ → Velocity} {u : Velocity} {E : ℝ → ℝ}

theorem LipEnergy.integrable (h : LipEnergy E) : Integrable E := by
  obtain ⟨_, hc, ⟨_, hL⟩⟩ := h
  exact hL.continuous.integrable_of_hasCompactSupport hc

private theorem memLp_spaceTime (hE : Integrable E)
    (hm : AEStronglyMeasurable (Function.uncurry u) (volume.prod dx))
    (h2 : ∀ t, MemLp (u t) 2 dx) (he : ∀ t, energy u t ≤ E t) :
    MemLp (Function.uncurry u) 2 (volume.prod dx) := by
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hms : AEStronglyMeasurable (fun z => ‖Function.uncurry u z‖ ^ 2) (volume.prod dx) :=
    hm.norm.pow 2
  apply (integrable_prod_iff hms).mpr
  refine ⟨ae_of_all _ fun t => (memLp_two_iff_integrable_sq_norm
    (h2 t).aestronglyMeasurable).mp (h2 t), ?_⟩
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  refine hE.mono' (hm.norm.pow 2).integral_prod_right' (ae_of_all _ fun t => ?_)
  change ‖energy u t‖ ≤ E t
  rw [Real.norm_of_nonneg (energy_nonneg u t)]
  exact he t

/-! Dominated spacetime `L²` convergence using an energy-only majorant, independent of time-varying spatial supports. -/
private theorem strongLimit_spaceTime (hE : Integrable E)
    (hm : ∀ n, Measurable (Function.uncurry (v n)))
    (hu : Measurable (Function.uncurry u))
    (h : ∀ t, StrongLimit dx 2 (fun n => v n t) (u t))
    (he : ∀ n t, energy (v n) t ≤ E t) :
    StrongLimit (timeSpace univ) 2 (fun n => Function.uncurry (v n)) (Function.uncurry u) := by
  rw [timeSpace, Measure.restrict_univ]
  have he' (t : ℝ) : energy u t ≤ E t :=
    le_of_tendsto (h t).integral_sq (Eventually.of_forall fun n => he n t)
  have hv (n : ℕ) := memLp_spaceTime hE (hm n).aestronglyMeasurable
    (fun t => (h t).1 n) (he n)
  have hmem := memLp_spaceTime hE hu.aestronglyMeasurable (fun t => (h t).2.1) he'
  have hi (n : ℕ) : Integrable (fun z : ℝ × Torus => ‖v n z.1 z.2 - u z.1 z.2‖ ^ 2)
      (volume.prod dx) :=
    (memLp_two_iff_integrable_sq_norm ((hv n).sub hmem).aestronglyMeasurable).mp ((hv n).sub hmem)
  refine strongLimit_of_integral_sub_sq hv hmem ?_
  have ht := tendsto_integral_of_dominated_convergence
    (F := fun n t => ∫ x, ‖v n t x - u t x‖ ^ 2 ∂dx) (f := fun _ => (0 : ℝ))
    (fun t => 4 * E t) (fun n => (hi n).aestronglyMeasurable.integral_prod_right')
    (hE.const_mul 4) (fun n => ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact integral_sub_sq_le ((h t).1 n) (h t).2.1 (he n t) (he' t))
    (ae_of_all _ fun t => (h t).integral_sub_sq)
  rw [integral_zero] at ht
  exact ht.congr' (Eventually.of_forall fun n => (integral_prod _ (hi n)).symm)

end CriticalNS

namespace CriticalNS.Scale

/-!
## Budget

Uniform parameter absorption and inductive closure for (4.21)–(4.22).
-/

variable {d g h a b C k x : ℝ} {N n : ℕ}

/-! Normalized absorption lemma for a pair of exponentially decaying error terms. -/
private theorem absorb_pair (hx : 1 ≤ x) (ha : 3 * x ≤ a) (hb : 3 * x ≤ b)
    (hc : C ≤ Real.exp x / 2) :
    C * (Real.exp (-a) + Real.exp (-b)) ≤ Real.exp (-(x + 1)) := by
  have aux (y : ℝ) (hy : 3 * x ≤ y) : C * Real.exp (-y) ≤ Real.exp (-(x + 1)) / 2 := by
    calc
      _ ≤ Real.exp x / 2 * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
      _ = Real.exp (x - y) / 2 := by rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  rw [mul_add]
  linarith [aux a ha, aux b hb]

private theorem polynomial_small (C k : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ k ≤ Real.exp x / 2 := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_exp_div_rpow_atTop k).eventually (eventually_ge_atTop (2 * C))] with x hx hs
  have := (le_div_iff₀ (Real.rpow_pos_of_pos hx k)).mp hs
  linarith

/-- Lifts an eventual real-parameter predicate to hold uniformly across all stages `n` for sufficiently large base threshold `N`. -/
theorem eventually_m {Q : ℝ → Prop} (hq : ∀ᶠ x : ℝ in atTop, Q x) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, Q (m N n) := by
  obtain ⟨M, hm⟩ := eventually_atTop.1 hq
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop M)]
    with N hN
  intro n
  exact hm _ (le_trans hN (le_add_of_nonneg_right (Nat.cast_nonneg n)))

private theorem absorb_eventually (hb : 0 < b) (C k : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      C * x ^ k * (Real.exp (-(step x)) + Real.exp (-(b * x ^ 3))) ≤ Real.exp (-(x + 1)) := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (3 / b), polynomial_small C k]
    with x hx hx' hc
  refine absorb_pair hx ?_ ?_ hc
  · unfold step
    nlinarith
  · have h1 := (div_le_iff₀ hb).mp hx'
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg x)]

theorem absorb_ratios (hgh : g < h) (C k : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      C * m N n ^ k * (B N n / B N (n + 1) + B N n ^ (-h + g)) ≤ ρ N (n + 1) := by
  filter_upwards [eventually_m (absorb_eventually (sub_pos.mpr hgh) C k)] with N hN
  intro n
  rw [← inv_div, B_ratio, ← Real.exp_neg, ρ, m_succ, B, ← Real.exp_mul,
    show m N n ^ 3 * (-h + g) = -((h - g) * m N n ^ 3) by ring]
  exact hN n

theorem absorb_laplacian (hC : 0 ≤ C)
    (hb : C * (B N n / B N (n + 1) + B N n ^ (-h + g)) ≤ ρ N (n + 1)) :
    C * B N n ≤ B N (n + 1) := by
  apply (div_le_one (B_pos N (n + 1))).mp
  have hl := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Real.rpow_pos_of_pos (B_pos N n) (-h + g)).le :
      B N n / B N (n + 1) ≤ _) hC
  rw [← mul_div_assoc] at hl
  simpa using hl.trans (hb.trans (ρ_le_one N (n + 1)))

theorem next_residual {F S : ℝ} (hd : 0 < d)
    (hf : F ≤ C * B N n) (hs : S ≤ C * δ d g N n * B N n ^ (-h))
    (hb : C * (B N n / B N (n + 1) + B N n ^ (-h + g)) ≤ ρ N (n + 1)) :
    F / B N (n + 1) + S / δ d g N (n + 1) ≤ ρ N (n + 1) := by
  refine le_trans (add_le_add (div_le_div_of_nonneg_right hf (B_pos N (n + 1)).le)
    (div_le_div_of_nonneg_right hs (δ_pos hd g N (n + 1)).le)) ?_
  rw [mul_add, ← mul_div_assoc] at hb
  have he : C * δ d g N n * B N n ^ (-h) / δ d g N (n + 1) = C * B N n ^ (-h + g) := by
    have hp := δ_pos hd g N n
    have hbp := Real.rpow_pos_of_pos (B_pos N n) (-g)
    rw [δ_succ, show -h + g = -h - -g by ring, Real.rpow_sub (B_pos N n)]
    field_simp
  rwa [he]

end CriticalNS.Scale

namespace CriticalNS

/-!
## Closure

Shared stage-limit construction for Sections 4.3 and 5.3.
-/

open scoped ENNReal

variable {w : ℕ → Velocity} {δ B L : ℕ → ℝ} {E : ℝ → ℝ} {C : ℝ}

private theorem measurable_approx (h : ∀ n, Measurable (Function.uncurry (w n))) (n : ℕ) :
    Measurable (Function.uncurry (approx w n)) := by
  induction n with
  | zero => rw [approx_zero]; exact measurable_const
  | succ n ih => rw [approx_succ]; exact ih.add (h n)

private theorem summable_ratio_zero (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hr : Tendsto (fun n => δ (n + 1) / δ n) atTop (𝓝 0)) : Summable δ := by
  apply summable_of_ratio_norm_eventually_le (r := (1 : ℝ) / 2) (by norm_num)
  filter_upwards [hδ, (tendsto_add_atTop_nat 1).eventually hδ,
    hr.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn hn' h
  rw [Real.norm_of_nonneg hn.le, Real.norm_of_nonneg hn'.le]
  exact ((div_lt_iff₀ hn).mp h).le

private theorem tendsto_zero_of_small {f : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |f n| ≤ C * δ n) : Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) h
    (by simpa using hd.const_mul C)

private theorem energy_of_gap {v : ℕ → Velocity} {u : Velocity}
    (h : ∀ t, StrongLimit dx 2 (fun n => v n t) (u t))
    (hd : Tendsto δ atTop (𝓝 0))
    (hg : ∀ n t, 0 ≤ E t - energy (v n) t ∧ E t - energy (v n) t ≤ C * δ n) :
    ∀ t, energy u t = E t := by
  intro t
  have h0 : Tendsto (fun n => E t - energy (v n) t) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hg n t).1) (fun n => (hg n t).2)
      (by simpa using hd.const_mul C)
  exact (sub_eq_zero.mp (tendsto_nhds_unique
    (tendsto_const_nhds.sub (h t).integral_sq) h0)).symm

theorem SummableIn.strong_two (h : SummableIn 2 w) (t : ℝ) :
    StrongLimit dx 2 (fun n => approx w n t) (limitField w t) := by
  simpa only [ENNReal.ofReal_ofNat] using (h.limit (by norm_num)).2 t

theorem approx_dist (h : SummableIn 2 w) (n : ℕ) (t : ℝ) :
    dist (((h.strong_two t).1 n).toLp (approx w n t))
      (((h.strong_two t).1 (n + 1)).toLp (approx w (n + 1) t)) =
      (eLpNorm (w n t) 2 dx).toReal := by
  have hw : MemLp (w n t) 2 dx := by simpa only [ENNReal.ofReal_ofNat] using (h.1 n).memLp t
  have he := (h.strong_two t).1 n
  have hs := ((h.strong_two t).1 (n + 1)).toLp_congr (he.add hw)
    (Eventually.of_forall fun x => by simp only [approx_succ, Pi.add_apply])
  rw [hs, he.toLp_add hw, dist_eq_norm, sub_add_cancel_left, norm_neg, Lp.norm_toLp]

theorem SummableIn.relative_tail (h : SummableIn 2 w)
    (hC : 0 ≤ C) (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hr : Tendsto (fun n => δ (n + 1) / δ n) atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, ∀ t, (eLpNorm (w n t) 2 dx).toReal ≤ C * Real.sqrt (δ n))
    (t : ℝ) :
    Tendsto (fun n => sqError (limitField w t) (approx w (n + 1) t) / δ n) atTop (𝓝 0) := by
  have ht := h.strong_two t
  apply relative_L2_tail ht.2.1 ht.1 hC ht.tendsto hδ hr
  filter_upwards [hi] with n hn
  rw [approx_dist h n t]
  exact hn t

private theorem SummableIn.continuousW1p {p : ℝ} {dw : Axis → ℕ → Velocity}
    (hv : SummableIn p w) (hp : 1 ≤ p) (hd : ∀ i, SummableIn p (dw i))
    (hw : ∀ i n t, WeakPartial i (approx w n t) (approx (dw i) n t)) :
    ContinuousW1p p (limitField w) := by
  refine ⟨(hv.limit hp).1, fun i => ⟨limitField (dw i), ((hd i).limit hp).1, fun t => ?_⟩⟩
  exact ((hv.limit hp).2 t).weakPartial (((hd i).limit hp).2 t)
    (by simpa using ENNReal.ofReal_le_ofReal hp) i (fun n => hw i n t)

theorem SummableIn.solves (h : SummableIn 2 w) (hE : Integrable E)
    (hm : ∀ n, Measurable (Function.uncurry (w n)))
    (he : ∀ n t, energy (approx w n) t ≤ E t)
    (hd : ∀ n, ∀ ψ : ℝ → Torus → ℝ, Test univ ψ →
      (∫ z, divPair (approx w n) ψ z ∂timeSpace univ) = 0)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hr : ∀ φ : Velocity, Test univ φ → SolenoidalTest φ → ∃ D : ℝ,
      ∀ᶠ n in atTop, |∫ z, momentumPair (approx w n) φ z ∂timeSpace univ| ≤ D * δ n) :
    SolvesOn univ (limitField w) := by
  have ht := strongLimit_spaceTime hE (measurable_approx hm) (measurable_limitField hm)
    h.strong_two he
  apply solvesOn_of_strongLimit ht
  · intro ψ hψ
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hd n ψ hψ).symm)
  · intro φ hφ hs
    obtain ⟨_, hD⟩ := hr φ hφ hs
    exact tendsto_zero_of_small hδ hD

theorem SummableIn.localized (h : SummableIn 2 w)
    {x₀ : Torus} {c : ℝ} (hc : 0 < c) (hE : ∀ t, 0 ≤ E t)
    (he : ∀ t, energy (limitField w) t = E t)
    (hs : ∀ t, 0 < E t → ∀ᶠ n in atTop,
      CurlOff {x | flatDist x x₀ ≤ 3 / 4 * (c * Real.sqrt (E t))} (approx w n t)) :
    ∀ t, curlSupport (limitField w t) ⊆ closure {x | flatDist x x₀ < c * Real.sqrt (E t)} := by
  intro t
  rcases (hE t).eq_or_lt with h0 | ht
  · have hr := (energy_eq_zero_iff (u := limitField w) (t := t)
      (h.strong_two t).2.1).mp ((he t).trans h0.symm)
    rw [curlSupport_empty_of_rest hr]
    exact empty_subset _
  · exact (h.strong_two t).localized (by norm_num) (mul_pos hc (Real.sqrt_pos.mpr ht)) (hs t ht)

/-! Fixed-time geometric peak condition with no time-measurability requirement on the peak sets or starting stage. -/
@[expose] def HasPeaks (B L : ℕ → ℝ) (w : ℕ → Velocity) (t : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n in atTop, ∃ A : Set Torus,
    b * (L n / B n) ^ 3 ≤ dx.real A ∧
    ∀ x ∈ A, 3 * (a * B n ^ 2 / L n) ≤ ‖approx w (n + 1) t x‖

theorem SummableIn.rough (h : SummableIn 2 w)
    (hB : Tendsto B atTop atTop) (hL : ∀ᶠ n in atTop, 0 < L n)
    (hr : Tendsto (fun n => B (n + 1) * L (n + 1) / (B n * L n)) atTop (𝓝 0))
    (hC : 0 ≤ C)
    (hi : ∀ᶠ n in atTop, ∀ t, (eLpNorm (w n t) 2 dx).toReal ≤ C * Real.sqrt (B n * L n))
    {t : ℝ} (hp : HasPeaks B L w t) : ¬ WeakThree (limitField w t) := by
  obtain ⟨a, b, ha, hb, hpeak⟩ := hp
  have hd : ∀ᶠ n in atTop, 0 < B n * L n := by
    filter_upwards [hB.eventually (eventually_gt_atTop 0), hL] with n hn hLn
    exact mul_pos hn hLn
  have ht := h.relative_tail (δ := fun n => B n * L n) hC hd hr hi t
  have hf := h.strong_two t
  exact (cubic_diverges_of_peaks (v := fun n => approx w (n + 1) t) ha hb hB hL
    (Eventually.of_forall fun n => hf.2.1.sub (hf.1 (n + 1))) hpeak ht).2

/-- Abstract limit theorem for the localized construction from stage increments, weak-solution bounds, and peak sets. -/
theorem localized_of_increments {dw : Axis → ℕ → Velocity} {x₀ : Torus} {c G : ℝ}
    (hE : LipEnergy E) (hc : 0 < c)
    (hB : Tendsto B atTop atTop) (hL : ∀ᶠ n in atTop, 0 < L n)
    (hr : Tendsto (fun n => B (n + 1) * L (n + 1) / (B n * L n)) atTop (𝓝 0))
    (hm : ∀ n, Measurable (Function.uncurry (w n)))
    (hq : ∀ q : ℝ, 2 ≤ q → q < 3 → SummableIn q w)
    (hdw : ∀ p : ℝ, 1 ≤ p → p < 3 / 2 → ∀ i, SummableIn p (dw i))
    (hw : ∀ i n t, WeakPartial i (approx w n t) (approx (dw i) n t))
    (hC : 0 ≤ C)
    (hi : ∀ᶠ n in atTop, ∀ t, (eLpNorm (w n t) 2 dx).toReal ≤ C * Real.sqrt (B n * L n))
    (hg : ∀ n t, 0 ≤ E t - energy (approx w n) t ∧
      E t - energy (approx w n) t ≤ G * (B n * L n))
    (hmean : ∀ n, MeanZero (approx w n))
    (hd : ∀ n, ∀ ψ : ℝ → Torus → ℝ, Test univ ψ →
      (∫ z, divPair (approx w n) ψ z ∂timeSpace univ) = 0)
    (hres : ∀ φ : Velocity, Test univ φ → SolenoidalTest φ → ∃ D : ℝ,
      ∀ᶠ n in atTop, |∫ z, momentumPair (approx w n) φ z ∂timeSpace univ| ≤ D * (B n * L n))
    (hpeak : ∀ t, 0 < E t → HasPeaks B L w t)
    (hs : ∀ t, 0 < E t → ∀ᶠ n in atTop,
      CurlOff {x | flatDist x x₀ ≤ 3 / 4 * (c * Real.sqrt (E t))} (approx w n t)) :
    Profile E (limitField w) ∧
      ∀ t, curlSupport (limitField w t) ⊆ closure {x | flatDist x x₀ < c * Real.sqrt (E t)} := by
  have hδ : ∀ᶠ n in atTop, 0 < B n * L n := by
    filter_upwards [hB.eventually (eventually_gt_atTop 0), hL] with n hb hl
    exact mul_pos hb hl
  have h0 := (summable_ratio_zero (δ := fun n => B n * L n) hδ hr).tendsto_atTop_zero
  have h2 := hq 2 le_rfl (by norm_num)
  have he := energy_of_gap (v := approx w) h2.strong_two h0 hg
  refine ⟨⟨h2.solves hE.integrable hm (fun n t => sub_nonneg.mp (hg n t).1) hd h0 hres,
    fun t => (h2.strong_two t).mean (by norm_num) (fun n => hmean n t), he,
    timeSupport_of_energy (fun t => (h2.strong_two t).2.1) he, ?_, ?_,
    fun t ht => h2.rough hB hL hr hC hi (hpeak t ht)⟩, h2.localized hc hE.nonneg he hs⟩
  · intro q h1 h3
    rcases le_total q 2 with h | h
    · exact ((h2.mono h).limit h1).1
    · exact ((hq q h h3).limit h1).1
  · intro p h1 hp
    exact (h2.mono (show p ≤ 2 by linarith)).continuousW1p h1 (hdw p h1 hp) hw

end CriticalNS

namespace CriticalNS.Scale

/-!
## Units

Rescaled velocity, time variable, and physical box scale, normalizing the energy variation rate per grid cell.
-/

@[expose] def U (b l : ℝ) : ℝ := √b / l
@[expose] def timeUnit (b l : ℝ) : ℝ := l / U b l
@[expose] def τ (b : ℝ) : ℝ := (b * √b)⁻¹
@[expose] def spacing (b a : ℝ) : ℝ := a^2 / b^4
@[expose] def η (b g : ℝ) : ℝ := b ^ (-g)
@[expose] def energyAt (E : ℝ → ℝ) (b a s : ℝ) : ℝ := E (spacing b a * s) / a

variable {d g b l a : ℝ} {N n : ℕ}

theorem U_pos (hb : 0 < b) (hl : 0 < l) : 0 < U b l := by unfold U; positivity
theorem timeUnit_pos (hb : 0 < b) (hl : 0 < l) : 0 < timeUnit b l :=
  div_pos hl (U_pos hb hl)
theorem τ_pos (hb : 0 < b) : 0 < τ b := by unfold τ; positivity
theorem spacing_pos (hb : 0 < b) (ha : 0 < a) : 0 < spacing b a := by unfold spacing; positivity
theorem η_pos (hb : 0 < b) (g : ℝ) : 0 < η b g := Real.rpow_pos_of_pos hb _

theorem U_energy (hb : 0 < b) (hl : 0 < l) :
    U b l ^ 2 * l^3 = b*l := by
  rw [U, div_pow, Real.sq_sqrt hb.le]
  field_simp

theorem U_peak (hb : 0 < b) (l : ℝ) : U b l * (τ b)⁻¹ = b^2/l := by
  rw [U, τ, inv_inv, div_mul_eq_mul_div, ← mul_assoc, mul_comm (√b) b, mul_assoc,
    Real.mul_self_sqrt hb.le, sq]

theorem τ_rpow (hb : 0 < b) : τ b = b ^ (-timeStepExp) := by
  rw [τ, timeStepExp, Real.rpow_neg hb.le, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hb,
    Real.rpow_one, Real.sqrt_eq_rpow]

theorem τ_sq (hb : 0 < b) : b⁻¹ ^ 3 = τ b ^ 2 := by
  rw [τ, inv_pow, inv_pow, mul_pow, Real.sq_sqrt hb.le]
  ring

theorem time_viscosity (hb : 0 < b) (hl : 0 < l) :
    timeUnit b l / l^2 = b ^ (-(1/2:ℝ)) := by
  rw [timeUnit, U, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow]
  field_simp

theorem time_spacing (hb : 0 < b) (hl : 0 < l) :
    τ b * timeUnit b l = spacing b (b*l) := by
  rw [τ, timeUnit, U, spacing]
  have hs := Real.sqrt_pos.mpr hb
  field_simp
  rw [Real.sq_sqrt hb.le]

theorem scaled_lipschitz {E : ℝ → ℝ} {K : ℝ≥0} (he : LipschitzWith K E)
    (hb : 0 < b) (ha : 0 < a) (s t : ℝ) :
    |energyAt E b a s - energyAt E b a t| ≤ K * a / b^4 * |s-t| := by
  have h := he.dist_le_mul (spacing b a*s) (spacing b a*t)
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (spacing_pos hb ha)] at h
  rw [energyAt, energyAt, ← sub_div, abs_div, abs_of_pos ha]
  refine (div_le_div_of_nonneg_right h ha.le).trans (le_of_eq ?_)
  rw [spacing]
  field_simp

theorem η_le_one (hb : 1 ≤ b) (hg : 0 ≤ g) : η b g ≤ 1 :=
  (Real.rpow_le_rpow_of_exponent_le hb (neg_nonpos.mpr hg)).trans (Real.rpow_zero b).le

theorem δ_le_start (hd : 0 < d) (hg : 0 ≤ g) (N n : ℕ) : δ d g N n ≤ d := by
  induction n with
  | zero => exact (δ_zero d g N).le
  | succ n ih =>
    rw [δ_succ]
    exact (mul_le_of_le_one_right (δ_pos hd g N n).le (η_le_one (B_ge_one N n) hg)).trans ih

theorem η_tendsto (hg : 0 < g) (N : ℕ) : Tendsto (fun n => η (B N n) g) atTop (𝓝 0) := by
  simp_rw [η, B, ← Real.exp_mul, mul_neg, mul_comm _ g]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop hg ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (m_tendsto N)))

theorem δ_tendsto (hd : 0 < d) (hg : 0 < g) (N : ℕ) :
    Tendsto (δ d g N) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => δ d g N (n+1)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (δ_pos hd _ _ _).le) (fun n => ?_)
      (show Tendsto (fun n => d * η (B N n) g) atTop (𝓝 0) by
        simpa using (η_tendsto hg N).const_mul d)
    rw [δ_succ]
    exact mul_le_mul_of_nonneg_right (δ_le_start hd hg.le N n) (η_pos (B_pos N n) g).le
  exact (tendsto_add_atTop_iff_nat 1).mp ht

theorem eventually_B {Q : ℝ → Prop} (h : ∀ᶠ b in atTop, Q b) :
    ∀ᶠ N in atTop, ∀ n : ℕ, Q (B N n) :=
  eventually_m ((Real.tendsto_exp_atTop.comp (tendsto_pow_atTop (by decide : 3 ≠ 0))).eventually h)

theorem eventually_η_small (hg : 0 < g) :
    ∀ᶠ N in atTop, ∀ n : ℕ, η (B N n) g ≤ 1/16 := by
  have h : Tendsto (fun b : ℝ => η b g) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hg
  exact eventually_B (h.eventually_le_const (by norm_num : (0:ℝ) < 1/16))

theorem scaled_rate {K : ℝ} (hK : 0 ≤ K) (hb : 1 ≤ b)
    (ha : a ≤ d) (hbig : K * d ≤ b^3) (hg : g ≤ 2) :
    K * a / b^4 ≤ √(η b g) := by
  have hbp : 0 < b := by linarith
  have h₁ := (mul_le_mul_of_nonneg_left ha hK).trans hbig
  refine (div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ b^4)).trans ?_
  rw [show b^3 / b^4 = b⁻¹ by field_simp, ← Real.rpow_neg_one, η, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hbp.le]
  exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)

theorem eventually_scaled_lip {E : ℝ → ℝ} {K : ℝ≥0} (he : LipschitzWith K E)
    (hd : 0 < d) (hg : 0 ≤ g) (hg' : g ≤ 2) :
    ∀ᶠ N in atTop, ∀ (n : ℕ) (s t : ℝ),
      |energyAt E (B N n) (δ d g N n) s - energyAt E (B N n) (δ d g N n) t| ≤
        √(η (B N n) g) * |s-t| := by
  have hB : ∀ᶠ b : ℝ in atTop, K * d ≤ b^3 :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_B hB] with N hN
  intro n s t
  exact (scaled_lipschitz he (B_pos N n) (δ_pos hd g N n) s t).trans
    (mul_le_mul_of_nonneg_right
      (scaled_rate K.coe_nonneg (B_ge_one N n) (δ_le_start hd hg N n) (hN n) hg') (abs_nonneg _))

theorem eventually_spacing_small (hd : 0 < d) (hg : 0 ≤ g) :
    ∀ᶠ N in atTop, ∀ n : ℕ, spacing (B N n) (δ d g N n) ≤ 1 := by
  have hB : ∀ᶠ b : ℝ in atTop, d^2 ≤ b^4 :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_B hB] with N hN
  intro n
  have hb := B_pos N n
  rw [spacing, div_le_iff₀ (by positivity), one_mul]
  exact (pow_le_pow_left₀ (δ_pos hd g N n).le (δ_le_start hd hg N n) 2).trans (hN n)

theorem P_bound {x : ℝ} (hx : 1 ≤ x) : P x ≤ x^4 := by
  unfold P
  have h : 0 ≤ x * (x-1)/2 := by
    have h₁ : 0 ≤ x-1 := by linarith
    have h₂ : 0 ≤ x := by linarith
    positivity
  exact (pow_le_pow_left₀ h (show x * (x - 1) / 2 ≤ x^2 by nlinarith) 2).trans
    (le_of_eq (by ring))

theorem log_spacing (hd : 0 < d) (g : ℝ) (N n : ℕ) :
    Real.log (spacing (B N n) (δ d g N n)) =
      2 * Real.log d - 2*g*(P (m N n)-P N) - 4 * m N n ^ 3 := by
  rw [spacing, Real.log_div (pow_pos (δ_pos hd g N n) _).ne'
    (pow_pos (B_pos N n) _).ne', Real.log_pow, Real.log_pow, δ,
    Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp, B, Real.log_exp]
  push_cast
  ring

end CriticalNS.Scale

namespace CriticalNS

/-!
## Interpolation

Continuity and intermediate-exponent strong-norm bounds from endpoint estimates on the stage increments.
-/

open scoped ENNReal

theorem continuousLp_of_joint {u : Velocity} (h : Continuous (Function.uncurry u))
    {p : ℝ} (hp : 1 ≤ p) : ContinuousLp p u := by
  let v : C(ℝ × Torus, Vec) := ⟨_, h⟩
  let P := ENNReal.ofReal p
  have : Fact (1 ≤ P) := ⟨by simpa [P] using ENNReal.ofReal_le_ofReal hp⟩
  have hm (t : ℝ) : MemLp (u t) P dx :=
    (v.curry t).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hm, fun t => ?_⟩
  have hc : Continuous (fun s => (hm s).toLp (u s)) := by
    exact (ContinuousMap.toLp (E := Vec) P dx ℝ).continuous.comp v.curry.continuous
  simpa only [Lp.edist_toLp_toLp] using tendsto_iff_edist_tendsto_0.mp (hc.tendsto t)

private theorem interpolate_powers {C B L p q : ℝ} (a b s : ℝ)
    (hc : 0 < C) (hb : 0 < B) (hl : 0 < L) (hp : 0 < p) (hq : 0 < q) :
    (C * (B ^ a * L ^ (3 / p - s))) ^ (p / q) *
      (C * (B ^ b * L ^ (-s))) ^ (1 - p / q) =
      C * (B ^ (a * (p / q) + b * (1 - p / q)) * L ^ (3 / q - s)) := by
  have he : (3 / p - s) * (p / q) + (-s) * (1 - p / q) = 3 / q - s := by
    field_simp
    ring
  have h₁ : C ^ (p / q) * C ^ (1 - p / q) = C := by
    rw [← Real.rpow_add hc, add_sub_cancel, Real.rpow_one]
  rw [Real.mul_rpow hc.le (by positivity), Real.mul_rpow hc.le (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_add hb, ← he, Real.rpow_add hl]
  simp only [Real.rpow_mul hb.le, Real.rpow_mul hl.le]
  conv => rhs; lhs; rw [← h₁]
  ring

/-! Unified interpolation between an `Lᵖ` endpoint and an `L∞` bound for physical fields, used
with `s = 1` for velocities and `s = 2` for first derivatives. -/
private theorem interpolate_slice {f : Slice} {C B L p q a b s : ℝ}
    (hf : Continuous f) (hc : 0 < C) (hb : 0 < B) (hl : 0 < L)
    (hp : 0 < p) (hpq : p ≤ q)
    (ha : (eLpNorm f (ENNReal.ofReal p) dx).toReal ≤ C * (B ^ a * L ^ (3 / p - s)))
    (hd : ∀ x, ‖f x‖ ≤ C * (B ^ b * L ^ (-s))) :
    (eLpNorm f (ENNReal.ofReal q) dx).toReal ≤
      C * (B ^ (a * (p / q) + b * (1 - p / q)) * L ^ (3 / q - s)) := by
  rw [← interpolate_powers a b s hc hb hl hp (hp.trans_le hpq)]
  have hm (r : ℝ≥0∞) : MemLp f r dx :=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  exact lp_interpolate hp hpq (hm _) (by positivity) (by positivity) ha (ae_of_all dx hd) (hm _)

open Scale

theorem velocity_gain {f : Slice} {C B L q : ℝ}
    (hf : Continuous f) (hc : 0 < C) (hb : 0 < B) (hl : 0 < L) (hq : 2 ≤ q)
    (ha : (eLpNorm f 2 dx).toReal ≤ C * Real.sqrt (B * L))
    (hs : ∀ x, ‖f x‖ ≤ C * (B ^ 2 / L)) :
    (eLpNorm f (ENNReal.ofReal q) dx).toReal ≤
      C * (B ^ (2 - 3 / q) * L ^ (3 / q - 1)) := by
  have he : (1 : ℝ) / 2 * (2 / q) + 2 * (1 - 2 / q) = 2 - 3 / q := by ring
  rw [← he]
  refine interpolate_slice hf hc hb hl (by norm_num) hq ?_ ?_
  · rw [ENNReal.ofReal_ofNat, show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num,
      ← Real.mul_rpow hb.le hl.le, ← Real.sqrt_eq_rpow]
    exact ha
  · simpa only [Real.rpow_ofNat, Real.rpow_neg hl.le, Real.rpow_one, div_eq_mul_inv] using hs

variable {w : ℕ → Velocity} {d g C : ℝ} {N : ℕ}

/-- Summability of velocity increments in `L^q` (`2 ≤ q < 3`) from `L²` and `L∞` endpoint bounds alone. -/
theorem summable_velocity (hd : 0 < d) (hg : 0 < g) (hc : 0 < C)
    (hw : ∀ n, Continuous (Function.uncurry (w n)))
    (ha : ∀ n t, (eLpNorm (w n t) 2 dx).toReal ≤ C * Real.sqrt (δ d g N n))
    (hs : ∀ n t x, ‖w n t x‖ ≤ C * (B N n ^ 2 / L d g N n)) :
    ∀ q : ℝ, 2 ≤ q → q < 3 → SummableIn q w := by
  intro q hq hq'
  refine ⟨fun n => continuousLp_of_joint (hw n) (by linarith), _,
    (velocity_summable hd hg N hq hq').mul_left C, ?_⟩
  intro n t
  have hf : Continuous (w n t) := (hw n).comp (continuous_const.prodMk continuous_id)
  exact velocity_gain hf hc (B_pos _ _) (L_pos hd _ _ _) hq
    (by rw [B_mul_L]; exact ha n t) (hs n t)

end CriticalNS

namespace CriticalNS.Scale

/-!
## Band Depth

Unified selection of minimum wavelength and occupancy across all stages, preserving the exact logarithmic depth window and quartic loss.
-/

section

open CriticalNS.Fourier
variable {N n k : ℕ} {d g q D a : ℝ}

theorem depth_log (hd : 0 < d) (g q : ℝ) (N n : ℕ) :
    Real.log ((1/L d g N n) / η (B N n) q) =
    (1+q)*m N n ^ 3 - Real.log d + g*(P (m N n) - P N) := by
  rw [Real.log_div (one_div_ne_zero (L_pos hd _ _ _).ne') (η_pos (B_pos _ _) _).ne',
    log_domain hd, η, Real.log_rpow (B_pos _ _), B, Real.log_exp]
  ring

@[expose] def depthCost (d g q : ℝ) := 1 + (1+q+|Real.log d|+g)/Real.log 2

theorem depthCost_pos (d : ℝ) (hg : 0 ≤ g) (hq : 0 ≤ q) : 0 < depthCost d g q := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold depthCost
  positivity

theorem depth_le (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q) (hm : 1 ≤ m N n)
    (hlo : η (B N n) q ≤ (1/L d g N n)/2^k) :
    (k : ℝ) + 1 ≤ depthCost d g q * m N n ^ 4 := by
  have ha := η_pos (B_pos N n) q
  have hpow : (2:ℝ)^k ≤ (1/L d g N n) / η (B N n) q :=
    (le_div_iff₀ ha).mpr (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hlo)
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, depth_log hd] at h
  have hp : P (m N n) - P N ≤ m N n ^ 4 :=
    (sub_le_self _ (sq_nonneg _)).trans (P_bound hm)
  have h3 : m N n ^ 3 ≤ m N n ^ 4 := pow_le_pow_right₀ hm (by decide)
  have h1 : (1:ℝ) ≤ m N n ^ 4 := one_le_pow₀ hm
  have hz : -Real.log d ≤ |Real.log d| * m N n ^ 4 :=
    (neg_le_abs _).trans (le_mul_of_one_le_right (abs_nonneg _) h1)
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold depthCost
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  refine (add_le_add ?_ h1).trans_eq (add_comm _ _)
  rw [le_div_iff₀ h2]
  linarith [mul_le_mul_of_nonneg_left hp hg,
    mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1+q)]

theorem polynomial_ρ_small (C : ℝ) (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ r * ρ N n < ε := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero r).const_mul C
  rw [mul_zero] at h
  simpa only [mul_assoc, ρ] using eventually_m (h.eventually_lt_const he)

theorem eventual_depth (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∃ k : ℕ, η (B N n) q ≤ (1/L d g N n)/2^k ∧
      (1/L d g N n)/2^k < 2*η (B N n) q ∧
      (k : ℝ) + 1 ≤ depthCost d g q * m N n ^ 4 := by
  filter_upwards [eventually_m (eventually_ge_atTop (1:ℝ)), eventually_B (eventually_ge_atTop d)]
    with N hm hb
  intro n
  have hl : L d g N n ≤ 1 := (div_le_one (B_pos N n)).mpr ((δ_le_start hd hg N n).trans (hb n))
  have hh := (η_le_one (B_ge_one N n) hq).trans ((one_le_div (L_pos hd g N n)).mpr hl)
  obtain ⟨r, _, k, hk, hk', he⟩ := exists_dyadic_cutoff (η_pos (B_pos N n) q) hh
  have he' : r = (1/L d g N n)/2^k := (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans he)
  subst r
  exact ⟨k,hk,hk',depth_le hd hg hq (hm n) hk⟩

end

/-!
## Prior Scale

Full decay of previous scales relative to the current stage; monotone weights telescope along past scales down to the final ratio.
-/

section

open Real

theorem previous_sum {b : ℕ → ℝ} {q : ℝ} (hstep : ∀ i, q * b i ≤ b (i+1)) (n : ℕ) :
    (q-1) * (∑ i ∈ Finset.range n, b i) ≤ b n - b 0 := by
  rw [Finset.mul_sum,← Finset.sum_range_sub b n]
  exact Finset.sum_le_sum (fun i _ => by linarith [hstep i])

theorem weighted_earlier {b H : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hh : ∀ n, 0 ≤ H n) (hm : Monotone H)
    {q X : ℝ} (hq : 1 < q) (hX : 0 < X) (hstep : ∀ i, q * b i ≤ b (i+1)) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), H i * (b i / X)) ≤
      H n * ((q * b n - b 0) / ((q-1) * X)) := by
  have hp := sub_pos.mpr hq
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), H n * (b i / X) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (hm (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (div_pos (hb i) hX).le
    _ ≤ _ := by
      rw [← Finset.mul_sum,← Finset.sum_div]
      apply mul_le_mul_of_nonneg_left _ (hh n)
      rw [le_div_iff₀ (mul_pos hp hX),Finset.sum_range_succ]
      have hid (y : ℝ) : y / X * ((q-1) * X) = (q-1)*y := by field_simp
      rw [hid]
      linarith [previous_sum hstep n]

theorem B_double (N n : ℕ) : 2 * B N n ≤ B N (n+1) := by
  rw [← le_div_iff₀ (B_pos N n),B_ratio]
  refine le_trans ?_ (Real.add_one_le_exp _)
  unfold step
  nlinarith [m_nonneg N n]

theorem B_monotone (N : ℕ) : Monotone (B N) :=
  monotone_nat_of_le_succ (fun n => by linarith [B_double N n,B_pos N n])

theorem δ_antitone {d g : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (N : ℕ) :
    Antitone (δ d g N) := by
  refine antitone_nat_of_succ_le (fun n => ?_)
  rw [← div_le_one (δ_pos hd g N n),δ_ratio hd,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hg (pow_nonneg (m_nonneg N n) _))

theorem L_antitone {d g : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (N : ℕ) :
    Antitone (L d g N) := by
  intro i j hij
  exact (div_le_div_of_nonneg_right (δ_antitone hd hg N hij) (B_pos N j).le).trans
    (div_le_div_of_nonneg_left (δ_pos hd g N i).le (B_pos N i) (B_monotone N hij))

theorem earlier_ratio_precise (N n : ℕ) :
    (∑ i ∈ Finset.range n, B N i / B N n) ≤ 1 - B N 0 / B N n := by
  have h := previous_sum (B_double N) n
  norm_num at h
  rw [← Finset.sum_div, ← div_self (B_pos N n).ne',← sub_div]
  exact div_le_div_of_nonneg_right h (B_pos N n).le

theorem earlier_ratio (N n : ℕ) :
    (∑ i ∈ Finset.range n, B N i / B N n) ≤ 1 :=
  (earlier_ratio_precise N n).trans (sub_le_self _ (div_pos (B_pos N 0) (B_pos N n)).le)

theorem prior_jet_factor {b B L l : ℝ}
    (hb : 0 < b) (hbB : b ≤ B) (hl : 0 < l) (hd : B*l ≤ b*L) (k : ℕ) :
    let α := U b L / U B l
    let Λ := L / l
    α / Λ^k = (b/B)^((k:ℝ)+3/2) * (B*l/(b*L))^(k+1) ∧
    α / Λ^k ≤ (b/B)^((k:ℝ)+3/2) := by
  intro α Λ
  have hB : 0 < B := lt_of_lt_of_le hb hbB
  have hBl : 0 < B * l := mul_pos hB hl
  have hbL : 0 < b * L := lt_of_lt_of_le hBl hd
  have hL : 0 < L := by nlinarith
  have hbB_pos : 0 < b / B := div_pos hb hB
  have hpow : (b / B) ^ ((k : ℝ) + 3 / 2) = (√b / √B) * (b / B) ^ (k + 1) := by
    have hexp : (k : ℝ) + 3 / 2 = (1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hexp, rpow_add hbB_pos, ← sqrt_eq_rpow, sqrt_div hb.le, rpow_natCast]
  have h1 : α / Λ ^ k = (b / B) ^ ((k : ℝ) + 3 / 2) * (B * l / (b * L)) ^ (k + 1) := by
    dsimp [α, Λ, U]
    rw [hpow, mul_assoc, ← mul_pow]
    have hfrac : (b / B) * (B * l / (b * L)) = l / L := by
      field_simp
    rw [hfrac, pow_succ, div_pow, div_pow]
    field_simp
  refine ⟨h1, ?_⟩
  rw [h1]
  apply mul_le_of_le_one_right (by positivity)
  apply pow_le_one₀ (by positivity)
  exact (div_le_one hbL).mpr hd

theorem earlier_amplitude {a r c E b B L l : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hb : 0 < b) (hB : 0 < B) (hL : 0 < L) (hl : 0 < l)
    (hscale : c ≤ b*r) (hE : a^2*r^3 ≤ E) :
    let α := U b L / U B l
    let s := L/l*r
    |a| * r ≤ √(E/c) * √b ∧
    |α*a| * s = (√b/√B) * (|a| * r) ∧
    |α*a| * s ≤ √(E/c) * (b/B) * √B := by
  dsimp only [U]
  have hE0 : 0 ≤ E := le_trans (by positivity) hE
  have h1 : |a| * r ≤ √(E / c) * √b := by
    have hsq : (|a| * r) ^ 2 ≤ E / c * b := by
      rw [mul_pow, sq_abs, div_mul_eq_mul_div, le_div_iff₀ hc]
      calc
        a ^ 2 * r ^ 2 * c ≤ a ^ 2 * r ^ 2 * (b * r) := by
          gcongr
        _ = a ^ 2 * r ^ 3 * b := by ring
        _ ≤ E * b := by
          exact mul_le_mul_of_nonneg_right hE hb.le
    calc
      |a| * r = √((|a| * r) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √(E / c * b) := Real.sqrt_le_sqrt hsq
      _ = √(E / c) * √b := Real.sqrt_mul (by positivity) b
  have h2 : |(√b / L) / (√B / l) * a| * (L / l * r) = (√b / √B) * (|a| * r) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    field_simp
  have h3 : |(√b / L) / (√B / l) * a| * (L / l * r) ≤ √(E / c) * (b / B) * √B := by
    rw [h2]
    calc
      (√b / √B) * (|a| * r) ≤ (√b / √B) * (√(E / c) * √b) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = √(E / c) * ((√b * √b) / √B) := by ring
      _ = √(E / c) * (b / √B) := by rw [Real.mul_self_sqrt hb.le]
      _ = √(E / c) * (b / (√B * √B)) * √B := by
        field_simp
      _ = √(E / c) * (b / B) * √B := by rw [Real.mul_self_sqrt hB.le]
  exact ⟨h1, h2, h3⟩

theorem earlier_window {b B L l : ℝ}
    (hb : 0 < b) (hbB : b ≤ B) (hl : 0 < l) (hlL : l ≤ L) :
    let α := U b L / U B l
    let Λ := L/l
    Λ*(timeUnit B l / timeUnit b L) = α ∧
    τ b * timeUnit b L / timeUnit B l = τ B * (Λ * (B/b))^2 ∧
    τ B ≤ τ b * timeUnit b L / timeUnit B l ∧
    α / τ b = (b/B)^2 / Λ / τ B ∧
    α / τ b ≤ 1 / τ B := by
  intro α Λ
  have hB : 0 < B := hb.trans_le hbB
  have hL : 0 < L := hl.trans_le hlL
  have hsb : √b ^ 2 = b := sq_sqrt hb.le
  have hsB : √B ^ 2 = B := sq_sqrt hB.le
  have h1 : Λ * (timeUnit B l / timeUnit b L) = α := by
    dsimp only [U, timeUnit, α, Λ]
    field_simp
  have h2 : τ b * timeUnit b L / timeUnit B l = τ B * (Λ * (B / b)) ^ 2 := by
    dsimp only [timeUnit, U, τ, Λ]
    field_simp
    ring_nf
    rw [hsb, hsB]
  have hΛ : 1 ≤ Λ := (one_le_div hl).mpr hlL
  have hBb : 1 ≤ B / b := (one_le_div hb).mpr hbB
  have h3 : τ B ≤ τ b * timeUnit b L / timeUnit B l := by
    rw [h2]
    have hprod : 1 ≤ Λ * (B / b) := one_le_mul_of_one_le_of_one_le hΛ hBb
    have hsq := one_le_pow₀ hprod (n := 2)
    exact le_mul_of_one_le_right (τ_pos hB).le hsq
  have h4 : α / τ b = (b / B) ^ 2 / Λ / τ B := by
    dsimp only [α, U, τ, Λ]
    field_simp
    ring_nf
    rw [hsb, hsB]
    ring
  have h5 : α / τ b ≤ 1 / τ B := by
    rw [h4]
    have hbB_div : b / B ≤ 1 := (div_le_one hB).mpr hbB
    have hbB_nonneg : 0 ≤ b / B := by positivity
    have hbB_sq : (b / B) ^ 2 ≤ 1 := by nlinarith
    have hnum : (b / B) ^ 2 / Λ ≤ 1 := (div_le_one (by positivity)).mpr (hbB_sq.trans hΛ)
    exact div_le_div_of_nonneg_right hnum (τ_pos hB).le
  exact ⟨h1, h2, h3, h4, h5⟩

variable {N n i : ℕ} {d g : ℝ}

theorem earlier_jet (hd : 0 < d) (hg : 0 ≤ g) (hi : i ≤ n) (k : ℕ) :
    let b := B N i
    let β := B N n
    let α := U b (L d g N i) / U β (L d g N n)
    let Λ := L d g N i / L d g N n
    α / Λ^k = (b/β)^((k:ℝ)+3/2) * (δ d g N n / δ d g N i)^(k+1) ∧
    α / Λ^k ≤ (b/β)^((k:ℝ)+3/2) ∧ (b/β)^((k:ℝ)+3/2) ≤ b/β := by
  have hδ : B N n * L d g N n ≤ B N i * L d g N i := by
    rw [B_mul_L,B_mul_L]
    exact δ_antitone hd hg N hi
  have h := prior_jet_factor (B_pos N i) (B_monotone N hi) (L_pos hd g N n) hδ k
  rw [B_mul_L,B_mul_L] at h
  exact ⟨h.1,h.2,Real.rpow_le_self_of_le_one
    (div_pos (B_pos N i) (B_pos N n)).le ((div_le_one (B_pos N n)).mpr (B_monotone N hi))
    (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩

end

end CriticalNS.Scale

namespace Mathlib.Meta.Positivity

open Lean Qq CriticalNS

/-- `positivity` extension: `Scale.α > 0`. -/
@[positivity CriticalNS.Scale.α]
meta def evalScaleAlpha : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Scale.α $inst) =>
    assertInstancesCommute; pure (.positive q(@CriticalNS.Scale.α_pos $inst))
  | _, _, _ => throwError "not Scale.α"

/-- `positivity` extension: `Scale.γ₁ > 0`. -/
@[positivity CriticalNS.Scale.γ₁]
meta def evalScaleGamma1 : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Scale.γ₁ $inst) =>
    assertInstancesCommute; pure (.positive q(@CriticalNS.Scale.γ₁_pos $inst))
  | _, _, _ => throwError "not Scale.γ₁"

/-- `positivity` extension: `Scale.γ₂ > 0`. -/
@[positivity CriticalNS.Scale.γ₂]
meta def evalScaleGamma2 : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Scale.γ₂ $inst) =>
    assertInstancesCommute; pure (.positive q(@CriticalNS.Scale.γ₂_pos $inst))
  | _, _, _ => throwError "not Scale.γ₂"

/-- `positivity` extension: `Scale.σ > 0`. -/
@[positivity CriticalNS.Scale.σ]
meta def evalScaleSigma : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Scale.σ $inst) =>
    assertInstancesCommute; pure (.positive q(@CriticalNS.Scale.σ_pos $inst))
  | _, _, _ => throwError "not Scale.σ"

/-- `positivity` extension: `Scale.ρ_s > 0`. -/
@[positivity CriticalNS.Scale.ρ_s]
meta def evalScaleRhoS : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Scale.ρ_s $inst) =>
    assertInstancesCommute; pure (.positive q(@CriticalNS.Scale.ρ_s_pos $inst))
  | _, _, _ => throwError "not Scale.ρ_s"

/-- `positivity` extension: `Scale.shellDecay > 0`. -/
@[positivity CriticalNS.Scale.shellDecay]
meta def evalScaleShellDecay : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Scale.shellDecay $inst) =>
    assertInstancesCommute; pure (.positive q(@CriticalNS.Scale.shellDecay_pos $inst))
  | _, _, _ => throwError "not Scale.shellDecay"

/-- `positivity` extension: `Scale.shellExp > 0`. -/
@[positivity CriticalNS.Scale.shellExp]
meta def evalScaleShellExp : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Scale.shellExp $inst) =>
    assertInstancesCommute; pure (.positive q(@CriticalNS.Scale.shellExp_pos $inst))
  | _, _, _ => throwError "not Scale.shellExp"

/-- `positivity` extension: `Scale.zetaFactor > 0`. -/
@[positivity CriticalNS.Scale.zetaFactor]
meta def evalScaleZetaFactor : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Scale.zetaFactor $inst) =>
    assertInstancesCommute; pure (.positive q(@CriticalNS.Scale.zetaFactor_pos $inst))
  | _, _, _ => throwError "not Scale.zetaFactor"

/-- `positivity` extension: `Scale.refLayerScale > 0`. -/
@[positivity CriticalNS.Scale.refLayerScale]
meta def evalScaleRefLayerScale : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Scale.refLayerScale $inst) =>
    assertInstancesCommute; pure (.positive q(@CriticalNS.Scale.refLayerScale_pos $inst))
  | _, _, _ => throwError "not Scale.refLayerScale"

/-- `positivity` extension: `Scale.cellLayerScale > 0`. -/
@[positivity CriticalNS.Scale.cellLayerScale]
meta def evalScaleCellLayerScale : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Scale.cellLayerScale $inst) =>
    assertInstancesCommute; pure (.positive q(@CriticalNS.Scale.cellLayerScale_pos $inst))
  | _, _, _ => throwError "not Scale.cellLayerScale"

/-- `positivity` extension: `Scale.zetaInvScale > 0`. -/
@[positivity CriticalNS.Scale.zetaInvScale]
meta def evalScaleZetaInvScale : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Scale.zetaInvScale $inst) =>
    assertInstancesCommute; pure (.positive q(@CriticalNS.Scale.zetaInvScale_pos $inst))
  | _, _, _ => throwError "not Scale.zetaInvScale"

/-- `positivity` extension: `Scale.farDecay > 0`. -/
@[positivity CriticalNS.Scale.farDecay]
meta def evalScaleFarDecay : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Scale.farDecay $inst) =>
    assertInstancesCommute; pure (.positive q(@CriticalNS.Scale.farDecay_pos $inst))
  | _, _, _ => throwError "not Scale.farDecay"

/-- `positivity` extension: `Scale.mixForceDecay > 0`. -/
@[positivity CriticalNS.Scale.mixForceDecay]
meta def evalScaleMixForceDecay : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Scale.mixForceDecay $inst) =>
    assertInstancesCommute; pure (.positive q(@CriticalNS.Scale.mixForceDecay_pos $inst))
  | _, _, _ => throwError "not Scale.mixForceDecay"

/-- `positivity` extension: `Scale.forceDecay > 0`. -/
@[positivity CriticalNS.Scale.forceDecay]
meta def evalScaleForceDecay : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Scale.forceDecay $inst) =>
    assertInstancesCommute; pure (.positive q(@CriticalNS.Scale.forceDecay_pos $inst))
  | _, _, _ => throwError "not Scale.forceDecay"

/-- `positivity` extension: `Scale.commutatorDecay > 0`. -/
@[positivity CriticalNS.Scale.commutatorDecay]
meta def evalScaleCommutatorDecay : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@CriticalNS.Scale.commutatorDecay $inst) =>
    assertInstancesCommute; pure (.positive q(@CriticalNS.Scale.commutatorDecay_pos $inst))
  | _, _, _ => throwError "not Scale.commutatorDecay"

end Mathlib.Meta.Positivity
