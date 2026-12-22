module

public import CriticalNS.Results.Existence
public import CriticalNS.Iteration.SlowDistribution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Quantitative Critical Logarithmic Superlevel Asymptotics

Derives two-sided superlevel measure asymptotics on the critical scale
`W(R) = √(log R · log log R)` for vorticity-localized weak solutions constructed under slow
logarithmic stage growth.
-/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter Scale
open scoped Real Topology ContDiff

variable {E : ℝ → ℝ} {u : Velocity} {a : ℝ}

theorem SuperlevelRate.translate (h : SuperlevelRate E u a) (x₀ : Torus) :
    SuperlevelRate E (fun t x => u t (x - x₀)) a := by
  refine ⟨fun H hH => ?_, fun c hc t ht => ?_⟩
  · filter_upwards [h.upper H hH] with R hR t
    simpa only [sub_eq_add_neg, superlevel_translate] using hR t
  · obtain ⟨r, hr, hb⟩ := h.lower c hc t ht
    exact ⟨r, hr, fun j => by simpa only [sub_eq_add_neg, superlevel_translate] using hb j⟩

theorem SuperlevelRate.bounds (h : SuperlevelRate E u a) (ha : 0 < a) :
    ∃ c H : ℝ, 0 < c ∧ c < H ∧
      (∀ᶠ R : ℝ in atTop, (⨆ t : ℝ, R ^ 3 * superlevel (u t) R) ≤
        Real.exp (H * logWeight R)) ∧
      ∀ t, 0 < E t → ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ j : ℕ, 0 < r j ∧
        Real.exp (c * logWeight (r j)) ≤ (r j) ^ 3 * superlevel (u t) (r j) := by
  refine ⟨a / 2, 2 * a, half_pos ha, by linarith, ?_, h.lower _ (half_lt_self ha)⟩
  filter_upwards [h.upper (2 * a) (by linarith)] with R hR
  exact ciSup_le hR

theorem Scheme.Iterates.superlevel_rate {w : ℕ → Velocity} {c : ℝ} {N : ℕ}
    (h : Scheme.Iterates Pace.logarithmic E c N w) (hN : 28 ≤ N) (hE : LipEnergy E) :
    SuperlevelRate E (limitField w) (Slow.tailCoefficient γ₁ 28) := by
  have h₀ : Pace.logarithmic.slow N := ⟨rfl, hN⟩
  have h₁ := Pace.logarithmic.slow_start h₀
  obtain ⟨C, hC, hi⟩ := h.increment_bounds
  have hp := fun t ht => h.peaks hE (t := t) ht
  have he : Pace.logarithmic.B N = Slow.B 28 N := by
    funext n
    simp only [Pace.B, ite_eq_left h₀]
  rw [he, Pace.logarithmic.L_slow h₀] at hp
  simp only [he, Pace.logarithmic.L_slow h₀] at hi
  have hh {r H : ℝ} := Slow.tails (c := r) (H := H) h₁ (start_pos hE) γ₁_pos
    (by norm_num : (0 : ℝ) < 28) hC hi hp
  have ha := Slow.tailCoefficient_pos γ₁_pos (by norm_num : (0 : ℝ) < 28)
  exact ⟨fun _ hH => (hh ha hH).1, fun _ hc => (hh hc (lt_add_one _)).2⟩

theorem localized_with_superlevel_rate (hE : LipEnergy E) (x₀ : Torus) {c : ℝ} (hc : 0 < c) :
    ∃ u : Velocity, Profile E u ∧
      (∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(E t)}) ∧
      SuperlevelRate E u (Slow.tailCoefficient γ₁ 28) := by
  obtain ⟨b, hb, hbc, hs⟩ := small_coefficient (1 + supEnergy E) c hc
  obtain ⟨N, hN, w, hw⟩ := ((eventually_ge_atTop (28 : ℕ)).and
    (Scheme.construct Pace.logarithmic hE hb hs)).exists
  obtain ⟨hp, hl⟩ := hw.localized hE hb
  obtain ⟨hp', hl'⟩ := hp.at_center hl x₀
  refine ⟨_, hp', fun t => (hl' t).trans (closure_mono ?_),
    (hw.superlevel_rate hN hE).translate x₀⟩
  exact fun _ hx => lt_of_lt_of_le hx (mul_le_mul_of_nonneg_right hbc (Real.sqrt_nonneg _))

/-- Quantitative near-weak-`L³` two-sided superlevel bounds for smooth prescribed energy. -/
theorem exists_quantitative_superlevel_bounds (E : ℝ → ℝ) (he : ∀ t, 0 ≤ E t)
    (hs : ContDiff ℝ ∞ E) (hc : HasCompactSupport E) :
    ∃ u : Velocity, Profile E u ∧ ∃ c H : ℝ, 0 < c ∧ c < H ∧
      (∀ᶠ R : ℝ in atTop, (⨆ t : ℝ, R ^ 3 * superlevel (u t) R) ≤
        Real.exp (H * logWeight R)) ∧
      ∀ t, 0 < E t → ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ j : ℕ, 0 < r j ∧
        Real.exp (c * logWeight (r j)) ≤ (r j) ^ 3 * superlevel (u t) (r j) := by
  obtain ⟨u, hu, _, hr⟩ := localized_with_superlevel_rate (.of_smooth he hs hc) 0 zero_lt_one
  exact ⟨u, hu, hr.bounds (Slow.tailCoefficient_pos γ₁_pos (by norm_num))⟩

end CriticalNS
