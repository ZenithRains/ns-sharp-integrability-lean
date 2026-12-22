module

public import CriticalNS.Scales.RateScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Regime-Generic Growth and Comparison Calculus

Proves monotonicity, cubic-regime upper/lower comparisons, and polynomial-loss absorption directly
from the abstract `ScaleRegime` axioms, then specializes to `Pace` in one line per property.
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse
open Scale Filter

theorem polynomial_rpow_lt {θ C ε : ℝ} (hθ : 0 < θ) (hc : 0 ≤ C) (k : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ k * B N n ^ (-θ) < ε := by
  filter_upwards [absorb_ratios hθ (C / ε) k] with N hN n
  have hl := hN n
  rw [add_zero] at hl
  have ht : ρ N (n + 1) < 1 := by
    rw [ρ, m_succ, Real.exp_lt_one_iff]
    linarith [m_nonneg N n]
  have hlt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (div_nonneg (B_pos N n).le (B_pos N (n + 1)).le)) (by positivity))
      (hl.trans_lt ht)
  rwa [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_one hε] at hlt

end CriticalNS.Pulse

namespace CriticalNS.ScaleRegime

open Scale Filter
open scoped Real Topology

variable {N : ℕ} (R : ScaleRegime N) {d g : ℝ}

theorem B_le (n : ℕ) : R.B n ≤ Scale.B N n :=
  (Real.log_le_iff_le_exp (R.B_pos n)).mp (R.log_B_le n)

theorem L_ge (hd : 0 < d) (hg : 0 ≤ g) (n : ℕ) :
    Scale.L d g N n ≤ R.L d g n := by
  apply le_of_one_div_le_one_div (R.L_pos hd g n)
  apply (Real.log_le_log_iff (one_div_pos.mpr (R.L_pos hd g n))
    (one_div_pos.mpr (Scale.L_pos hd g N n))).mp
  exact R.log_domain_le hd hg n

theorem δ_ge (hd : 0 < d) (hg : 0 ≤ g) (n : ℕ) :
    Scale.δ d g N n ≤ R.δ d g n := by
  induction n with
  | zero => rw [R.δ_zero, Scale.δ_zero]
  | succ n ih =>
    rw [R.δ_succ, Scale.δ_succ]
    exact mul_le_mul ih
      (Real.rpow_le_rpow_of_nonpos (R.B_pos n) (R.B_le n) (neg_nonpos.mpr hg))
      (Real.rpow_nonneg (Scale.B_pos N n).le _) (R.δ_pos hd g n).le

theorem B_monotone : Monotone R.B :=
  monotone_nat_of_le_succ fun n =>
    (le_mul_of_one_le_left (R.B_pos n).le (by norm_num : (1 : ℝ) ≤ 2)).trans (R.B_double n)

end CriticalNS.ScaleRegime

namespace CriticalNS.Pace

open Scale Filter
open scoped Real Topology

variable (pace : Pace) {N n : ℕ} {d g : ℝ}

theorem slow_large (h : pace.slow N) : pace.K ≤ (N : ℝ) := h.2

theorem L_slow (hs : pace.slow N) (d g : ℝ) :
    pace.L d g N = Slow.L d g pace.K N := by funext n; simp [L, δ, B, hs, Slow.L]

theorem L_cubic (hs : ¬ pace.slow N) (d g : ℝ) :
    pace.L d g N = Scale.L d g N := by funext n; simp [L, δ, B, hs, Scale.L]

theorem log_B_le (N n : ℕ) : Real.log (pace.B N n) ≤ m N n ^ 3 := by
  simpa only [pace.regime_B] using (pace.regime N).log_B_le n

theorem B_le (N n : ℕ) : pace.B N n ≤ Scale.B N n := by
  simpa only [pace.regime_B] using (pace.regime N).B_le n

theorem L_ge (hd : 0 < d) (hg : 0 ≤ g) (N n : ℕ) :
    Scale.L d g N n ≤ pace.L d g N n := by
  simpa only [pace.regime_L] using (pace.regime N).L_ge hd hg n

theorem δ_ge (hd : 0 < d) (hg : 0 ≤ g) (N n : ℕ) :
    Scale.δ d g N n ≤ pace.δ d g N n := by
  simpa only [pace.regime_δ] using (pace.regime N).δ_ge hd hg n

theorem B_double (N n : ℕ) : 2 * pace.B N n ≤ pace.B N (n + 1) := by
  simpa only [pace.regime_B] using (pace.regime N).B_double n

theorem B_monotone (N : ℕ) : Monotone (pace.B N) := by
  simpa only [funext (pace.regime_B N)] using (pace.regime N).B_monotone

theorem m_le_B (N n : ℕ) : m N n ≤ pace.B N n := by
  simpa only [pace.regime_B] using (pace.regime N).m_le_B n

theorem eventually_B {Q : ℝ → Prop} (h : ∀ᶠ b in atTop, Q b) :
    ∀ᶠ N in atTop, ∀ n : ℕ, Q (pace.B N n) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  filter_upwards [eventually_m (eventually_ge_atTop M)] with N hN n
  exact hM _ ((hN n).trans (pace.m_le_B N n))

theorem polynomial_rpow_lt {θ ε C : ℝ} (hθ : 0 < θ) (hc : 0 ≤ C) (k : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ k * pace.B N n ^ (-θ) < ε := by
  filter_upwards [Slow.polynomial_rpow_lt pace.K_pos hθ hc k hε,
    Pulse.polynomial_rpow_lt hθ hc k hε] with N hs hc' n
  by_cases h : pace.slow N
  · simpa [B, h] using hs n pace.K le_rfl
  · simpa [B, h] using hc' n

end CriticalNS.Pace
