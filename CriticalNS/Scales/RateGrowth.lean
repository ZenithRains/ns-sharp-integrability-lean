module

public import CriticalNS.Scales.RateScale
public import CriticalNS.Scales.PriorScale
public import CriticalNS.Scales.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 两种频率的共同性质。单步内只需要频率的任意固定负幂吸收多项式，跨步转移再单独结算。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse
open Scale Filter

theorem polynomial_rpow_lt {θ C ε : ℝ} (hθ : 0 < θ) (hc : 0 ≤ C) (k : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ k * B N n ^ (-θ) < ε := by
  filter_upwards [absorb_ratios hθ (C/ε) k] with N hN
  intro n
  have hl := hN n
  rw [add_zero] at hl
  have ht : ρ N (n+1) < 1 := by
    rw [ρ, m_succ, Real.exp_lt_one_iff]
    linarith [m_nonneg N n]
  have hm := m_nonneg N n
  have hlt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (div_nonneg (B_pos N n).le (B_pos N (n+1)).le)) (by positivity))
      (hl.trans_lt ht)
  rwa [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_one hε] at hlt

end CriticalNS.Pulse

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
  by_cases hs : pace.slow N
  · simpa [B, hs] using Slow.log_B_le (pace.slow_start hs)
      pace.K_pos.le (pace.slow_large hs) n
  · simp [B, hs, Scale.B]

theorem B_le (N n : ℕ) : pace.B N n ≤ Scale.B N n :=
  (Real.log_le_iff_le_exp (pace.B_pos _ _)).mp (pace.log_B_le N n)

theorem L_ge (hd : 0 < d) (hg : 0 ≤ g) (N n : ℕ) :
    Scale.L d g N n ≤ pace.L d g N n := by
  by_cases hs : pace.slow N
  · apply le_of_one_div_le_one_div (pace.L_pos hd g N n)
    apply (Real.log_le_log_iff (one_div_pos.mpr (pace.L_pos hd _ _ _))
      (one_div_pos.mpr (Scale.L_pos hd _ _ _))).mp
    rw [pace.L_slow hs]
    exact Slow.log_domain_le (pace.slow_start hs) hd hg pace.K_pos.le (pace.slow_large hs) n
  · rw [pace.L_cubic hs]

theorem δ_ge (hd : 0 < d) (hg : 0 ≤ g) (N n : ℕ) :
    Scale.δ d g N n ≤ pace.δ d g N n := by
  induction n with
  | zero => rw [pace.δ_zero, Scale.δ_zero]
  | succ n ih =>
    rw [pace.δ_succ, Scale.δ_succ]
    exact mul_le_mul ih (Real.rpow_le_rpow_of_nonpos (pace.B_pos _ _) (pace.B_le N n)
      (neg_nonpos.mpr hg)) (Real.rpow_nonneg (Scale.B_pos _ _).le _) (pace.δ_pos hd _ _ _).le

theorem B_double (N n : ℕ) : 2 * pace.B N n ≤ pace.B N (n + 1) := by
  by_cases hs : pace.slow N
  · simp only [B, ite_eq_left hs]
    have h₁ := pace.slow_start hs
    have hK₂ : (2 : ℝ) ≤ pace.K := by linarith [pace.K_gt_18]
    have hK₁ : (1 : ℝ) ≤ pace.K := by linarith [pace.K_gt_18]
    have h₂ : (2 : ℝ) ≤ m N n :=
      hK₂.trans ((pace.slow_large hs).trans (le_add_of_nonneg_right (Nat.cast_nonneg n)))
    rw [← le_div_iff₀ (Slow.B_pos h₁ _ _)]
    exact (h₂.trans (Real.self_le_rpow_of_one_le (Tail.m_ge_one h₁ n) hK₁)).trans
      (Slow.B_ratio h₁ pace.K_pos.le n)
  · simpa [B, hs] using Scale.B_double N n

theorem B_monotone (N : ℕ) : Monotone (pace.B N) :=
  monotone_nat_of_le_succ fun n =>
    (le_mul_of_one_le_left (pace.B_pos _ _).le (by norm_num : (1 : ℝ) ≤ 2)).trans
      (pace.B_double N n)

theorem m_le_B (N n : ℕ) : m N n ≤ pace.B N n := by
  by_cases hs : pace.slow N
  · have hm := Tail.m_ge_one (pace.slow_start hs) n
    simp only [B, ite_eq_left hs, Slow.B]
    exact Real.self_le_rpow_of_one_le hm (by nlinarith [pace.K_gt_18, hm])
  · simpa [B, hs] using Scale.m_le_B N n

theorem eventually_B {Q : ℝ → Prop} (h : ∀ᶠ b in atTop, Q b) :
    ∀ᶠ N in atTop, ∀ n : ℕ, Q (pace.B N n) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  filter_upwards [eventually_m (eventually_ge_atTop M)] with N hN
  exact fun n => hM _ ((hN n).trans (pace.m_le_B N n))

theorem polynomial_rpow_lt {θ ε C : ℝ} (hθ : 0 < θ) (hc : 0 ≤ C) (k : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ k * pace.B N n ^ (-θ) < ε := by
  filter_upwards [Slow.polynomial_rpow_lt pace.K_pos hθ hc k hε,
    Pulse.polynomial_rpow_lt hθ hc k hε] with N hs hc'
  intro n
  by_cases h : pace.slow N
  · simpa [B, h] using hs n pace.K le_rfl
  · simpa [B, h] using hc' n

end CriticalNS.Pace
