module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.SlowGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 两种频率的跨步预算。慢频率的力余量为 28−20−2，实际 Laplace 步的余量为 28−9。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pace

open Scale Filter
open scoped Real Topology

open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Hill CriticalNS.Scheme
open scoped ENNReal
variable (pace : Pace) {N n : ℕ} {d g : ℝ} {U X : ℝ}

theorem gridProfileLog_scale (hd : 0 < d) (hg : 0 ≤ g) (hm : 1 ≤ m N n) (Q : ℝ) :
    gridProfileLog (pace.L d g N n) (pace.B N n) Q ≤ gridProfileLogBase d g Q * m N n ^ 4 := by
  by_cases hs : pace.slow N
  · simpa only [pace.L_slow hs, B, ite_eq_left hs] using
      Slow.gridProfileLog_scale (pace.slow_start hs) hd hg pace.K_pos.le (pace.slow_large hs) n Q
  · simpa only [pace.L_cubic hs, B, ite_eq_right hs] using Scheme.gridProfileLog_scale hd hg hm Q

theorem eventual_grid_price_restore (hd : 0 < d) (Q : ℝ) (hU : 0 ≤ U) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ M ℓ A₀ S₀ A₁ S₁ : ℝ, ∀ F : Residual,
      let b := pace.B N n
      let l := pace.L d γ₁ N n
      let a := pace.δ d γ₁ N n
      let x := m N n
      M ≤ 10 → ℓ ≤ 2 * η b γ₂ →
      A₀ ≤ (switchForceBase U + 1) * x ^ 2 → S₀ ≤ (switchStressBase U + 1) * x ^ 4 * η b γ₂ →
      A₁ ≤ 1 → S₁ ≤ η b γ₂ →
      DualPrice l⁻¹ F (gridForcePrice Q l b a M U A₀ A₁) (gridStressPrice Q l b a M U ℓ S₀ S₁) →
      residualBudget (pace.B N (n + 1)) (pace.δ d γ₁ N (n + 1)) (b • F) ≤
        ENNReal.ofReal (pace.ρ N (n + 1)) := by
  filter_upwards [Scheme.eventual_grid_price_restore hd Q hU,
    Slow.eventual_grid_price_restore pace.r_pos.le pace.K_gt hd Q hU] with N hc hl
  intro n
  by_cases hs : pace.slow N
  · simpa only [B, δ, pace.L_slow hs, ρ, ite_eq_left hs] using hl n
  · simpa only [B, δ, pace.L_cubic hs, ρ, ite_eq_right hs] using hc n

theorem eventual_grid_residual_scale (hd : 0 < d) (Q : ℝ) (hU : 0 ≤ U) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ M ℓ A₀ S₀ A₁ S₁ : ℝ,
      let b := pace.B N n
      let l := pace.L d γ₁ N n
      let a := pace.δ d γ₁ N n
      let x := m N n
      M ≤ 10 → ℓ ≤ 2 * η b γ₂ →
      A₀ ≤ (switchForceBase U + 1) * x ^ 2 → S₀ ≤ (switchStressBase U + 1) * x ^ 4 * η b γ₂ →
      A₁ ≤ 1 → S₁ ≤ η b γ₂ →
      gridForcePrice Q l b a M U A₀ A₁ ≤ gridStepForce Q U * x ^ 2 ∧
      gridStressPrice Q l b a M U ℓ S₀ S₁ ≤ gridStepStress Q U * x ^ 4 * η b γ₂ := by
  filter_upwards [Scheme.eventual_grid_residual_scale hd Q hU,
    Slow.eventual_grid_residual_scale pace.K_pos hd Q hU] with N hc hl
  intro n
  by_cases hs : pace.slow N
  · simpa only [B, δ, pace.L_slow hs, ite_eq_left hs] using hl n
  · simpa only [B, δ, pace.L_cubic hs, ite_eq_right hs] using hc n

theorem eventual_laplace_factor (Q : ℝ) (hX : 0 ≤ X) (j : ℕ) (hj : (j : ℝ) ≤ 18) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      (1 + X * m N n ^ j + 48 * gridLaplaceCost Q) * pace.B N n ≤ pace.B N (n + 1) := by
  filter_upwards [Scheme.eventual_laplace_factor Q hX j,
    Slow.eventual_laplace_factor Q hX j (lt_of_le_of_lt hj pace.K_gt_18)] with N hc hl
  intro n
  by_cases hs : pace.slow N
  · simpa only [B, ite_eq_left hs] using hl n
  · simpa only [B, ite_eq_right hs] using hc n


end CriticalNS.Pace
