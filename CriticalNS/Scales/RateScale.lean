module

public import CriticalNS.Scales.SlowTransition
public import CriticalNS.Scales.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Unified Stage-Frequency Regime (`Pace`)

Unifies the rapid cubic exponential frequency growth (`Pace.cubic`) and the parametric slow
polynomial frequency growth (`Pace.logarithmic r K hr hK`, for any `16 < r` and `r + 2 < K`)
behind a single step interface.
-/

@[expose] public section
noncomputable section
namespace CriticalNS

inductive Pace where
  | cubic : Pace
  | logarithmic (r K : ℝ) (hr : 16 < r) (hK : r + 2 < K) : Pace

namespace Pace

@[simp] def isLog : Pace → Bool
  | cubic => false
  | logarithmic _ _ _ _ => true

@[simp] def r : Pace → ℝ
  | cubic => 20
  | logarithmic r _ _ _ => r

@[simp] def K : Pace → ℝ
  | cubic => 28
  | logarithmic _ K _ _ => K

theorem r_gt (pace : Pace) : 16 < pace.r := by
  cases pace with
  | cubic => norm_num [r]
  | logarithmic _ _ hr _ => exact hr

theorem K_gt (pace : Pace) : pace.r + 2 < pace.K := by
  cases pace with
  | cubic => norm_num [r, K]
  | logarithmic _ _ _ hK => exact hK

theorem r_pos (pace : Pace) : 0 < pace.r := lt_trans (by norm_num) pace.r_gt

theorem K_gt_18 (pace : Pace) : 18 < pace.K := by
  linarith [pace.r_gt, pace.K_gt]

theorem K_pos (pace : Pace) : 0 < pace.K := lt_trans (by norm_num) pace.K_gt_18

open Scale Filter
open scoped Real Topology

variable (pace : Pace) {N n : ℕ} {d g : ℝ}

def slow (N : ℕ) : Prop := pace.isLog = true ∧ pace.K ≤ (N : ℝ)

open Classical in
instance (N : ℕ) : Decidable (pace.slow N) := inferInstance

theorem slow_start (h : pace.slow N) : 1 ≤ N := by
  have h₁ : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le (lt_trans (by norm_num) pace.K_gt_18) h.2
  exact_mod_cast h₁.le

def B (N n : ℕ) := if pace.slow N then Slow.B pace.K N n else Scale.B N n

def δ (d g : ℝ) (N n : ℕ) :=
  if pace.slow N then Slow.δ d g pace.K N n else Scale.δ d g N n

def ρ (N n : ℕ) := if pace.slow N then Slow.ρ pace.r N n else Scale.ρ N n

def L (d g : ℝ) (N n : ℕ) := pace.δ d g N n / pace.B N n

theorem B_pos (N n : ℕ) : 0 < pace.B N n := by
  unfold B
  split
  · exact Slow.B_pos (pace.slow_start ‹_›) pace.K n
  · exact Scale.B_pos N n

theorem B_ge_one (N n : ℕ) : 1 ≤ pace.B N n := by
  unfold B
  split
  · exact Slow.B_ge_one (pace.slow_start ‹_›) pace.K_pos.le n
  · exact Scale.B_ge_one N n

theorem B_tendsto (N : ℕ) : Tendsto (pace.B N) atTop atTop := by
  by_cases hs : pace.slow N
  · simpa only [show pace.B N = Slow.B pace.K N by funext n; simp [B, hs]]
      using Slow.B_tendsto (pace.slow_start hs) pace.K_pos
  · rw [show pace.B N = Scale.B N by funext n; simp [B, hs]]
    exact Scale.B_tendsto N

theorem ρ_pos (N n : ℕ) : 0 < pace.ρ N n := by
  unfold ρ
  split
  · exact Real.rpow_pos_of_pos (Slow.m_pos (pace.slow_start ‹_›) n) _
  · exact Scale.ρ_pos N n

theorem ρ_le_one (N n : ℕ) : pace.ρ N n ≤ 1 := by
  unfold ρ
  split
  · exact Real.rpow_le_one_of_one_le_of_nonpos (Tail.m_ge_one (pace.slow_start ‹_›) n)
      (neg_nonpos.mpr pace.r_pos.le)
  · exact Scale.ρ_le_one N n

theorem δ_pos (hd : 0 < d) (g : ℝ) (N n : ℕ) : 0 < pace.δ d g N n := by
  unfold δ
  split
  · exact Slow.δ_pos hd _ _ _ _
  · exact Scale.δ_pos hd _ _ _

theorem L_pos (hd : 0 < d) (g : ℝ) (N n : ℕ) : 0 < pace.L d g N n :=
  div_pos (pace.δ_pos hd g N n) (pace.B_pos _ _)

theorem B_mul_L (d g : ℝ) (N n : ℕ) : pace.B N n * pace.L d g N n = pace.δ d g N n :=
  mul_div_cancel₀ _ (pace.B_pos N n).ne'

theorem δ_zero (d g : ℝ) (N : ℕ) : pace.δ d g N 0 = d := by
  simp only [δ, Slow.δ_zero, Scale.δ_zero, ite_self]

theorem δ_succ (d g : ℝ) (N n : ℕ) :
    pace.δ d g N (n + 1) = pace.δ d g N n * pace.B N n ^ (-g) := by
  by_cases hs : pace.slow N
  · simpa [δ, B, hs] using Slow.δ_succ (pace.slow_start hs) d g pace.K n
  · simpa [δ, B, hs] using Scale.δ_succ d g N n

end Pace
end CriticalNS
