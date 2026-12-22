module

public import CriticalNS.Scales.SlowTransition
public import CriticalNS.Scales.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 标准频率与命题 4.2 的慢频率共用同一个单步构造。慢频率只在起点 N 足够大时启用，保留所有步的正性与倍增。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

structure Pace where
  useLog : Bool

namespace Pace

def cubic : Pace := ⟨false⟩
def logarithmic : Pace := ⟨true⟩

open Scale Filter
open scoped Real Topology

variable (pace : Pace) {N n : ℕ} {d g : ℝ}

def slow (N : ℕ) : Prop := pace.useLog = true ∧ 28 ≤ N

instance (N : ℕ) : Decidable (pace.slow N) := by unfold slow; infer_instance

theorem slow_start (h : pace.slow N) : 1 ≤ N := le_trans (by decide : 1 ≤ 28) h.2

def B (N n : ℕ) := if pace.slow N then Slow.B 28 N n else Scale.B N n

def δ (d g : ℝ) (N n : ℕ) :=
  if pace.slow N then Slow.δ d g 28 N n else Scale.δ d g N n

def ρ (N n : ℕ) := if pace.slow N then Slow.ρ N n else Scale.ρ N n

def L (d g : ℝ) (N n : ℕ) := pace.δ d g N n / pace.B N n

theorem B_pos (N n : ℕ) : 0 < pace.B N n := by
  unfold B
  split
  · exact Slow.B_pos (pace.slow_start ‹_›) 28 n
  · exact Scale.B_pos N n

theorem B_ge_one (N n : ℕ) : 1 ≤ pace.B N n := by
  unfold B
  split
  · exact Slow.B_ge_one (pace.slow_start ‹_›) (by norm_num) n
  · exact Scale.B_ge_one N n

theorem B_tendsto (N : ℕ) : Tendsto (pace.B N) atTop atTop := by
  by_cases hs : pace.slow N
  · simpa only [show pace.B N = Slow.B 28 N by funext n; simp [B,hs]]
      using Slow.B_tendsto (pace.slow_start hs) (by norm_num : (0:ℝ) < 28)
  · rw [show pace.B N = Scale.B N by funext n; simp [B,hs]]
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
      (by norm_num)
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
    pace.δ d g N (n+1) = pace.δ d g N n * pace.B N n ^ (-g) := by
  by_cases hs : pace.slow N
  · simpa [δ,B,hs] using Slow.δ_succ (pace.slow_start hs) d g 28 n
  · simpa [δ,B,hs] using Scale.δ_succ d g N n

end Pace
end CriticalNS
