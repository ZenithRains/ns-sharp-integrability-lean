module

public import CriticalNS.Scales.Amplitude
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 在归一化时间 s 上选择格点。每一时刻只有两个相邻窗口可能有贡献。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


def adjacent (s : ℝ) : Finset ℤ := {⌊s⌋, ⌊s⌋ + 1}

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

theorem shift_pair (g : ℝ → ℝ)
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


/-- S 是已包含缓冲区间的半长与物理格长之比。 -/
def grid (S : ℝ) : Finset ℤ := Finset.Icc (-⌈S⌉ - 2) (⌈S⌉ + 2)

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
