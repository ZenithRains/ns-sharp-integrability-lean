module

public import Hexagon.PlainGridBound
public import Hexagon.OldWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 旧脉冲只需逐格有限。时间原点可以随来源层改变。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

open scoped NNReal Classical Pointwise

/-- 不需要所有格的并为有限集。路径在单位环面上记录。 -/
structure SavedWave where
  Index : Type
  origin : ℝ
  cell : Index → ℤ
  fiber : ℤ → Finset Index
  listed : ∀ i j, i ∈ fiber j ↔ cell i = j
  count : ∀ j, (fiber j).card ≤ 48
  radius : Index → ℝ
  amp : Index → ℝ → ℝ
  axis : Index → Vec
  K : Index → Hill.Kernel
  path : Index → ℝ → Torus

namespace SavedWave

variable {w : SavedWave} {i : w.Index} {b l c C s t T : ℝ}

def window (w : SavedWave) (b : ℝ) (i : w.Index) := tickWindow (τ b) (w.cell i) + {w.origin}

theorem window_iff : s ∈ w.window b i ↔ s-w.origin ∈ tickWindow (τ b) (w.cell i) := by
  rw [window]
  simp only [Set.mem_add,Set.mem_singleton_iff]
  constructor
  · rintro ⟨x,hx,y,rfl,rfl⟩
    simpa
  · exact fun h => ⟨_,h,_,rfl,sub_add_cancel _ _⟩

def near (w : SavedWave) (T p : ℝ) :=
  w.fiber ⌊p/T⌋ ∪ w.fiber (⌊p/T⌋+1)

theorem near_card (w : SavedWave) (T p : ℝ) : (w.near T p).card ≤ 96 :=
  (Finset.card_union_le _ _).trans (add_le_add (w.count _) (w.count _))

theorem near_mem (hT : 0 < T) (h : |t-T*(w.cell i:ℝ)| < T) : i ∈ w.near T t := by
  rw [near,Finset.mem_union,w.listed,w.listed]
  have hu := (le_div_iff₀ hT).mp (Int.floor_le (t/T))
  have hv := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t/T))
  have h₁ : ⌊t/T⌋-1 < w.cell i := by
    have : (⌊t/T⌋:ℝ)-1 < (w.cell i:ℝ) := by
      apply lt_of_mul_lt_mul_left _ hT.le
      linarith [(abs_lt.mp h).2]
    exact_mod_cast this
  have h₂ : w.cell i < ⌊t/T⌋+2 := by
    have : (w.cell i:ℝ) < (⌊t/T⌋:ℝ)+2 := by
      apply lt_of_mul_lt_mul_left _ hT.le
      linarith [(abs_lt.mp h).1]
    exact_mod_cast this
  omega

/-- t 的四分之一格邻域共用这两格。 -/
theorem near_of_close (hb : 0 < b) (hst : |s-t| ≤ τ b/4) (hi : s ∈ w.window b i) :
    i ∈ w.near (τ b) (t-w.origin) := by
  have h := abs_le.mp (mem_tickWindow.mp (window_iff.mp hi))
  apply near_mem (τ_pos hb)
  rw [abs_lt]
  constructor <;> linarith [abs_le.mp hst,τ_pos hb]

def live (w : SavedWave) (b t : ℝ) :=
  (w.near (τ b) (t-w.origin)).filter (fun i => t ∈ w.window b i)

theorem live_card (w : SavedWave) (b t : ℝ) : (w.live b t).card ≤ 96 :=
  (Finset.card_filter_le _ _).trans (near_card _ _ _)

theorem mem_live (hb : 0 < b) : i ∈ w.live b t ↔ t ∈ w.window b i :=
  Finset.mem_filter.trans (and_iff_right_of_imp (near_of_close hb (by
    rw [sub_self,abs_zero]; exact (div_pos (τ_pos hb) (by norm_num)).le)))

/-- 间距不小于新格长的旧全窗，凡与新全窗相交，都在这四格内。 -/
def around (w : SavedWave) (T p : ℝ) := w.near T (p-T/2) ∪ w.near T (p+T/2)

theorem around_card (w : SavedWave) (T p : ℝ) : (w.around T p).card ≤ 192 :=
  (Finset.card_union_le _ _).trans (add_le_add (near_card _ _ _) (near_card _ _ _))

theorem around_mem (hT : 0 < T) (h : |t-T*(w.cell i:ℝ)| ≤ 4*T/3) :
    i ∈ w.around T t := by
  rw [around,Finset.mem_union]
  rcases le_total (T*(w.cell i:ℝ)) t with h' | h'
  · left; apply near_mem hT; rw [abs_lt]; constructor <;> linarith [abs_le.mp h]
  right; apply near_mem hT; rw [abs_lt]; constructor <;> linarith [abs_le.mp h]

end SavedWave

end Hexagon.Positive.Plain
