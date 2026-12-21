module

public import Hexagon.CommonGradient
public import Hexagon.RegularityHolder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! 引言的两个比较指数。只考察本文处方解的正则性，不涉及两个速度迹的逼近。 -/

@[expose] public section
noncomputable section
namespace Hexagon

open MeasureTheory

variable {E : ℝ → ℝ} {u : Velocity}

def comparisonP : ℝ := 6/5 + 5 * (10:ℝ)⁻¹ ^ 5
def comparisonQ : ℝ := 3 * comparisonP / (3-comparisonP)

theorem comparison_values :
    comparisonP = 24001/20000 ∧ comparisonQ = 72003/35999 ∧
      comparisonQ = 2+5/35999 ∧
      3/2 - comparisonP = 5999/20000 ∧ 3-comparisonQ = 35994/35999 ∧
      3/comparisonQ - 1 = 35994/72003 := by
  norm_num [comparisonQ,comparisonP]

theorem comparison_embedding (h : ContinuousW1p comparisonP u) :
    ContinuousLp comparisonQ u :=
  Sobolev.continuous_embedding (by norm_num [comparisonP]) (by norm_num [comparisonP]) h

theorem Profile.comparison (h : Profile E u) :
    ContinuousW1p comparisonP u ∧ ContinuousLp comparisonQ u := by
  have hg := h.2.2.2.2.2.1 comparisonP (by norm_num [comparisonP]) (by norm_num [comparisonP])
  exact ⟨hg,comparison_embedding hg⟩

theorem Profile.comparison_holder (h : Profile E u) (hE : HasCompactSupport E)
    {α : ℝ} (hα : 0 < α) (ht : α < 5999/24001) : Regularity.HolderTimeLp α comparisonQ u := by
  apply Regularity.profile_holder h hE (by norm_num [comparisonQ,comparisonP])
    (by norm_num [comparisonQ,comparisonP]) (by linarith)
  rw [comparison_values.2.2.2.2.2]
  linarith

end Hexagon
