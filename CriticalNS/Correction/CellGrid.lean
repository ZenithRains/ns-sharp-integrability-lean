module

public import CriticalNS.Correction.CellIdeal
public import CriticalNS.Correction.CellCorrected
public import CriticalNS.Correction.RadiusWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 同一网格同时承载相邻振幅、离散选择和左开右闭的源平均。两端各留足窗口。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Pulse Radial
variable {B T t : ℝ} {j : ℤ}

def timeCells (T : ℝ) := Finset.Ico (-⌈T⌉ - 2) (⌈T⌉ + 3)

theorem timeCells_eq (T : ℝ) : timeCells T = grid T := by
  ext i
  rw [timeCells,grid,Finset.mem_Ico,Finset.mem_Icc]
  omega

theorem timeCells_card (hT : 0 ≤ T) : ((timeCells T).card : ℝ) ≤ 2*T+7 := by
  rw [timeCells_eq]
  exact grid_card hT

theorem timeCells_cover (hb : 0 < B) (ht : |t / τ B| ≤ T) :
    ∃ j : ↥(timeCells T), t ∈ cell (τ B) (midpoint B j) := by
  have h := τ_pos hb
  let i := ⌈t/τ B - 1/2⌉
  have hi : t/τ B - 1/2 ≤ i := Int.le_ceil _
  have hi' : (i:ℝ) < t/τ B - 1/2 + 1 := Int.ceil_lt_add_one _
  have hmem : i ∈ timeCells T := by
    rw [timeCells_eq]
    exact grid_buffer ht (abs_le.mpr (by constructor <;> linarith))
  refine ⟨⟨i,hmem⟩,?_⟩
  change τ B * (i:ℝ) - τ B/2 < t ∧ t ≤ τ B * (i:ℝ) + τ B/2
  constructor
  · linarith [(lt_div_iff₀ h).mp (show (i:ℝ)-1/2 < t/τ B by linarith)]
  · linarith [(div_le_iff₀ h).mp (show t/τ B ≤ (i:ℝ)+1/2 by linarith)]

theorem midpoint_spaced (hb : 0 < B) (I : Finset ℤ) :
    Spaced I (midpoint B) (τ B) := by
  rw [show midpoint B = (fun j : ℤ => (j:ℝ) * τ B) from funext fun _ => mul_comm _ _]
  exact spaced_integer (τ_pos hb).le I

theorem midpoint_mono (hb : 0 < B) : Monotone (midpoint B) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hij : (i:ℝ) ≤ j) (τ_pos hb).le

def gridEnd (B T : ℝ) := τ B * (T+4)

theorem timeCells_range (hb : 0 < B) (hj : j ∈ timeCells T) :
    midpoint B j ∈ Icc (-gridEnd B T) (gridEnd B T) ∧
    Ioc (lowerEdge B (midpoint B j)) (upperEdge B (midpoint B j)) ⊆
      Ioc (-gridEnd B T) (gridEnd B T) := by
  rw [timeCells_eq,grid,Finset.mem_Icc,← Int.cast_le (R := ℝ),← Int.cast_le (R := ℝ)] at hj
  push_cast at hj
  have h := τ_pos hb
  have hl := mul_le_mul_of_nonneg_left (show -(T+3) ≤ (j:ℝ) by
    linarith [Int.ceil_lt_add_one T]) h.le
  have hr := mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ T+3 by
    linarith [Int.ceil_lt_add_one T]) h.le
  unfold gridEnd midpoint lowerEdge upperEdge
  exact ⟨⟨by linarith,by linarith⟩,Ioc_subset_Ioc (by linarith) (by linarith)⟩

theorem cell_distance (hb : 0 < B) (ht : t ∈ cell (τ B) (midpoint B j)) :
    |t/τ B - j| ≤ 1/2 := by
  unfold cell midpoint at ht
  have h := τ_pos hb
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith [ht.1,ht.2]


end CriticalNS.Scheme
