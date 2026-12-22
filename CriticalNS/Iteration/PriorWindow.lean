module

public import CriticalNS.Iteration.SavedWave
public import CriticalNS.Vortex.OrbitPlacement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 旧全窗在当前时间变量下的精确长度与中心速度。只改变时间参数，中心仍在单位环面上。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {Q b l t : ℝ}
variable {b₀ l₀ s : ℝ} {w : SavedWave} {i : GridIndex w.cells}

def clockRatio (b₀ b l₀ l : ℝ) := timeUnit b l / timeUnit b₀ l₀

def priorSpacing (b₀ b l₀ l : ℝ) := τ b₀ / clockRatio b₀ b l₀ l

def tickWindow (T : ℝ) (j : ℤ) : Set ℝ := Icc (T*j-2*T/3) (T*j+2*T/3)

theorem mem_tickWindow {T : ℝ} {j : ℤ} :
    t ∈ tickWindow T j ↔ |t - T*j| ≤ 2*T/3 := by
  rw [tickWindow,mem_Icc,abs_le]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem gridWindow_tick {J : Finset ℤ} (b : ℝ) (j : GridIndex J) :
    gridWindow b j = tickWindow (τ b) j.1.val := rfl

theorem clockRatio_pos (hb₀ : 0 < b₀) (hb : 0 < b) (hl₀ : 0 < l₀) (hl : 0 < l) :
    0 < clockRatio b₀ b l₀ l := div_pos (timeUnit_pos hb hl) (timeUnit_pos hb₀ hl₀)

theorem priorSpacing_exact (hb₀ : 0 < b₀) (hB : b₀ ≤ b) (hl : 0 < l) (hL : l ≤ l₀) :
    priorSpacing b₀ b l₀ l = τ b * (l₀/l*(b/b₀))^2 ∧ τ b ≤ priorSpacing b₀ b l₀ l := by
  obtain ⟨_,h,h',_⟩ := earlier_window hb₀ hB hl hL
  rw [priorSpacing,clockRatio,div_div_eq_mul_div]
  exact ⟨h,h'⟩

theorem priorWindow_iff {J : Finset ℤ} {j : GridIndex J}
    (hb₀ : 0 < b₀) (hb : 0 < b) (hl₀ : 0 < l₀) (hl : 0 < l) :
    t ∈ tickWindow (priorSpacing b₀ b l₀ l) j.1.val ↔
      clockRatio b₀ b l₀ l*t ∈ gridWindow b₀ j := by
  let c := clockRatio b₀ b l₀ l
  have hc : 0 < c := clockRatio_pos hb₀ hb hl₀ hl
  rw [gridWindow_tick,mem_tickWindow,mem_tickWindow,priorSpacing]
  change |t-τ b₀/c*j.1.val| ≤ 2*(τ b₀/c)/3 ↔ |c*t-τ b₀*j.1.val| ≤ _
  rw [← mul_le_mul_iff_right₀ hc,← abs_of_pos hc,← abs_mul,abs_of_pos hc,
    mul_sub,← mul_assoc c (τ b₀/c),mul_div_cancel₀ _ hc.ne']
  field_simp

def SavedWave.position (w : SavedWave) (b₀ b l₀ l : ℝ) (i : GridIndex w.cells) (t : ℝ) :=
  scaledWrap l₀ (w.path i (clockRatio b₀ b l₀ l * t))

theorem prior_speed_exact (hb₀ : 0 < b₀) (hB : b₀ ≤ b) (hl : 0 < l) (hL : l ≤ l₀) (C : ℝ) :
    l₀ * (C/τ b₀) * clockRatio b₀ b l₀ l =
      l * (C * ((b₀/b)^2/(l₀/l)/τ b)) := by
  have h := earlier_window hb₀ hB hl hL
  change l₀ * (C/τ b₀) * (timeUnit b l / timeUnit b₀ l₀) = _
  rw [← h.2.2.2.1,← h.1]
  field_simp


theorem SavedWave.Valid.moving (h : w.Valid Q b₀ l₀) (hi : i ∈ w.reps)
    (hb₀ : 0 < b₀) (hB : b₀ ≤ b) (hl : 0 < l) (hL : l ≤ l₀) :
    TorusLipschitzOn l ((gridHeight Q+1)/τ b)
      (tickWindow (priorSpacing b₀ b l₀ l) i.1.val) (w.position b₀ b l₀ l i) := by
  have hb := hb₀.trans_le hB
  have hl₀ := hl.trans_le hL
  have hv := gridHeight_pos Q
  have hτ := τ_pos hb₀
  have hc := clockRatio_pos hb₀ hb hl₀ hl
  intro s hs t ht
  have hk := (h.speed i hi).dist_le_mul _ ((priorWindow_iff (j := i) hb₀ hb hl₀ hl).mp hs)
    _ ((priorWindow_iff (j := i) hb₀ hb hl₀ hl).mp ht)
  rw [Real.coe_toNNReal _ (by positivity),Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hc] at hk
  refine (flatDist_scaledWrap_le hl₀ _ _).trans
    ((mul_le_mul_of_nonneg_left hk hl₀.le).trans ?_)
  rw [← mul_assoc,← mul_assoc,prior_speed_exact hb₀ hB hl hL]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hl.le) (abs_nonneg _)
  have hs' := (earlier_window hb₀ hB hl hL).2.2.2
  rw [← hs'.1]
  exact (mul_le_mul_of_nonneg_left hs'.2 (by positivity)).trans_eq (by ring)


end CriticalNS.Scheme
