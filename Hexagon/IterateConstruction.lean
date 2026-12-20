module

public import Hexagon.IterateStep
public import Hexagon.IterateSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 从任意允许的能量曲线实际构造增量序列。不预设解的存在、峰值或能量迭代可行性。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace Prior
open scoped NNReal ENNReal
variable {n N : ℕ} {E : ℝ → ℝ} {c T p κ ρ₀ d Q : ℝ} {K : ℝ≥0}

def Iterates (E : ℝ → ℝ) (c : ℝ) (N : ℕ) (w : ℕ → Velocity) :=
  let d := 1+supEnergy E
  (∀ n, ∃ s : Stage E c N n, approx w n = s.velocity) ∧
  (∀ n, StepPeak d N n E (w n)) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ n, IncrementBounds C (B N n) (L d γ₁ N n) (m N n) (w n)

theorem construct (hE : LipEnergy E)
    (hc : 0 < c) (hsmall : c * √(1+supEnergy E) < 1/40) :
    ∀ᶠ N in atTop, ∃ w, Iterates E c N w := by
  obtain ⟨K,hK⟩ := hE.2.2
  obtain ⟨T,hT,hbound⟩ := support_bound hE
  filter_upwards [eventual_stage_step hE hK hc hsmall (zero_le_one.trans hT) hbound
    (by norm_num : (0:ℝ) < 1/32) (by norm_num : (2:ℝ)*(1/32) ≤ 1/8)
    (by norm_num) zero_lt_one] with N hs
  obtain ⟨w,hw,hstate⟩ := series_of_stage_step hE hs
  exact ⟨w,hstate,fun n => (hw n).1,_,gridIncrementCost_pos _ _ _ _,fun n => (hw n).2⟩

variable {w : ℕ → Velocity}

theorem Iterates.peaks (h : Iterates E c N w) (hE : LipEnergy E) {t : ℝ} (ht : 0 < E t) :
    HasPeaks (B N) (L (1+supEnergy E) γ₁ N) w t := by
  obtain ⟨_,hpeak,C,hC,hb⟩ := h
  exact hasPeaks_of_steps (start_pos hE) hC.le (fun n => (hb n).top)
    (Eventually.of_forall hpeak) ht

theorem Iterates.rough (h : Iterates E c N w) (hE : LipEnergy E) {t : ℝ} (ht : 0 < E t) :
    ¬ WeakThree (limitField w t) := by
  obtain ⟨_,hpeak,C,hC,hb⟩ := h
  exact rough_of_steps (start_pos hE) hC (fun n => (hb n).continuous)
    (fun n t => by rw [← B_mul_L]; exact (hb n).two t)
    (fun n => (hb n).top) (Eventually.of_forall hpeak) ht

end Hexagon.Positive
