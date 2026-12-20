module

public import Hexagon.IterateData
public import Hexagon.DampedIncrementBounds
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 将单步存在性迭代为同一列增量。有限部分和同时满足能量、零均值和旋度支撑条件。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace Prior
open scoped NNReal ENNReal
variable {n N : ℕ} {E : ℝ → ℝ} {c T p κ ρ₀ d Q : ℝ} {K : ℝ≥0}

theorem series_of_stage_step (hE : LipEnergy E) {P : ℕ → Velocity → Prop}
    (hstep : ∀ n : ℕ, ∀ s : Stage E c N n,
      ∃ (s' : Stage E c N (n+1)) (u : Velocity), s'.velocity = s.velocity + u ∧ P n u) :
    ∃ w : ℕ → Velocity, (∀ n, P n (w n)) ∧
      ∀ n, ∃ s : Stage E c N n, approx w n = s.velocity := by
  choose nextStage inc he hp using hstep
  let s : ∀ n, Stage E c N n := Nat.rec (motive := Stage E c N) (Stage.initial hE c N) nextStage
  let w := fun n => inc n (s n)
  refine ⟨w,fun n => hp n (s n),fun n => ⟨s n,?_⟩⟩
  induction n with
  | zero => exact (approx_zero w).trans (Stage.initial_velocity hE c N).symm
  | succ n ih =>
    rw [approx_succ,ih]
    exact (he n (s n)).symm

theorem Stage.gap_bound (s : Stage E c N n) (hE : LipEnergy E) (t : ℝ) :
    0 ≤ E t - energy s.velocity t ∧
      E t - energy s.velocity t ≤ 10 * δ (1+supEnergy E) γ₁ N n := by
  obtain ⟨_,hi,hl⟩ := s.physical.energy_gap t
  exact ⟨(le_min (hE.1 t) (δ_pos (start_pos hE) γ₁ N n).le).trans hi,hl⟩

theorem Stage.mean_zero (s : Stage E c N n) : MeanZero s.velocity :=
  fun t => integral_leray (s.located.trace.smooth t)

theorem Stage.localized (s : Stage E c N n) (hc : 0 < c) (t : ℝ) :
    CurlOff {x | flatDist x 0 ≤ 3 / 4 * (c * √(E t))} (s.velocity t) := by
  apply (curlOff_leray_iff (s.located.trace.smooth t) _).mpr
  apply curlOff_of_compact
  intro x hx
  apply s.located.outside t x
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (beta_mem n).2.le (by positivity)).trans_lt
    (lt_of_not_ge hx)

end Hexagon.Positive
