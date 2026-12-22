module

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.PriorMotion
public import CriticalNS.Iteration.InputGrid
public import CriticalNS.Iteration.GridCorrectedAdvance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 归纳状态只记录下一步实际读取的原像、余项和分代历史。增量的积分界和峰值下界在状态之间验证。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace Prior
open scoped NNReal ENNReal
variable {n N : ℕ} {E : ℝ → ℝ} {c T p κ ρ₀ d Q : ℝ} {K : ℝ≥0}

structure Stage (E : ℝ → ℝ) (c : ℝ) (N n : ℕ) where
  W : Velocity
  Y : Velocity
  A : ℝ → Residual
  waves : Fin n → SavedWave
  corr : Fin n → Velocity
  located : LocatedInput n E c (pace.δ (1+supEnergy E) γ₁ N n) W Y
  physical : PhysicalBounds E (pace.B N n) (pace.δ (1+supEnergy E) γ₁ N n) (pace.ρ N n)
    (projectVelocity W) (projectVelocity Y) A
  history : History pace waves corr 2 (1+supEnergy E) γ₁ N (projectVelocity W)

def Stage.velocity {pace : Pace} (s : Stage pace E c N n) := projectVelocity s.W

def Stage.initial (hE : LipEnergy E) (c : ℝ) (N : ℕ) : Stage pace E c N 0 where
  W := 0
  Y := 0
  A := 0
  waves := Fin.elim0
  corr := Fin.elim0
  located := LocatedInput.zero _ _ _ _
  physical := by rw [pace.δ_zero]; exact PhysicalBounds.initial hE (pace.B_pos _ _) _
  history := by
    rw [show projectVelocity 0 = 0 from funext fun _ => leray_null]
    exact Prior.empty pace _ _ _ _

theorem Stage.initial_velocity (hE : LipEnergy E) (c : ℝ) (N : ℕ) :
    (initial pace hE c N).velocity = 0 :=
  funext fun _ => leray_null

theorem Stage.top {pace : Pace} (hE : LipEnergy E) (s : Stage pace E c N n) (t : ℝ) (x : Torus) :
    ‖s.velocity t x‖ ≤ velocityCost 2 * pace.peakLevel (1+supEnergy E) γ₁ N n :=
  s.history.top (start_pos hE) γ₁_pos.le t x

theorem window_order {b a : ℝ} (hT : 0 ≤ T) (hb : 0 < b) (ha : 0 < a) :
    -gridEnd b (T / spacing b a) ≤ gridEnd b (T / spacing b a) := by
  have := div_nonneg hT (spacing_pos hb ha).le
  have := τ_pos hb
  unfold gridEnd
  exact neg_le_self (by positivity)

theorem grid_kernel {b : ℝ} (hb : 0 < b) :
    ∃ W : Hill.Kernel, W.rOut ≤ 1/b^4 ∧
      ∀ g y, W.normed volume (rotate g y) = W.normed volume y := by
  have hk : 0 < 1/b^4 := by positivity
  exact ⟨Hill.bump hk,le_rfl,fun g => bump_normed_isometry hk (rotate g)⟩

end CriticalNS.Scheme
