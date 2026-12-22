module

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.IterateStep
public import CriticalNS.Iteration.IterateSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inductive Stage-Increment Sequence Construction

Constructs the infinite sequence of smooth stage velocity increments `{w_n}_{n ≥ 0}` from any
admissible compactly supported Lipschitz energy profile `E`, together with core peak lower bounds
and scale-sharp increment norm bounds.
-/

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

/-- Complete inductive stage-increment realization at base threshold `N`:
partial sums match stage velocities `s_n.velocity`, each step realizes a concentrated core peak,
and all increments obey uniform physical norm budgets. -/
structure Iterates (E : ℝ → ℝ) (c : ℝ) (N : ℕ) (w : ℕ → Velocity) : Prop where
  stages : ∀ n, ∃ s : Stage pace E c N n, approx w n = s.velocity
  step_peaks : ∀ n, StepPeak pace (1 + supEnergy E) N n E (w n)
  increment_bounds : ∃ C : ℝ, 0 < C ∧
    ∀ n, IncrementBounds C (pace.B N n) (pace.L (1 + supEnergy E) γ₁ N n) (m N n) (w n)

theorem construct (hE : LipEnergy E)
    (hc : 0 < c) (hsmall : c * √(1 + supEnergy E) < 1 / 40) :
    ∀ᶠ N in atTop, ∃ w, Iterates pace E c N w := by
  obtain ⟨K, hK⟩ := hE.lipschitz
  obtain ⟨T, hT, hbound⟩ := support_bound hE
  filter_upwards [eventual_stage_step (pace := pace) hE hK hc hsmall (zero_le_one.trans hT) hbound
    (by norm_num : (0 : ℝ) < 1 / 32) (by norm_num : (2 : ℝ) * (1 / 32) ≤ 1 / 8)
    (by norm_num) zero_lt_one] with N hs
  obtain ⟨w, hw, hstate⟩ := series_of_stage_step (pace := pace) hE hs
  exact ⟨w, ⟨hstate, fun n => (hw n).1, ⟨_, gridIncrementCost_pos _ _ _ _, fun n => (hw n).2⟩⟩⟩

variable {w : ℕ → Velocity}

theorem Iterates.peaks {pace : Pace} (h : Iterates pace E c N w) (hE : LipEnergy E)
    {t : ℝ} (ht : 0 < E t) :
    HasPeaks (pace.B N) (pace.L (1 + supEnergy E) γ₁ N) w t := by
  obtain ⟨C, hC, hb⟩ := h.increment_bounds
  exact hasPeaks_of_steps (pace := pace) (start_pos hE) hC.le (fun n => (hb n).top)
    (Eventually.of_forall h.step_peaks) ht

theorem Iterates.rough {pace : Pace} (h : Iterates pace E c N w) (hE : LipEnergy E)
    {t : ℝ} (ht : 0 < E t) :
    ¬ WeakThree (limitField w t) := by
  obtain ⟨C, hC, hb⟩ := h.increment_bounds
  exact rough_of_steps (pace := pace) (start_pos hE) hC (fun n => (hb n).continuous)
    (fun n t => by rw [← pace.B_mul_L]; exact (hb n).two t)
    (fun n => (hb n).top) (Eventually.of_forall h.step_peaks) ht

end CriticalNS.Scheme
