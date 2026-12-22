module

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.PriorHistory
public import CriticalNS.Iteration.GridWaveLayer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 在实际历史给定的漂移中同时选出新中心。漂移常数与频带、选项、代数和时间无关。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}
variable {ι : Type} {z : ↥J → OptionSpace ι} {e G E : ℝ → ℝ}
    {D a c ℓ M : ℝ} {u : ι → ℝ} {V : Velocity} {w : Fin n → SavedWave}


namespace Prior

theorem eventual_motion {K : ℝ≥0} (hE : LipEnergy E) (hK : LipschitzWith K E)
    (hc : 0 < c) (hsmall : c * √(1+supEnergy E) < 1/40) (hd : 0 < d) (Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
      {u : ι → ℝ} {ℓ : ℝ} {W Y : Velocity} {A : ℝ → Residual}
      {w : Fin n → SavedWave} {Z : Fin n → Velocity},
      let b := pace.B N n
      let l := pace.L d γ₁ N n
      let a := pace.δ d γ₁ N n
      LocatedInput n E c a W Y →
      PhysicalBounds E b a (pace.ρ N n) (projectVelocity W) (projectVelocity Y) A →
      History pace w Z Q d γ₁ N (projectVelocity W) →
      (∀ k, 0 < u k) →
      (∀ i : ↥J, (1/l) * flatDist (anchor (z i).1) 0 ≤
        layer n (shellRadius E c b a (midpoint b i)) 7) →
      η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ →
      ∃ X, Motion pace w d γ₁ N Q u (η b γ₁) (energyAt E b a)
        (gapAt E (projectVelocity W) b a) z (drift pace w Z Q d γ₁ N) ℓ X := by
  have hF := (add_pos one_pos (wideValue_pos Q)).le
  filter_upwards [eventual_ideal_grid (pace := pace) hd γ₁_pos.le Q,eventual_grid_drift (pace := pace) hF,
    pace.eventually_η_small γ₁_pos, pace.eventually_scaled_lip hK hd γ₁_pos.le (by linarith [γ₁_lt_one_fifteenth])]
    with N hplace hmove hη he
  intro n ι J z u ℓ W Y A w Z b l a h hp history hu hbase hℓ hℓ'
  have hb := pace.B_pos N n
  have ha := pace.δ_pos hd γ₁ N n
  have hl := pace.L_pos hd γ₁ N n
  have hg (s) := (gapAt_mem (b := b) ha hp.energy_gap s).2.1
  have hg₀ := h.gap_rate hp hb hl (pace.B_mul_L d γ₁ N n) (velocityCost_pos Q).le
    (hη n) (pace.ρ_pos N n).le (pace.ρ_le_one N n) hK.continuous (he n)
    (history.top hd γ₁_pos.le)
  have hA := gridAmplitude_uniform hb ha hu (hη n) hp.energy_gap (he n) hg₀ Q z
  have hB := anchor_bound hE hc hsmall hb ha (pace.B_mul_L d γ₁ N n) hl hbase
  have h₀ := hplace n w history.valid z hu (η_pos hb γ₁) hg
    (fun i => (hA i).continuous.continuousOn) hB hℓ hℓ'
  obtain ⟨ht,hs,_,hf,hh⟩ := drift_good (pace := pace) history.valid history.good hd γ₁_pos.le
  exact h₀.flow hd (fun i => (hA i).continuous.continuousOn) ht (fun t => (hs t).1)
    hf hh (hmove n)

end Prior

end CriticalNS.Scheme
