module

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.IterateData
public import CriticalNS.Iteration.GridPeakStep
public import CriticalNS.Iteration.DampedIncrementGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform base-frequency selection across all stages: each inductive step constructs
the velocity perturbation, transported orbits, energy profile, and next-stage state
from a single synchronized grid choice. -/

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

theorem eventual_stage_step (hE : LipEnergy E) (hK : LipschitzWith K E)
    (hc : 0 < c) (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hp : 0 < p) (hκ : 2*p ≤ κ) (hκ' : κ < 1/4) (hρ : 0 < ρ₀) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ s : Stage pace E c N n,
      ∃ (s' : Stage pace E c N (n+1)) (u : Velocity), s'.velocity = s.velocity + u ∧
        StepPeak pace (1+supEnergy E) N n E u ∧
        IncrementBounds (gridIncrementCost 2 (1+supEnergy E)
          (amplitudePrice (velocityCost 2)) hκ') (pace.B N n) (pace.L (1+supEnergy E) γ₁ N n) (m N n) u := by
  let d := 1+supEnergy E
  have hd := start_pos hE
  have hC := (velocityCost_pos 2).le
  have hF := (add_pos one_pos (wideValue_pos 2)).le
  have hH := (add_pos one_pos (wideGradient_pos 2)).le
  have hκ₀ : 0 < κ := (by positivity : 0 < 2*p).trans_le hκ
  filter_upwards [eventual_input_grid (pace := pace) hE hd hc hsmall hT hbound hC hp hκ hκ' hρ,
    eventual_grid_increment (pace := pace) hE hc hsmall hT hbound (amplitudePrice_nonneg hC) hp hκ₀ hκ',
    eventual_grid_peak (pace := pace) hd 2 hbound,eventual_motion (pace := pace) hE hK hc hsmall hd 2,
    eventual_grid_corrected (pace := pace) hE hK hc hsmall hT hbound hC hF hH hp hκ₀ hκ' hρ]
    with N hgrid hinc hpeak hflow hstep
  intro n s
  let ctx : Pace.StepContext pace d γ₁ γ₂ N n := ⟨hd⟩
  let r := gridEnd ctx.b (T / spacing ctx.b ctx.a)
  have hab : -r ≤ r := window_order hT ctx.b_pos ctx.a_pos
  have hwin : Icc (-r) r ⊆ Icc (-r) r := Subset.rfl
  obtain ⟨k,j,hj,hk,hℓ,hℓ',h₁,h₂,h₃,hoptions⟩ := hgrid n
  let d₀ := wavelength ctx.D j
  have hd₀ : 0 < d₀ := zero_lt_one.trans_le h₁
  have hw : η ctx.b γ₂ ≤ wavelength d₀ (k-j) := hℓ.trans_eq h₃.symm
  obtain ⟨z,hz,hbase,F',_,heF,_,hf,hs,R,S,B₀,Z,hS,heR,heZ⟩ :=
    hoptions s.located s.physical (s.top hE) (-r) r hwin
  obtain ⟨X,hX⟩ := hflow n s.located s.physical s.history (gridBand_pos hd₀ (k-j))
    hbase hℓ hℓ'.le
  obtain ⟨K₀,hk₀,hrot⟩ := grid_kernel ctx.b_pos
  obtain ⟨_,hV,h₀,h₁',h₂'⟩ := drift_good (pace := pace) s.history.valid s.history.good hd γ₁_pos.le
  obtain ⟨h',g',hu,hvalid,hproj,hM,hZ,hgood⟩ :=
    hstep n k (k-j) d₀ (-r) r hℓ hℓ' hd₀ hw hab hwin s.located s.physical
      (s.top hE) hz hbase heF hf hs hk₀ hrot hV h₀ h₁' h₂' s.history.valid
      (s.history.split hd) hX Z hS (fun t ht => (heR t ht).1) heZ
  have hi := hinc n k (-r) r hℓ hℓ'.le hwin Z hvalid hproj hM.trace hZ.trace
  have hx := hpeak n (k-j) s.physical.energy_gap hk₀ hvalid hX.separated hgood
  rw [hproj] at hu hi
  have hnext := s.history.next hvalid hgood hu
  exact ⟨⟨_,_,_,_,_,h',g',hnext⟩,_,hu,hx,hi⟩

end CriticalNS.Scheme
