module

public import Hexagon.Vortex.PrimaryPaths
public import Hexagon.Vortex.ChoiceLaw
public import Hexagon.Vortex.StressAction
public import Hexagon.Vortex.BandStress

public import Hexagon.Scales.BandDepth
public import Hexagon.Vortex.BandStressMass
public import Hexagon.Transport.DampedDyadic
public import Hexagon.Vortex.CompensationCore
public import Hexagon.Transport.PrimaryEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 对任意固定正 γ 统一控制所有时间格的主脉冲占用率。取 γ 时同时容纳 24 个副本。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Pulse
open scoped ENNReal
variable {d g q D γ : ℝ}

def amplitudeFactor : ℝ := 1/(384*CV)

theorem amplitudeFactor_pos : 0 < amplitudeFactor := by
  have h := CV_pos
  unfold amplitudeFactor
  positivity

theorem primaryWeight_le {r : ℕ} (hr : r ≤ 24) (Q : ℝ) (hd : 0 < d) :
    weight r CV amplitudeFactor (travelLength Q d) ∈ Icc (0:ℝ) (1/16) :=
  small_weight hr CV_pos (travelLength_unit _ hd) ⟨amplitudeFactor_pos.le, le_rfl⟩

def gridBand (D : ℝ) (k : ℕ) (b : Fin (k+1)) := wavelength D b.val

theorem gridBand_pos (hD : 0 < D) (k : ℕ) (b : Fin (k+1)) : 0 < gridBand D k b :=
  wavelength_pos hD _

end Hexagon.Positive
