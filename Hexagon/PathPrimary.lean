module

public import Hexagon.PathTorus
public import Hexagon.PrimaryImpulse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 单条主轨道上的实际向量测度。冲量预算不含路程，张量预算与路程成正比。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped Pulse ChoiceSpace
open scoped ENNReal RealInnerProductSpace ContDiff Topology Real

variable {D γ τ ℓ s a b : ℝ}

theorem single_measures (D : ℝ) (hγ : 0 < γ) (hl : 0 < ℓ) (hτ : 0 < τ)
    (e : Dir) (y : Torus) (ha : a ≤ s-τ/4) (hb : s+τ/4 ≤ b) :
    let X := orbitPath D y (wavePath ℓ τ s e 0)
    let A := waveAmplitude ℓ τ s
    let m := 2*π*primaryRadius γ τ ℓ^3
    let hab : a ≤ b := by linarith
    let F := impulseMeasure hab X A (direction e) m
    let S := pathStress hab X A (direction e) m
    F.variation univ ≤ ENNReal.ofReal (2*π*γ*τ*primaryVariation) ∧
      S.variation univ = ENNReal.ofReal (2*π*γ*ℓ*τ*c₂) ∧
      ∀ φ : SpatialTest, vectorPairing F φ.val = singleSource D γ ℓ τ e y φ ∧
        vectorPairing S (stressTest D φ) = singleSource D γ ℓ τ e y φ := by
  have h₁ : waveAmplitude ℓ τ s a = 0 := wave_zero hτ ℓ
    ((by linarith : τ/4 ≤ -(a-s)).trans (neg_le_abs _))
  have h₂ : waveAmplitude ℓ τ s b = 0 := wave_zero hτ ℓ
    ((by linarith : τ/4 ≤ b-s).trans (le_abs_self _))
  have hab : a ≤ b := by linarith
  have hX := wave_motion ℓ τ s e 0 (Icc a b)
  have hA := wave_ac ℓ τ s a b
  obtain ⟨hf,hs⟩ := orbitPath_variation hab hX hA (direction_norm e)
    (primaryRadius_pos hγ hl hτ).le D y
  rw [wave_force_window hτ hl hγ ha hb] at hf
  rw [wave_stress_cost hτ hl hγ ha hb] at hs
  refine ⟨hf,hs,fun φ => ?_⟩
  rw [single_window D hγ hl hτ e y ha hb]
  exact ⟨orbitPath_force hab hX hA D _ y φ,orbitPath_stress hab hX hA h₁ h₂ D _ y φ⟩

end Hexagon.Positive
