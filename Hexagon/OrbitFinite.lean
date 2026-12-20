module

public import Hexagon.CellPosition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 至多使用投影测试维数加一份实际选项。完整冲量、均值和中心化冲量各自保持群对称性。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Directions ChoiceSpace
open scoped ENNReal
variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
    [DiscreteTopology ι] [BorelSpace ι]
    {D γ Q τ R a b ℓ B : ℝ} {A : Unit ⊕ ι → ℝ → ℝ} {d : ι → ℝ}

theorem finite_orbits (μ : Measure (Primary ι)) [IsProbabilityMeasure μ]
    (hab : a ≤ b) (hA : ∀ i, Continuous (A i))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b)
    (ha : ∀ i, A i a = 0) (hb : ∀ i, A i b = 0)
    (hD : 0 < D) (hg : 0 < γ) (ht : 0 < τ) (hR : 0 ≤ R)
    (hd : ∀ b, 0 < d b) (hℓ : 0 < ℓ) (hB : 0 ≤ B)
    (hf : ∀ i, forcePrice γ τ R a b (A i) ≤ B)
    (hs : ∀ i, stressPrice γ Q τ R a b (A i) ≤ B) :
    let q := orbitOption hab hA hac D γ Q τ R d
    let J := residualAverage (meanResidual μ (primarySource D γ Q τ d)
      (primarySource_continuous D γ Q τ d))
    let G := fun o => q o - J
    (∀ φ : SpatialTest, (∫ o, q o φ ∂optionLaw μ) = J φ) ∧
    (∀ o, EquivariantResidual (G o)) ∧
    ∃ (n : ℕ) (o : Fin n → OptionSpace ι) (p : Fin n → ℝ),
      n ≤ Module.finrank ℝ (bandTests (freqBall (ℓ/D) 2)) + 1 ∧
      (∀ i, o i ∈ (optionLaw μ).support) ∧ (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, forceNorm (G (o i)) ≤ ENNReal.ofReal (2*B)) ∧
      (∀ i, stressNorm D (G (o i)) ≤ ENNReal.ofReal (2*B)) ∧
      ∀ φ ∈ bandTests (freqBall (ℓ/D) 2), (∑ i, p i • G (o i)) φ = 0 := by
  let q := orbitOption hab hA hac D γ Q τ R d
  let J := residualAverage (meanResidual μ (primarySource D γ Q τ d)
    (primarySource_continuous D γ Q τ d))
  have hq := option_continuous hab hA hac ha hb D γ Q τ R d
  have he := option_mean hab hA hac ha hb μ D γ Q τ R d
  have he' : meanResidual (optionLaw μ) q hq = J := by ext φ; exact he φ
  have bound := option_bounds hab hA hac ha hb hD hg Q ht hR hd
  refine ⟨he,?_,?_⟩
  · intro o g
    rw [map_sub, option_equivariant hab hA hac D γ Q τ R d o g, residualAverage_equivariant]
  · have h := finite_centered (μ := optionLaw μ) hD hℓ hB hq
      (fun o _ => (bound o).1.trans (ENNReal.ofReal_le_ofReal (hf _)))
      (fun o _ => (bound o).2.trans (ENNReal.ofReal_le_ofReal (hs _)))
    rw [he'] at h
    exact h


end Hexagon.Positive
