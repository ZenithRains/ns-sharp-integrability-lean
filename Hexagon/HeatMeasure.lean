module

public import Hexagon.VectorPolar
public import Hexagon.HeatStress
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 引理 2.2 的向量测度和张量测度版本。势的输入取测度本身，物理体积不再归一化。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Fourier

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Topology Real

def measurePotential (D d ν : ℝ) (σ : VectorMeasure Torus Vec) [IsFiniteMeasure σ.variation] :=
  physicalPotential D d ν σ.variation (polarField σ)

def measureTensor (σ : VectorMeasure Torus StressSpace) [IsFiniteMeasure σ.variation] :
    TensorField := fun i j x => polarField σ x j i

theorem tensorValue_measureTensor (σ : VectorMeasure Torus StressSpace)
    [IsFiniteMeasure σ.variation] : tensorValue (measureTensor σ) = polarField σ := by
  ext x j i
  rfl

def measureStressPotential (D d ν : ℝ) (σ : VectorMeasure Torus StressSpace)
    [IsFiniteMeasure σ.variation] :=
  physicalStressPotential D d ν σ.variation (measureTensor σ)

variable {c D d ν t : ℝ}

theorem measurePotential_estimates (hc : c < 1/4) (n j : ℕ) :
    ∃ C > (0:ℝ), ∀ i ≤ n, ∀ js : List Axis, js.length = j →
      ∀ {D d ν t : ℝ}, 0 < d → 0 < D → 0 ≤ ν*t →
      ∀ (σ : VectorMeasure Torus Vec) [IsFiniteMeasure σ.variation],
        physicalL1 D (physicalMixed D i js (measurePotential D d ν σ) t) ≤
          C * d * heatFactor d (ν/d^2) t c i j * σ.variation.real univ ∧
        ∀ x, ‖physicalMixed D i js (measurePotential D d ν σ) t x‖ ≤
          C * (d / d^3) * heatFactor d (ν/d^2) t c i j * σ.variation.real univ := by
  obtain ⟨C,hC,h⟩ := physicalPotential_estimates hc n j
  refine ⟨C,hC,?_⟩
  intro i hi js hj D d ν t hd hD ht σ hσ
  simpa only [measurePotential,polarField_mass] using h i hi js hj hd hD ht (polarField_integrable σ)

theorem measureStress_estimates (hc : c < 1/4) (n j : ℕ) :
    ∃ C > (0:ℝ), ∀ i ≤ n, ∀ js : List Axis, js.length = j →
      ∀ {D d ν t : ℝ}, 0 < d → 0 < D → 0 ≤ ν*t →
      ∀ (σ : VectorMeasure Torus StressSpace) [IsFiniteMeasure σ.variation],
        physicalL1 D (physicalMixed D i js (measureStressPotential D d ν σ) t) ≤
          C * heatFactor d (ν/d^2) t c i j * σ.variation.real univ ∧
        ∀ x, ‖physicalMixed D i js (measureStressPotential D d ν σ) t x‖ ≤
          C / d^3 * heatFactor d (ν/d^2) t c i j * σ.variation.real univ := by
  obtain ⟨C,hC,h⟩ := physicalStress_estimates hc n j
  refine ⟨C,hC,?_⟩
  intro i hi js hj D d ν t hd hD ht σ hσ
  have hR : Integrable (tensorValue (measureTensor σ)) σ.variation := by
    rw [tensorValue_measureTensor]
    exact polarField_integrable σ
  simpa only [measureStressPotential,tensorMass,tensorValue_measureTensor,polarField_mass]
    using h i hi js hj hd hD ht hR

end Hexagon.Fourier
