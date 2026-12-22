module

public import CriticalNS.Correction.OrbitLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 第 5 节的完整选项。补偿振幅只依赖离散主类型，位置与连续方向不参与振幅选择。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Directions ChoiceSpace
open scoped ENNReal
variable {ι : Type*} {a b : ℝ} {A : Unit ⊕ ι → ℝ → ℝ}

def kind : Primary ι → Unit ⊕ ι := value (Sum.inl ()) fun p _ => Sum.inr p.1

theorem kind_continuous [TopologicalSpace ι] [DiscreteTopology ι] :
    Continuous (kind (ι := ι)) := value_continuous _ fun _ => continuous_const

abbrev OptionSpace (ι : Type*) := Primary ι × UnitVector

def compensation (hab : a ≤ b) (hA : ∀ i, Continuous (A i))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b) (D R : ℝ) (o : OptionSpace ι) : Residual :=
  radialImpulse hab (hA (kind o.1)) (hac (kind o.1)) D R o.2

def orbitOption (hab : a ≤ b) (hA : ∀ i, Continuous (A i))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b) (D γ Q τ R : ℝ) (d : ι → ℝ)
    (o : OptionSpace ι) : Residual :=
  residualOrbit (primarySource D γ Q τ d o.1 + compensation hab hA hac D R o)

theorem option_equivariant (hab : a ≤ b) (hA : ∀ i, Continuous (A i))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b) (D γ Q τ R : ℝ) (d : ι → ℝ)
    (o : OptionSpace ι) : EquivariantResidual (orbitOption hab hA hac D γ Q τ R d o) :=
  residualOrbit_equivariant _

variable [TopologicalSpace ι] [DiscreteTopology ι]
    (hab : a ≤ b) (hA : ∀ i, Continuous (A i)) (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b)
    (ha : ∀ i, A i a = 0) (hb : ∀ i, A i b = 0)

include ha hb in
theorem compensation_continuous (D R : ℝ) (φ : SpatialTest) :
    Continuous fun o => compensation hab hA hac D R o φ := by
  have hi : Continuous (fun p : (Unit ⊕ ι) × UnitVector =>
      radialImpulse hab (hA p.1) (hac p.1) D R p.2 φ) :=
    continuous_prod_of_discrete_left.mpr fun i =>
      radialImpulse_continuous hab (hA i) (hac i) (ha i) (hb i) D R φ
  exact hi.comp ((kind_continuous.comp continuous_fst).prodMk continuous_snd)

include ha hb in
theorem option_continuous (D γ Q τ R : ℝ) (d : ι → ℝ) (φ : SpatialTest) :
    Continuous fun o => orbitOption hab hA hac D γ Q τ R d o φ := by
  apply continuous_orbit _ φ
  intro ψ
  exact ((primarySource_continuous D γ Q τ d ψ).comp continuous_fst).add
    (compensation_continuous hab hA hac ha hb D R ψ)

variable [MeasurableSpace ι] [Fintype ι] [BorelSpace ι]

def optionLaw (μ : Measure (Primary ι)) : Measure (OptionSpace ι) :=
  (orbitLaw μ blank).prod sphereLaw

instance option_probability (μ : Measure (Primary ι)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (optionLaw μ) :=
  inferInstanceAs (IsProbabilityMeasure ((orbitLaw μ blank).prod sphereLaw))

include ha hb in
theorem option_mean (μ : Measure (Primary ι)) [IsProbabilityMeasure μ]
    (D γ Q τ R : ℝ) (d : ι → ℝ) (φ : SpatialTest) :
    (∫ o, orbitOption hab hA hac D γ Q τ R d o φ ∂optionLaw μ) =
      residualAverage (meanResidual μ (primarySource D γ Q τ d)
        (primarySource_continuous D γ Q τ d)) φ := by
  have hc := primarySource_continuous D γ Q τ d
  have hu := compensation_continuous hab hA hac ha hb D R
  have hz (o : Primary ι) (ψ : SpatialTest) :
      (∫ y, residualOrbit (compensation hab hA hac D R (o,y)) ψ ∂sphereLaw) = 0 :=
    orbit_zero (q := fun y => compensation hab hA hac D R (o,y))
      (fun χ => (hu χ).comp (continuous_const.prodMk continuous_id))
      (radialImpulse_zero hab (hA (kind o)) (hac (kind o)) D R) ψ
  simp only [orbitOption,map_add,optionLaw]
  exact (attach_mean (μ := orbitLaw μ blank) (q := fun p => residualOrbit (primarySource D γ Q τ d p))
    (u := fun p => residualOrbit (compensation hab hA hac D R p)) (continuous_orbit hc)
    (continuous_orbit hu) hz φ).trans (orbitLaw_mean hc rfl φ)


end CriticalNS.Scheme
