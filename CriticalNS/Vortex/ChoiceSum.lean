module

public import CriticalNS.Vortex.DensityLaw
public import CriticalNS.Vortex.Moments
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! 把离散类型、连续位置与空选项放在同一可测空间。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter
open scoped ENNReal Topology

abbrev ChoiceSpace (ι X : Type*) := Unit ⊕ (ι × X)

namespace ChoiceSpace

variable {X ι F : Type*}

def blank : ChoiceSpace ι X := Sum.inl ()

def place (i : ι) (x : X) : ChoiceSpace ι X := Sum.inr (i,x)

theorem measurable_place [MeasurableSpace X] [MeasurableSpace ι] (i : ι) : Measurable (place (X := X) i) :=
  measurable_inr.comp (measurable_const.prodMk measurable_id)

def value (a : F) (f : ι → X → F) : ChoiceSpace ι X → F :=
  Sum.elim (fun _ => a) (Function.uncurry f)

@[simp] theorem value_blank (a : F) (f : ι → X → F) : value a f blank = a := rfl

@[simp] theorem value_place (a : F) (f : ι → X → F) (i : ι) (x : X) :
    value a f (place i x) = f i x := rfl

theorem value_continuous [TopologicalSpace F] [TopologicalSpace ι] [DiscreteTopology ι] [TopologicalSpace X]
    {f : ι → X → F} (a : F) (hf : ∀ i, Continuous (f i)) : Continuous (value a f) :=
  continuous_sum_dom.mpr ⟨continuous_const,continuous_prod_of_discrete_left.mpr hf⟩

variable [MeasurableSpace X] [MeasurableSpace ι] [Fintype ι]

def occupied (μ : ι → Measure X) : Measure (ChoiceSpace ι X) :=
  ∑ i, (μ i).map (place i)

theorem occupied_mass (μ : ι → Measure X) :
    occupied μ univ = ∑ i, μ i univ := by
  simp only [occupied, sum_apply, Measure.map_apply (measurable_place _)
    MeasurableSet.univ, preimage_univ]

variable [NormedAddCommGroup F] {μ : ι → Measure X} {g : ChoiceSpace ι X → F}

theorem occupied_integrable (hg : StronglyMeasurable g)
    (hi : ∀ i, Integrable (fun x => g (place i x)) (μ i)) : Integrable g (occupied μ) :=
  integrable_finsetSum_measure.mpr fun i _ =>
    (integrable_map_measure hg.aestronglyMeasurable (measurable_place i).aemeasurable).mpr (hi i)

theorem occupied_integral [NormedSpace ℝ F] (hg : StronglyMeasurable g)
    (hi : ∀ i, Integrable (fun x => g (place i x)) (μ i)) :
    (∫ o, g o ∂occupied μ) = ∑ i, ∫ x, g (place i x) ∂μ i := by
  rw [occupied, integral_finsetSum_measure (integrable_finsetSum_measure.mp
    (occupied_integrable hg hi))]
  exact Finset.sum_congr rfl fun i _ => integral_map (measurable_place i).aemeasurable
    hg.aestronglyMeasurable

end ChoiceSpace

end CriticalNS
