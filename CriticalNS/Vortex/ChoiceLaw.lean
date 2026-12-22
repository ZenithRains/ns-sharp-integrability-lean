module

public import CriticalNS.Vortex.ChoiceSum
public import Mathlib.MeasureTheory.Measure.Support

/-! 按剩余质量补空选项。对紧空间仅在概率支撑内选择有限个代表。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter
open scoped ENNReal Topology

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def completeLaw (μ : Measure X) (a : X) : Measure X :=
  μ + (1 - μ univ) • Measure.dirac a

theorem completeLaw_probability (h : μ univ ≤ 1) (a : X) :
    IsProbabilityMeasure (completeLaw μ a) := by
  refine ⟨?_⟩
  simp [completeLaw, add_tsub_cancel_of_le h]

theorem completeLaw_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : X → F} (a : X) (hf : StronglyMeasurable f) (hi : Integrable f μ) :
    (∫ x, f x ∂completeLaw μ a) = (∫ x, f x ∂μ) + (1 - μ univ).toReal • f a := by
  have hc : 1 - μ univ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hd : Integrable f (Measure.dirac a) := integrable_dirac' hf eNorm_lt_top
  rw [completeLaw, integral_add_measure hi (hd.smul_measure hc),
    integral_smul_measure, integral_dirac' f a hf]

theorem finite_supported_moments [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    [SecondCountableTopology X] [IsProbabilityMeasure μ]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : X → F} (hf : Continuous f) :
    ∃ (n : ℕ) (x : Fin n → X) (p : Fin n → ℝ),
      n ≤ Module.finrank ℝ F + 1 ∧ (∀ i, x i ∈ μ.support) ∧ (∀ i, 0 < p i) ∧
        ∑ i, p i = 1 ∧ ∑ i, p i • f (x i) = ∫ y, f y ∂μ :=
  finite_moments (Measure.isClosed_support.isCompact.image hf) Measure.support_mem_ae
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end

namespace ChoiceSpace
variable {X ι : Type*} [MeasurableSpace X] [MeasurableSpace ι] [Fintype ι]
    {μ : ι → Measure X}

scoped instance opens [TopologicalSpace ι] [DiscreteTopology ι] [BorelSpace ι]
    [TopologicalSpace X] [OpensMeasurableSpace X] : OpensMeasurableSpace (ChoiceSpace ι X) := by
  refine opensMeasurableSpace_iff_forall_measurableSet.mpr fun s hs => ?_
  exact measurableSet_sum_iff.mpr ⟨(hs.preimage continuous_inl).measurableSet,
    (hs.preimage continuous_inr).measurableSet⟩

def law (μ : ι → Measure X) := completeLaw (occupied μ) blank

theorem law_probability (hm : (∑ i, μ i univ) ≤ 1) : IsProbabilityMeasure (law μ) :=
  completeLaw_probability (by rw [occupied_mass]; exact hm) _

theorem law_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : ChoiceSpace ι X → F} (hg : StronglyMeasurable g)
    (hi : ∀ i, Integrable (fun x => g (place i x)) (μ i)) :
    (∫ o, g o ∂law μ) = (∑ i, ∫ x, g (place i x) ∂μ i) +
      (1 - ∑ i, μ i univ).toReal • g blank := by
  rw [law, completeLaw_integral blank hg (occupied_integrable hg hi), occupied_integral hg hi,
    occupied_mass]

theorem law_empty (h : ∀ i, μ i = 0) : law μ = Measure.dirac blank := by
  simp [law, completeLaw, occupied, h]

end ChoiceSpace

end CriticalNS
