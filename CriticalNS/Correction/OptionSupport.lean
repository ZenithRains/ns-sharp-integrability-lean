module

public import CriticalNS.Correction.OrbitImpulse
public import CriticalNS.Correction.PositionLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 有限化后每条非空主轨道的初始位置仍在闭支撑内。空主选项以原点作为位置标记。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Directions ChoiceSpace
open scoped ENNReal

variable {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]

def anchor : Primary ι → Torus := value 0 (fun _ y => y)

theorem anchor_continuous : Continuous (anchor (ι := ι)) :=
  value_continuous 0 fun _ => continuous_id

variable [Fintype ι] [MeasurableSpace ι] [BorelSpace ι]
    {w : ι → Dir → Torus → ℝ} {s : Set Torus}

theorem anchor_mem (D γ Q : ℝ) (d : ι → ℝ) (hs : IsClosed s) (hs0 : 0 ∈ s)
    (hw : ∀ b e, Continuous (w b e)) (hz : ∀ b e y, y ∉ s → w b e y = 0) :
    ∀ᵐ o ∂primaryLaw D γ Q d w, anchor o ∈ s := by
  have hm : MeasurableSet {o : Primary ι | anchor o ∈ s} :=
    anchor_continuous.measurable hs.measurableSet
  rw [primaryLaw,ChoiceSpace.law,completeLaw,ae_add_measure_iff]
  refine ⟨?_, Measure.ae_smul_measure ((ae_dirac_iff (a := (blank : Primary ι)) hm).mpr hs0) _⟩
  rw [occupied,ae_finsetSum_measure_iff]
  rintro ⟨b,e⟩ _
  rw [ae_map_iff (measurable_place _).aemeasurable hm]
  unfold starts startWeight weightedLaw
  rw [ae_withDensity_iff ((hw b e).div_const _).measurable.ennreal_ofReal]
  refine ae_of_all _ fun y hy => ?_
  change y ∈ s
  by_contra hn
  exact hy (by simp [hz b e y hn])

theorem option_support (D γ Q : ℝ) (d : ι → ℝ) (hs : IsClosed s) (hs0 : 0 ∈ s)
    (hw : ∀ b e, Continuous (w b e)) (hz : ∀ b e y, y ∉ s → w b e y = 0)
    {o : OptionSpace ι} (ho : o ∈ (optionLaw (primaryLaw D γ Q d w)).support) :
    anchor o.1 ∈ s := by
  let μ := primaryLaw D γ Q d w
  have hm : MeasurableSet {o : Primary ι | anchor o ∈ s} :=
    anchor_continuous.measurable hs.measurableSet
  have h : ∀ᵐ p ∂(optionLaw μ).map Prod.fst, anchor p ∈ s := by
    rw [optionLaw,Measure.map_fst_prod,measure_univ,one_smul,orbitLaw,completeLaw,ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (anchor_mem D γ Q d hs hs0 hw hz) _,
      Measure.ae_smul_measure ((ae_dirac_iff (a := (blank : Primary ι)) hm).mpr hs0) _⟩
  exact Measure.support_subset_of_isClosed (hs.preimage (anchor_continuous.comp continuous_fst))
    ((ae_map_iff measurable_fst.aemeasurable hm).mp h) ho


end CriticalNS.Scheme
