module

public import CriticalNS.Foundation.Profile
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 有限非负密度的推前。先保留原质量，在正质量时再归一为概率。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {w : X → ℝ} {S : X → Y} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def weightedLaw (μ : Measure X) (w : X → ℝ) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal (w x))

theorem weightedLaw_univ (hw : Integrable w μ) (hp : ∀ x, 0 ≤ w x) :
    weightedLaw μ w univ = ENNReal.ofReal (∫ x, w x ∂μ) := by
  rw [weightedLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hw (ae_of_all _ hp)]

theorem integral_weightedLaw (hm : Measurable w) (hp : ∀ x, 0 ≤ w x) (f : X → F) :
    (∫ x, f x ∂weightedLaw μ w) = ∫ x, w x • f x ∂μ := by
  rw [weightedLaw, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hp _)]

def densityLaw (μ : Measure X) (w : X → ℝ) (S : X → Y) : Measure Y :=
  (ENNReal.ofReal (∫ x, w x ∂μ))⁻¹ • (weightedLaw μ w).map S

theorem densityLaw_probability (hS : Measurable S) (hw : Integrable w μ)
    (hp : ∀ x, 0 ≤ w x) (hm : 0 < ∫ x, w x ∂μ) :
    IsProbabilityMeasure (densityLaw μ w S) := by
  constructor
  rw [densityLaw, smul_apply, Measure.map_apply hS MeasurableSet.univ, preimage_univ,
    weightedLaw_univ hw hp, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top]

theorem integral_densityLaw (hS : Measurable S) (hw : Measurable w)
    (hp : ∀ x, 0 ≤ w x) (hm : 0 < ∫ x, w x ∂μ) {f : Y → F} (hf : StronglyMeasurable f) :
    (∫ y, f y ∂densityLaw μ w S) =
      (∫ x, w x ∂μ)⁻¹ • ∫ x, w x • f (S x) ∂μ := by
  rw [densityLaw, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hm.le,
    integral_map hS.aemeasurable hf.aestronglyMeasurable, integral_weightedLaw hw hp]

theorem ae_densityLaw (μ : Measure X) (w : X → ℝ) (hS : Measurable S)
    {P : Y → Prop} (hm : MeasurableSet {y | P y}) (h : ∀ x, P (S x)) :
    ∀ᵐ y ∂densityLaw μ w S, P y := by
  exact Measure.ae_smul_measure ((ae_map_iff hS.aemeasurable hm).mpr (ae_of_all _ h)) _


end CriticalNS
