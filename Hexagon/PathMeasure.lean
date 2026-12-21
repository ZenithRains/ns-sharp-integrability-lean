module

public import Hexagon.ProjectedMeasure
public import Hexagon.ImpulseBudget
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 有限时间窗上的向量密度沿连续轨道推前。允许自交和静止段，变差只取上界。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Pulse

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations
open scoped ENNReal RealInnerProductSpace ContDiff Topology Real

variable {Y H : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} {X : ℝ → Y} {w : ℝ → H}

def track (hab : a ≤ b) (X : ℝ → Y) (t : ℝ) := X (projIcc a b hab t)

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem continuous_track (hab : a ≤ b) (hX : ContinuousOn X (Icc a b)) :
    Continuous (track hab X) :=
  (continuousOn_iff_continuous_domRestrict.mp hX).comp continuous_projIcc

omit [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem track_eq (hab : a ≤ b) (X : ℝ → Y) {t : ℝ} (ht : t ∈ Icc a b) :
    track hab X t = X t := by
  rw [track,projIcc_of_mem _ ht]

def pathMeasure (hab : a ≤ b) (X : ℝ → Y) (w : ℝ → H) :=
  ((volume.restrict (Ioc a b)).withDensityᵥ w).map (track hab X)

theorem pathMeasure_tv (hab : a ≤ b) (hX : ContinuousOn X (Icc a b))
    (hw : IntegrableOn w (Ioc a b)) :
    (pathMeasure hab X w).variation univ ≤ ENNReal.ofReal (∫ t in Ioc a b, ‖w t‖) := by
  refine le_trans (VectorMeasure.variation_map_le (s := univ)) ?_
  rw [Measure.map_apply (continuous_track hab hX).measurable MeasurableSet.univ,
    preimage_univ,variation_density hw]

theorem pathMeasure_pair [SecondCountableTopology Y] (hab : a ≤ b) (hX : ContinuousOn X (Icc a b))
    (hw : IntegrableOn w (Ioc a b)) {f : Y → H} (hf : Continuous f) :
    vectorPairing (pathMeasure hab X w) f = ∫ t in Ioc a b, ⟪f (X t),w t⟫ := by
  let σ := (volume.restrict (Ioc a b)).withDensityᵥ w
  have : IsFiniteMeasure σ.variation := ⟨(variation_density hw).trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.comp_continuousOn hX)
  have hi : Integrable (f ∘ track hab X) σ.variation :=
    Integrable.of_bound (hf.comp (continuous_track hab hX)).aestronglyMeasurable C
      (ae_of_all _ fun t => hC _ (projIcc a b hab t).property)
  rw [vectorPairing,pathMeasure,VectorMeasure.integral_map
    (continuous_track hab hX).measurable hf.aestronglyMeasurable hi]
  refine (vectorPairing_density hw hi).trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Function.comp_apply,track_eq hab X (Ioc_subset_Icc_self ht)]

end Hexagon.Pulse
