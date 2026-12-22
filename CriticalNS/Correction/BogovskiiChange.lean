module

public import CriticalNS.Vortex.BogovskiiMass

/-! t 可带任意有限或 SFinite 测度。两端点与位移坐标的配对换元只依赖绝对可积性。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii

open Set Filter Metric MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : ℝ → Vec × Vec → F}

theorem measurePreserving_time_endPoints (μ : Measure ℝ) [SFinite μ] :
    MeasurePreserving (fun q : ℝ × Vec × Vec => (q.1,endPoints q.1 q.2))
      (μ.prod (volume.prod volume)) (μ.prod (volume.prod volume)) := by
  refine MeasurePreserving.skew_product (g := fun t z => endPoints t z)
    (MeasurePreserving.id μ) ?_ (Eventually.of_forall fun t => (measurePreserving_endPoints t).map_eq)
  change Measurable (fun q : ℝ × Vec × Vec =>
    (q.2.1 + q.1 • q.2.2,q.2.1+(q.1-1) • q.2.2))
  fun_prop

theorem integral_segment_change {μ : Measure ℝ} [SFinite μ]
    (hH : Integrable H.uncurry (μ.prod (volume.prod volume))) :
    (∫ x, ∫ t, ∫ z, H t (x+t • z,x+(t-1) • z) ∂volume ∂μ ∂volume) =
      ∫ y, ∫ u, ∫ t, H t (u,y) ∂μ ∂volume ∂volume := by
  have hG := (measurePreserving_time_endPoints μ).integrable_comp_of_integrable hH
  have hG' := (measurePreserving_prodAssoc μ volume volume).integrable_comp_of_integrable hG
  calc
    _ = ∫ t, ∫ x, ∫ z, H t (x+t • z,x+(t-1) • z) ∂volume ∂volume ∂μ := by
      exact (integral_integral_swap (f := fun t x => ∫ z, H t (x+t • z,x+(t-1) • z))
        hG'.integral_prod_left).symm
    _ = ∫ t, ∫ p, H t p ∂volume.prod volume ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hH.prod_right_ae] with t ht
      exact (integral_ends t (H t) ht).trans (integral_prod _ ht).symm
    _ = ∫ p, ∫ t, H t p ∂μ ∂volume.prod volume := integral_integral_swap hH
    _ = _ := integral_prod_symm _ hH.integral_prod_right

theorem integral_segment_unit
    (hH : Integrable H.uncurry ((volume.restrict (Ioc 0 1)).prod (volume.prod volume))) :
    (∫ x, ∫ t in (0:ℝ)..1, ∫ z, H t (x+t • z,x+(t-1) • z)) =
      ∫ y, ∫ u, ∫ t in (0:ℝ)..1, H t (u,y) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact integral_segment_change hH

omit [NormedSpace ℝ F] in
theorem integrable_time_compact {C : Set (Vec × Vec)} (hC : IsCompact C)
    (hH : Continuous H.uncurry) (hs : ∀ t ∈ Ioc (0:ℝ) 1, Function.support (H t) ⊆ C) :
    Integrable H.uncurry ((volume.restrict (Ioc 0 1)).prod (volume.prod volume)) := by
  rw [← Measure.restrict_univ (μ := (volume.prod volume : Measure (Vec × Vec))),
    Measure.prod_restrict]
  refine IntegrableOn.of_inter_support (measurableSet_Ioc.prod .univ) ?_
  have hI : IsCompact (Icc (0:ℝ) 1) := isCompact_Icc
  refine (hH.continuousOn.integrableOn_compact (hI.prod hC)).mono_set ?_
  exact fun q hq => ⟨Ioc_subset_Icc_self hq.1.1,hs _ hq.1.1 hq.2⟩

end CriticalNS.Bogovskii
