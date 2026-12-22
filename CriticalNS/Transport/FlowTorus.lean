module

public import CriticalNS.Transport.Period

/-!
# 由欧氏保测映射得到环面保测映射

基本域的原像也是基本域。只比较同一周期可测集在两个基本域上的测度，
所以不要求映射把中心立方体送回自身。
-/

@[expose] public section
namespace CriticalNS.Chart

open MeasureTheory Set

variable {F : Vec → Vec}

theorem wrap_map_rep (hF : ∀ x k, F (x + lattice k) = F x + lattice k) (x : Vec) :
    wrap (F (rep (wrap x))) = wrap (F x) := by
  exact periodic_rep (f := fun y => wrap (F y)) (by intro y k; rw [hF, wrap_shift]) x

theorem measurePreserving_wrap_map (hF : ∀ x k, F (x + lattice k) = F x + lattice k)
    (hvol : MeasurePreserving F volume volume) :
    MeasurePreserving (fun x => wrap (F x)) (volume.restrict cube) dx := by
  let _ : Countable lattice.range := Countable.of_equiv _ latticeEquiv
  have hdom : IsAddFundamentalDomain lattice.range (F ⁻¹' cube) volume := by
    refine fundamental.preimage_of_equiv hvol.quasiMeasurePreserving Function.bijective_id ?_
    intro g x
    obtain ⟨k, rfl⟩ := latticeEquiv.surjective g
    change F (lattice k + x) = lattice k + F x
    rw [add_comm, hF, add_comm]
  have hm : Measurable (fun x => wrap (F x)) := wrap_continuous.measurable.comp hvol.measurable
  refine ⟨hm, Measure.ext fun A hA => ?_⟩
  have hpre : MeasurableSet (wrap ⁻¹' A) := wrap_continuous.measurable hA
  have hinv (g : lattice.range) :
      (fun x : Vec => g +ᵥ x) ⁻¹' (F ⁻¹' (wrap ⁻¹' A)) = F ⁻¹' (wrap ⁻¹' A) := by
    obtain ⟨k, rfl⟩ := latticeEquiv.surjective g
    ext x
    change wrap (F (lattice k + x)) ∈ A ↔ wrap (F x) ∈ A
    rw [add_comm, hF, wrap_shift]
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA)]
  change volume ((F ⁻¹' (wrap ⁻¹' A)) ∩ cube) = dx A
  rw [fundamental.measure_set_eq hdom (hvol.measurable hpre) hinv, ← preimage_inter,
    hvol.measure_preimage (hpre.inter cube_measurable).nullMeasurableSet,
    ← Measure.restrict_apply hpre]
  exact wrap_preserving.measure_preimage hA.nullMeasurableSet

theorem measurePreserving_torus_map (hF : ∀ x k, F (x + lattice k) = F x + lattice k)
    (hvol : MeasurePreserving F volume volume) :
    MeasurePreserving (fun y => wrap (F (rep y))) dx dx :=
  (measurePreserving_wrap_map hF hvol).comp rep_preserving

end CriticalNS.Chart
