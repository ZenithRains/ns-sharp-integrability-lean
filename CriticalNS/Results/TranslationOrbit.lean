module

public import CriticalNS.Results.UncountableProfiles
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Tactic.NormNum

/-! 中文引言的平移轨道。允许速度和位移同时变化，单个正能量时刻的轨道是紧道路连通集。 -/
@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter
open scoped Real ENNReal RealInnerProductSpace Topology


variable {T : Type*} [TopologicalSpace T] {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : T → Torus}
    {v : T → Slice} {u : Velocity} {E : ℝ → ℝ} {f : Slice} {t : ℝ}

theorem continuous_translation_family (hp : p ≠ ∞) (hv : ∀ z, MemLp (v z) p dx)
    (hc : Continuous fun z => (hv z).toLp (v z)) (ha : Continuous a) :
    Continuous fun z => ((hv z).comp_measurePreserving (dx_translate (a z))).toLp
      (fun x => v z (x+a z)) := by
  let _ : dx.Regular := by unfold dx; infer_instance
  let g : T → C(Torus, Torus) := fun z => ⟨fun x => x+a z, continuous_id.add continuous_const⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (continuous_snd.add (ha.comp continuous_fst))
  exact hc.compMeasurePreservingLp hg (fun z => dx_translate (a z)) hp

theorem translatedL2_continuous (hf : MemLp f 2 dx) : Continuous (translatedL2 f hf) :=
  continuous_translation_family (v := fun _ => f) (a := id) (by norm_num)
    (fun _ => hf) continuous_const continuous_id

theorem Profile.translatedL2_joint (hu : Profile E u) :
    Continuous fun z : ℝ × Torus => translatedL2 (u z.1) (hu.memLp_two z.1) z.2 := by
  have hc : Continuous fun t => (hu.memLp_two t).toLp (u t) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    apply tendsto_iff_edist_tendsto_0.mpr
    simpa only [Lp.edist_toLp_toLp, ENNReal.ofReal_ofNat] using
      (hu.continuous_lp 2 (by norm_num) (by norm_num)).2 t
  exact continuous_translation_family (v := fun z : ℝ × Torus => u z.1)
    (a := Prod.snd) (by norm_num : (2:ℝ≥0∞) ≠ ∞) (fun z => hu.memLp_two z.1)
    (hc.comp continuous_fst) continuous_snd

theorem Profile.translation_orbit (hu : Profile E u) (ht : 0 < E t) :
    let S := range (translatedL2 (u t) (hu.memLp_two t))
    S ⊆ profileSlices E t ∧ IsCompact S ∧ IsPathConnected S ∧
      Cardinal.continuum ≤ Cardinal.mk S := by
  have hc := translatedL2_continuous (hu.memLp_two t)
  have he : 0 < energy u t := (hu.energy_eq t).symm ▸ ht
  refine ⟨?_,isCompact_range hc,isPathConnected_range hc,
    continuum_le_translation_orbit (hu.memLp_two t) (hu.mean_zero t) he⟩
  rintro _ ⟨a,rfl⟩
  exact ⟨_,hu.translate a,translatedL2_ae (hu.memLp_two t) a⟩

end CriticalNS
