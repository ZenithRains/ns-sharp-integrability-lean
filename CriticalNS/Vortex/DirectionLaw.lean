module

public import CriticalNS.Transport.ResidualNorms
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 三维单位球的归一化体积沿射线投至球面。先在环境空间证明对所有正交变换不变，再转成紧选项空间。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Directions

open MeasureTheory Set Filter Metric CriticalNS.Fourier Chart Rotations
open scoped Real RealInnerProductSpace Topology ContDiff ENNReal

def unitDirection (x : Vec) : Vec := ‖x‖⁻¹ • x

def law : Measure Vec :=
  (volume (ball (0:Vec) 1))⁻¹ • (volume.restrict (ball (0:Vec) 1)).map unitDirection

theorem sphere_probability : IsProbabilityMeasure law ∧ ∀ᵐ x ∂law, ‖x‖ = 1 := by
  have hmeas : Measurable unitDirection := measurable_norm.inv.smul measurable_id
  have hpos : volume (ball (0 : Vec) 1) ≠ 0 := (measure_ball_pos volume (0 : Vec) zero_lt_one).ne'
  have htop : volume (ball (0 : Vec) 1) ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨⟨?_⟩, ?_⟩
  · rw [law, smul_apply,smul_eq_mul,Measure.map_apply hmeas MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ,ENNReal.inv_mul_cancel hpos htop]
  · have hae_vol : ∀ᵐ x : Vec ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simp
    have hae_rest : ∀ᵐ x ∂volume.restrict (ball (0 : Vec) 1), ‖unitDirection x‖ = 1 := by
      filter_upwards [ae_restrict_of_ae hae_vol] with x hx
      simp [unitDirection, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hset : MeasurableSet {x : Vec | ‖x‖ = 1} :=
      (isClosed_eq continuous_norm continuous_const).measurableSet
    have hae_map : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec) 1)).map unitDirection, ‖x‖ = 1 :=
      (ae_map_iff hmeas.aemeasurable hset).mpr hae_rest
    rw [ae_iff] at hae_map ⊢
    simp [law, hae_map]

instance law_probability : IsProbabilityMeasure law := sphere_probability.1

theorem direction_invariant (R : Vec ≃ₗᵢ[ℝ] Vec) : MeasurePreserving R law law := by
  have hR_meas : Measurable R := R.continuous.measurable
  have hu_meas : Measurable unitDirection := measurable_id.norm.inv.smul measurable_id
  refine ⟨hR_meas, ?_⟩
  unfold law
  rw [Measure.map_smul, Measure.map_map hR_meas hu_meas]
  · have hcomm : (R : Vec → Vec) ∘ unitDirection = unitDirection ∘ R := by
      ext x
      simp [unitDirection, map_smul, R.norm_map]
    rw [hcomm, ← Measure.map_map hu_meas hR_meas]
    have hpre : R ⁻¹' ball (0 : Vec) 1 = ball (0 : Vec) 1 := by
      ext x
      simp
    have hrest : (volume.restrict (ball (0 : Vec) 1)).map R = volume.restrict (ball (0 : Vec) 1) := by
      nth_rw 1 [← hpre]
      exact (R.measurePreserving.restrict_preimage_emb R.toHomeomorph.measurableEmbedding (ball (0 : Vec) 1)).map_eq
    rw [hrest]
  · exact hR_meas.aemeasurable

theorem restrict_probability {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {S : Set X} (hs : MeasurableSet S) (ha : ∀ᵐ x ∂μ, x ∈ S) :
    IsProbabilityMeasure (μ.comap (Subtype.val : S → X)) ∧
    (μ.comap (Subtype.val : S → X)).map (Subtype.val : S → X) = μ := by
  have hmap : (μ.comap (Subtype.val : S → X)).map (Subtype.val : S → X) = μ := by
    rw [(MeasurableEmbedding.subtype_coe hs).map_comap, Subtype.range_coe,
      Measure.restrict_eq_self_of_ae_mem ha]
  refine ⟨⟨?_⟩, hmap⟩
  calc
    (μ.comap (Subtype.val : S → X)) univ
      = (μ.comap (Subtype.val : S → X)) ((Subtype.val : S → X) ⁻¹' univ) := by rw [preimage_univ]
    _ = ((μ.comap (Subtype.val : S → X)).map (Subtype.val : S → X)) univ := by
        rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
    _ = μ univ := by rw [hmap]
    _ = 1 := measure_univ

abbrev UnitVector := ↥(sphere (0:Vec) 1)

def sphereLaw : Measure UnitVector := law.comap Subtype.val

theorem sphereLaw_spec : IsProbabilityMeasure sphereLaw ∧
    sphereLaw.map (Subtype.val : UnitVector → Vec) = law := by
  apply restrict_probability isClosed_sphere.measurableSet
  simpa only [mem_sphere,dist_zero_right] using sphere_probability.2

instance sphereLaw_probability : IsProbabilityMeasure sphereLaw := sphereLaw_spec.1

theorem vector_norm (x : UnitVector) : ‖(x : Vec)‖ = 1 := by
  simpa only [mem_sphere,dist_zero_right] using x.property

theorem integral_sphereLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Vec → E) :
    (∫ x, f x.val ∂sphereLaw) = ∫ x, f x ∂law := by
  have h := (MeasurableEmbedding.subtype_coe
    (show MeasurableSet (sphere (0:Vec) 1) from isClosed_sphere.measurableSet)).integral_map (μ := sphereLaw) f
  rw [sphereLaw_spec.2] at h
  exact h.symm


end CriticalNS.Directions
