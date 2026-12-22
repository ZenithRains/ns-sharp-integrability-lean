module

public import CriticalNS.Vortex.TensorAverage
import Mathlib.Tactic.Positivity

/-!
任意可积的力和张量密度在旋转下的作用。先把底测度与密度同时推前，
再对不变底测度作群平均。点力可以直接用 Dirac 测度，不要求绝对连续。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Rotations Chart
open scoped Real ENNReal RealInnerProductSpace

variable {μ : Measure Torus} {F : TensorField} {u : Slice} {D : ℝ}

theorem integral_map_act {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Torus) (g : Gamma) (f : Torus → E) :
    (∫ y, f y ∂μ.map (act g)) = ∫ x, f (act g x) ∂μ := integral_map_equiv (torusEquiv g) f

theorem measurePreserving_box_act (D : ℝ) (g : Gamma) :
    MeasurePreserving (act g) (boxVolume D⁻¹) (boxVolume D⁻¹) := by
  refine ⟨(continuous_act g).measurable, ?_⟩
  rw [boxVolume, Measure.map_smul, (measurePreserving_act g).map_eq]
  exact (continuous_act g).measurable.aemeasurable

theorem integrable_push_map (hu : Integrable u μ) (g : Gamma) :
    Integrable (push g u) (μ.map (act g)) := by
  apply (integrable_map_equiv (μ := μ) (torusEquiv g) (push g u)).mpr
  change Integrable (fun x => rotate g (u (act g⁻¹ (act g x)))) μ
  simp only [act_inv_act]
  exact (rotate g).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hu

theorem integrable_pushTensor_map (hF : Integrable (tensorValue F) μ) (g : Gamma) :
    Integrable (tensorValue (pushTensor g F)) (μ.map (act g)) := by
  apply (integrable_map_equiv (μ := μ) (torusEquiv g) (tensorValue (pushTensor g F))).mpr
  change Integrable (fun x => rotateStress g (tensorValue F (act g⁻¹ (act g x)))) μ
  simp only [act_inv_act]
  exact (rotateStress g).toContinuousLinearMap.integrable_comp hF

theorem mass_push_map (μ : Measure Torus) (g : Gamma) (u : Slice) :
    (∫ y, ‖push g u y‖ ∂μ.map (act g)) = ∫ x, ‖u x‖ ∂μ := by
  rw [integral_map_act]
  simp only [push, act_inv_act, LinearIsometryEquiv.norm_map]

theorem tensorMass_push_map (μ : Measure Torus) (g : Gamma) (F : TensorField) :
    tensorMass (μ.map (act g)) (pushTensor g F) = tensorMass μ F := by
  rw [tensorMass, tensorMass, integral_map_act]
  simp only [tensorValue_push, act_inv_act, LinearIsometry.norm_map]

theorem forceAction_apply (hu : Integrable u μ) (φ : SpatialTest) :
    forceAction μ u hu φ = ∫ x, ⟪φ.val x, u x⟫ ∂μ := rfl

theorem pushResidual_forceAction (hu : Integrable u μ) (g : Gamma) :
    pushResidual g (forceAction μ u hu) =
      forceAction (μ.map (act g)) (push g u) (integrable_push_map hu g) := by
  ext φ
  rw [pushResidual_apply, forceAction_apply, forceAction_apply, integral_map_act]
  simp only [pushTest_apply, push, act_inv_act, inv_inv, inner_rotate_inv]

theorem integrable_test_tensor (D : ℝ) (hF : Integrable (tensorValue F) μ) (φ : SpatialTest) :
    Integrable (fun x => ⟪stressTest D φ x, tensorValue F x⟫) μ := by
  refine (hF.norm.const_mul ‖stressTest D φ‖).mono'
    ((stressTest D φ).continuous.aestronglyMeasurable.inner hF.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((stressTest D φ).norm_coe_le_norm x) (norm_nonneg _))

def tensorAction (D : ℝ) (μ : Measure Torus) (F : TensorField)
    (hF : Integrable (tensorValue F) μ) : Residual where
  toFun φ := ∫ x, ⟪stressTest D φ x, tensorValue F x⟫ ∂μ
  map_add' φ ψ := by
    simp only [map_add, ContinuousMap.add_apply, inner_add_left]
    exact integral_add (integrable_test_tensor D hF φ) (integrable_test_tensor D hF ψ)
  map_smul' a φ := by
    simp only [map_smul, ContinuousMap.smul_apply, real_inner_smul_left, integral_const_mul,
      RingHom.id_apply, smul_eq_mul]

theorem tensorAction_apply (D : ℝ) (hF : Integrable (tensorValue F) μ) (φ : SpatialTest) :
    tensorAction D μ F hF φ = ∫ x, ⟪-spatialGradient D φ.val x, tensorValue F x⟫ ∂μ := rfl

theorem stressNorm_tensorAction (D : ℝ) (hF : Integrable (tensorValue F) μ) :
    stressNorm D (tensorAction D μ F hF) ≤ ENNReal.ofReal (tensorMass μ F) :=
  stressNorm_le_mass hF fun _ => rfl

theorem tensorAction_eq_stressResidual (hD : 0 < D) (hF : SmoothTensor F) :
    tensorAction D (boxVolume D⁻¹) F
      ((continuous_tensorValue hF).integrable_of_hasCompactSupport (.of_compactSpace _)) =
      stressResidual D hF := by
  ext φ
  exact stressResidual_stress hD hF φ

theorem pushResidual_tensorAction (D : ℝ) (hF : Integrable (tensorValue F) μ) (g : Gamma) :
    pushResidual g (tensorAction D μ F hF) =
      tensorAction D (μ.map (act g)) (pushTensor g F) (integrable_pushTensor_map hF g) := by
  ext φ
  rw [pushResidual_apply, tensorAction_apply, tensorAction_apply, integral_map_act]
  simp only [pushTest_apply, spatialGradient_push (test_smooth φ), tensorValue_push, inv_inv,
    act_inv_act, inner_neg_left, inner_rotateStress_inv]

theorem pushResidual_dirac (x : Torus) (a : Vec) (g : Gamma) :
    pushResidual g (forceAction (Measure.dirac x) (fun _ => a) (integrable_const _)) =
      forceAction (Measure.dirac (act g x)) (fun _ => rotate g a) (integrable_const _) := by
  ext φ
  simp only [pushResidual_apply, forceAction_apply, integral_dirac, pushTest_apply, push,
    inv_inv, inner_rotate_inv]

end CriticalNS.Fourier
