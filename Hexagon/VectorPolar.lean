module

public import Hexagon.ProjectedMeasure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 对任意有限变差 Hilbert 空间值测度，在自身变差的 L² 上取 Riesz 代表，再用示性函数恢复测度。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Fourier

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Topology Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (σ : VectorMeasure Torus H) [IsFiniteMeasure σ.variation]

def variationFunctional : Lp H 2 σ.variation →ₗ[ℝ] ℝ where
  toFun f := vectorPairing σ f
  map_add' f g := by
    have hi (v : Lp H 2 σ.variation) : σ.Integrable v :=
      (Lp.memLp v).integrable (by norm_num)
    exact (VectorMeasure.integral_congr_ae (Lp.coeFn_add f g)).trans
      (VectorMeasure.integral_add (hi f) (hi g))
  map_smul' c f :=
    (VectorMeasure.integral_congr_ae (Lp.coeFn_smul c f)).trans
      (VectorMeasure.integral_smul _ σ _ c)

theorem variationFunctional_norm (f : Lp H 2 σ.variation) :
    ‖variationFunctional σ f‖ ≤ Real.sqrt (σ.variation.real univ) * ‖f‖ := by
  refine VectorMeasure.norm_integral_le_integral_norm.trans ?_
  exact (mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _)
    (norm_innerSL_le ℝ)).trans (integral_norm_L2 f)

variable [CompleteSpace H]

def variationDual : Lp H 2 σ.variation →L[ℝ] ℝ :=
  (variationFunctional σ).mkContinuous (Real.sqrt (σ.variation.real univ))
    (variationFunctional_norm σ)

def polarField : Lp H 2 σ.variation :=
  (InnerProductSpace.toDual ℝ (Lp H 2 σ.variation)).symm (variationDual σ)

theorem polarField_bound : ‖polarField σ‖ ≤ Real.sqrt (σ.variation.real univ) := by
  rw [polarField,LinearIsometryEquiv.norm_map]
  exact (variationDual σ).opNorm_le_bound (Real.sqrt_nonneg _) (variationFunctional_norm σ)

theorem polarField_integrable : Integrable (polarField σ) σ.variation :=
  (Lp.memLp _).integrable (by norm_num)

theorem polarField_pair {v : Torus → H} (hv : MemLp v 2 σ.variation) :
    (∫ x, ⟪v x,polarField σ x⟫ ∂σ.variation) = vectorPairing σ v := by
  let f := hv.toLp v
  have h : ⟪f,polarField σ⟫ = variationDual σ f :=
    (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
  rw [L2.inner_def] at h
  refine (integral_congr_ae ?_).trans (h.trans (VectorMeasure.integral_congr_ae hv.coeFn_toLp))
  filter_upwards [hv.coeFn_toLp] with x hx
  exact congrArg (fun y => ⟪y,polarField σ x⟫) hx.symm

theorem polarField_recovers :
    σ.variation.withDensityᵥ (polarField σ) = σ := by
  refine VectorMeasure.ext fun s hs => ?_
  rw [withDensityᵥ_apply (polarField_integrable σ) hs]
  apply ext_inner_left ℝ
  intro y
  have h := polarField_pair σ (memLp_indicator_const 2 hs.nullMeasurableSet y
    (Or.inr (measure_ne_top _ _)))
  have hi : (fun x => ⟪s.indicator (fun _ => y) x,polarField σ x⟫) =
      s.indicator (fun x => ⟪y,polarField σ x⟫) := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [vectorPairing,VectorMeasure.integral_indicator_const _ hs,hi,integral_indicator hs,
    integral_inner (polarField_integrable σ).integrableOn y] at h
  exact h

theorem polarField_mass :
    (∫ x, ‖polarField σ x‖ ∂σ.variation) = σ.variation.real univ := by
  have h := variation_density (polarField_integrable σ)
  rw [polarField_recovers] at h
  exact (ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)).symm.trans
    (congrArg ENNReal.toReal h.symm)

theorem polarField_unit : ∀ᵐ x ∂σ.variation, ‖polarField σ x‖ = 1 :=
  norm_one_ae_of_L2 (polarField_mass σ).ge (polarField_bound σ)

theorem vectorPairing_polarField {v : Torus → H} (hv : Integrable v σ.variation) :
    vectorPairing σ v = ∫ x, ⟪v x,polarField σ x⟫ ∂σ.variation := by
  have h := vectorPairing_polar (polarField_integrable σ) (polarField_unit σ) hv
  rw [polarField_recovers] at h
  exact h

end Hexagon.Fourier
