module

public import CriticalNS.Transport.ResidualNorms
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 误差作用在无散测试空间上时的精确缩放。允许对偶范数取无穷，零倍也成立。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus Rotations Chart Set Filter
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate

open scoped ENNReal
variable {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dualSize_scaled (J : V →ₗ[ℝ] E) (G : V →ₗ[ℝ] ℝ)
    {a : ℝ} (ha : 0 < a) (c : ℝ) :
    dualSize (a • J) (c • G) = ENNReal.ofReal (|c|/a) * dualSize J G := by
  unfold dualSize
  simp_rw [ENNReal.mul_iSup]
  have ha0 : a ≠ 0 := ha.ne'
  have hca : 0 ≤ |c| / a := by positivity
  apply le_antisymm
  · refine iSup_le fun v => iSup_le fun hv => ?_
    have hv' : ‖J (a • v)‖ ≤ 1 := by
      simpa [LinearMap.smul_apply, map_smul] using hv
    refine le_iSup_of_le (a • v) (le_iSup_of_le hv' ?_)
    rw [← ENNReal.ofReal_mul hca]
    apply le_of_eq
    congr 1
    simp [LinearMap.smul_apply, map_smul, smul_eq_mul, abs_mul, abs_of_pos ha]
    field_simp
  · refine iSup_le fun v => iSup_le fun hv => ?_
    have hv' : ‖(a • J) (a⁻¹ • v)‖ ≤ 1 := by
      simpa [LinearMap.smul_apply, map_smul, smul_smul, inv_mul_cancel₀ ha0] using hv
    refine le_iSup_of_le (a⁻¹ • v) (le_iSup_of_le hv' ?_)
    rw [← ENNReal.ofReal_mul hca]
    apply le_of_eq
    congr 1
    have hainv : 0 < a⁻¹ := inv_pos.mpr ha
    simp [LinearMap.smul_apply, map_smul, smul_eq_mul, abs_mul, abs_of_pos hainv]
    ring

theorem stressTest_scale (D : ℝ) : stressTest D = D⁻¹ • stressTest 1 := by
  apply LinearMap.ext
  intro φ
  apply ContinuousMap.ext
  intro x
  simp only [LinearMap.smul_apply, ContinuousMap.smul_apply, stressTest_apply, spatialGradient,
    inv_one, one_smul, smul_neg]

theorem forceNorm_smul (c : ℝ) (G : Residual) :
    forceNorm (c • G) = ENNReal.ofReal |c| * forceNorm G := by
  simpa [forceNorm] using dualSize_scaled forceTest G zero_lt_one c

theorem stressNorm_rescale {D : ℝ} (hD : 0 < D) (c : ℝ) (G : Residual) :
    stressNorm D (c • G) = ENNReal.ofReal (|c| * D) * stressNorm 1 G := by
  unfold stressNorm
  rw [stressTest_scale D, dualSize_scaled _ _ (inv_pos.mpr hD), div_inv_eq_mul]

theorem stressNorm_restore {D : ℝ} (hD : 0 < D) (c : ℝ) (G : Residual) :
    stressNorm 1 (c • G) = ENNReal.ofReal (|c|/D) * stressNorm D G := by
  have heq : stressTest 1 = D • stressTest D := by
    rw [stressTest_scale D, smul_inv_smul₀ hD.ne']
  unfold stressNorm
  rw [heq, dualSize_scaled _ _ hD]

end CriticalNS.Fourier
