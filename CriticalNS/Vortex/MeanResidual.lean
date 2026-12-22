module

public import CriticalNS.Vortex.ResidualRotation
public import CriticalNS.Vortex.HeatCenter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 投影源在概率空间上的逐测试期望与中心化。无需在分布全空间上选择拓扑。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] {q : X → Residual} {A : ℝ}

def meanResidual (μ : Measure X) [IsFiniteMeasure μ] (q : X → Residual)
    (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ) : Residual where
  toFun φ := ∫ x, q x φ ∂μ
  map_add' := by
    intro φ ψ
    simp only [map_add]
    exact integral_add ((hc φ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hc ψ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' := by
    intro r φ
    simp only [map_smul,RingHom.id_apply,integral_smul]

theorem mean_apply (μ : Measure X) [IsFiniteMeasure μ] (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (φ : SpatialTest) :
    meanResidual μ q hc φ = ∫ x, q x φ ∂μ := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : SpatialTest →ₗ[ℝ] E} {μ : Measure X} [IsProbabilityMeasure μ]

theorem mean_dualSize (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (hA : 0 ≤ A) (hb : ∀ᵐ x ∂μ, dualSize J (q x) ≤ ENNReal.ofReal A) :
    dualSize J (meanResidual μ q hc) ≤ ENNReal.ofReal A := by
  refine (dualSize_le_iff hA).mpr fun φ hφ => ?_
  rw [mean_apply]
  refine (abs_integral_le_integral_abs).trans ?_
  have hi := (hc φ).abs.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  refine (integral_mono_ae hi (integrable_const A) ?_).trans_eq (by simp)
  filter_upwards [hb] with x hx
  exact (dualSize_le_iff hA).mp hx φ hφ

theorem center_dualSize (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (hA : 0 ≤ A) (hb : ∀ᵐ x ∂μ, dualSize J (q x) ≤ ENNReal.ofReal A)
    {x : X} (hx : dualSize J (q x) ≤ ENNReal.ofReal A) :
    dualSize J (q x - meanResidual μ q hc) ≤ ENNReal.ofReal (2*A) := by
  refine (dualSize_le_iff (by positivity)).mpr fun φ hφ => ?_
  rw [LinearMap.sub_apply,two_mul]
  exact (abs_sub _ _).trans (add_le_add ((dualSize_le_iff hA).mp hx _ hφ)
    ((dualSize_le_iff hA).mp (mean_dualSize hc hA hb) _ hφ))

omit [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X] in
theorem continuous_average (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (φ : SpatialTest) : Continuous fun x => residualAverage (q x) φ := by
  simp only [residualAverage_apply, LinearMap.smul_apply, LinearMap.sum_apply, pushResidual_apply, smul_eq_mul]
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ => hc _)

theorem mean_average (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    :
    meanResidual μ (fun x => residualAverage (q x)) (continuous_average hc) = residualAverage (meanResidual μ q hc) := by
  ext φ
  simp only [mean_apply, residualAverage_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    pushResidual_apply, smul_eq_mul]
  rw [integral_const_mul,integral_finsetSum]
  · exact fun g _ => (hc _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)


end CriticalNS.Scheme
