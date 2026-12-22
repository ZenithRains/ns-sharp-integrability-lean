module

public import CriticalNS.Vortex.SphereImpulse
public import CriticalNS.Vortex.PrimaryImpulse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 同一选项同时使用 24 份旋转副本。选中概率除以 24，空缺质量归给空主选项。
补偿方向在选定主类型后取样，空主选项也按其自身的补偿振幅取样。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Directions ChoiceSpace
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def orbitLaw (μ : Measure X) (o : X) := completeLaw ((24 : ℝ≥0∞)⁻¹ • μ) o

instance orbit_probability (μ : Measure X) [IsProbabilityMeasure μ] (o : X) :
    IsProbabilityMeasure (orbitLaw μ o) := by
  apply completeLaw_probability
  rw [smul_apply,smul_eq_mul,measure_univ,mul_one]
  exact ENNReal.inv_le_one.mpr (by norm_num)

section Orbit
variable [TopologicalSpace X] {q : X → Residual}
omit [MeasurableSpace X] in
theorem continuous_orbit (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (φ : SpatialTest) : Continuous fun x => residualOrbit (q x) φ := by
  simp only [residualOrbit_apply, LinearMap.sum_apply,pushResidual_apply]
  exact continuous_finsetSum _ fun _ _ => hc _

variable [OpensMeasurableSpace X] [CompactSpace X] [IsProbabilityMeasure μ]

theorem orbit_integral (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ) (φ : SpatialTest) :
    (∫ x, residualOrbit (q x) φ ∂μ) = residualOrbit (meanResidual μ q hc) φ := by
  simp only [residualOrbit_apply,LinearMap.sum_apply,pushResidual_apply,mean_apply]
  rw [integral_finsetSum]
  exact fun _ _ => (hc _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem orbitLaw_mean {o : X} (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (ho : q o = 0) (φ : SpatialTest) :
    (∫ x, residualOrbit (q x) φ ∂orbitLaw μ o) = residualAverage (meanResidual μ q hc) φ := by
  have hi : Integrable (fun x => residualOrbit (q x) φ) μ :=
    (continuous_orbit hc φ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [orbitLaw,completeLaw_integral o (continuous_orbit hc φ).stronglyMeasurable
    (hi.smul_measure (by simp)),ho,map_zero,LinearMap.zero_apply,smul_zero,add_zero,
    integral_smul_measure,orbit_integral hc,ENNReal.toReal_inv,residualAverage,
    LinearMap.smul_apply,LinearMap.smul_apply]
  norm_num

theorem orbit_zero (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (hz : ∀ φ : SpatialTest, (∫ x, q x φ ∂μ) = 0) (φ : SpatialTest) :
    (∫ x, residualOrbit (q x) φ ∂μ) = 0 := by
  have h : meanResidual μ q hc = 0 := by ext ψ; exact hz ψ
  rw [orbit_integral hc,h,map_zero, LinearMap.zero_apply]

variable [SecondCountableTopology X] {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [CompactSpace Y] [SecondCountableTopology Y] [OpensMeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν]

theorem attach_mean (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    {u : X × Y → Residual} (hu : ∀ φ : SpatialTest, Continuous fun p => u p φ)
    (hz : ∀ x (φ : SpatialTest), (∫ y, u (x,y) φ ∂ν) = 0) (φ : SpatialTest) :
    (∫ p, (q p.1 + u p) φ ∂μ.prod ν) = ∫ x, q x φ ∂μ := by
  have hi : Integrable (fun p : X × Y => u p φ) (μ.prod ν) :=
    (hu φ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun p : X × Y => q p.1 φ) (μ.prod ν) :=
    ((hc φ).comp continuous_fst).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [LinearMap.add_apply]
  rw [integral_add hj hi,integral_prod _ hj,integral_prod _ hi]
  simp [hz]

end Orbit


end CriticalNS.Scheme
