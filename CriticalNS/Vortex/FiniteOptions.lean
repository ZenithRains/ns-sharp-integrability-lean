module

public import CriticalNS.Vortex.BandTests
public import CriticalNS.Vortex.PrimaryImpulse
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 正权重有限化。选点只在联合支撑内进行，所有频带共用同一批点。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [CompactSpace X] [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
  {q : X → Residual} {G : Residual}

/-- 有限个测试即可使任意给定子空间上的泛函取平均为零。 -/
theorem finite_test_center (T : Submodule ℝ SpatialTest) [FiniteDimensional ℝ T]
    (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (he : ∀ φ ∈ T, (∫ x, q x φ ∂μ) = 0) :
    ∃ (n : ℕ) (o : Fin n → X) (p : Fin n → ℝ),
      n ≤ Module.finrank ℝ T + 1 ∧ (∀ i, o i ∈ μ.support) ∧ (∀ i, 0 < p i) ∧
      (∑ i, p i = 1) ∧ ∀ φ ∈ T, (∑ i, p i • q (o i)) φ = 0 := by
  let _ : Module.Free ℝ T := Module.Free.of_divisionRing ℝ T
  let b := Module.finBasis ℝ T
  let f (x : X) (i : Fin (Module.finrank ℝ T)) := q x (b i).val
  have hf : Continuous f := continuous_pi fun i => hc _
  have hi : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨n,o,p,hn,ho,hp,hs,h⟩ := finite_supported_moments (μ := μ) hf
  refine ⟨n,o,p,by simpa using hn,ho,hp,hs,?_⟩
  have hz : (∑ i, p i • q (o i)).comp T.subtype = (0 : T →ₗ[ℝ] ℝ) := by
    refine b.ext fun i => ?_
    let L : (Fin (Module.finrank ℝ T) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hv := congrArg L h
    rw [← L.integral_comp_comm hi] at hv
    change L (∑ j, p j • f (o j)) = ∫ x, q x (b i).val ∂μ at hv
    rw [he _ (b i).property, map_sum] at hv
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.zero_apply]
    exact hv
  exact fun φ hφ => DFunLike.congr_fun hz ⟨φ,hφ⟩

theorem finite_band_options {D r : ℝ} (hD : 0 < D) (hr : 0 < r)
    (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (he : ∀ φ : SpatialTest, (∫ x, q x φ ∂μ) = G φ) :
    ∃ (n : ℕ) (o : Fin n → X) (p : Fin n → ℝ),
      n ≤ Module.finrank ℝ (bandTests (freqBall (r/D) 2)) + 1 ∧
      (∀ i, o i ∈ μ.support) ∧ (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∀ φ ∈ bandTests (freqBall (r/D) 2), (∑ i, p i • (q (o i) - G)) φ = 0) ∧
      ∀ d : ℝ, ∀ h : r ≤ d, residualBand (hr.trans_le h) hD
        (∑ i, p i • (q (o i) - G)) = 0 := by
  let T := bandTests (freqBall (r/D) 2)
  have hz (φ : SpatialTest) (_ : φ ∈ T) : (∫ x, (q x - G) φ ∂μ) = 0 := by
    simp only [LinearMap.sub_apply]
    rw [integral_sub ((hc φ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _), he]
    simp
  obtain ⟨n,o,p,hn,ho,hp,hs,he'⟩ := finite_test_center (q := fun x => q x-G) T
    (fun φ => (hc φ).sub continuous_const) hz
  exact ⟨n,o,p,hn,ho,hp,hs,he',fun d h => band_centered _ hD hr h he'⟩

end CriticalNS.Scheme
