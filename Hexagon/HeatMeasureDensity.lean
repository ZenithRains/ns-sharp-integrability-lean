module

public import Hexagon.HeatTensor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 极分解定义的热势与任意给定密度定义的热势相等，不要求密度逐点非零。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Fourier

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Topology Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {σ : VectorMeasure Torus H} [IsFiniteMeasure σ.variation]
    {μ : Measure Torus} {w : Torus → H} {D d : ℝ}

theorem convolve_polarField (hw : Integrable w μ) (he : μ.withDensityᵥ w = σ)
    {K : Torus → ℝ} (hK : Continuous K) (x : Torus) :
    (∫ y, K (x-y) • polarField σ y ∂σ.variation) = ∫ y, K (x-y) • w y ∂μ := by
  apply ext_inner_left ℝ
  intro v
  let f := fun y => K (x-y) • v
  have hi : Integrable f σ.variation :=
    ((hK.comp (continuous_const.sub continuous_id)).smul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := vectorPairing_density hw (f := f) (by rw [he]; exact hi)
  rw [he,vectorPairing_polarField σ hi] at h
  rw [← integral_inner (integrable_smul_convolution hK (polarField_integrable σ) x) v,
    ← integral_inner (integrable_smul_convolution hK hw x) v]
  simpa only [f,real_inner_smul_left,real_inner_smul_right] using h

theorem measurePotential_density {σ : VectorMeasure Torus Vec} [IsFiniteMeasure σ.variation]
    {u : Slice} (hu : Integrable u μ) (he : μ.withDensityᵥ u = σ)
    (hd : 0 < d) (hD : 0 < D) (ν : ℝ) :
    measurePotential D d ν σ = physicalPotential D d ν μ u := by
  funext t
  have h : vectorDensity (heatBandSymbol D d ν t) σ.variation (polarField σ) =
      vectorDensity (heatBandSymbol D d ν t) μ u :=
    funext (convolve_polarField hu he (finite_heatBandSymbol hd hD ν t).smooth_kernel.continuous)
  rw [measurePotential,physicalPotential,physicalPotential,h]

theorem projected_convolution (L : H →L[ℝ] Vec) (hw : Integrable w μ)
    {K : Torus → ℝ} (hK : Continuous K) (x : Torus) :
    L (∫ y, K (x-y) • w y ∂μ) = ∫ y, K (x-y) • L (w y) ∂μ := by
  rw [← L.integral_comp_comm (integrable_smul_convolution hK hw x)]
  simp only [map_smul]

theorem measureStressPotential_density {σ : VectorMeasure Torus StressSpace}
    [IsFiniteMeasure σ.variation] {R : TensorField} (hR : Integrable (tensorValue R) μ)
    (he : μ.withDensityᵥ (tensorValue R) = σ)
    (hd : 0 < d) (hD : 0 < D) (ν : ℝ) :
    measureStressPotential D d ν σ = physicalStressPotential D d ν μ R := by
  funext t
  let K := kernel (heatBandSymbol D d ν t)
  have hK : Continuous K := (finite_heatBandSymbol hd hD ν t).smooth_kernel.continuous
  have h (j : Axis) : vectorDensity (heatBandSymbol D d ν t) σ.variation
      (column (measureTensor σ) j) = vectorDensity (heatBandSymbol D d ν t) μ (column R j) := by
    funext x
    let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => Vec) j
    exact (projected_convolution L (polarField_integrable σ) hK x).symm.trans
      ((congrArg L (convolve_polarField hR he hK x)).trans (projected_convolution L hR hK x))
  simp only [measureStressPotential,physicalStressPotential,physicalPotential,h]

end Hexagon.Fourier
