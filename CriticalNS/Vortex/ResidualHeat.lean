module

public import CriticalNS.Transport.ResidualBands

/-!
物理频带的热势直接作用于测试场上的残差。力和应力的代表可取不同底测度。
只在零均值无散测试场上检验两种表示相等，就得到任意时刻相同的热势。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory
open scoped Real RealInnerProductSpace ENNReal

variable {L d : ℝ} {μ η : Measure Torus} {u : Slice} {R : TensorField} {G : Residual}

def forceAction (μ : Measure Torus) (u : Slice) (hu : Integrable u μ) : Residual where
  toFun φ := ∫ x, ⟪φ.val x, u x⟫ ∂μ
  map_add' := by
    intro φ ψ
    change (∫ x, ⟪φ.val x + ψ.val x, u x⟫ ∂μ) = _
    simp_rw [inner_add_left]
    exact integral_add (integrable_inner_continuous (test_smooth φ).continuous hu)
      (integrable_inner_continuous (test_smooth ψ).continuous hu)
  map_smul' := by
    intro a φ
    change (∫ x, ⟪a • φ.val x, u x⟫ ∂μ) = a * ∫ x, ⟪φ.val x, u x⟫ ∂μ
    simp_rw [real_inner_smul_left, integral_const_mul]

def residualPotential (hd : 0 < d) (hL : 0 < L) (ν : ℝ) (G : Residual) (t : ℝ) : Slice :=
  (L/L^3) • vectorPotential ((finite_heatBandSymbol hd hL ν t).residual G)

theorem residualPotential_force (hd : 0 < d) (hL : 0 < L) (ν : ℝ)
    (hu : Integrable u μ) (he : ∀ φ : SpatialTest, (∫ x, ⟪φ.val x, u x⟫ ∂μ) = G φ) :
    residualPotential hd hL ν G = physicalPotential L d ν μ u := by
  funext t
  have hm := finite_heatBandSymbol hd hL ν t
  rw [residualPotential, hm.residual_of_force (heatBandSymbol_zero L d ν t) hu he,
    vectorPotential_leray (hm.smooth_vectorDensity hu), physicalPotential]

theorem residualPotential_stress (hd : 0 < d) (hL : 0 < L) (ν : ℝ)
    (hR : Integrable (tensorValue R) η)
    (he : ∀ φ : SpatialTest, (∫ x, ⟪-spatialGradient L φ.val x, tensorValue R x⟫ ∂η) = G φ) :
    residualPotential hd hL ν G = physicalStressPotential L d ν η R := by
  funext t
  have hm := finite_heatBandSymbol hd hL ν t
  have hs (j : Axis) := (hm.deriv j).smooth_vectorDensity (integrable_column hR j)
  rw [residualPotential, hm.residual_of_stress hR he, vectorPotential_sum
    (V := fun j => L⁻¹ • leray (vectorDensity (derivSymbol j (heatBandSymbol L d ν t)) η (column R j)))
    (fun j => (smooth_leray (hs j)).smul _), Finset.smul_sum, physicalStressPotential]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hv := hm.smooth_vectorDensity (integrable_column hR j)
  rw [vectorPotential_smul (smooth_leray (hs j)), vectorPotential_leray (hs j),
    physicalPotential, partialSlice_smul (smooth_vectorPotential hv),
    ← vectorPotential_partialSlice hv, smul_comm]
  have hp := hm.partials_vectorDensity (integrable_column hR j) [j]
  rw [partialsSlice_cons, partialsSlice_nil, derivsSymbol, derivsSymbol] at hp
  rw [hp]

theorem physicalPotential_eq_stress (hd : 0 < d) (hL : 0 < L) (ν : ℝ)
    (hu : Integrable u μ) (hR : Integrable (tensorValue R) η)
    (h : ∀ φ : SpatialTest, (∫ x, ⟪φ.val x, u x⟫ ∂μ) =
      ∫ x, ⟪-spatialGradient L φ.val x, tensorValue R x⟫ ∂η) (t : ℝ) :
    physicalPotential L d ν μ u t = physicalStressPotential L d ν η R t := by
  let G := forceAction μ u hu
  have hf : ∀ φ : SpatialTest, (∫ x, ⟪φ.val x, u x⟫ ∂μ) = G φ := fun _ => rfl
  exact congrFun ((residualPotential_force hd hL ν hu hf).symm.trans
    (residualPotential_stress hd hL ν hR fun φ => (h φ).symm.trans (hf φ))) t

theorem residualPotential_curl (hd : 0 < d) (hL : 0 < L) (ν t : ℝ)
    (h : forceNorm G ≠ ∞) :
    L⁻¹ • curlX (residualPotential hd hL ν G t) =
      (finite_heatBandSymbol hd hL ν t).physicalResidual L G := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  rw [residualPotential_force hd hL ν hu he, physicalPotential_curl hd hL ν t hu,
    physicalProjected, FiniteSymbol.physicalResidual,
    (finite_heatBandSymbol hd hL ν t).residual_of_force (heatBandSymbol_zero L d ν t) hu he]

theorem residualPotential_initial_curl (hd : 0 < d) (hL : 0 < L) (ν : ℝ)
    (h : forceNorm G ≠ ∞) :
    L⁻¹ • curlX (residualPotential hd hL ν G 0) = residualBand hd hL G := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  rw [residualPotential_force hd hL ν hu he, physicalPotential_curl hd hL ν 0 hu,
    physicalProjected, heatBandSymbol_initial, residualBand, FiniteSymbol.physicalResidual,
    (finite_bandSymbol (div_pos hd hL)).residual_of_force (bandSymbol_zero _) hu he]

theorem residualPotential_heat_equation (hd : 0 < d) (hL : 0 < L) (ν t : ℝ)
    (h : forceNorm G ≠ ∞) (x : Torus) :
    HasDerivAt (fun s => residualPotential hd hL ν G s x)
      ((ν/L^2) • laplacianSlice (residualPotential hd hL ν G t) x) t := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  rw [residualPotential_force hd hL ν hu he]
  exact physicalPotential_heat_equation hd hL ν t hu x

end CriticalNS.Fourier
