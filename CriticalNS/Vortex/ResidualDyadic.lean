module

public import CriticalNS.Vortex.ResidualCutoff
public import CriticalNS.Vortex.DampedFine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
频带残差与低通残差在物理体积下的作用。反射乘子给核的转置，
无散零均值测试场消去 Leray 投影。二进求和沿用粗漂移的波长和下标。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Damped
open scoped Real ENNReal RealInnerProductSpace

variable {μ : Measure Torus} {u v : Slice} {m : (Axis → ℤ) → ℂ} {G : Residual} {D d : ℝ}

theorem FiniteSymbol.integral_inner_density [SFinite μ] (hm : FiniteSymbol m)
    (hu : Integrable u μ) (hv : SmoothSlice v) :
    (∫ x, ⟪v x, vectorDensity m μ u x⟫ ∂dx) =
      ∫ y, ⟪vectorMultiplier (reflectedSymbol m) v y, u y⟫ ∂μ := by
  have hp := integrable_smul_prod hm.smooth_kernel.continuous hu
  let V : C(Torus, Vec) := ⟨v, hv.continuous⟩
  have hi : Integrable (fun z : Torus × Torus => ⟪v z.1, kernel m (z.1-z.2) • u z.2⟫)
      (dx.prod μ) := by
    refine (hp.norm.const_mul ‖V‖).mono'
      ((hv.continuous.comp continuous_fst).aestronglyMeasurable.inner hp.aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (V.norm_coe_le_norm z.1) (norm_nonneg _))
  simp_rw [vectorDensity, ← integral_inner (integrable_smul_convolution hm.smooth_kernel.continuous hu _)]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [hm.reflect.vector_eq_integral hv.integrable y, real_inner_comm (u y) _,
    ← integral_inner (integrable_smul_convolution hm.reflect.smooth_kernel.continuous hv.integrable y)]
  simp_rw [kernel_reflect, neg_sub, real_inner_smul_right, real_inner_comm (u y)]

theorem FiniteSymbol.physicalResidual_action (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hD : 0 < D) (h : forceNorm G ≠ ∞) (φ : SpatialTest) :
    (∫ x, ⟪φ.val x, hm.physicalResidual D G x⟫ ∂boxVolume D⁻¹) =
      G (hm.reflect.testMap φ) := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  simp only [integral_boxVolume (inv_pos.mpr hD), inv_pow, inv_inv, FiniteSymbol.physicalResidual,
    hm.residual_of_force hz hu he, Pi.smul_apply, real_inner_smul_right,
    integral_const_mul, mul_inv_cancel_left₀ (pow_ne_zero 3 hD.ne')]
  rw [← integral_inner_leray_self_adjoint (test_smooth φ) (hm.smooth_vectorDensity hu),
    test_projected, hm.integral_inner_density hu (test_smooth φ), ← he]
  rfl

theorem bandSymbol_reflect (r : ℝ) : reflectedSymbol (bandSymbol r) = bandSymbol r := by
  funext k
  simp only [reflectedSymbol, bandSymbol, lowSymbol, scaledFrequency_neg, cutoff_eq, norm_neg]

theorem lowPassSymbol_reflect (r : ℝ) : reflectedSymbol (lowPassSymbol r) = lowPassSymbol r := by
  funext k
  simp only [reflectedSymbol, lowPassSymbol, neg_eq_zero, lowSymbol, scaledFrequency_neg,
    cutoff_eq, norm_neg]

theorem residualBand_action (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞)
    (φ : SpatialTest) :
    (∫ x, ⟪φ.val x, residualBand hd hD G x⟫ ∂boxVolume D⁻¹) =
      G ((finite_bandSymbol (div_pos hd hD)).testMap φ) := by
  have hm := finite_bandSymbol (div_pos hd hD)
  rw [residualBand, hm.physicalResidual_action (bandSymbol_zero _) hD h]
  congr 1
  apply Subtype.ext
  change vectorMultiplier (reflectedSymbol (bandSymbol (d/D))) φ.val =
    vectorMultiplier (bandSymbol (d/D)) φ.val
  rw [bandSymbol_reflect]

theorem lowResidual_action (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞)
    (φ : SpatialTest) :
    (∫ x, ⟪φ.val x, (finite_lowPassSymbol (div_pos hd hD)).physicalResidual D G x⟫
      ∂boxVolume D⁻¹) = lowResidual (div_pos hd hD) G φ := by
  have hm := finite_lowPassSymbol (div_pos hd hD)
  rw [hm.physicalResidual_action (lowPassSymbol_zero _) hD h]
  change G (hm.reflect.testMap φ) = G (hm.testMap φ)
  congr 1
  apply Subtype.ext
  change vectorMultiplier (reflectedSymbol (lowPassSymbol (d/D))) φ.val =
    vectorMultiplier (lowPassSymbol (d/D)) φ.val
  rw [lowPassSymbol_reflect]

theorem bandTest_sum (hD : 0 < D) (n : ℕ) (φ : SpatialTest) :
    (∑ b : Fin (n+1), (finite_bandSymbol (div_pos (wavelength_pos hD b.val) hD)).testMap φ) =
      lowTest (div_pos (wavelength_pos hD n) hD) φ := by
  apply Subtype.ext
  rw [← Submodule.subtype_apply, map_sum]
  change (∑ b : Fin (n+1), priorBand D b.val φ.val) =
    vectorMultiplier (lowPassSymbol (wavelength D n / D)) φ.val
  rw [Fin.sum_univ_eq_sum_range (fun i => priorBand D i φ.val), band_prefix hD, wavelength]
  congr 2
  field_simp

theorem residualBand_action_sum (hD : 0 < D) (h : forceNorm G ≠ ∞) (n : ℕ) (φ : SpatialTest) :
    (∑ b : Fin (n+1), ∫ x, ⟪φ.val x, residualBand (wavelength_pos hD b.val) hD G x⟫
      ∂boxVolume D⁻¹) = lowResidual (div_pos (wavelength_pos hD n) hD) G φ := by
  simp_rw [residualBand_action _ hD h]
  rw [← map_sum]
  exact congrArg G (bandTest_sum hD n φ)

theorem smooth_residualBand (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞) :
    SmoothSlice (residualBand hd hD G) :=
  ((finite_bandSymbol (div_pos hd hD)).smooth_residual_of_force (bandSymbol_zero _) h).smul _

theorem residualBand_sum_action (hD : 0 < D) (h : forceNorm G ≠ ∞) (n : ℕ) (φ : SpatialTest) :
    (∫ x, ⟪φ.val x, (∑ b : Fin (n+1), residualBand (wavelength_pos hD b.val) hD G) x⟫
      ∂boxVolume D⁻¹) = lowResidual (div_pos (wavelength_pos hD n) hD) G φ := by
  simp_rw [Finset.sum_apply, inner_sum]
  rw [integral_finsetSum _ (fun b _ => integrable_inner_continuous (test_smooth φ).continuous
    (smooth_integrable_finite (μ := boxVolume D⁻¹) (smooth_residualBand (wavelength_pos hD b.val) hD h)))]
  exact residualBand_action_sum hD h n φ

end CriticalNS.Fourier
