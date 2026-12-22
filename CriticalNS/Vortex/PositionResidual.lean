module

public import CriticalNS.Vortex.PositionBands
public import CriticalNS.Vortex.ResidualDyadic
public import CriticalNS.Vortex.StressAction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
光滑张量行散度在投影测试场上的作用。保留原张量和行散度两个代表，
并给第 5 节第二项误差的双范数界。高频算子出现负号，因误差是低通减原场。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Damped
open scoped Real ENNReal RealInnerProductSpace

variable {F H : TensorField} {D d₀ r : ℝ} {G : Residual}

def stressResidual (D : ℝ) {F : TensorField} (hF : SmoothTensor F) : Residual :=
  forceAction (boxVolume D⁻¹) (D⁻¹ • tensorDiv F) (smooth_integrable_finite (hF.div.smul _))

theorem stressResidual_apply (D : ℝ) (hF : SmoothTensor F) (φ : SpatialTest) :
    stressResidual D hF φ = ∫ x, ⟪φ.val x, D⁻¹ • tensorDiv F x⟫ ∂boxVolume D⁻¹ := rfl

theorem stressResidual_entries (hD : 0 < D) (hF : SmoothTensor F) (φ : SpatialTest) :
    stressResidual D hF φ =
      ∑ i, ∑ j, ∫ x, F i j x * stressEntry D φ i j x ∂boxVolume D⁻¹ := by
  rw [stressResidual_apply]
  simpa only [Pi.zero_apply, zero_mul, add_zero] using
    (stressAction hD hF (p := 0) contDiff_const φ).symm

theorem stressResidual_stress (hD : 0 < D) (hF : SmoothTensor F) (φ : SpatialTest) :
    (∫ x, ⟪-spatialGradient D φ.val x, tensorValue F x⟫ ∂boxVolume D⁻¹) =
      stressResidual D hF φ := by
  have hi (i j : Axis) : Integrable (fun x => F i j x * stressEntry D φ i j x)
      (boxVolume D⁻¹) :=
    ((hF i j).continuous.mul (stressEntry_smooth D φ i j).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [stressResidual_entries hD hF, matrixIntegral_sum hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ⟪stressTest D φ x, tensorValue F x⟫ = ∑ i, ∑ j, F i j x * stressEntry D φ i j x
  rw [PiLp.inner_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Hill.inner_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [stressEntry_eq, mul_comm]; rfl

theorem stressResidual_stressNorm (hD : 0 < D) (hF : SmoothTensor F) :
    stressNorm D (stressResidual D hF) ≤ ENNReal.ofReal (tensorMass (boxVolume D⁻¹) F) :=
  stressNorm_le_mass ((continuous_tensorValue hF).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (stressResidual_stress hD hF)

theorem stressResidual_forceNorm (D : ℝ) (hF : SmoothTensor F) :
    forceNorm (stressResidual D hF) ≤
      ENNReal.ofReal (∫ x, ‖D⁻¹ • tensorDiv F x‖ ∂boxVolume D⁻¹) :=
  forceNorm_le_mass (smooth_integrable_finite (μ := boxVolume D⁻¹) (hF.div.smul D⁻¹))
    (fun _ => rfl)

theorem stressResidual_gradient (D : ℝ) (hF : SmoothTensor F) :
    forceNorm (stressResidual D hF) ≤ ENNReal.ofReal (Real.sqrt 3 * tensorGradientMass D F) :=
  (stressResidual_forceNorm D hF).trans (ENNReal.ofReal_le_ofReal (integral_physical_div_le D hF))

theorem stressResidual_sub (D : ℝ) (hF : SmoothTensor F) (hH : SmoothTensor H) :
    stressResidual D (hF.sub hH) = stressResidual D hF - stressResidual D hH := by
  ext φ
  rw [LinearMap.sub_apply, stressResidual_apply, stressResidual_apply, stressResidual_apply,
    tensorDiv_sub hF hH]
  simp_rw [Pi.sub_apply, smul_sub, inner_sub_right]
  exact integral_sub
    (integrable_inner_continuous (test_smooth φ).continuous (smooth_integrable_finite (hF.div.smul _)))
    (integrable_inner_continuous (test_smooth φ).continuous (smooth_integrable_finite (hH.div.smul _)))

theorem lowSymbol_reflect (r : ℝ) : reflectedSymbol (lowSymbol r) = lowSymbol r := by
  funext k
  simp only [reflectedSymbol, lowSymbol, scaledFrequency_neg, cutoff_eq, norm_neg]

theorem stressResidual_low (hD : 0 < D) (hr : 0 < r) (hF : SmoothTensor F) :
    stressResidual D ((finite_lowSymbol hr).smooth_tensor F) =
      lowResidual hr (stressResidual D hF) := by
  have hm := finite_lowSymbol hr
  ext φ
  change stressResidual D (hm.smooth_tensor F) φ = stressResidual D hF (lowTest hr φ)
  rw [stressResidual_apply, stressResidual_apply, lowTest_eq, hm.tensorDiv_multiplier hF,
    integral_boxVolume (inv_pos.mpr hD), integral_boxVolume (inv_pos.mpr hD)]
  simp only [real_inner_smul_right, integral_const_mul, ← hm.vectorDensity_dx hF.div.integrable,
    hm.integral_inner_density hF.div.integrable (test_smooth φ), lowSymbol_reflect]

theorem stressResidual_sum_of_eq {ι : Type*} [Fintype ι] {V : ι → TensorField}
    (hD : 0 < D) (hV : ∀ a, SmoothTensor (V a)) (hH : SmoothTensor H)
    (he : ∑ a, V a = H) :
    (∑ a, stressResidual D (hV a)) = stressResidual D hH := by
  ext φ
  rw [LinearMap.sum_apply, stressResidual_entries hD hH]
  simp_rw [stressResidual_entries hD]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi (a : ι) : Integrable (fun x => V a i j x * stressEntry D φ i j x)
      (boxVolume D⁻¹) :=
    ((hV a i j).continuous.mul (stressEntry_smooth D φ i j).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [← he, Finset.sum_apply, Finset.sum_mul]
  exact (integral_finsetSum _ fun a _ => hi a).symm

theorem positionBand_residual_sum (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F) (n : ℕ) :
    (∑ j : Fin (n+1), stressResidual D (positionBand_smooth hD h₀ j.val F)) =
      lowResidual (div_pos (wavelength_pos h₀ n) hD) (stressResidual D hF) := by
  rw [← stressResidual_low hD _ hF]
  exact stressResidual_sum_of_eq hD (fun j : Fin (n+1) => positionBand_smooth hD h₀ j.val F)
    _ (positionBand_sum hD h₀ n F)

theorem positionBand_residual_error (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F) (n : ℕ) :
    (∑ j : Fin (n+1), stressResidual D (positionBand_smooth hD h₀ j.val F)) - stressResidual D hF =
      -highResidual (div_pos (wavelength_pos h₀ n) hD) (stressResidual D hF) := by
  rw [positionBand_residual_sum hD h₀ hF, highResidual_eq, neg_sub]

theorem positionBand_residual_bounds (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F) (n : ℕ) :
    let G := (∑ j : Fin (n+1), stressResidual D (positionBand_smooth hD h₀ j.val F)) -
      stressResidual D hF
    forceNorm G ≤ ENNReal.ofReal (Real.sqrt 3 * (1 + lowMass) * tensorGradientMass D F) ∧
    stressNorm D G ≤ ENNReal.ofReal (lowMoment * wavelength d₀ n * tensorGradientMass D F) := by
  have hd := wavelength_pos h₀ n
  have he := ((finite_lowSymbol (div_pos hd hD)).smooth_tensor F).sub hF
  dsimp only
  rw [positionBand_residual_sum hD h₀ hF, ← stressResidual_low hD _ hF,
    ← stressResidual_sub, mul_assoc]
  exact ⟨(stressResidual_gradient D he).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (lowTensor_gradient_error hd hD hF) (Real.sqrt_nonneg _))),
    (stressResidual_stressNorm hD he).trans (ENNReal.ofReal_le_ofReal
      (lowTensor_mass_error hd hD hF))⟩

end CriticalNS.Fourier
