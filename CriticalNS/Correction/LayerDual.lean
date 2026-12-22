module

public import CriticalNS.Correction.LayerStress
public import CriticalNS.Correction.RadialDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 实际迭代层上的测试场和残差。内球允许更小的闭球，外球用于控制测试场和梯度。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Set Rotations Radial
open scoped ENNReal

variable {D R i j M N : ℝ} {F : Residual}

def layerRatio (n : ℕ) (j : ℝ) := beta n + j*zeta n

theorem layerRatio_mem (n : ℕ) (hj : 0 ≤ j) (hj' : j ≤ 20) :
    layerRatio n j ∈ Ico (1/2:ℝ) (3/4) := by
  simpa only [layer,mul_one,layerRatio] using layer_range n zero_lt_one hj hj'

theorem layerRatio_ge (n : ℕ) (hj : 0 ≤ j) (hj' : j ≤ 20) :
    1/16 ≤ layerRatio n j := by linarith [(layerRatio_mem n hj hj').1]

def layerForceCost (n : ℕ) (i j : ℝ) :=
  localForceCost (layerRatio n j + 1/16) (layerCutCost n i j 1)

def layerStressCost (n : ℕ) (i j : ℝ) :=
  localStressCost (layerRatio n j) (layerRatio n j + 1/16) (layerCutCost n i j 1)
    (Real.sqrt 3 * layerCutCost n i j 2)

theorem layerForceCost_pos (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    0 < layerForceCost n i j := by
  have h := layerRatio_ge n (hi.trans hij.le) hj
  exact localForceCost_pos (by linarith) (layerCutCost_nonneg n hij 1)

theorem layerStressCost_pos (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    0 < layerStressCost n i j := by
  have h := layerRatio_ge n (hi.trans hij.le) hj
  exact localStressCost_pos (by linarith) (by linarith) (layerCutCost_nonneg n hij 1)
    (mul_nonneg (Real.sqrt_nonneg _) (layerCutCost_nonneg n hij 2))

theorem layerCut_hessian (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (x : Torus) :
    ‖D⁻¹ • spatialGradient D (gradientX (layerCut n D R i j)) x‖ ≤
      (Real.sqrt 3 * layerCutCost n i j 2) / R^2 := by
  obtain ⟨hb,hba⟩ := layer_width n hR hi hij hj
  refine (cutoff_hessian (by linarith : 0 < D) hb hba
    (by rw [layer_gap]; exact layer_small n hR hD (hi.trans hij.le) hj) x).trans_eq ?_
  rw [layerCutCost,layerFactor,inv_pow,mul_pow,← div_eq_mul_inv,div_mul_eq_div_div,mul_div_assoc]

def layerTest (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) : SpatialTest →ₗ[ℝ] SpatialTest :=
  localizeTest (div_pos hR (by linarith : 0 < D))
    (layer_small n hR hD (hi.trans hij.le) hj)
    (layerCut_smooth n hR hD hi hij hj) (layerCut_outside n hR (by linarith) hij)

theorem layerLocalize_apply (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (F : Residual) (φ : SpatialTest) :
    layerLocalize n hR hD hi hij hj F φ = F (layerTest n hR hD hi hij hj φ) := rfl

theorem layerTest_inside (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (φ : SpatialTest)
    (x : Torus) (hx : flatDist x 0 ≤ layer n R i / D) :
    (layerTest n hR hD hi hij hj φ).val x = φ.val x := by
  have hd : 0 < D := by linarith
  have ha := (half_pos hR).trans_le (layer_range n hR hi (hij.le.trans hj)).1
  exact unitTest_closed_inside (div_pos hR hd) (div_pos ha hd) (layerCut_smooth n hR hD hi hij hj)
    (fun z hz => layerCut_inside n hR hd hij z hz.le) φ.val x hx

theorem layerTest_outside (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (φ : SpatialTest)
    (x : Torus) (hx : layer n R j / D < flatDist x 0) :
    (layerTest n hR hD hi hij hj φ).val x = 0 :=
  unitTest_outside (div_pos hR (by linarith : 0 < D))
    (layerCut_outside n hR (by linarith) hij) φ.val x hx

theorem layerLocalize_apply_of_agree (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) {s : ℝ} (hs : s ≤ layer n R i / D)
    (hF : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → F φ = F ψ)
    (φ : SpatialTest) : layerLocalize n hR hD hi hij hj F φ = F φ :=
  hF _ _ (fun x hx => layerTest_inside n hR hD hi hij hj φ x (hx.trans hs))

theorem forceNorm_layerLocalize (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (F : Residual) :
    forceNorm (layerLocalize n hR hD hi hij hj F) ≤
      ENNReal.ofReal (layerForceCost n i j) * forceNorm F := by
  have hd : 0 < D := by linarith
  exact forceNorm_scaled hd hR (layerRatio_ge n (hi.trans hij.le) hj)
    (layer_small n hR hD (hi.trans hij.le) hj) (layerCut_smooth n hR hD hi hij hj)
    (layerCut_outside n hR hd hij) (cutoff_abs _ _ _)
    (layerCut_gradient n hR hD hi hij hj) F

theorem stressNorm_layerLocalize (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (he : EquivariantResidual F) :
    stressNorm D (layerLocalize n hR hD hi hij hj F) ≤
      ENNReal.ofReal (layerStressCost n i j) * stressNorm D F := by
  have hd : 0 < D := by linarith
  exact stressNorm_scaled hd hR (layerRatio_ge n (hi.trans hij.le) hj)
    (layer_small n hR hD (hi.trans hij.le) hj) (layerCut_smooth n hR hD hi hij hj)
    (layerCut_outside n hR hd hij) (cutoff_abs _ _ _)
    (layerCut_gradient n hR hD hi hij hj) (layerCut_hessian n hR hD hi hij hj)
    (cutoff_act _ _ _) he

theorem layerTest_bound (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (φ : SpatialTest)
    (hM : ∀ z, flatDist z 0 ≤ layer n R j / D → ‖φ.val z‖ ≤ M) (x : Torus) :
    ‖(layerTest n hR hD hi hij hj φ).val x‖ ≤ layerForceCost n i j * M := by
  have hd : 0 < D := by linarith
  exact scaledTest_bound hd hR (layerRatio_ge n (hi.trans hij.le) hj)
    (layerCut_outside n hR hd hij) (cutoff_abs _ _ _)
    (layerCut_gradient n hR hD hi hij hj) hM x

theorem layerTest_gradient (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (φ : SpatialTest)
    (hM : ∀ z, flatDist z 0 ≤ layer n R j / D → ‖φ.val z‖ ≤ M)
    (hN : ∀ z, flatDist z 0 ≤ layer n R j / D → ‖spatialGradient D φ.val z‖ ≤ N) (x : Torus) :
    ‖spatialGradient D (layerTest n hR hD hi hij hj φ).val x‖ ≤
      localGradientCost (layerRatio n j + 1/16) (layerCutCost n i j 1) * N +
      localValueCost (layerRatio n j + 1/16) (layerCutCost n i j 1)
        (Real.sqrt 3 * layerCutCost n i j 2) * (M/R) := by
  have hd : 0 < D := by linarith
  exact scaledTest_gradient hd hR (layerRatio_ge n (hi.trans hij.le) hj)
    (layer_small n hR hD (hi.trans hij.le) hj) (layerCut_smooth n hR hD hi hij hj)
    (layerCut_outside n hR hd hij) (cutoff_abs _ _ _)
    (layerCut_gradient n hR hD hi hij hj) (layerCut_hessian n hR hD hi hij hj)
    (test_smooth φ) hM hN x

theorem EquivariantResidual.layer (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (hF : EquivariantResidual F) :
    EquivariantResidual (layerLocalize n hR hD hi hij hj F) := by
  have hd : 0 < D := by linarith
  exact EquivariantResidual.localize (div_pos hR hd)
    (layer_small n hR hD (hi.trans hij.le) hj) (layerCut_smooth n hR hD hi hij hj)
    (layerCut_outside n hR hd hij) hF (cutoff_act _ _ _)
end CriticalNS.Fourier
