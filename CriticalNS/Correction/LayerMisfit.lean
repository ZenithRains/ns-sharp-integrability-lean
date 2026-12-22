module

public import CriticalNS.Correction.LayerDual
public import CriticalNS.Correction.CompactStress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
紧支撑修补前后的差恰是局域高通。对测试作用只要求内球内的值决定残差。
两项误差均用原始力范数，应力范数多得一个物理波长。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Damped Radial
open scoped Real ENNReal

variable {D R d i j s ρ : ℝ} {G J : Residual}

def layerForceLoss (n : ℕ) (i j : ℝ) : ℝ := layerForceCost n i j * (1+lowMass)
def layerStressLoss (n : ℕ) (i j : ℝ) : ℝ := layerStressCost n i j * lowMoment

theorem layerForceLoss_pos (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    0 < layerForceLoss n i j :=
  mul_pos (layerForceCost_pos n hi hij hj) (add_pos zero_lt_one lowMass_pos)

theorem layerStressLoss_pos (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    0 < layerStressLoss n i j :=
  mul_pos (layerStressCost_pos n hi hij hj) lowMoment_pos

theorem layer_misfit_eq (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hs : s ≤ layer n R i / D)
    (ha : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ)
    (hd : 0 < d)
    (hJ : J = -layerLocalize n hR hD hi hij hj
      (lowResidual (div_pos hd (by linarith : 0 < D)) G)) :
    G + J = layerLocalize n hR hD hi hij hj
      (highResidual (div_pos hd (by linarith : 0 < D)) G) := by
  have h : layerLocalize n hR hD hi hij hj G = G := by
    ext φ
    exact layerLocalize_apply_of_agree n hR hD hi hij hj hs ha φ
  rw [hJ, highResidual_eq, map_sub, h, sub_eq_add_neg]

theorem layer_high_bounds (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hd : 0 < d) (he : EquivariantResidual G) (hf : forceNorm G ≤ ENNReal.ofReal ρ) :
    let U := layerLocalize n hR hD hi hij hj
      (highResidual (div_pos hd (by linarith : 0 < D)) G)
    forceNorm U ≤ ENNReal.ofReal (layerForceLoss n i j * ρ) ∧
      stressNorm D U ≤ ENNReal.ofReal (layerStressLoss n i j * d * ρ) := by
  have hD' : 0 < D := by linarith
  have hr := div_pos hd hD'
  have h₀ := layerForceCost_pos n hi hij hj
  have h₁ := layerStressCost_pos n hi hij hj
  have hm := lowMass_pos
  have hv := lowMoment_pos
  dsimp only
  constructor
  · refine ((forceNorm_layerLocalize n hR hD hi hij hj _).trans
      (mul_le_mul_of_nonneg_left ((highResidual_force hr G).trans
        (mul_le_mul_of_nonneg_left hf (by positivity))) (by positivity))).trans_eq ?_
    rw [layerForceLoss, mul_assoc, ENNReal.ofReal_mul h₀.le, ENNReal.ofReal_mul (by positivity)]
  · refine ((stressNorm_layerLocalize n hR hD hi hij hj (he.high hr)).trans
      (mul_le_mul_of_nonneg_left ((highResidual_stress_physical hd hD' G).trans
        (mul_le_mul_of_nonneg_left hf (by positivity))) (by positivity))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hv.le hd.le), ← ENNReal.ofReal_mul h₁.le,
      layerStressLoss]
    simp only [mul_assoc]

theorem layer_misfit_bounds (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hs : s ≤ layer n R i / D)
    (ha : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ)
    (hd : 0 < d) (he : EquivariantResidual G) (hf : forceNorm G ≤ ENNReal.ofReal ρ)
    (hJ : J = -layerLocalize n hR hD hi hij hj
      (lowResidual (div_pos hd (by linarith : 0 < D)) G)) :
    forceNorm (G + J) ≤ ENNReal.ofReal (layerForceLoss n i j * ρ) ∧
      stressNorm D (G + J) ≤ ENNReal.ofReal (layerStressLoss n i j * d * ρ) := by
  rw [layer_misfit_eq n hR hD hi hij hj hs ha hd hJ]
  exact layer_high_bounds n hR hD hi hij hj hd he hf

theorem exists_cellStress (n N : ℕ) (hR : 1 ≤ R) (hD : R ≤ D/40)
    (hs : s ≤ layer n R 2 / D)
    (ha : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ s → φ.val x = ψ.val x) → G φ = G ψ)
    (he : EquivariantResidual G) (hρ : 0 ≤ ρ)
    (hf : forceNorm G ≤ ENNReal.ofReal ρ) (ht : stressNorm D G ≤ ENNReal.ofReal ρ) :
    ∃ F : TensorField, ∃ hF : SmoothTensor F, EquivariantTensor F ∧
      (∀ x k l, F k l x = F l k x) ∧
      (∀ x, layer n R 4 / D < flatDist x 0 → tensorValue F x = 0) ∧
      tensorW11 D F ≤ layerPatchCost n N R 2 4 * ρ ∧
      (G = 0 → tensorMass (boxVolume D⁻¹) F = 0) ∧
      forceNorm (G + stressResidual D hF) ≤ ENNReal.ofReal (layerForceLoss n 2 4 * ρ) ∧
      stressNorm D (G + stressResidual D hF) ≤
        ENNReal.ofReal (layerStressLoss n 2 4 * wavelength D N * ρ) := by
  have hd : 0 < D := by linarith
  have hi : (0:ℝ) ≤ 2 := by norm_num
  have hij : (2:ℝ) < 4 := by norm_num
  have hj : (4:ℝ) ≤ 20 := by norm_num
  have hsmall : ∃ r : ℝ, 0 ≤ r ∧ r ≤ ρ ∧ (G = 0 → r = 0) ∧
      forceNorm G ≤ ENNReal.ofReal r ∧ stressNorm D G ≤ ENNReal.ofReal r := by
    by_cases hz : G = 0
    · exact ⟨0,le_rfl,hρ,fun _ => rfl,by simp [hz,forceNorm,dualSize],by simp [hz,stressNorm,dualSize]⟩
    · exact ⟨ρ,hρ,le_rfl,fun h => (hz h).elim,hf,ht⟩
  obtain ⟨r,hr,hrρ,hz,hf',ht'⟩ := hsmall
  obtain ⟨F,hF,heF,hsym,hout,hJ,hm⟩ := exists_layerStress n N hR hD hi hij hj he hr hf' ht'
  have hp := zero_lt_one.trans_le hR
  refine ⟨F,hF,heF,hsym,hout,hm.trans (mul_le_mul_of_nonneg_left hrρ
    (layerPatchCost_nonneg n N hp hij)),?_,?_⟩
  · intro h
    rw [hz h,mul_zero] at hm
    exact le_antisymm ((le_add_of_nonneg_right (tensorGradientMass_nonneg D F)).trans hm)
      (tensorMass_nonneg _ _)
  · exact layer_misfit_bounds n hp hD hi hij hj hs ha (wavelength_pos hd N) he hf hJ

end CriticalNS.Fourier
