module

public import CriticalNS.Correction.CellMisfit
public import CriticalNS.Correction.LayerCost
public import CriticalNS.Correction.LayerBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
先保留局域高通的 m² 与 m⁴，再与 W¹,¹ 的 m²⁰ 合并。
质量截断只需 lossRate ≤ ℓ；应力被估计为力的公共尺度乘以 ℓ。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open MeasureTheory Damped Radial CriticalNS.Scheme
open scoped Real ENNReal

variable {N n : ℕ} {R d d₀ A ρ M : ℝ}

def layerForceScale : ℝ := layerForceConstant * 80 * (1+lowMass)
def layerStressScale : ℝ := layerStressConstant * 80^2 * lowMoment

def cellForceScale (A : ℝ) : ℝ :=
  layerForceScale + max (Real.sqrt 3 * (1+lowMass)) (variationRate 2) * patchScale A

def cellStressScale (A : ℝ) : ℝ :=
  layerStressScale + max lowMoment 1 * patchScale A

def cellScale (A : ℝ) : ℝ := max (cellForceScale A) (cellStressScale A)

theorem layerForceConstant_pos : 0 < layerForceConstant := by
  have h := Radial.cost_nonneg 1
  unfold layerForceConstant
  positivity

theorem layerStressConstant_pos : 0 < layerStressConstant := by
  have h₁ := Radial.cost_nonneg 1
  have h₂ := Radial.cost_nonneg 2
  unfold layerStressConstant
  positivity

theorem layerForceScale_pos : 0 < layerForceScale :=
  mul_pos (mul_pos layerForceConstant_pos (by norm_num)) (add_pos zero_lt_one lowMass_pos)

theorem layerStressScale_pos : 0 < layerStressScale :=
  mul_pos (mul_pos layerStressConstant_pos (by norm_num)) lowMoment_pos

theorem cellScale_pos (hA : 0 ≤ A) : 0 < cellScale A := by
  have hp := patchPolynomial_nonneg
  have hf := layerForceScale_pos
  have hl := lowMass_pos
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  unfold cellForceScale patchScale
  positivity

theorem layerForceLoss_scale (hN : 1 ≤ N) (n : ℕ) :
    layerForceLoss n 2 4 ≤ layerForceScale * Scale.m N n ^ 2 := by
  have h := (layerForceCost_le n (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) < 4) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (layerFactor_cell_le hN n) layerForceConstant_pos.le)
  refine (mul_le_mul_of_nonneg_right h (add_nonneg zero_le_one lowMass_pos.le)).trans_eq ?_
  unfold layerForceScale
  ring

theorem layerStressLoss_scale (hN : 1 ≤ N) (n : ℕ) :
    layerStressLoss n 2 4 ≤ layerStressScale * Scale.m N n ^ 4 := by
  have h := (layerStressCost_le n (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) < 4) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (layerFactor_pos n (by norm_num : (2:ℝ) < 4)).le (layerFactor_cell_le hN n) 2)
        layerStressConstant_pos.le)
  refine (mul_le_mul_of_nonneg_right h lowMoment_pos.le).trans_eq ?_
  unfold layerStressScale
  ring

theorem cellForceBound_scale (hN : 1 ≤ N) (hρ : 0 ≤ ρ) (hm : 0 ≤ M)
    (hl : lossRate d₀ (zeta n*R) ≤ 1) :
    cellForceBound n R d₀ ρ M ≤ layerForceScale * Scale.m N n ^ 2 * ρ +
      max (Real.sqrt 3 * (1+lowMass)) (variationRate 2) * M :=
  add_le_add (mul_le_mul_of_nonneg_right (layerForceLoss_scale hN n) hρ)
    (mul_le_mul_of_nonneg_right (max_le_max le_rfl
      (mul_le_of_le_one_right (variationRate_nonneg 2) hl)) hm)

theorem cellStressBound_scale (hN : 1 ≤ N) (hρ : 0 ≤ ρ) (hm : 0 ≤ M)
    (hd : 0 ≤ d) (hl : lossRate d₀ (zeta n*R) ≤ d) :
    cellStressBound n R d₀ d ρ M ≤ (layerStressScale * Scale.m N n ^ 4 * ρ +
      max lowMoment 1 * M) * d := by
  have hmax : max (lowMoment*d) (lossRate d₀ (zeta n*R)) ≤ max lowMoment 1 * d := by
    rw [max_mul_of_nonneg _ _ hd, one_mul]
    exact max_le_max le_rfl hl
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (layerStressLoss_scale hN n) hd) hρ)
      (mul_le_mul_of_nonneg_right hmax hm)).trans_eq ?_
  ring

theorem cellBounds_polynomial (hN : 1 ≤ N) (hρ : 0 ≤ ρ) (hm : 0 ≤ M)
    (hM : M ≤ patchScale A * Scale.m N n ^ 20 * ρ)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hl : lossRate d₀ (zeta n*R) ≤ d) :
    cellForceBound n R d₀ ρ M ≤ cellScale A * Scale.m N n ^ 20 * ρ ∧
    cellStressBound n R d₀ d ρ M ≤ cellScale A * Scale.m N n ^ 20 * ρ * d := by
  have hx : 1 ≤ Scale.m N n :=
    le_add_of_le_of_nonneg (by exact_mod_cast hN : 1 ≤ (N:ℝ)) (Nat.cast_nonneg n)
  have hf := layerForceScale_pos
  have hs := layerStressScale_pos
  have hc := lowMass_pos
  have h₀ := pow_le_pow_right₀ hx (by decide : 2 ≤ 20)
  have h₁ := pow_le_pow_right₀ hx (by decide : 4 ≤ 20)
  constructor
  · refine (cellForceBound_scale hN hρ hm (hl.trans hd₁)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left (cellForceScale A) (cellStressScale A)) (by positivity : 0 ≤ Scale.m N n ^ 20)) hρ)
    refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ hf.le) hρ)
      (mul_le_mul_of_nonneg_left hM
        (by positivity : 0 ≤ max (Real.sqrt 3 * (1+lowMass)) (variationRate 2)))).trans_eq ?_
    unfold cellForceScale
    ring
  · refine (cellStressBound_scale hN hρ hm hd hl).trans (mul_le_mul_of_nonneg_right ?_ hd)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right (cellForceScale A) (cellStressScale A)) (by positivity : 0 ≤ Scale.m N n ^ 20)) hρ)
    refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hs.le) hρ)
      (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ max lowMoment 1))).trans_eq ?_
    unfold cellStressScale
    ring

theorem cellBounds_depth (hN : 1 ≤ N) (hR : 1 ≤ R) (hρ : 0 ≤ ρ) {k : ℕ}
    (hk : (k:ℝ)+1 ≤ A * Scale.m N n ^ 4)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hl : lossRate d₀ (zeta n*R) ≤ d) :
    let M := layerPatchCost n k R 2 4 * ρ
    let C := cellScale A * Scale.m N n ^ 20 * ρ
    cellForceBound n R d₀ ρ M ≤ C ∧ cellStressBound n R d₀ d ρ M ≤ C * d :=
  cellBounds_polynomial hN hρ (mul_nonneg (layerPatchCost_nonneg n k
    (zero_lt_one.trans_le hR) (by norm_num : (2:ℝ) < 4)) hρ)
    (mul_le_mul_of_nonneg_right (layerPatchCost_scale hN hR hk) hρ) hd hd₁ hl

end CriticalNS.Fourier
