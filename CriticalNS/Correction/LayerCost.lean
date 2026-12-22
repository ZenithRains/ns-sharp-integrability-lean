module

public import CriticalNS.Correction.LayerDual
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 层宽因子 q=((j−i)ζ)⁻¹。力常数至多一次，应力常数至多二次。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open Radial

variable {i j : ℝ}

theorem layerForceCost_split (n : ℕ) (i j : ℝ) :
    layerForceCost n i j =
      1 + ((layerRatio n j+1/16)/2 * Radial.cost 1) * layerFactor n i j := by
  unfold layerForceCost localForceCost layerCutCost
  ring

theorem layerStressCost_split (n : ℕ) (i j : ℝ) :
    layerStressCost n i j =
      1 + ((layerRatio n j + Real.sqrt 3 * (layerRatio n j/2 + (layerRatio n j+1/16)/3)) *
        Radial.cost 1) * layerFactor n i j +
      (layerRatio n j*(layerRatio n j+1/16)/2 * Real.sqrt 3 * Radial.cost 2) *
        layerFactor n i j ^ 2 := by
  unfold layerStressCost localStressCost layerCutCost
  ring

def layerForceConstant := 1 + (13/32) * Radial.cost 1

def layerStressConstant :=
  1 + (3/4 + Real.sqrt 3 * (31/48)) * Radial.cost 1 +
    (39/128) * Real.sqrt 3 * Radial.cost 2

theorem layerForceCost_le (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    layerForceCost n i j ≤ layerForceConstant * layerFactor n i j := by
  have hu := (layerRatio_mem n (hi.trans hij.le) hj).2
  have h := layerFactor_ge_one n hi hij hj
  have hp := layerFactor_pos n hij
  have hc := Radial.cost_nonneg 1
  rw [layerForceCost_split,layerForceConstant,add_mul,one_mul]
  exact add_le_add h (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hc) hp.le)

theorem layerStressCost_le (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    layerStressCost n i j ≤ layerStressConstant * layerFactor n i j ^ 2 := by
  obtain ⟨hl,hu⟩ := layerRatio_mem n (hi.trans hij.le) hj
  have h := layerFactor_ge_one n hi hij hj
  have hp := layerFactor_pos n hij
  have hc := Radial.cost_nonneg 1
  have hd := Radial.cost_nonneg 2
  have hv : 0 ≤ layerRatio n j := by linarith
  have h₁ : layerRatio n j + Real.sqrt 3 * (layerRatio n j/2 + (layerRatio n j+1/16)/3) ≤
      3/4 + Real.sqrt 3 * (31/48) :=
    add_le_add hu.le (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _))
  have h₂ : layerRatio n j * (layerRatio n j + 1/16)/2 ≤ 39/128 := by
    refine le_trans (b := (3/4:ℝ)*(3/4 + 1/16)/2) ?_ (by norm_num)
    gcongr
  rw [layerStressCost_split]
  conv_rhs => rw [layerStressConstant,add_mul,add_mul,one_mul]
  exact add_le_add (add_le_add (one_le_pow₀ h)
    (mul_le_mul (mul_le_mul_of_nonneg_right h₁ hc) (le_self_pow₀ h (by decide)) hp.le
      (by positivity))) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _)) hd)
        (sq_nonneg _))
end CriticalNS.Fourier
