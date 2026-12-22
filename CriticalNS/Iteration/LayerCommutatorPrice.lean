module

public import CriticalNS.Iteration.LocalizedBudget
public import CriticalNS.Iteration.DampedCommCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 空间单次、双次交换及时间项的微分损失。
时间项的零阶与一阶分别需要一次和二次逆宽。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Scale Bogovskii Radial
open scoped Real

variable {i j : ℝ} {N n k p : ℕ}

theorem layerCutCost_power (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hkp : k ≤ p) :
    layerCutCost n i j k ≤ cost k * layerFactor n i j ^ p :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (layerFactor_ge_one n hi hij hj) hkp)
    (cost_nonneg _)

theorem cutSingleCost_layer (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    cutSingleCost (layerCutCost n i j) ≤ cutSingleCost cost * layerFactor n i j ^ 2 := by
  have h₁ := layerCutCost_power n hi hij hj (by decide : 1 ≤ 2)
  have h₂ := densityMass_nonneg 1
  rw [cutSingleCost,cutSingleCost]
  calc
    _ ≤ cost 1 * layerFactor n i j ^ 2 +
        17/32 * (layerCutCost n i j 2 + densityMass 1 * (cost 1 * layerFactor n i j ^ 2)) := by
      gcongr
    _ = _ := by rw [layerCutCost]; ring

theorem cutDoubleCost_layer (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    cutDoubleCost (layerCutCost n i j) ≤ cutDoubleCost cost * layerFactor n i j ^ 3 := by
  have h₁ := layerCutCost_power n hi hij hj (by decide : 1 ≤ 3)
  have h₂ := layerCutCost_power n hi hij hj (by decide : 2 ≤ 3)
  have hc := densityMass_nonneg 1
  have hd := densityMass_nonneg 2
  rw [cutDoubleCost,cutDoubleCost]
  calc
    _ ≤ cost 2 * layerFactor n i j ^ 3 +
        17/32 * (layerCutCost n i j 3 + 2*densityMass 1 * (cost 2 * layerFactor n i j ^ 3) +
          densityMass 2 * (cost 1 * layerFactor n i j ^ 3)) := by
      gcongr
    _ = _ := by rw [layerCutCost]; ring

def movingCostBase (k : ℕ) :=
  5/3 * transition_bound.choose * cost k +
    (1/2) * (3/4 * cost (k+1) + k * cost k)

theorem movingCostBase_nonneg (k : ℕ) : 0 ≤ movingCostBase k := by
  have h₁ := transition_bound.choose_spec.1
  have h₂ := cost_nonneg k
  have h₃ := cost_nonneg (k+1)
  unfold movingCostBase
  positivity

theorem movingCost_layer (n k : ℕ) :
    movingCost n k ≤ movingCostBase k * layerFactor n 13 17 ^ (k+1) := by
  have ht := transition_bound.choose_spec.1
  have hi : (0:ℝ) ≤ 13 := by norm_num
  have hij : (13:ℝ) < 17 := by norm_num
  have hj : (17:ℝ) ≤ 20 := by norm_num
  have hL := (layerRatio_mem n (hi.trans hij.le) hj).2.le
  have h₁ := layerCutCost_power n hi hij hj (Nat.le_succ k)
  have h₂ := layerCutCost_nonneg n hij (k+1)
  rw [movingCost,movingCostBase,layerMotionCost]
  calc
    _ ≤ 5/3 * transition_bound.choose * (cost k * layerFactor n 13 17 ^ (k+1)) +
        1/2 * (3/4 * layerCutCost n 13 17 (k+1) +
          k * (cost k * layerFactor n 13 17 ^ (k+1))) := by gcongr
    _ = _ := by rw [layerCutCost]; ring

def cutMotionBase :=
  movingCostBase 0 + 17/32 * (movingCostBase 1 + (1/2)*densityRateMass * cost 1)

theorem cutMotionBase_nonneg : 0 ≤ cutMotionBase := by
  have h₁ := movingCostBase_nonneg 0
  have h₂ := movingCostBase_nonneg 1
  have h₃ := densityRateMass_nonneg
  have h₄ := cost_nonneg 1
  unfold cutMotionBase
  positivity

theorem cutMotionCost_layer (n : ℕ) :
    cutMotionCost n ≤ cutMotionBase * layerFactor n 13 17 ^ 2 := by
  have hi : (0:ℝ) ≤ 13 := by norm_num
  have hij : (13:ℝ) < 17 := by norm_num
  have hj : (17:ℝ) ≤ 20 := by norm_num
  have h₀ := (movingCost_layer n 0).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (layerFactor_ge_one n hi hij hj) (by decide : 0+1 ≤ 2))
    (movingCostBase_nonneg 0))
  have h₁ : movingCost n 1 ≤ movingCostBase 1 * layerFactor n 13 17 ^ 2 :=
    movingCost_layer n 1
  have h₂ := layerCutCost_power n hi hij hj (by decide : 1 ≤ 2)
  have h₃ := densityRateMass_nonneg
  rw [cutMotionCost,cutMotionBase]
  calc
    _ ≤ movingCostBase 0 * layerFactor n 13 17 ^ 2 +
        17/32 * (movingCostBase 1 * layerFactor n 13 17 ^ 2 +
          (1/2)*densityRateMass * (cost 1 * layerFactor n 13 17 ^ 2)) := by gcongr
    _ = _ := by ring

theorem cutSingleCost_scale (hN : 2 ≤ N) (n : ℕ) :
    cutSingleCost (layerCutCost n 13 17) ≤ cutSingleCost cost * 20^2 * m N n ^ 4 := by
  refine (cutSingleCost_layer n (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num)).trans ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (layerFactor_pos n (by norm_num : (13:ℝ) < 17)).le (layerFactor_ref_scale hN n) 2)
      (cutSingleCost_nonneg cost_nonneg)).trans_eq (by ring)

theorem cutDoubleCost_scale (hN : 2 ≤ N) (n : ℕ) :
    cutDoubleCost (layerCutCost n 13 17) ≤ cutDoubleCost cost * 20^3 * m N n ^ 6 := by
  refine (cutDoubleCost_layer n (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num)).trans ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (layerFactor_pos n (by norm_num : (13:ℝ) < 17)).le (layerFactor_ref_scale hN n) 3)
      (cutDoubleCost_nonneg cost_nonneg)).trans_eq (by ring)

theorem cutMotionCost_scale (hN : 2 ≤ N) (n : ℕ) :
    cutMotionCost n ≤ cutMotionBase * 20^2 * m N n ^ 4 :=
  (cutMotionCost_layer n).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (layerFactor_pos n (by norm_num : (13:ℝ) < 17)).le (layerFactor_ref_scale hN n) 2)
      cutMotionBase_nonneg).trans_eq (by ring))

end CriticalNS.Fourier
