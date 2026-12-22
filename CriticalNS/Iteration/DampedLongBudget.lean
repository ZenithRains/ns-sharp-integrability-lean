module

public import CriticalNS.Iteration.DampedLogBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 长时间项的对数依赖

L∞ 系数的十一次对数损失经 2/3 插值变成 22/3 次。
此处单独给出交叉项、交换子和阻尼的常数，不把 A+U 同时算入长时间项。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter
open scoped ENNReal Real

variable {D B ρ A U P Q p c X Y : ℝ}

theorem mixed_log (hD : 4 ≤ D) (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h₀ : P ≤ X * A * Real.log D ^ 11) (h₁ : Q ≤ Y * A) :
    P ^ (2/3 : ℝ) * Q ^ (1/3 : ℝ) ≤
      (X ^ (2/3 : ℝ) * Y ^ (1/3 : ℝ)) * A * Real.log D ^ (22/3 : ℝ) := by
  have hl := zero_le_one.trans (log_ge_one hD)
  refine (mul_le_mul (Real.rpow_le_rpow hP h₀ (by norm_num : (0:ℝ) ≤ 2/3))
    (Real.rpow_le_rpow hQ h₁ (by norm_num : (0:ℝ) ≤ 1/3)) (by positivity) (by positivity)).trans_eq ?_
  have he : (Real.log D ^ 11) ^ (2/3 : ℝ) = Real.log D ^ (22/3 : ℝ) := by
    rw [← Real.rpow_natCast_mul hl]
    norm_num
  have ha : A ^ (2/3 : ℝ) * A ^ (1/3 : ℝ) = A := by
    rw [← Real.rpow_add_of_nonneg hA (by norm_num) (by norm_num),
      show (2/3 : ℝ) + 1/3 = 1 by norm_num,Real.rpow_one]
  rw [Real.mul_rpow (mul_nonneg hX hA) (pow_nonneg hl 11),Real.mul_rpow hX hA,
    Real.mul_rpow hY hA,he]
  calc
    _ = (X ^ (2/3 : ℝ) * Y ^ (1/3 : ℝ)) * (A ^ (2/3 : ℝ) * A ^ (1/3 : ℝ)) *
        Real.log D ^ (22/3 : ℝ) := by ring
    _ = _ := by rw [ha]

theorem balanced_log (hD : 4 ≤ D) (hρ : 0 ≤ ρ)
    (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h₀ : P ≤ X * A * Real.log D ^ 11) (h₁ : Q ≤ Y * A) :
    balancedConstant ρ P Q ≤ balancedConstant ρ X Y * A * Real.log D ^ (22/3 : ℝ) := by
  have hm := midConstant_nonneg
  have hf := farConstant_nonneg
  unfold balancedConstant
  exact (mul_le_mul_of_nonneg_left (mixed_log hD hA hX hY hP hQ h₀ h₁)
    (by positivity)).trans_eq (by ring)

theorem curlPrice_log (hD : 4 ≤ D) (hρ : 0 ≤ ρ) (hB : 1 ≤ B)
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (T : Option ℝ) :
    curlPrice ρ (potentialTop D A p hc T U) (potentialOne B Scale.γ₂ A hc U) ≤
      curlPrice ρ (topFactor p hc) (oneFactor hc) * (A+U) * Real.log D ^ (22/3 : ℝ) := by
  have hd := driftCost_nonneg
  unfold curlPrice
  refine (mul_le_mul_of_nonneg_left (balanced_log hD hρ (add_nonneg hA hU)
    (topFactor_nonneg p hc) (oneFactor_nonneg hc) (potentialTop_nonneg D hA hp hc T hU)
    (potentialOne_nonneg (zero_lt_one.trans_le hB) _ hA hc₀ hc hU)
    (potentialTop_log hD hA hU hp hc T) (potentialOne_log hB hA hU hc))
      (by positivity)).trans_eq ?_
  ring

theorem dampingProductCost_one (hB : 1 ≤ B) :
    dampingProductCost 1 (coarseRadius B 1) ≤ dampingProductCost 1 1 := by
  have hf := fixedDamping_pos
  have hx := envelopeCosts_nonneg 36 4 0
  unfold dampingProductCost
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le zero_lt_one (coarseRadius_ge hB zero_lt_one)) hx)
      (by norm_num))) hf.le

def longFactor (p : ℝ) (hc : c < 1/4) (ρ : ℝ) :=
  let X := intervalCoefficient p hc
  let Y := prefixOneConstant 1 Scale.γ₂ 1 1 hc 3
  commutatorConstant 1 ρ * (X ^ (2/3 : ℝ) * Y ^ (1/3 : ℝ)) * ((2*p+c)/3)⁻¹ +
    dampingProductCost 1 1 * balancedConstant ρ X Y

theorem longFactor_nonneg (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (hρ : 0 ≤ ρ) :
    0 ≤ longFactor p hc ρ := by
  have hx := intervalCoefficient_nonneg hp hc
  have hy := prefixOneConstant_nonneg zero_lt_one zero_le_one zero_le_one hc₀ hc Scale.γ₂ 3
  have h₁ := commutatorConstant_nonneg 1 hρ
  have h₂ := dampingProductCost_nonneg zero_le_one zero_lt_one
  have h₃ := balancedConstant_nonneg hρ hx hy
  unfold longFactor
  dsimp only
  positivity

theorem longConstant_log (hD : 4 ≤ D) (hρ : 0 ≤ ρ) (hB : 1 ≤ B) (hA : 0 ≤ A)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (T : Option ℝ) :
    longConstant B D A p hc T ρ ≤ longFactor p hc ρ * A * Real.log D ^ (22/3 : ℝ) := by
  have hx := intervalCoefficient_nonneg hp hc
  have hy := prefixOneConstant_nonneg zero_lt_one zero_le_one zero_le_one hc₀ hc Scale.γ₂ 3
  have hP := stepTopConstant_nonneg D hA hp hc T
  have hQ := prefixOneConstant_nonneg (zero_lt_one.trans_le hB) hA zero_le_one hc₀ hc Scale.γ₂ 3
  have h₀ := stepTop_log hD hA hp hc T
  have h₁ := prefixOne_log hB hA zero_le_one hc
  have hh := mixed_log hD hA hx hy hP hQ h₀ h₁
  have hi := balanced_log hD hρ hA hx hy hP hQ h₀ h₁
  refine (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (commutatorConstant_nonneg 1 hρ))
      (by positivity : 0 ≤ ((2*p+c)/3)⁻¹))
    (mul_le_mul (dampingProductCost_one hB) hi (balancedConstant_nonneg hρ hP hQ)
      (dampingProductCost_nonneg zero_le_one zero_lt_one))).trans_eq ?_
  unfold longFactor
  dsimp only
  ring

end CriticalNS.Damped
