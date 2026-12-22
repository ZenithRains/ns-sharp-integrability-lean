module

public import CriticalNS.Iteration.DampedLongBudget
public import CriticalNS.Iteration.DampedPublic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 逐带代价和二次代价的显式总预算

H、J 为两个截断系数的界，不截时均为零。J 可以含一个额外的 log B。
二次项没有频带数损失，线性项按 log D 计带数，D = selectionP。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter
open scoped ENNReal Real

variable {L ℓ B D ρ A U P Q M N H J p c : ℝ}

def shortErrorFactor := shortConstant 1 * (16*(3/π)^3+1)

theorem shortErrorFactor_nonneg : 0 ≤ shortErrorFactor :=
  mul_nonneg (shortConstant_nonneg zero_le_one) (by positivity)

def errorFactor (p : ℝ) (hc : c < 1/4) (ρ H J : ℝ) :=
  max H J + longFactor p hc ρ + shortErrorFactor

theorem errorFactor_nonneg (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4)
    (hρ : 0 ≤ ρ) (hH : 0 ≤ H) (J : ℝ) : 0 ≤ errorFactor p hc ρ H J :=
  add_nonneg (add_nonneg (hH.trans (le_max_left _ _)) (longFactor_nonneg hp hc₀ hc hρ))
    shortErrorFactor_nonneg

theorem power_log_le (hD : 4 ≤ D) : Real.log D ^ (22/3 : ℝ) ≤ Real.log D ^ 11 := by
  rw [← Real.rpow_natCast _ 11]
  exact Real.rpow_le_rpow_of_exponent_le (log_ge_one hD) (by norm_num)

theorem errorConstant_log (hD : 4 ≤ D) (hB : 1 ≤ B) (hρ : 0 ≤ ρ)
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hM : M ≤ H * A)
    (hN : N ≤ J * A * Real.log D ^ 11) (T : Option ℝ) :
    errorConstant U M N (longConstant B D A p hc T ρ) ≤
      errorFactor p hc ρ H J * (A+U) * Real.log D ^ 11 := by
  have hl := zero_le_one.trans (log_ge_one hD)
  have he : 1 ≤ Real.log D ^ 11 := one_le_pow₀ (log_ge_one hD)
  have hm := le_add_of_nonneg_right hU (a := A)
  have hj := le_add_of_nonneg_left hA (a := U)
  have h₀ := longFactor_nonneg hp hc₀ hc hρ
  have hc₁ := shortErrorFactor_nonneg
  rw [errorConstant,errorFactor,add_mul,add_mul,add_mul,add_mul]
  refine add_le_add (add_le_add (max_le ?_ ?_) ?_) ?_
  · exact hM.trans ((le_mul_of_one_le_right (mul_nonneg hH hA) he).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) hm hA (hH.trans (le_max_left _ _)))
        (by positivity)))
  · exact hN.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right _ _) hm hA (hJ.trans (le_max_right _ _))) (by positivity))
  · exact (longConstant_log hD hρ hB hA hp hc₀ hc T).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hm h₀) (power_log_le hD) (by positivity) (by positivity))
  · have hu : shortConstant U * (16*(3/π)^3+1) = shortErrorFactor * U := by
      unfold shortErrorFactor shortConstant
      ring
    rw [hu]
    exact (le_mul_of_one_le_right (mul_nonneg hc₁ hU) he).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hc₁) (by positivity))

def bandFactor (p : ℝ) (hc : c < 1/4) (ρ H J : ℝ) :=
  publicBandConstant ρ (topFactor p hc) (oneFactor hc) (errorFactor p hc ρ H J)

theorem bandFactor_nonneg (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4)
    (hρ : 0 ≤ ρ) (hH : 0 ≤ H) (J : ℝ) : 0 ≤ bandFactor p hc ρ H J := by
  have he := errorFactor_nonneg hp hc₀ hc hρ hH J
  have ht := topFactor_nonneg p hc
  have hh := curlPrice_nonneg hρ ht (oneFactor_nonneg hc)
  have hs := fineSlope_nonneg
  have hv := fineValue_nonneg
  unfold bandFactor publicBandConstant
  positivity

theorem publicBandConstant_log (hD : 4 ≤ D) (hB : 1 ≤ B) (hρ : 0 ≤ ρ)
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hM : M ≤ H * A)
    (hN : N ≤ J * A * Real.log D ^ 11) (T : Option ℝ) :
    let P := potentialTop D A p hc T U
    let Q := potentialOne B Scale.γ₂ A hc U
    let K := errorConstant U M N (longConstant B D A p hc T ρ)
    publicBandConstant ρ P Q K ≤ bandFactor p hc ρ H J * (A+U) * Real.log D ^ 11 := by
  have hx := curlPrice_nonneg hρ (topFactor_nonneg p hc) (oneFactor_nonneg hc)
  have hy := (curlPrice_log hD hρ hB hA hU hp hc₀ hc T).trans
    (mul_le_mul_of_nonneg_left (power_log_le hD) (by positivity))
  have hv := fineValue_nonneg
  have hs := fineSlope_nonneg
  dsimp only
  unfold publicBandConstant
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (errorConstant_log hD hB hρ hA hU hp hc₀ hc hH hJ hM hN T)
      (by positivity))
    (mul_le_mul_of_nonneg_left hy (by positivity)))
    (mul_le_mul_of_nonneg_left (potentialTop_log hD hA hU hp hc T) (by positivity))).trans_eq ?_
  unfold bandFactor publicBandConstant
  ring

def squareFactor (p : ℝ) (hc : c < 1/4) :=
  topFactor p hc * oneFactor hc * (sqrtBandFactor 0 * sqrtBandFactor 1 + 2 * (sqrtBandFactor 0)^2)

theorem squareFactor_nonneg (p : ℝ) (hc : c < 1/4) : 0 ≤ squareFactor p hc := by
  have ht := topFactor_nonneg p hc
  have ho := oneFactor_nonneg hc
  have hs := sqrtBandFactor_pos 0
  have hr := sqrtBandFactor_pos 1
  unfold squareFactor
  positivity

def errorBudget (D A U p : ℝ) (hc : c < 1/4) (ρ H J : ℝ) :=
  squareFactor p hc * (A+U)^2 * Real.log D ^ 11 +
    (4/Real.log 2 * bandFactor p hc ρ H J) * (A+U) * Real.log D ^ 12

theorem publicErrorConstant_log (hℓ : 0 < ℓ) (hr : L / ℓ ≤ D^2) (hD : 4 ≤ D)
    (hB : 1 ≤ B) (hρ : 0 ≤ ρ)
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hM : M ≤ H * A)
    (hN : N ≤ J * A * Real.log D ^ 11) (T : Option ℝ) :
    let P := potentialTop D A p hc T U
    let Q := potentialOne B Scale.γ₂ A hc U
    let K := errorConstant U M N (longConstant B D A p hc T ρ)
    publicErrorConstant L ℓ ρ P Q K ≤ errorBudget D A U p hc ρ H J := by
  have hl := zero_le_one.trans (log_ge_one hD)
  have hs := sqrtBandFactor_pos 0
  have hr' := sqrtBandFactor_pos 1
  have ht := topFactor_nonneg p hc
  have hf := bandFactor_nonneg hp hc₀ hc hρ hH J
  dsimp only
  rw [publicErrorConstant,errorBudget]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_right
      (mul_le_mul (potentialTop_log hD hA hU hp hc T) (potentialOne_log hB hA hU hc)
        (potentialOne_nonneg (zero_lt_one.trans_le hB) _ hA hc₀ hc hU) (by positivity))
      (by positivity)).trans_eq ?_
    unfold squareFactor
    ring
  refine (mul_le_mul_of_nonneg_left
    (publicBandConstant_log hD hB hρ hA hU hp hc₀ hc hH hJ hM hN T)
    (Nat.cast_nonneg _)).trans ?_
  exact (mul_le_mul_of_nonneg_right (log_band_count hℓ hr hD) (by positivity)).trans_eq (by ring)

end CriticalNS.Damped
