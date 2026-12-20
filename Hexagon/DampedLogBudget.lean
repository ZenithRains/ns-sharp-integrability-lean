module

public import Hexagon.DampedAppliedCorrection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 联合选取的对数常数

D 是联合选取时的总尺度 selectionP。三阶势及二阶速度的 L∞ 系数
至多损失 log(D) 的十一次方，L¹ 系数无对数损失。截断高频项单列 log B。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open Hexagon.Fourier Hexagon.Positive Chart MeasureTheory Set Filter
open scoped ENNReal Real

variable {L ℓ D B ρ A U W C cE p c : ℝ}

theorem log_ge_one (hD : 4 ≤ D) : 1 ≤ Real.log D := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [Real.log_inv] at hh
  have he := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ D by linarith)
  rw [Real.log_pow] at he
  norm_num at he
  linarith

theorem log_band_count (hℓ : 0 < ℓ) (hr : L/ℓ ≤ D^2) (hD : 4 ≤ D) :
    (Fintype.card (Bands L ℓ) : ℝ) ≤ 4 / Real.log 2 * Real.log D := by
  have hh : (Fintype.card (Bands L ℓ) : ℝ) ≤ 2 * (selectionDepth D : ℝ) + 1 := by
    rw [Fintype.card_coe]
    exact_mod_cast selection_band_count hℓ hr (by linarith : 0 < D)
  rw [show (4:ℝ) / Real.log 2 = 2 * (2 / Real.log 2) by ring,mul_assoc]
  exact hh.trans ((by linarith : 2 * (selectionDepth D : ℝ) + 1 ≤ 2 * (selectionDepth D + 1 : ℝ)).trans
    (mul_le_mul_of_nonneg_left (selectionDepth_add_one hD) zero_le_two))

theorem prefixTop_log (hD : 4 ≤ D) (hA : 0 ≤ A) (hp : 0 < p) (hc : c < 1/4)
    (hW : 0 ≤ W) :
    prefixTopConstant (selectionDepth D) 3 (blockCoefficient p hc * A * Real.log D ^ 10) W ≤
      (W/2 * intervalCoefficient p hc) * A * Real.log D ^ 11 := by
  have hx := blockCoefficient_nonneg hp hc
  unfold prefixTopConstant
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (selectionDepth_add_one hD) hW) (by positivity))
      (by positivity)).trans_eq ?_
  unfold intervalCoefficient
  ring

theorem stepTop_log (hD : 4 ≤ D) (hA : 0 ≤ A) (hp : 0 < p) (hc : c < 1/4)
    (T : Option ℝ) :
    stepTopConstant D A p hc T ≤ intervalCoefficient p hc * A * Real.log D ^ 11 := by
  obtain ⟨hw,hW⟩ := variationFactor_bounds T
  have h := intervalCoefficient_nonneg hp hc
  have h₀ := zero_le_one.trans (log_ge_one hD)
  refine (prefixTop_log hD hA hp hc (zero_le_one.trans hw)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left h (by linarith)) hA) (by positivity)

theorem prefixOne_log (hB : 1 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hc : c < 1/4) :
    prefixOneConstant B Scale.γ₂ A W hc 3 ≤
      prefixOneConstant 1 Scale.γ₂ 1 W hc 3 * A := by
  have hc' := impulseConstant_pos hc 3
  have he := Real.rpow_le_one_of_one_le_of_nonpos hB
    (by norm_num [Scale.γ₂] : 2 * Scale.γ₂ - 2 ≤ 0)
  unfold prefixOneConstant
  refine (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by positivity)).trans_eq ?_
  rw [Real.one_rpow]
  ring

def topFactor (p : ℝ) (hc : c < 1/4) :=
  max (intervalCoefficient p hc) (shortConstant 1)

def oneFactor (hc : c < 1/4) :=
  max (prefixOneConstant 1 Scale.γ₂ 1 1 hc 3) (shortConstant 1)

theorem topFactor_nonneg (p : ℝ) (hc : c < 1/4) : 0 ≤ topFactor p hc :=
  (shortConstant_nonneg zero_le_one).trans (le_max_right _ _)

theorem oneFactor_nonneg (hc : c < 1/4) : 0 ≤ oneFactor hc :=
  (shortConstant_nonneg zero_le_one).trans (le_max_right _ _)

theorem potentialTop_log (hD : 4 ≤ D) (hA : 0 ≤ A) (hU : 0 ≤ U) (hp : 0 < p)
    (hc : c < 1/4) (T : Option ℝ) :
    potentialTop D A p hc T U ≤ topFactor p hc * (A+U) * Real.log D ^ 11 := by
  have h := log_ge_one hD
  have h₀ := zero_le_one.trans h
  have hi := one_le_pow₀ h (n := 11)
  rw [potentialTop,mul_add,add_mul]
  refine add_le_add ((stepTop_log hD hA hp hc T).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)
      (by positivity))) ?_
  refine (le_mul_of_one_le_right (shortConstant_nonneg hU) hi).trans ?_
  have hu : shortConstant U = shortConstant 1 * U := by unfold shortConstant; ring
  rw [hu]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hU) (by positivity)

theorem potentialOne_log (hB : 1 ≤ B) (hA : 0 ≤ A) (hU : 0 ≤ U) (hc : c < 1/4) :
    potentialOne B Scale.γ₂ A hc U ≤ oneFactor hc * (A+U) := by
  have he := Real.rpow_le_one_of_one_le_of_nonpos hB
    (by norm_num [Scale.γ₂] : 2 * Scale.γ₂ - 2 ≤ 0)
  rw [potentialOne,mul_add]
  refine add_le_add ((prefixOne_log hB hA zero_le_one hc).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)) ?_
  refine (mul_le_of_le_one_right (shortConstant_nonneg hU) he).trans ?_
  rw [show shortConstant U = shortConstant 1 * U by unfold shortConstant; ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hU

def cutoffFactor (p : ℝ) (hc : c < 1/4) (C cE : ℝ) :=
  (cutoffVariation/2 * intervalCoefficient p hc) * (C / cE^2)

theorem cutoffFactor_nonneg (hp : 0 < p) (hc : c < 1/4) (hC : 0 ≤ C) (cE : ℝ) :
    0 ≤ cutoffFactor p hc C cE :=
  mul_nonneg (mul_nonneg (div_nonneg cutoffVariation_nonneg zero_le_two)
    (intervalCoefficient_nonneg hp hc)) (div_nonneg hC (sq_nonneg _))

theorem cutoffHigh_log (hB : 1 ≤ B) (hD : 4 ≤ D) (hA : 0 ≤ A) (hp : 0 < p)
    (hc : c < 1/4) (hC : 0 ≤ C) (cE : ℝ) :
    cutoffHigh B D A p hc C cE ≤ cutoffFactor p hc C cE * A * Real.log D ^ 11 * Real.log B := by
  have h := Real.log_nonneg hB
  refine (mul_le_mul_of_nonneg_right (prefixTop_log hD hA hp hc cutoffVariation_nonneg)
    (by positivity : 0 ≤ C * Real.log B / cE^2)).trans_eq ?_
  unfold cutoffFactor
  ring

end Hexagon.Damped
