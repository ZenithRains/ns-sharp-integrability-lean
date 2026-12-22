module

public import CriticalNS.Correction.DampedDepth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 联合选择的对数损失

矩阵列界有六个对数因子，角点复原再用四个，
从二进块拼接任意连续区间再用一个。所有常数和步参数分开。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.Fourier Set

variable {L ℓ P A C B p c : ℝ} {h N : ℕ}

def gridCoefficient : ℝ := 1920 * 6^6 * 4^2 * 25 + 1

def blockCoefficient (p : ℝ) (hc : c < 1/4) : ℝ :=
  40 * √3 * columnConstant 6 p 1 hc * gridCoefficient * (2 / Real.log 2)^10

def intervalCoefficient (p : ℝ) (hc : c < 1/4) : ℝ :=
  4 / Real.log 2 * (normCost 3).toReal * blockCoefficient p hc

theorem blockCoefficient_nonneg (hp : 0 < p) (hc : c < 1/4) :
    0 ≤ blockCoefficient p hc := by
  have hC := columnConstant_nonneg 6 hp zero_le_one hc
  unfold blockCoefficient gridCoefficient
  positivity

theorem intervalCoefficient_nonneg (hp : 0 < p) (hc : c < 1/4) :
    0 ≤ intervalCoefficient p hc := by
  have h := blockCoefficient_nonneg hp hc
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold intervalCoefficient
  positivity

private theorem grid_polynomial (h : ℕ) :
    1920 * (h+1 : ℝ) * (↑(6*h+1 : ℕ) + 1 : ℝ)^6 * (↑(4*h : ℕ) + 1 : ℝ)^2 *
        (25 * (h+1 : ℝ)) + 1 ≤
      gridCoefficient * (h+1 : ℝ)^10 := by
  push_cast
  have hx : 6 * (h : ℝ) + 1 + 1 ≤ 6 * (h+1 : ℝ) := by linarith
  have hy : 4 * (h : ℝ) + 1 ≤ 4 * (h+1 : ℝ) := by linarith
  have hz : 1 ≤ (h+1 : ℝ)^10 := one_le_pow₀ (by simp)
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 6)
      (by positivity)) (pow_le_pow_left₀ (by positivity) hy 2)
      (by positivity) (by positivity)) (by positivity)) hz).trans_eq ?_
  unfold gridCoefficient
  ring

/-- 这一步之前的精确表达式为 chosenConstant_eq，不使用最坏波段数。 -/
theorem chosenConstant_depth (hL : 0 < L) (hℓ : 0 < ℓ)
    (hD : L/ℓ ≤ P^2) (hP : 4 ≤ P) (hN : (N : ℝ) ≤ P) (hC : 0 ≤ C)
    (w : ↥(retained L ℓ)) :
    chosenConstant (selectionDepth P) (6 * selectionDepth P + 1) (4 * selectionDepth P) N
      L (fun i : ↥(retained L ℓ) => wavelength L i) C w ≤
      40 * √3 * C * (gridCoefficient * ((selectionDepth P : ℝ)+1)^10) := by
  have hP' : 0 < P := by linarith
  have hr : (wavelength L w / L)⁻¹ ≤ P^2 := by
    rw [inv_div]
    exact (div_le_div_of_nonneg_left hL.le hℓ ((mem_retained hℓ).mp w.property)).trans hD
  have he := (mul_le_mul_of_nonneg_right (selection_samplingError hP' hr)
    (Nat.cast_nonneg N)).trans (selection_grid_error_budget hP hN)
  rw [chosenConstant_eq]
  exact mul_le_mul_of_nonneg_left ((add_le_add
    (mul_le_mul_of_nonneg_left (selection_band_weight hL hℓ hD hP) (by positivity)) he).trans
      (grid_polynomial _)) (by positivity)

theorem chosenConstant_log (hL : 0 < L) (hℓ : 0 < ℓ)
    (hD : L/ℓ ≤ P^2) (hP : 4 ≤ P) (hN : (N : ℝ) ≤ P)
    (hA : 0 ≤ A) (hp : 0 < p) (hc : c < 1/4) (w : ↥(retained L ℓ)) :
    chosenConstant (selectionDepth P) (6 * selectionDepth P + 1) (4 * selectionDepth P) N
      L (fun i : ↥(retained L ℓ) => wavelength L i) (columnConstant 6 p A hc) w ≤
      blockCoefficient p hc * A * Real.log P ^ 10 := by
  have hC := columnConstant_nonneg 6 hp hA hc
  have hg : 0 ≤ gridCoefficient := by unfold gridCoefficient; positivity
  refine (chosenConstant_depth hL hℓ hD hP hN hC w).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (selectionDepth_add_one hP) 10) hg) (by positivity)).trans_eq ?_
  unfold blockCoefficient columnConstant
  ring

theorem intervalCost_log (hP : 4 ≤ P) (o i : ℤ) :
    (intervalCost (selectionDepth P) o i : ℝ) ≤ 4 / Real.log 2 * Real.log P := by
  have h₁ : (intervalCost (selectionDepth P) o i : ℝ) ≤ 2 * (selectionDepth P : ℝ) + 1 := by
    exact_mod_cast intervalCost_le _ o i
  have h₂ := selectionDepth_add_one hP
  rw [show (4:ℝ) / Real.log 2 = 2 * (2 / Real.log 2) by ring, mul_assoc]
  linarith

theorem intervalCoefficient_log (hP : 4 ≤ P) (hA : 0 ≤ A) (hp : 0 < p)
    (hc : c < 1/4) (o i : ℤ) :
    (intervalCost (selectionDepth P) o i : ℝ) *
      ((normCost 3).toReal * (blockCoefficient p hc * A * Real.log P ^ 10)) ≤
        intervalCoefficient p hc * A * Real.log P ^ 11 := by
  have hC := blockCoefficient_nonneg hp hc
  refine (mul_le_mul_of_nonneg_right (intervalCost_log hP o i) (by positivity)).trans_eq ?_
  unfold intervalCoefficient
  ring

theorem columnBudget_log (hL : 0 < L) (hℓ : 0 < ℓ)
    (hD : L/ℓ ≤ P^2) (hP : 4 ≤ P) (hC : 0 ≤ C) :
    columnBudget (selectionDepth P) (6 * selectionDepth P + 1) (4 * selectionDepth P)
      (width L (fun i : ↥(retained L ℓ) => wavelength L i)) C ≤
      (960 * 6^3 * 4 * 25 * (2 / Real.log 2)^6) * C * Real.log P ^ 6 := by
  let h := selectionDepth P
  have hx : (↑(6*h+1 : ℕ) + 1 : ℝ) ≤ 6 * (h+1 : ℝ) := by push_cast; linarith
  have hy : (↑(4*h : ℕ) + 1 : ℝ) ≤ 4 * (h+1 : ℝ) := by push_cast; linarith
  have hd : ∀ i : ↥(retained L ℓ), 0 < wavelength L i := fun i => wavelength_pos hL i
  rw [columnBudget_eq]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 3)
      (by positivity)) hy (by positivity) (by positivity))
    (selection_band_weight hL hℓ hD hP) (bandCountWeight_nonneg hL hd)
    (by positivity)) hC).trans ?_
  calc
    _ = (960 * 6^3 * 4 * 25) * C * ((h:ℝ)+1)^6 := by unfold h; ring
    _ ≤ (960 * 6^3 * 4 * 25) * C * (2 / Real.log 2 * Real.log P)^6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (selectionDepth_add_one hP) _) (by positivity)
    _ = _ := by ring

end CriticalNS.Damped
