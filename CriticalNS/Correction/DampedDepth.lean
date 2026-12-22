module

public import CriticalNS.Correction.DampedSelection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 共同网格、真实列常数与对数层数

整数深度 H 使 2^H 至少为 P。时间索引使用 H 层，空间使用 6H+1 层，
压缩热龄使用 4H 层。前者足以容纳所有真实格，后两者保证原有 P⁻⁴ 格宽。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.Fourier Set

variable {W : Type} [Fintype W] {d : W → ℝ} {L ℓ P C B r : ℝ} {h n m N : ℕ}

/-- 对于每个波段仅计入 3·40 个真实分量。 -/
theorem feature_sum (d : W → ℝ) (L : ℝ) (f : ℝ → ℝ) :
    (∑ e : Feature W, f (width L d e)) = 120 * ∑ w, f (d w/L) := by
  simp only [Fintype.sum_prod_type, width, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  norm_num

def bandCountWeight (L : ℝ) (d : W → ℝ) : ℝ := ∑ w, (d w / L + 2)^3

theorem columnBudget_eq (h n m : ℕ) (L : ℝ) (d : W → ℝ) (C : ℝ) :
    columnBudget h n m (width L d) C =
      960 * (h+1 : ℝ) * (n+1 : ℝ)^3 * (m+1 : ℝ) * bandCountWeight L d * C := by
  rw [columnBudget, feature_sum d L (fun x => boxCost n m x * C)]
  simp only [boxCost, ← Finset.sum_mul, ← Finset.mul_sum, bandCountWeight]
  ring

theorem chosenConstant_eq (h n m N : ℕ) (L : ℝ) (d : W → ℝ) (C : ℝ) (w : W) :
    chosenConstant h n m N L d C w =
      40 * √3 * C * (1920 * (h+1 : ℝ) * (n+1 : ℝ)^6 * (m+1 : ℝ)^2 *
        bandCountWeight L d + samplingError n m (d w / L) * N) := by
  rw [chosenConstant, reconstructionCost, columnBudget_eq]
  ring

def selectionP (N : ℕ) (B L ℓ : ℝ) : ℝ := 10 + N + B + L + ℓ⁻¹

theorem selectionP_bounds (hB : 0 ≤ B) (hL : 0 < L) (hℓ : 0 < ℓ) (N : ℕ) :
    4 ≤ selectionP N B L ℓ ∧ (N : ℝ) ≤ selectionP N B L ℓ ∧
    L/ℓ ≤ selectionP N B L ℓ ^ 2 := by
  have hℓ' := inv_pos.mpr hℓ
  unfold selectionP
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) N], by linarith,
    ?_⟩
  rw [div_eq_mul_inv, sq]
  exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) N])
    (by linarith [Nat.cast_nonneg (α := ℝ) N]) hℓ'.le (by positivity)

def selectionDepth (P : ℝ) : ℕ := ⌈Real.log P / Real.log 2⌉₊

theorem le_pow_selectionDepth (hP : 0 < P) : P ≤ 2 ^ selectionDepth P := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [← Real.log_le_log_iff hP (by positivity), Real.log_pow, ← div_le_iff₀ h₂]
  exact Nat.le_ceil _

theorem selectionDepth_add_one (hP : 4 ≤ P) :
    (selectionDepth P : ℝ) + 1 ≤ 2 / Real.log 2 * Real.log P := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₀ : 2 ≤ Real.log P / Real.log 2 := by
    rw [le_div_iff₀ h₂]
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^2)
      (show (2:ℝ)^2 ≤ P by linarith)
    rw [Real.log_pow] at h
    exact_mod_cast h
  have hh := Nat.ceil_lt_add_one (zero_le_two.trans h₀)
  unfold selectionDepth
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith

theorem selection_band_count (hℓ : 0 < ℓ) (hD : L/ℓ ≤ P^2) (hP : 0 < P) :
    (retained L ℓ).card ≤ 2 * selectionDepth P + 1 := by
  refine (Finset.card_le_card (t := Finset.range (2 * selectionDepth P + 1)) ?_).trans_eq
    (Finset.card_range _)
  intro i hi
  have h : (2:ℝ)^i ≤ L / ℓ := (le_div_iff₀ hℓ).mpr (by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ((mem_retained hℓ).mp hi))
  have hh := (h.trans hD).trans
    (pow_le_pow_left₀ hP.le (le_pow_selectionDepth hP) 2)
  rw [← pow_mul, mul_comm (selectionDepth P)] at hh
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le
    ((pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hh))

theorem selection_grid_space (hP : 0 < P) (hrP : r⁻¹ ≤ P^2) :
    2 / 2^(6 * selectionDepth P + 1) / r ≤ 1 / P^4 := by
  have hh := pow_le_pow_left₀ hP.le (le_pow_selectionDepth hP) 6
  rw [pow_succ, mul_comm 6, pow_mul, div_eq_mul_inv _ r]
  have hs : (2:ℝ) / ((2^selectionDepth P)^6 * 2) = 1 / ((2^selectionDepth P)^6) := by
    field_simp
  rw [hs, one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right hrP (pow_pos hP 4).le).trans
    ((le_of_eq (by ring : P^2 * P^4 = P^6)).trans hh)

theorem selection_grid_time (hP : 0 < P) :
    (1:ℝ) / 2^(4 * selectionDepth P) ≤ 1 / P^4 := by
  rw [mul_comm 4, pow_mul]
  exact div_le_div_of_nonneg_left zero_le_one (pow_pos hP 4)
    (pow_le_pow_left₀ hP.le (le_pow_selectionDepth hP) 4)

theorem selection_samplingError (hP : 0 < P) (hrP : r⁻¹ ≤ P^2) :
    samplingError (6 * selectionDepth P + 1) (4 * selectionDepth P) r ≤ 4 / P^4 := by
  unfold samplingError
  refine (add_le_add (mul_le_mul_of_nonneg_left (selection_grid_space hP hrP)
    (by norm_num : (0:ℝ) ≤ 3)) (selection_grid_time hP)).trans_eq ?_
  ring

theorem bandCountWeight_nonneg (hL : 0 < L) (hd : ∀ w, 0 < d w) :
    0 ≤ bandCountWeight L d :=
  Finset.sum_nonneg fun w _ => pow_nonneg
    (add_nonneg (div_pos (hd w) hL).le zero_le_two) _

/-- 二进波长的常数项计 8 倍波段数，高次项只增加 232/7。 -/
theorem bandCountWeight_dyadic (hL : 0 < L) (J : Finset ℕ) :
    bandCountWeight L (fun i : ↥J => wavelength L i) ≤ 8 * (J.card : ℝ) + 232/7 := by
  let R (i : ℕ) := wavelength L i / L
  have hR (i : ℕ) : 0 < R i := div_pos (wavelength_pos hL _) hL
  have hR' (i : ℕ) : R i ≤ 1 := (div_le_one hL).mpr (wavelength_le hL.le i)
  have hs (k : ℕ) (hk : 0 < k) :
      ∑ i ∈ J, (R i)^k ≤ (2:ℝ)^k / (2^k-1) := by
    have h := sum_geometric_falling (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hk.ne')
      (fun i => (pow_pos (hR i) k).le)
      (fun i => by rw [← mul_pow, show 2 * R (i+1) = R i by unfold R; rw [wavelength_succ]; ring])
      zero_le_one (J := J) (fun i _ => pow_le_one₀ (hR i).le (hR' i))
    rwa [mul_one] at h
  rw [bandCountWeight, Finset.sum_coe_sort J (fun i => (wavelength L i / L + 2)^3)]
  have he (i : ℕ) : (wavelength L i / L + 2)^3 = 8 + 12 * (R i)^1 + 6 * (R i)^2 + (R i)^3 := by
    unfold R; ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  linarith [hs 1 (by decide), hs 2 (by decide), hs 3 (by decide)]

theorem selection_band_weight (hL : 0 < L) (hℓ : 0 < ℓ) (hD : L/ℓ ≤ P^2) (hP : 4 ≤ P) :
    bandCountWeight L (fun i : ↥(retained L ℓ) => wavelength L i) ≤
      25 * ((selectionDepth P : ℝ)+1) := by
  have hP' : 0 < P := by linarith
  have hh : (2:ℕ) ≤ selectionDepth P :=
    (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      ((by norm_num : (2:ℝ)^2 ≤ 4).trans (hP.trans (le_pow_selectionDepth hP')))
  have hh' : (2:ℝ) ≤ (selectionDepth P : ℝ) := by exact_mod_cast hh
  have hcnt : ((retained L ℓ).card : ℝ) ≤ 2 * (selectionDepth P : ℝ) + 1 := by
    exact_mod_cast selection_band_count hℓ hD hP'
  exact (bandCountWeight_dyadic hL (retained L ℓ)).trans (by linarith)

theorem selection_grid_error_budget (hP : 4 ≤ P) (hN : (N : ℝ) ≤ P) :
    4 / P^4 * N ≤ 1 := by
  have hP' : 0 < P := by linarith
  refine (mul_le_mul_of_nonneg_left hN (by positivity : (0:ℝ) ≤ 4 / P^4)).trans ?_
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  have h : (4:ℝ) ≤ P^3 := hP.trans (le_self_pow₀ (by linarith) (by decide))
  exact (mul_le_mul_of_nonneg_right h hP'.le).trans_eq (by ring)

end CriticalNS.Damped
