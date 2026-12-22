module

public import CriticalNS.Correction.UnitLocalJet
public import CriticalNS.Correction.ErrorCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 逐项量纲与二阶统一常数。z = h/R 计入每个截断或线段密度导数，
y = h/d 计入每个输入导数。每项总指数为实际微分阶数。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Fourier

open Bogovskii

variable {h R d z y M : ℝ} {K K' C : ℕ → ℝ}

def rawJetFactor (z y : ℝ) (K C : ℕ → ℝ) (n : ℕ) :=
  cutoffCost z K (fun b => y^b) 0 n + cutoffCost z C (cutoffCost z K (fun b => y^b) 1) 0 n

theorem cutJetCost_factor (hh : 0 < h) (hR : 0 < R) (hd : 0 < d) (K : ℕ → ℝ)
    (t : ℝ) (m n : ℕ) :
    cutJetCost R K (fun b => t / d^b) m n =
      cutoffCost (h/R) K (fun b => (h/d)^b) m n * (t / R^m / h^n) := by
  rw [cutJetCost,cutoffCost,← leibnizSum_mul]
  refine leibnizSum_congr fun a b e => ?_
  rw [← e,div_pow,div_pow,pow_add,pow_add]
  field_simp

theorem unitLocalCost_factor (hh : 0 < h) (hR : 0 < R) (hd : 0 < d) (K C : ℕ → ℝ)
    (t : ℝ) (n : ℕ) :
    unitLocalCost R K C (fun b => t / d^b) n =
      rawJetFactor (h/R) (h/d) K C n * (t / h^n) := by
  rw [unitLocalCost,rawJetFactor,add_mul,cutJetCost_factor hh hR hd,pow_zero,div_one]
  congr 1
  rw [curlJetCost,cutoffCost,← leibnizSum_mul]
  refine leibnizSum_congr fun a b e => ?_
  rw [cutJetCost_factor hh hR hd,Nat.add_zero,pow_one,← e,pow_add,div_pow]
  field_simp

theorem rawJetFactor_nonneg (hz : 0 ≤ z) (hy : 0 ≤ y)
    (hK : ∀ k, 0 ≤ K k) (hC : ∀ k, 0 ≤ C k) (n : ℕ) :
    0 ≤ rawJetFactor z y K C n :=
  add_nonneg (cutoffCost_nonneg hz hK (pow_nonneg hy) _ _)
    (cutoffCost_nonneg hz hC (cutoffCost_nonneg hz hK (pow_nonneg hy) _) _ _)

theorem rawJetFactor_compare (hz : 0 ≤ z) (hz₁ : z ≤ 1) (hy : 0 ≤ y) (hy₁ : y ≤ 1)
    (hK : ∀ k, 0 ≤ K k) (hC : ∀ k, 0 ≤ C k) (n : ℕ)
    (hK' : ∀ k ≤ n+1, K k ≤ K' k * M) :
    rawJetFactor z y K C n ≤ rawJetFactor 1 1 K' C n * M := by
  have he (m k : ℕ) (hm : k+m ≤ n+1) :
      cutoffCost z K (fun b => y^b) m k ≤ cutoffCost 1 K' (fun b => (1:ℝ)^b) m k * M :=
    cutoffCost_compare hz hz₁ hK (pow_nonneg hy) m k
      (fun j hj => hK' j (hj.trans hm)) (fun j _ => pow_le_pow_left₀ hy hy₁ j)
  rw [rawJetFactor,rawJetFactor,add_mul]
  refine add_le_add (he 0 n (by omega)) ?_
  rw [cutoffCost,cutoffCost,← leibnizSum_mul]
  refine leibnizSum_mono fun a b e => ?_
  refine (mul_le_mul (pow_le_pow_left₀ hz hz₁ a)
    (mul_le_mul_of_nonneg_left (he 1 b (by omega)) (hC _))
    (mul_nonneg (hC _) (cutoffCost_nonneg hz hK (pow_nonneg hy) _ _)) (by positivity)).trans_eq ?_
  ring

def rawJetMax (K C : ℕ → ℝ) :=
  max (rawJetFactor 1 1 K C 0) (max (rawJetFactor 1 1 K C 1) (rawJetFactor 1 1 K C 2))

theorem rawJetMax_nonneg (hK : ∀ k, 0 ≤ K k) (hC : ∀ k, 0 ≤ C k) :
    0 ≤ rawJetMax K C :=
  (rawJetFactor_nonneg zero_le_one zero_le_one hK hC 0).trans (le_max_left _ _)

theorem rawJetFactor_le_max (K C : ℕ → ℝ) {n : ℕ} (hn : n ≤ 2) :
    rawJetFactor 1 1 K C n ≤ rawJetMax K C := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem unitLocalCost_uniform (hh : 0 < h) (hhR : h ≤ R) (hhd : h ≤ d)
    (hK : ∀ k, 0 ≤ K k) (hC : ∀ k, 0 ≤ C k) {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : n ≤ 2) :
    unitLocalCost R K C (fun b => t / d^b) n ≤ rawJetMax K C * t / h^n := by
  have hR := hh.trans_le hhR
  have hd := hh.trans_le hhd
  have he := rawJetFactor_compare (div_pos hh hR).le ((div_le_one hR).mpr hhR)
    (div_pos hh hd).le ((div_le_one hd).mpr hhd) hK hC n
    (K' := K) (M := 1) (fun k _ => (mul_one _).ge)
  rw [mul_one] at he
  rw [unitLocalCost_factor hh hR hd,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (he.trans (rawJetFactor_le_max _ _ hn)) (by positivity)

theorem rawJetMax_compare (hK : ∀ k, 0 ≤ K k) (hC : ∀ k, 0 ≤ C k) (hM : 0 ≤ M)
    (hK' : ∀ k ≤ 3, K k ≤ K' k * M) : rawJetMax K C ≤ rawJetMax K' C * M := by
  have he (n : ℕ) (hn : n ≤ 2) : rawJetFactor 1 1 K C n ≤ rawJetMax K' C * M :=
    (rawJetFactor_compare zero_le_one le_rfl zero_le_one le_rfl hK hC n
      (fun j hj => hK' j (by omega))).trans
        (mul_le_mul_of_nonneg_right (rawJetFactor_le_max _ _ hn) hM)
  exact max_le (he 0 (by decide)) (max_le (he 1 (by decide)) (he 2 le_rfl))

theorem rawJetMax_layer (n : ℕ) {i j : ℝ} (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hC : ∀ k, 0 ≤ C k) :
    rawJetMax (layerCutCost n i j) C ≤ rawJetMax Radial.cost C * layerFactor n i j ^ 3 := by
  refine rawJetMax_compare (layerCutCost_nonneg n hij) hC
    (pow_nonneg (layerFactor_pos n hij).le _) ?_
  exact fun k hk => mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (layerFactor_ge_one n hi hij hj) hk) (Radial.cost_nonneg _)

end CriticalNS.Fourier
