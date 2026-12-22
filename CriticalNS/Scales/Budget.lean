module

public import CriticalNS.Scales.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 公开 (4.21) 至 (4.22) 的一致吸收与归纳闭合。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scale

open Filter
open scoped Topology

variable {d g h a b C k x : ℝ} {N n : ℕ}

/-- 归一化后只需检查两项损失各自有足够衰减。 -/
theorem absorb_pair (hx : 1 ≤ x) (ha : 3 * x ≤ a) (hb : 3 * x ≤ b)
    (hc : C ≤ Real.exp x / 2) :
    C * (Real.exp (-a) + Real.exp (-b)) ≤ Real.exp (-(x + 1)) := by
  have aux (y : ℝ) (hy : 3 * x ≤ y) : C * Real.exp (-y) ≤ Real.exp (-(x + 1)) / 2 := by
    calc
      _ ≤ Real.exp x / 2 * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
      _ = Real.exp (x - y) / 2 := by rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  rw [mul_add]
  linarith [aux a ha, aux b hb]

theorem polynomial_small (C k : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ k ≤ Real.exp x / 2 := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_exp_div_rpow_atTop k).eventually (eventually_ge_atTop (2 * C))] with x hx hs
  have := (le_div_iff₀ (Real.rpow_pos_of_pos hx k)).mp hs
  linarith

/-- 把单个实参数的最终条件变成关于偏移量与全部迭代步的联合条件。 -/
theorem eventually_m {Q : ℝ → Prop} (hq : ∀ᶠ x : ℝ in atTop, Q x) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, Q (m N n) := by
  obtain ⟨M, hm⟩ := eventually_atTop.1 hq
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop M)]
    with N hN
  intro n
  exact hm _ (le_trans hN (le_add_of_nonneg_right (Nat.cast_nonneg n)))

theorem absorb_eventually (hb : 0 < b) (C k : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      C * x ^ k * (Real.exp (-(step x)) + Real.exp (-(b * x ^ 3))) ≤ Real.exp (-(x + 1)) := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (3 / b), polynomial_small C k]
    with x hx hx' hc
  refine absorb_pair hx ?_ ?_ hc
  · unfold step
    nlinarith
  · have h1 := (div_le_iff₀ hb).mp hx'
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg x)]

theorem absorb_ratios (hgh : g < h) (C k : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      C * m N n ^ k * (B N n / B N (n + 1) + B N n ^ (-h + g)) ≤ ρ N (n + 1) := by
  filter_upwards [eventually_m (absorb_eventually (sub_pos.mpr hgh) C k)] with N hN
  intro n
  rw [← inv_div, B_ratio, ← Real.exp_neg, ρ, m_succ, B, ← Real.exp_mul,
    show m N n ^ 3 * (-h + g) = -((h - g) * m N n ^ 3) by ring]
  exact hN n

theorem absorb_laplacian (hC : 0 ≤ C)
    (hb : C * (B N n / B N (n + 1) + B N n ^ (-h + g)) ≤ ρ N (n + 1)) :
    C * B N n ≤ B N (n + 1) := by
  apply (div_le_one (B_pos N (n + 1))).mp
  have hl := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Real.rpow_pos_of_pos (B_pos N n) (-h + g)).le :
      B N n / B N (n + 1) ≤ _) hC
  rw [← mul_div_assoc] at hl
  simpa using hl.trans (hb.trans (ρ_le_one N (n + 1)))

theorem next_residual {F S : ℝ} (hd : 0 < d)
    (hf : F ≤ C * B N n) (hs : S ≤ C * δ d g N n * B N n ^ (-h))
    (hb : C * (B N n / B N (n + 1) + B N n ^ (-h + g)) ≤ ρ N (n + 1)) :
    F / B N (n + 1) + S / δ d g N (n + 1) ≤ ρ N (n + 1) := by
  refine le_trans (add_le_add (div_le_div_of_nonneg_right hf (B_pos N (n + 1)).le)
    (div_le_div_of_nonneg_right hs (δ_pos hd g N (n + 1)).le)) ?_
  rw [mul_add, ← mul_div_assoc] at hb
  have he : C * δ d g N n * B N n ^ (-h) / δ d g N (n + 1) = C * B N n ^ (-h + g) := by
    have hp := δ_pos hd g N n
    have hbp := Real.rpow_pos_of_pos (B_pos N n) (-g)
    rw [δ_succ, show -h + g = -h - -g by ring, Real.rpow_sub (B_pos N n)]
    field_simp
  rwa [he]

/-- 残差和拉普拉斯用同一个偏移量 N，允许多项式系数和次数独立给定。 -/
theorem budget_eventually (hd : 0 < d) (hgh : g < h) (hC : 0 ≤ C) (k : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ F S A : ℝ,
      F ≤ C * m N n ^ k * B N n →
      S ≤ C * m N n ^ k * δ d g N n * B N n ^ (-h) →
      A ≤ C * m N n ^ k * B N n →
      F / B N (n + 1) + S / δ d g N (n + 1) ≤ ρ N (n + 1) ∧ A ≤ B N (n + 1) := by
  filter_upwards [absorb_ratios hgh C k] with N hN
  intro n F S A hf hs ha
  exact ⟨next_residual hd hf hs (hN n),
    ha.trans (absorb_laplacian (mul_nonneg hC (Real.rpow_nonneg (m_nonneg N n) k)) (hN n))⟩


end CriticalNS.Scale
