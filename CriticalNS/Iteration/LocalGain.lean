module

public import CriticalNS.Correction.LocalNumbers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 保留线性交换子的逐带质量、无频带界及真实半径下界的幂次。
这里仅处理系数，场本身满足交换子估计是单独的解析命题。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Damped
variable {b R d p c : ℝ}

theorem linearStress_uniform (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearStress b R d ≤ (√b)⁻¹ * R^(-(1/4:ℝ)) := by
  refine (pow_le_pow_iff_left₀ (linearStress_pos hb hr hd).le (by positivity)
    (by decide : 4 ≠ 0)).mp ((linearStress_fourth hb hr hd).trans_eq ?_)
  rw [mul_pow,inv_pow,show √b ^ 4 = b^2 by rw [show (4:ℕ) = 2*2 by decide, pow_mul,Real.sq_sqrt hb.le],
    ← Real.rpow_mul_natCast hr.le,show -(1/4:ℝ)*(↑(4:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one]
  field_simp

theorem linearStress_gain (hb : 0 < b) (hd : 0 < d) (hc : 0 < c) (hr : c*b^p ≤ R) :
    linearStress b R d ≤ c^(-(1/4:ℝ)) * b^(-(1/2+p/4)) := by
  have h := mul_pos hc (Real.rpow_pos_of_pos hb p)
  refine (linearStress_uniform hb (h.trans_le hr) hd).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos h hr (by norm_num : -(1/4:ℝ) ≤ 0))
      (by positivity : 0 ≤ (√b)⁻¹)).trans_eq ?_
  rw [Real.mul_rpow hc.le (Real.rpow_pos_of_pos hb p).le,
      ← Real.rpow_mul hb.le,Real.sqrt_eq_rpow,← Real.rpow_neg hb.le,
      mul_left_comm,← Real.rpow_add hb,show -(1/2:ℝ)+p * -(1/4) = -(1/2+p/4) by ring]

theorem linearForce_gain (hb : 0 < b) (hd : 0 < d) (hc : 0 < c) (hr : c*b^p ≤ R) :
    linearForce b R d ≤ (c^(-(1/4:ℝ))*b^(-(1/2+p/4))+1)/(c*b^p) := by
  have h := mul_pos hc (Real.rpow_pos_of_pos hb p)
  refine (linearForce_le hb (h.trans_le hr) hd).trans ?_
  exact div_le_div₀ (by positivity) (add_le_add_left (linearStress_gain hb hd hc hr) 1) h hr

theorem linear_margins :
    let p := 1 - γ₁/2
    1/2 + p/4 = (5999/8000:ℝ) ∧
    1/2 + p/4 - 1/10 = (5199/8000:ℝ) ∧
    p - 1/10 = (1799/2000:ℝ) := by norm_num [γ₁]


end CriticalNS.Scale
