module

public import CriticalNS.Transport.PulseCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 新脉冲之间的相互作用。先分开记录三个量的指数，最后才统一放宽。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


open Scale

variable {b h : ℝ}

/-- β 是时间指数，h 是中心最小间距的指数。 -/
theorem pulse_power (hb : 0 < b) (β h : ℝ) (k j : ℕ) :
    (b ^ (-β)) ^ k / (b ^ (-h)) ^ j = b ^ (-(k:ℝ)*β + j*h) := by
  rw [← Real.rpow_mul_natCast hb.le, ← Real.rpow_mul_natCast hb.le, ← Real.rpow_sub hb]
  congr 1
  ring

theorem far_gradient_exponent (hb : 0 < b) :
    τ b / separation b ^ 4 = b ^ (-(11/10:ℝ)) := by
  rw [τ_rpow hb, separation, ← Real.rpow_mul_natCast hb.le, ← Real.rpow_sub hb]
  norm_num

theorem pair_value_exponent (hb : 0 < b) :
    τ b ^ 2 / separation b ^ 3 = b ^ (-(27/10:ℝ)) := by
  rw [τ_rpow hb, separation, pulse_power hb]
  norm_num

theorem pair_far_gradient_exponent (hb : 0 < b) :
    τ b ^ 2 / separation b ^ 4 = b ^ (-(13/5:ℝ)) := by
  rw [τ_rpow hb, separation, pulse_power hb]
  norm_num

theorem pair_integrated_gradient_exponent (hb : 0 < b) :
    τ b / separation b ^ 3 * b ^ (-(1/2:ℝ)) = b ^ (-(17/10:ℝ)) := by
  rw [far_exponent hb, ← Real.rpow_add hb]
  norm_num

/-- 给定 β 和 h，三个指数分别达到目标负幂 −σ 的充要条件。
    L 为本步梯度 L¹ 的衰减指数。 -/
theorem pair_constraints (β h L σ : ℝ) :
    (-2*β + 3*h ≤ -σ ∧ -2*β + 4*h ≤ -σ ∧ -β + 3*h - L ≤ -σ) ↔
    (3*h + σ ≤ 2*β ∧ 4*h + σ ≤ 2*β ∧ 3*h + σ ≤ β + L) := by
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem pair_margins :
    (27/10:ℝ) - 1/2 = 11/5 ∧ (13/5:ℝ) - 1/2 = 21/10 ∧
    (17/10:ℝ) - 1/2 = 6/5 := by norm_num

/-- 三个系数允许分别包含 m 的幂或对数损失。 -/
def pairScale (b d X Y Z : ℝ) :=
  X * (τ b^2/d^3) + Y * (τ b^2/d^4) + Z * (τ b/d^3 * b^(-(1/2:ℝ)))

theorem pairScale_exact (hb : 0 < b) (X Y Z : ℝ) :
    pairScale b (separation b) X Y Z =
      X*b^(-(27/10:ℝ)) + Y*b^(-(13/5:ℝ)) + Z*b^(-(17/10:ℝ)) := by
  rw [pairScale, pair_value_exponent hb, pair_far_gradient_exponent hb,
    pair_integrated_gradient_exponent hb]

theorem pairScale_le (hb : 1 ≤ b) {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    pairScale b (separation b) X Y Z ≤ (X + Y + Z) * b^(-(17/10:ℝ)) := by
  rw [pairScale_exact (by linarith : 0 < b), add_mul, add_mul]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb (by norm_num)) hx)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb (by norm_num)) hy)) le_rfl

theorem pairScale_gain (hb : 1 ≤ b) {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    pairScale b (separation b) X Y Z ≤
      (X + Y + Z) * b^(-(1/2:ℝ)) * b^(-(6/5:ℝ)) := by
  rw [mul_assoc, ← Real.rpow_add (by linarith : 0 < b),
    show -(1/2:ℝ) + -(6/5:ℝ) = -(17/10:ℝ) by norm_num]
  exact pairScale_le hb hx hy

theorem pair_uniform_loss (hb : 1 ≤ b) {m C k : ℝ} (hm : 0 ≤ m) (hC : 0 ≤ C) :
    C * m^k * (τ b^2/separation b^3 + τ b^2/separation b^4 +
      τ b/separation b^3 * b^(-(1/2:ℝ))) ≤
    3*C * m^k * b^(-(17/10:ℝ)) := by
  have h := pairScale_le (X := 1) (Y := 1) (Z := 1) hb (by norm_num) (by norm_num)
  simp only [pairScale, one_mul] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C * m^k)).trans (le_of_eq (by ring))


theorem prior_core_near (hb : 0 < b) :
    √b * b^(-(18/20:ℝ)) / separation b^3 = b^(-(1/10:ℝ)) ∧
    √b * b^(-(18/20:ℝ)) / separation b^4 = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb, separation, ← Real.rpow_mul_natCast hb.le,
    ← Real.rpow_mul_natCast hb.le, ← Real.rpow_sub hb, ← Real.rpow_sub hb]
  norm_num

theorem prior_new_exponents (hb : 0 < b) :
    b^(-(1/10:ℝ)) * τ b = b^(-(8/5:ℝ)) ∧
    b^(-(2/5:ℝ)) * (τ b/separation b^3) = b^(-(8/5:ℝ)) ∧
    b^(-(1/10:ℝ)) * b^(-(1/2:ℝ)) = b^(-(3/5:ℝ)) ∧
    b^(-(2/5:ℝ)) * (τ b/separation b^4) = b^(-(3/2:ℝ)) ∧
    1 * τ b = b^(-(3/2:ℝ)) ∧
    b^((1/20:ℝ)) * (τ b/separation b^3) = b^(-(23/20:ℝ)) := by
  rw [far_exponent hb, far_gradient_exponent hb, τ_rpow hb]
  simp only [← Real.rpow_add hb, one_mul]
  norm_num

theorem prior_new_margin : (3/5:ℝ) - 1/2 = 1/10 := by norm_num


end CriticalNS.Pulse
