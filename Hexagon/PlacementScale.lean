module

public import Hexagon.OldInteraction
public import Hexagon.OrbitPlacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 轨道安放的精确指数。只使用二进制格长的下界，并保留旧轨道的相对行程。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Pulse

open Set Filter
open scoped Topology ContDiff

open Scale

variable {b ℓ α θ σ H C D P Q : ℝ}

theorem placement_powers (hb : 0 < b) (a c : ℝ) (j k : ℕ) :
    (b^(-a))^j / (b^(-c))^k = b^(-a*j + c*k) := by
  rw [← Real.rpow_mul_natCast hb.le, ← Real.rpow_mul_natCast hb.le, ← Real.rpow_sub hb]
  congr 1
  ring

theorem placement_constraints (a c : ℝ) :
    (-2*a + 3*c < 0 ∧ -a + c < 0 ∧ -(11/20:ℝ) < -a) ↔
    (3*c < 2*a ∧ c < a ∧ a < 11/20) := by
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem placement_margins :
    (2*(1/10:ℝ) - 3*γ₂ = 17/100) ∧
    (3*(1/10:ℝ) - 3*γ₂ = 27/100) ∧
    ((1/10:ℝ) - γ₂ = 9/100) ∧
    ((1/10:ℝ) - 2*γ₂ = 8/100) ∧
    ((11/20:ℝ) - 1/10 = 9/20) := by norm_num [γ₂]

theorem exclusion_scales (hb : 0 < b) (hℓ : b^(-γ₂) ≤ ℓ) :
    separation b ^ 2 / ℓ^3 ≤ b^(-(17/100:ℝ)) ∧
    separation b ^ 3 / ℓ^3 ≤ b^(-(27/100:ℝ)) ∧
    separation b / ℓ ≤ b^(-(9/100:ℝ)) ∧
    separation b / ℓ^2 ≤ b^(-(8/100:ℝ)) := by
  have aux (j k : ℕ) : separation b ^ j / ℓ^k ≤ b^(-(1/10:ℝ)*j + γ₂*k) := by
    rw [← placement_powers hb]
    exact div_le_div_of_nonneg_left (pow_nonneg (separation_pos hb).le _) (by positivity)
      (pow_le_pow_left₀ (by positivity) hℓ _)
  exact ⟨by have := aux 2 3; norm_num [γ₂] at this ⊢; exact this,
    by have := aux 3 3; norm_num [γ₂] at this ⊢; exact this,
    by have := aux 1 1; norm_num [γ₂] at this ⊢; exact this,
    by have := aux 1 2; norm_num [γ₂] at this ⊢; exact this⟩

def commonDistanceCost (ℓ d H C p q : ℝ) :=
  Rotations.uniformCost C p q H ℓ d d

theorem placementCost_fine (hb : 0 < b) (hℓ : b^(-γ₂) ≤ ℓ)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    commonDistanceCost ℓ (3*separation b) H C P Q ≤
      729*Q*H*b^(-(17/100:ℝ)) + 2187*Q*b^(-(27/100:ℝ)) +
      3*(C+384*P)*b^(-(9/100:ℝ)) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := exclusion_scales hb hℓ
  have h := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 729*Q*H))
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2187*Q)))
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 3*(C+384*P)))
  exact le_trans (le_of_eq (by unfold commonDistanceCost Rotations.uniformCost; ring)) h

/-- 大于零的幂次余量都可以一致吸收 m 的任意固定实次幂。 -/
theorem polynomial_rpow_lt {ε : ℝ} (hθ : 0 < θ) (hc : 0 ≤ C) (k : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ k * B N n ^ (-θ) < ε := by
  filter_upwards [absorb_ratios hθ (C/ε) k] with N hN
  intro n
  have hl := hN n
  rw [add_zero] at hl
  have ht : ρ N (n+1) < 1 := by
    rw [ρ, m_succ, Real.exp_lt_one_iff]
    linarith [m_nonneg N n]
  have hm := m_nonneg N n
  have hlt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (div_nonneg (B_pos N n).le (B_pos N (n+1)).le)) (by positivity))
      (hl.trans_lt ht)
  rwa [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_one hε] at hlt

theorem placement_small (hH : 0 ≤ H) (hC : 0 ≤ C) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (k : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ p q : ℝ,
      (B N n)^(-γ₂) ≤ ℓ → 0 ≤ p → p ≤ P → 0 ≤ q → q ≤ Q * m N n ^ k →
      commonDistanceCost ℓ (3*separation (B N n)) H C p q < 1 := by
  have h₁ := polynomial_rpow_lt (by norm_num : (0:ℝ) < 17/100)
    (by positivity : 0 ≤ 729*Q*H) k (by norm_num : (0:ℝ) < 1/3)
  have h₂ := polynomial_rpow_lt (by norm_num : (0:ℝ) < 27/100)
    (by positivity : 0 ≤ 2187*Q) k (by norm_num : (0:ℝ) < 1/3)
  have h₃ := polynomial_rpow_lt (by norm_num : (0:ℝ) < 9/100)
    (by positivity : 0 ≤ 3*(C+384*P)) 0 (by norm_num : (0:ℝ) < 1/3)
  filter_upwards [h₁,h₂,h₃] with N h₁ h₂ h₃
  intro n ℓ p q hℓ hp hp' hq hq'
  have hb := B_pos N n
  apply lt_of_le_of_lt (placementCost_fine hb hℓ hH hC hp hq)
  have u : 729*q*H*(B N n)^(-(17/100:ℝ)) < 1/3 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by positivity)) (h₁ n)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' (by norm_num : (0:ℝ) ≤ 729))
      hH).trans (le_of_eq (by ring))
  have v : 2187*q*(B N n)^(-(27/100:ℝ)) < 1/3 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by positivity)) (h₂ n)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hq' (by norm_num)
  have w : 3*(C+384*p)*(B N n)^(-(9/100:ℝ)) < 1/3 := by
    have hh := h₃ n
    rw [Real.rpow_zero, mul_one] at hh
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hh
  linarith

theorem drift_small (hC : 0 ≤ C) (k : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      C * m N n ^ k * (B N n)^((19/20:ℝ)) * τ (B N n) < separation (B N n) := by
  filter_upwards [polynomial_rpow_lt (by norm_num : (0:ℝ) < 9/20) hC k zero_lt_one] with N hN
  intro n
  rw [mul_assoc, ← div_lt_one (separation_pos (B_pos N n)), mul_div_assoc,
    (drift_exponents (B_pos N n)).2.2]
  exact hN n
/-- 以每窗五条新邻居和至多 6n 条旧邻居计数。
H 对应归一化时间内两速度和乘 τ。 -/
theorem window_cost_small (hC : 0 ≤ C) (hH : 0 ≤ H) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ : ℝ, (B N n)^(-γ₂) ≤ ℓ →
      Rotations.uniformCost C 5 (6*n) (4*H/3) ℓ
        (3*separation (B N n)) (3*separation (B N n)) < 1 := by
  filter_upwards [placement_small (by positivity : 0 ≤ 4*H/3) hC
    (by norm_num : (0:ℝ) ≤ 5) (by norm_num : (0:ℝ) ≤ 6) 1] with N hN
  intro n ℓ hℓ
  exact hN n ℓ 5 (6*n) hℓ (by norm_num) le_rfl (by positivity)
    (by rw [Real.rpow_one, m]; linarith [(Nat.cast_nonneg (α := ℝ) N)])

theorem placement_parameters (hC : 0 ≤ C) (hH : 0 ≤ H) (hD : 0 ≤ D) (k : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ : ℝ, (B N n)^(-γ₂) ≤ ℓ →
      Rotations.uniformCost C 5 (6*n) (4*H/3) ℓ
        (3*separation (B N n)) (3*separation (B N n)) < 1 ∧
      4 * τ (B N n) / 3 * (D * m N n ^ k * (B N n)^((19/20:ℝ))) < separation (B N n) := by
  filter_upwards [window_cost_small hC hH, drift_small (by positivity : 0 ≤ 4*D/3) k] with N hN hd
  exact fun n ℓ hℓ => ⟨hN n ℓ hℓ, by linarith [hd n]⟩


end Hexagon.Pulse
