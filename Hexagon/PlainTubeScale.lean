module

public import Hexagon.PlainAvoid
public import Hexagon.PlacementScale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 无旋转自交限制时，两种曲线管都保留行程项 17/100 和球端项 27/100 的幂次余量。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open Set Filter Rotations Pulse Scale
open scoped Real Topology ENNReal

open scoped NNReal Classical


variable {b ℓ H H₀ C : ℝ}

theorem tubeCost_fine (hb : 0 < b) (hℓ : b^(-γ₂) ≤ ℓ) (hH : 0 ≤ H) :
    tubeCost ℓ (3*separation b) H ≤
      243/8 * H * b^(-(17/100:ℝ)) + 729/8 * b^(-(27/100:ℝ)) := by
  obtain ⟨h₁,h₂,_⟩ := exclusion_scales hb hℓ
  exact le_trans (le_of_eq (by unfold tubeCost; ring))
    (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 243/8*H))
      (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 729/8)))

theorem tube_small (pace : Pace) (hH : 0 ≤ H) (hC : 0 ≤ C) (k : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ p : ℝ, (pace.B N n)^(-γ₂) ≤ ℓ →
      0 ≤ p → p ≤ C * m N n ^ k →
      p * tubeCost ℓ (3*separation (pace.B N n)) H < 1/2 := by
  filter_upwards [pace.polynomial_rpow_lt (by norm_num : (0:ℝ) < 17/100)
    (by positivity : 0 ≤ C*(243/8)*H) k (by norm_num : (0:ℝ) < 1/4),
    pace.polynomial_rpow_lt (by norm_num : (0:ℝ) < 27/100)
    (by positivity : 0 ≤ C*(729/8)) k (by norm_num : (0:ℝ) < 1/4)] with N h₁ h₂
  intro n ℓ p hℓ hp hp'
  have hb := pace.B_pos N n
  apply lt_of_le_of_lt (mul_le_mul hp' (tubeCost_fine hb hℓ hH)
    (tubeCost_nonneg ((Real.rpow_pos_of_pos hb _).trans_le hℓ)
      (by have := separation_pos hb; positivity) hH) (hp.trans hp'))
  have h := add_lt_add (h₁ n) (h₂ n)
  convert h using 1 <;> ring

theorem placement_budget (pace : Pace) (hH : 0 ≤ H) (hH₀ : 0 ≤ H₀) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ : ℝ, (pace.B N n)^(-γ₂) ≤ ℓ →
      ∀ p q : ℕ, p ≤ 5 → q ≤ 192*n →
      p * tubeCost ℓ (3*separation (pace.B N n)) H +
        q * tubeCost ℓ (3*separation (pace.B N n)) H₀ < 1 := by
  filter_upwards [tube_small pace hH (by norm_num : (0:ℝ) ≤ 5) 0,
    tube_small pace hH₀ (by norm_num : (0:ℝ) ≤ 192) 1] with N h₁ h₂
  intro n ℓ hℓ p q hp hq
  have a := h₁ n ℓ p hℓ (by positivity)
    (by rw [Real.rpow_zero,mul_one]; exact_mod_cast hp)
  have b := h₂ n ℓ q hℓ (by positivity) (by
    rw [Real.rpow_one,m]
    have h : (q:ℝ) ≤ 192*n := by exact_mod_cast hq
    linarith [Nat.cast_nonneg (α := ℝ) N])
  exact (add_lt_add a b).trans_le (by norm_num)

end Hexagon.Positive.Plain
