module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.DampedLinearScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 同时选取得到的时间系数。分开保留两个端点与含频带个数的一阶价格，
最后才用球体积因子合并，以便局域能量和对流共用。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Damped CriticalNS.Fourier CriticalNS.Scheme Filter
open scoped Real

variable {T d g W p κ : ℝ}

def gridPairScale (T d g W p : ℝ) (hκ : κ < 1/4) :=
  max (oneScale W hκ) (π*4/3*topScale T d g W p hκ)

theorem gridPairScale_nonneg (T d g : ℝ) (hW : 0 ≤ W) (p : ℝ) (hκ : κ < 1/4) :
    0 ≤ gridPairScale T d g W p hκ :=
  le_max_of_le_left (mul_nonneg (oneFactor_nonneg hκ) hW)

theorem peak_le_localPair {P : ℝ} (hP : 0 ≤ P) (Q : ℝ) : P ≤ max Q (π*4/3*P) :=
  le_max_of_le_right (le_mul_of_one_le_left hP (by linarith [Real.two_le_pi]))

theorem gridPair_polynomial {x P Q : ℝ} {j : ℕ} (hx : 1 ≤ x) (hW : 0 ≤ W)
    {hκ : κ < 1/4} (hP : P ≤ topScale T d g W p hκ * x^(j+44))
    (hQ : Q ≤ oneScale W hκ * x^j) :
    max Q (π*4/3*P) ≤ gridPairScale T d g W p hκ * x^(j+44) := by
  have hA := gridPairScale_nonneg T d g hW p hκ
  have hx₀ := zero_le_one.trans hx
  refine max_le (hQ.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hx
    (Nat.le_add_right _ _)) (pow_nonneg hx₀ _) hA)) ?_
  exact (mul_le_mul_of_nonneg_left hP (by positivity : (0:ℝ) ≤ π*4/3)).trans
    ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg hx₀ _)))

theorem eventual_grid_pair {U₀ M₀ : ℝ} (hT : 0 ≤ T) (hd : 0 < d) (hg : 0 ≤ g)
    (hu : 0 ≤ U₀) (hm : 0 ≤ M₀) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (i j : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ U M : ℝ, ∀ H : Option ℝ,
      let b := pace.B N n
      let S := gridSelection pace T d g N n ℓ
      let P₀ := potentialTop S (2*orbitBudget U) p hκ H (M+rawBudget U)
      let Q₀ := potentialOne b γ₂ (2*orbitBudget U) hκ (M+rawBudget U)
      let W := timeInputCost U₀ M₀
      η b γ₂ ≤ ℓ → 0 ≤ U → 0 ≤ M → U ≤ U₀ * m N n ^ i → M ≤ M₀ * m N n ^ j →
      0 ≤ P₀ ∧ 0 ≤ Q₀ ∧
      max Q₀ (π*4/3*P₀) ≤ gridPairScale T d g W p hκ * m N n ^ (max i j + 44) ∧
      P₀ ≤ topScale T d g W p hκ * m N n ^ (max i j + 44) ∧
      Q₀ ≤ oneScale W hκ * m N n ^ max i j ∧
      Fintype.card (Bands (1/pace.L d g N n) ℓ) * Q₀ ≤
        derivativeScale T d g W hκ * m N n ^ (max i j + 4) := by
  have hw := timeInputCost_nonneg hu hm
  filter_upwards [eventual_time_coefficients (pace := pace) hT hd hg hw hp hκ₀ hκ (max i j),
    eventually_m (eventually_ge_atTop (1:ℝ))] with N hprice hN
  intro n ℓ U M H b S P₀ Q₀ _ hℓ hU hM h₁ h₂
  have hA := mul_nonneg zero_le_two (orbitBudget_nonneg hU)
  have hB := add_nonneg hM (rawBudget_nonneg hU)
  have hh := hprice n ℓ _ _ H hℓ hA hB (timeInput_polynomial (hN n) hU hu hm h₁ h₂)
  exact ⟨potentialTop_nonneg S hA hp hκ H hB,
    potentialOne_nonneg (pace.B_pos N n) _ hA hκ₀ hκ hB,
    gridPair_polynomial (hN n) hw hh.1 hh.2.1, hh⟩

end CriticalNS.Scale
