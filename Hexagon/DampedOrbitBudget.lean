module

public import Hexagon.RateUnits
public import Hexagon.DampedEventual
public import Hexagon.CellEvolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 格源和补偿振幅的实际系数

一次安放含整轨道 24 个旋转。振幅的归一化 Lipschitz 常数 U
在中心化原子中贡献 128πU，在投影前的格源中贡献 48πU。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

variable (pace : Pace)

open Hexagon.Damped Hexagon.Scale Set Filter
open scoped Real

variable {U M U₀ M₀ x : ℝ} {i j : ℕ}

theorem rawBudget_nonneg (hU : 0 ≤ U) : 0 ≤ rawBudget U := by
  have ha := amplitudeFactor_pos
  have hp := primaryPeak_nonneg
  unfold rawBudget
  positivity

theorem rawBudget_eq (U : ℝ) : rawBudget U = rawBudget 0 + 48*π*U := by
  unfold rawBudget
  ring

theorem orbitBudget_le (hU : 0 ≤ U) : orbitBudget U ≤ orbitBudget 0 + 64*π*U := by
  have hh : orbitForce amplitudeFactor U = orbitForce amplitudeFactor 0 + 64*π*U := by
    unfold orbitForce
    ring
  rw [orbitBudget,hh,orbitBudget]
  exact max_le (add_le_add (le_max_left _ _) le_rfl)
    ((le_max_right _ _).trans (le_add_of_nonneg_right (by positivity)))

def timeInputCost (U M : ℝ) := 2 * orbitBudget 0 + rawBudget 0 + M + 176*π*U

theorem timeInputCost_nonneg (hU : 0 ≤ U) (hM : 0 ≤ M) : 0 ≤ timeInputCost U M := by
  have ht := orbitBudget_nonneg (le_refl 0)
  have hr := rawBudget_nonneg (le_refl 0)
  unfold timeInputCost
  positivity

theorem timeInput_le (hU : 0 ≤ U) (M : ℝ) :
    2 * orbitBudget U + (M + rawBudget U) ≤ timeInputCost U M := by
  rw [rawBudget_eq U,timeInputCost]
  linarith [orbitBudget_le hU]

theorem timeInput_polynomial (hx : 1 ≤ x) (hU : 0 ≤ U) (hu : 0 ≤ U₀) (hm : 0 ≤ M₀)
    (h₁ : U ≤ U₀ * x^i) (h₂ : M ≤ M₀ * x^j) :
    2 * orbitBudget U + (M + rawBudget U) ≤ timeInputCost U₀ M₀ * x^max i j := by
  have ht := orbitBudget_nonneg (le_refl 0)
  have hr := rawBudget_nonneg (le_refl 0)
  have h₀ := one_le_pow₀ hx (n := max i j)
  have hU' := h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_left i j)) hu)
  have hM' := h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_right i j)) hm)
  refine (timeInput_le hU M).trans ?_
  rw [timeInputCost,timeInputCost,add_mul,add_mul,mul_assoc (176*π)]
  exact add_le_add (add_le_add (le_mul_of_one_le_right (by positivity) h₀) hM')
    (mul_le_mul_of_nonneg_left hU' (by positivity))

variable {d g T ε ρ₀ p c : ℝ}

theorem eventual_orbit_uncut (hT : 0 ≤ T) (hd : 0 < d) (hg : 0 ≤ g)
    (hε : 0 < ε) (hρ : 0 < ρ₀) (hu : 0 ≤ U₀) (hm : 0 ≤ M₀)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (i j : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ U M : ℝ,
      let b := pace.B N n
      let D := gridSelection pace T d g N n ℓ
      let A := 2 * orbitBudget U
      let R := M + rawBudget U
      let P₀ := potentialTop D A p hc none R
      let Q₀ := potentialOne b γ₂ A hc R
      let K := errorConstant R 0 0 (longConstant b D A p hc none ρ₀)
      b ^ (-γ₂) ≤ ℓ → 0 ≤ U → 0 ≤ M → U ≤ U₀ * m N n ^ i → M ≤ M₀ * m N n ^ j →
      totalErrorPrice (1/pace.L d g N n) ℓ b ρ₀ P₀ Q₀ K ≤ ε * b^(-(7/100 : ℝ)) := by
  filter_upwards [eventual_time_uncut (pace := pace) hT hd hg hε hρ (timeInputCost_nonneg hu hm) hp hc₀ hc
    (max i j),eventually_m (eventually_ge_atTop (1:ℝ))] with N h hx
  intro n ℓ U M b D A R P₀ Q₀ K hℓ hU hM h₁ h₂
  exact h n ℓ A R hℓ (mul_nonneg zero_le_two (orbitBudget_nonneg hU))
    (add_nonneg hM (rawBudget_nonneg hU)) (timeInput_polynomial (hx n) hU hu hm h₁ h₂)

theorem eventual_orbit_capped {C : ℝ} (hT : 0 ≤ T) (hd : 0 < d) (hg : 0 ≤ g)
    (hε : 0 < ε) (hρ : 0 < ρ₀) (hu : 0 ≤ U₀) (hm : 0 ≤ M₀)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (hC : 0 ≤ C) (cE : ℝ) (i j : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ U M : ℝ,
      let b := pace.B N n
      let D := gridSelection pace T d g N n ℓ
      let A := 2 * orbitBudget U
      let R := M + rawBudget U
      let P₀ := potentialTop D A p hc (some 1) R
      let Q₀ := potentialOne b γ₂ A hc R
      let H₀ := prefixOneConstant b γ₂ A (cutoffVariation/2) hc 3
      let J₀ := cutoffHigh b D A p hc C cE
      let K := errorConstant R H₀ J₀ (longConstant b D A p hc (some 1) ρ₀)
      b ^ (-γ₂) ≤ ℓ → 0 ≤ U → 0 ≤ M → U ≤ U₀ * m N n ^ i → M ≤ M₀ * m N n ^ j →
      totalErrorPrice (1/pace.L d g N n) ℓ b ρ₀ P₀ Q₀ K ≤ ε * b^(-(7/100 : ℝ)) := by
  filter_upwards [eventual_time_capped (pace := pace) hT hd hg hε hρ (timeInputCost_nonneg hu hm) hp hc₀ hc
    hC cE (max i j),eventually_m (eventually_ge_atTop (1:ℝ))] with N h hx
  intro n ℓ U M b D A R P₀ Q₀ H₀ J₀ K hℓ hU hM h₁ h₂
  exact h n ℓ A R hℓ (mul_nonneg zero_le_two (orbitBudget_nonneg hU))
    (add_nonneg hM (rawBudget_nonneg hU)) (timeInput_polynomial (hx n) hU hu hm h₁ h₂)

end Hexagon.Positive
