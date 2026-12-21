module

public import Hexagon.DampedSingleGrid
public import Hexagon.DampedSingleMargin
public import Hexagon.DampedLinearScale
public import Hexagon.GridPair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 全环面时间修正的统一价格

使用公开命题的立方尺度。取一个统一阈值，先把校正步骤的力与应力压到
一和末波长的下界，随后再加入真实脉冲的自交互、交叉项及黏性项。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open Hexagon.Fourier Damped Scale MeasureTheory Set Filter
open scoped Real

variable {d T U p κ ρ₀ : ℝ}

def correctionSlopeCost (d U : ℝ) (hκ : κ < 1/4) :=
  depthCost d γ₁ γ₂ * oneScale (timeInputCost U sourceBound) hκ

theorem correctionSlopeCost_nonneg (d : ℝ) (hU : 0 ≤ U) (hκ : κ < 1/4) :
    0 ≤ correctionSlopeCost d U hκ :=
  mul_nonneg (depthCost_pos d γ₁_pos.le (γ₁_pos.trans γ₁_lt_γ₂).le).le
    (mul_nonneg (oneFactor_nonneg hκ) (timeInputCost_nonneg hU sourceBound_pos.le))

theorem eventual_single_prices (hd : 0 < d) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (hρ : 0 < ρ₀) (K : ℝ) :
    ∀ᶠ N in atTop, ∀ n k : ℕ,
      let b := B N n
      let a := δ d γ₁ N n
      let D := 1/L d γ₁ N n
      let ℓ := wavelength D k
      let t₀ := T/spacing b a
      let P := gridTop b D t₀ U p k hκ
      let Q := gridOne b U hκ
      let J := gridErr b D t₀ U p ρ₀ k hκ
      let R := gateConstant K / (b*√(η b γ₁))
      η b γ₂ ≤ ℓ → ℓ < 2*η b γ₂ → (k:ℝ)+1 ≤ depthCost d γ₁ γ₂ * m N n^4 →
      0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ J ∧
      (8/7+16/15) * P * τ b * (ℓ^4)⁻¹ ≤ 1 ∧
      (k+1:ℝ) * Q ≤ correctionSlopeCost d U hκ * m N n^4 ∧
      2*totalPairPrice D ℓ b ρ₀ P Q + squareMass b ℓ P Q ≤ 2 * b^(-(7/100:ℝ)) ∧
      sourceForce * ρ N n + totalForcePrice D ℓ b ρ₀ P Q J +
        R * √(squareMass b ℓ P Q) ≤ 1 ∧
      sourceStress * ρ N n * ℓ + totalMassPrice D ℓ b ρ₀ P Q J +
        R * (√2 * (k+1:ℝ) * √(P*Q/b)) ≤ η b γ₂ := by
  let W := timeInputCost U sourceBound
  let X := topScale T d γ₁ W p hκ
  let Y := oneScale W hκ
  let A := depthCost d γ₁ γ₂
  have hM := sourceBound_pos.le
  have hW : 0 ≤ W := timeInputCost_nonneg hU hM
  have hX : 0 ≤ X := mul_nonneg (mul_nonneg (topFactor_nonneg p hκ) hW)
    (pow_nonneg (selectionScale_pos T d γ₁_pos.le).le 11)
  have hY : 0 ≤ Y := mul_nonneg (oneFactor_nonneg hκ) hW
  have hA : 0 ≤ A := (depthCost_pos d γ₁_pos.le (γ₁_pos.trans γ₁_lt_γ₂).le).le
  have hε : (0:ℝ) < 1/3 := by norm_num
  filter_upwards [
    eventual_grid_pair Pace.cubic hT hd γ₁_pos.le hU hM hp hκ₀ hκ 0 0,
    eventual_orbit_uncut Pace.cubic hT hd γ₁_pos.le zero_lt_one hρ hU hM hp hκ₀ hκ 0 0,
    eventually_polynomial_decay Pace.cubic (by norm_num : (0:ℝ) < 73/50)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8/7+16/15) hX) zero_lt_one 44,
    eventually_polynomial_decay Pace.cubic (by norm_num : (0:ℝ) < 2989/2000)
      (gateForceFactor_nonneg K X Y) hε 22,
    eventually_polynomial_decay Pace.cubic (by norm_num [γ₂] : γ₂ < 2999/2000)
      (gateStressFactor_nonneg hA K X Y) hε 26,
    eventually_polynomial_decay Pace.cubic (by norm_num [γ₂] : γ₂ < 7/100)
      zero_le_one hε 0,
    polynomial_ρ_small sourceForce 0 hε,polynomial_ρ_small (2*sourceStress) 0 hε]
    with N hc he h₁ h₂ h₃ h₄ h₅ h₆
  intro n k b a D ℓ t₀ P Q J R hℓ hℓ' hk
  have hb : 0 < b := B_pos N n
  have hB : 1 ≤ b := B_ge_one N n
  have hD : 0 < D := one_div_pos.mpr (L_pos hd γ₁ N n)
  have hℓ₀ := wavelength_pos hD k
  have h₀ := hc n ℓ U sourceBound none hℓ hU hM (by simp) (by simp)
  have hp₀ : 0 ≤ P := h₀.1
  have hq₀ : 0 ≤ Q := h₀.2.1
  have hp₁ : P ≤ X * m N n^44 := h₀.2.2.2.1
  have hq₁ : Q ≤ Y := by
    have hh := h₀.2.2.2.2.1
    simp only [Nat.max_self,pow_zero,mul_one] at hh
    exact hh
  have hj : 0 ≤ J := errorConstant_nonneg (add_nonneg hM (rawBudget_nonneg hU)) le_rfl
    (longConstant_nonneg hB (mul_nonneg zero_le_two (orbitBudget_nonneg hU)) hp hκ₀ hκ hρ _ _) 0
  have hcost : totalErrorPrice D ℓ b ρ₀ P Q J ≤ b^(-(7/100:ℝ)) := by
    have hh := he n ℓ U sourceBound hℓ hU hM (by simp) (by simp)
    rw [one_mul] at hh
    exact hh
  obtain ⟨hf,hs,hen⟩ := total_margins (D := D) hb hℓ₀ hρ.le hp₀ hq₀ hj
  have hRate : b^(-(7/100:ℝ)) < 1/3 * η b γ₂ := by
    have hh := h₄ n
    rw [pow_zero,mul_one,one_mul] at hh
    exact hh
  have hm₀ : totalErrorPrice D ℓ b ρ₀ P Q J ≤ 1/3 * η b γ₂ := hcost.trans hRate.le
  have hg₁ := gate_force_margin hb hℓ hp₀ hq₀ hX hY hp₁ hq₁ K
  have hg₂ := gate_stress_margin hb hq₀ hX hY hp₁ hq₁ hk K
  refine ⟨hp₀,hq₀,hj,?_,?_,hen.trans (mul_le_mul_of_nonneg_left hcost zero_le_two),?_,?_⟩
  · have ht := h₁ n
    rw [neg_zero,Real.rpow_zero,mul_one] at ht
    exact (single_top_margin hb hℓ hp₀ hp₁).trans ht.le
  · exact (mul_le_mul hk hq₁ hq₀ (mul_nonneg hA (by positivity))).trans_eq
      (mul_right_comm _ _ _)
  · have ht := h₂ n
    rw [neg_zero,Real.rpow_zero,mul_one] at ht
    have hR : R * √(squareMass b ℓ P Q) ≤ 1/3 := hg₁.trans ht.le
    have hh := h₅ n
    rw [pow_zero,mul_one] at hh
    have hfp : totalForcePrice D ℓ b ρ₀ P Q J ≤ 1/3 :=
      (hf.trans hm₀).trans (mul_le_of_le_one_right hε.le
        (η_le_one hB (γ₁_pos.trans γ₁_lt_γ₂).le))
    linarith only [hfp,hh,hR]
  · have hR : R * (√2 * (k+1:ℝ) * √(P*Q/b)) ≤ 1/3 * η b γ₂ := hg₂.trans (h₃ n).le
    have hh := h₆ n
    rw [pow_zero,mul_one] at hh
    have hm : sourceStress * ρ N n * ℓ ≤ 1/3 * η b γ₂ := by
      refine (mul_le_mul_of_nonneg_left hℓ'.le
        (mul_nonneg sourceStress_pos.le (ρ_pos N n).le)).trans ?_
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hh.le (η_pos hb γ₂).le)
    have hsp : totalMassPrice D ℓ b ρ₀ P Q J ≤ 1/3 * η b γ₂ := hs.trans hm₀
    linarith only [hsp,hm,hR]

end Hexagon.Positive.Plain
