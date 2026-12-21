module

public import Hexagon.SingleResidual
public import Hexagon.GridResidualScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 原始残差与混合项均可取单位预算时，单步残差的两端不再产生 m 的损失。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill
open scoped Real ENNReal

variable {d Q U a l b ℓ M : ℝ} {N n : ℕ}

theorem singleDefect_scale (hd : 0 < d) (hm : 1 ≤ m N n) (Q : ℝ) :
    defectPrice (10/CV) (δ d γ₁ N n) (radiusMultiplier*gridRadiusUpper Q)
      (gridProfileLog (L d γ₁ N n) (B N n) Q) ≤ 24 * gridDefectBase d Q * m N n ^ 4 := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gridDefect_scale hd hm le_rfl Q)
    (by norm_num : (0:ℝ) ≤ 24))
  have he : (δ d γ₁ N n * (radiusMultiplier*gridRadiusUpper Q))^3 =
      24 * (δ d γ₁ N n * gridRadiusUpper Q)^3 := by
    rw [mul_left_comm,mul_pow,radiusMultiplier_cube]
  rw [defectPrice,defectPrice,he,mul_left_comm 24]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) CV_pos.le)
  linarith only [defectSmoothingCost_pos]

theorem eventual_single_defect (hd : 0 < d) (Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let b := B N n
      let C := defectPrice (10/CV) (δ d γ₁ N n) (radiusMultiplier*gridRadiusUpper Q)
        (gridProfileLog (L d γ₁ N n) b Q)
      C / (radiusMultiplier*gridRadiusLower Q) * b^(-(499/100:ℝ)) ≤ 1 ∧
      C * b^(-(599/100:ℝ)) ≤ η b γ₂ := by
  have hc := mul_nonneg (by norm_num : (0:ℝ) ≤ 24) (gridDefectBase_nonneg hd Q)
  have hr := mul_pos radiusMultiplier_pos (gridRadiusLower_pos Q)
  filter_upwards [eventually_ge_atTop 2,
    eventually_polynomial_decay Pace.cubic (by norm_num : (0:ℝ) < 499/100)
      (div_nonneg hc hr.le) zero_lt_one 4,
    eventually_polynomial_decay Pace.cubic (by norm_num [γ₂] : γ₂ < 599/100) hc zero_lt_one 4]
    with N hN h₀ h₁
  intro n b C
  have hb := B_pos N n
  have h := singleDefect_scale hd (adv_m_ge_one hN n) Q
  constructor
  · refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h hr.le)
      (Real.rpow_pos_of_pos hb _).le).trans ?_
    rw [mul_div_right_comm]
    simpa [Pace.B,Pace.cubic,Pace.slow] using (h₀ n).le
  · exact (mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hb _).le).trans
      ((h₁ n).le.trans_eq (one_mul _))

def singleStepForce (Q U : ℝ) :=
  3 + (1+lowMass)*switchBudget U + 2*singleLaplaceCost Q

def singleStepStress (Q U : ℝ) :=
  3 + 2*((5/2+lowMoment)*switchBudget U) + 2*singleGradientCost Q

theorem singleStepForce_pos (Q : ℝ) (hU : 0 ≤ U) : 0 < singleStepForce Q U := by
  have hp := lowMass_pos
  have hc := singleLaplaceCost_pos Q
  have hw := switchBudget_nonneg hU
  unfold singleStepForce
  positivity

theorem singleStepStress_pos (Q : ℝ) (hU : 0 ≤ U) : 0 < singleStepStress Q U := by
  have hp := lowMoment_pos
  have hc := singleGradientCost_pos Q
  have hw := switchBudget_nonneg hU
  unfold singleStepStress
  positivity

theorem eventual_single_price (hd : 0 < d) (Q : ℝ) (hU : 0 ≤ U) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ : ℝ,
      let b := B N n
      let l := L d γ₁ N n
      let a := δ d γ₁ N n
      ℓ ≤ 2*η b γ₂ →
      singleForcePrice Q l b a 10 U 1 1 ≤ singleStepForce Q U ∧
      singleStressPrice Q l b a 10 U ℓ (η b γ₂) (η b γ₂) ≤ singleStepStress Q U * η b γ₂ := by
  filter_upwards [eventual_single_defect hd Q] with N h
  intro n ℓ b l a hℓ
  obtain ⟨hf,hs⟩ := h n
  constructor
  · unfold singleForcePrice singleStepForce
    linarith
  · have hi : b⁻¹ ≤ η b γ₂ := by
      rw [← Real.rpow_neg_one b]
      exact Real.rpow_le_rpow_of_exponent_le (B_ge_one N n) (by norm_num [γ₂])
    have hp := lowMoment_pos
    have hw := switchBudget_nonneg hU
    have h₀ := mul_le_mul_of_nonneg_left hℓ (by positivity : 0 ≤ (5/2+lowMoment)*switchBudget U)
    have h₁ := mul_le_mul_of_nonneg_left hi (mul_nonneg zero_le_two (singleGradientCost_pos Q).le)
    unfold singleStressPrice singleStepStress
    linarith

theorem eventual_single_price_restore (hd : 0 < d) (Q : ℝ) (hU : 0 ≤ U) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ : ℝ, ∀ F : Residual,
      let b := B N n
      let l := L d γ₁ N n
      let a := δ d γ₁ N n
      ℓ ≤ 2*η b γ₂ →
      DualPrice l⁻¹ F (singleForcePrice Q l b a 10 U 1 1)
        (singleStressPrice Q l b a 10 U ℓ (η b γ₂) (η b γ₂)) →
      residualBudget (B N (n+1)) (δ d γ₁ N (n+1)) (b • F) ≤ ENNReal.ofReal (ρ N (n+1)) := by
  filter_upwards [eventual_single_price hd Q hU,
    eventual_price_restore (S := singleStepStress Q U) hd γ₁_lt_γ₂
      (singleStepForce_pos Q hU).le 0 0] with N hp hr
  intro n ℓ F b l a hℓ hF
  obtain ⟨hf,hs⟩ := hp n ℓ hℓ
  apply hr n F
  simpa only [one_div,pow_zero,mul_one] using hF.mono hf hs

end Hexagon.Positive.Plain
