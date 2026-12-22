module

public import CriticalNS.Iteration.AdvectionPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 代入实际截断成本。短波价格保留内区 m^8、外区 m^15，
长波的全局估计只损失 m^14。这里的幂次均相对于输入系数。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Scale
open scoped Real

variable {D R ℓ A C P Q : ℝ} {N n : ℕ}

def advOuterScale (A C : ℝ) :=
  (2 * (loczMassBase * A * 20^3) + advOuterBase) * advOutsideBase C

def advLargeScale (A : ℝ) :=
  advGlobalBase * A * (2 * (loczPeakBase * A * 20^3) + advLargeBase)

def energyShortScale (A C : ℝ) :=
  innerOldCost C * advVelocityBase + (loczMassBase * A * 20^3 + 1) * advOutsideBase C

def energyLongScale (A : ℝ) :=
  advGlobalBase * A * (loczPeakBase * A * 20^3 + 1)

theorem advOuterScale_nonneg (hA : 0 ≤ A) (C : ℝ) : 0 ≤ advOuterScale A C := by
  have h₁ := loczMassBase_nonneg
  have h₂ := advOuterBase_nonneg
  have h₃ := advOutsideBase_nonneg C
  unfold advOuterScale
  positivity

theorem advLargeScale_nonneg (hA : 0 ≤ A) : 0 ≤ advLargeScale A := by
  have h₁ := loczPeakBase_nonneg
  have h₂ := advLargeBase_nonneg
  have h₃ := advGlobalBase_nonneg
  unfold advLargeScale
  positivity

theorem energyShortScale_nonneg (hA : 0 ≤ A) (C : ℝ) : 0 ≤ energyShortScale A C := by
  have h₁ := loczMassBase_nonneg
  have h₂ := innerOldCost_nonneg C
  have h₃ := advOutsideBase_nonneg C
  have h₄ := advVelocityBase_nonneg
  unfold energyShortScale
  positivity

theorem energyLongScale_nonneg (hA : 0 ≤ A) : 0 ≤ energyLongScale A := by
  have h₁ := loczPeakBase_nonneg
  have h₂ := advGlobalBase_nonneg
  unfold energyLongScale
  positivity

theorem advOuterCost_scale (hN : 2 ≤ N) (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (hA : lerayDepth D ℓ ≤ A * m N n ^ 4) (C P : ℝ) (hQ : 0 ≤ Q) :
    advOuterCost n C Q (loczMassCost D ℓ P Q (layerCutCost n 13 17)) ≤
      advOuterScale A C * m N n ^ 15 * max Q (π*4/3*P) := by
  have hm := adv_m_ge_one hN n
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hq := loczMassCost_nonneg D ℓ P hQ hK
  have he := loczMassCost_scale hN hℓ hℓD hA P hQ
  have hf := pow_le_pow_right₀ hm (by decide : 4 ≤ 10)
  have hc := advOuterBase_nonneg
  have ho := advOutsideBase_nonneg C
  have hm₀ := m_nonneg N n
  refine (advOuterCost_terms hN n C hQ hq).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul (mul_le_mul_of_nonneg_left hf hc) (le_max_left Q (π*4/3*P))
        hQ (by positivity))) (by positivity : 0 ≤ advOutsideBase C * m N n ^ 5)).trans_eq ?_
  unfold advOuterScale
  ring

theorem energyShortCost_scale (hN : 2 ≤ N) (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (hA : lerayDepth D ℓ ≤ A * m N n ^ 4) (C P : ℝ) (hQ : 0 ≤ Q) :
    energyShortCost n C Q (loczMassCost D ℓ P Q (layerCutCost n 13 17)) ≤
      energyShortScale A C * m N n ^ 15 * max Q (π*4/3*P) := by
  have hm := adv_m_ge_one hN n
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hq := loczMassCost_nonneg D ℓ P hQ hK
  have he := loczMassCost_scale hN hℓ hℓD hA P hQ
  have hi := innerOldCost_nonneg C
  have hv := advVelocityBase_nonneg
  have ho := advOutsideBase_nonneg C
  have hm₀ := m_nonneg N n
  have hM : Q ≤ max Q (π*4/3*P) := le_max_left _ _
  have hQ' := hM.trans (le_mul_of_one_le_left (hQ.trans hM) (one_le_pow₀ hm (n := 10)))
  refine (energyShortCost_terms hN n C hQ hq).trans ?_
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by decide : 6 ≤ 15)) hv) hi)
      hM hQ (by positivity)) (mul_le_mul_of_nonneg_right (add_le_add he hQ')
        (by positivity : 0 ≤ advOutsideBase C * m N n ^ 5))).trans_eq ?_
  unfold energyShortScale
  ring

theorem advLargeCost_scale (hN : 2 ≤ N) (hR : 0 < R) (hRD : R ≤ D)
    (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) (hA : lerayDepth D ℓ ≤ A * m N n ^ 4) (hP : 0 ≤ P) :
    advLargeCost n D R P (loczPeakCost D ℓ P (layerCutCost n 13 17)) ≤
      advLargeScale A * m N n ^ 14 * P := by
  have hm := adv_m_ge_one hN n
  have hℓD := hℓR.trans hRD
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hp := loczPeakCost_nonneg hℓ hℓD hP hK
  have he := loczPeakCost_scale hN hℓ hℓD hA hP
  have hf := pow_le_pow_right₀ hm (by decide : 4 ≤ 10)
  have hc := advLargeBase_nonneg
  have ho := advGlobalBase_nonneg
  have ha := (zero_le_one.trans (lerayDepth_ge_one hℓ hℓD)).trans hA
  refine (advLargeCost_terms hN n hR hRD hℓ hℓR hP hp).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hA ho)
    (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hc) hP))
    (by positivity) (mul_nonneg ho ha)).trans_eq ?_
  unfold advLargeScale
  ring

theorem energyLongCost_scale (hN : 2 ≤ N) (hR : 0 < R) (hRD : R ≤ D)
    (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) (hA : lerayDepth D ℓ ≤ A * m N n ^ 4) (hP : 0 ≤ P) :
    energyLongCost D R P (loczPeakCost D ℓ P (layerCutCost n 13 17)) ≤
      energyLongScale A * m N n ^ 14 * P := by
  have hm := adv_m_ge_one hN n
  have hℓD := hℓR.trans hRD
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hp := loczPeakCost_nonneg hℓ hℓD hP hK
  have he := loczPeakCost_scale hN hℓ hℓD hA hP
  have ho := advGlobalBase_nonneg
  have ha := (zero_le_one.trans (lerayDepth_ge_one hℓ hℓD)).trans hA
  refine (energyLongCost_terms hR hRD hℓ hℓR hP hp).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hA ho)
    (add_le_add he (le_mul_of_one_le_left hP (one_le_pow₀ hm (n := 10))))
    (add_nonneg hp hP) (mul_nonneg ho ha)).trans_eq ?_
  unfold energyLongScale
  ring

end CriticalNS.Fourier
