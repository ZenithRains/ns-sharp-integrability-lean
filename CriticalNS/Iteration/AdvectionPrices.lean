module

public import CriticalNS.Iteration.AdvectionFactors
public import CriticalNS.Iteration.AdvectionEnergyCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 对流与能量的两种价格。投影前 P,Q 与投影后 P',Q' 分开保留。
特别地，外区应力的层宽损失只作用于 Q，长波的只作用于 P。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Scale
open scoped Real

variable {D R ℓ C P Q P' Q' : ℝ} {N n : ℕ}

def advInnerBase (C : ℝ) :=
  max (2 * (innerOldCost C * advVelocityBase))
    (max (innerOldCost C * advGradientBase) (velocityGradientCost * advVelocityBase))

def advOuterBase :=
  max (2 * (2 + activeStressBase))
    (2 + activeForceBase + 2 * (1 + activeForceBase) * activeCutBase)

def advLargeBase := max (2 * activeStressBase) activeForceBase

theorem advInnerBase_nonneg (C : ℝ) : 0 ≤ advInnerBase C :=
  le_max_of_le_left (mul_nonneg (by norm_num)
    (mul_nonneg (innerOldCost_nonneg C) advVelocityBase_nonneg))

theorem advOuterBase_nonneg : 0 ≤ advOuterBase :=
  le_max_of_le_left (mul_nonneg (by norm_num) (add_nonneg (by norm_num) activeStressBase_nonneg))

theorem advLargeBase_nonneg : 0 ≤ advLargeBase :=
  le_max_of_le_right activeForceBase_nonneg

theorem advInnerCost_scale (hN : 2 ≤ N) (n : ℕ) (C : ℝ) (hQ : 0 ≤ Q) :
    advInnerCost n C Q ≤ advInnerBase C * m N n ^ 8 * Q := by
  have hv := (advVelocity_scale hN n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (adv_m_ge_one hN n) (by decide : 6 ≤ 8)) advVelocityBase_nonneg)
  have hg := advGradient_scale hN n
  have ho := innerOldCost_nonneg C
  have hd := velocityGradientCost_nonneg
  have hm : 0 ≤ m N n ^ 8 := by positivity
  rw [advInnerCost,advInnerBase,max_mul_of_nonneg _ _ hm,max_mul_of_nonneg _ _ hm,
    max_mul_of_nonneg _ _ hQ,max_mul_of_nonneg _ _ hQ]
  refine max_le_max ?_ (max_le_max ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv ho) hQ) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg ho) hQ).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hd) hQ).trans_eq (by ring)

theorem energyShortCost_terms (hN : 2 ≤ N) (n : ℕ) (C : ℝ) (hQ : 0 ≤ Q) (hQ' : 0 ≤ Q') :
    energyShortCost n C Q Q' ≤ innerOldCost C * (advVelocityBase * m N n ^ 6) * Q +
      (Q'+Q) * (advOutsideBase C * m N n ^ 5) :=
  add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (advVelocity_scale hN n) (innerOldCost_nonneg C)) hQ)
    (mul_le_mul_of_nonneg_left (outerOldCost_scale hN n C) (add_nonneg hQ' hQ))

theorem energyLongCost_terms (hR : 0 < R) (hRD : R ≤ D) (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R)
    (hP : 0 ≤ P) (hP' : 0 ≤ P') :
    energyLongCost D R P P' ≤ advGlobalBase * lerayDepth D ℓ * (P'+P) :=
  mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right velocityGradientCost_nonneg).trans
    (localVelocityCost_depth hR hRD hℓ hℓR)) (add_nonneg hP' hP)

theorem activeOuter_stress (hN : 2 ≤ N) (n : ℕ) :
    2 * (2 + layerStressCost n 13 17) ≤ advOuterBase * m N n ^ 4 := by
  have hm : 1 ≤ m N n ^ 4 := one_le_pow₀ (adv_m_ge_one hN n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hm))
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2) hm) (activeStress_scale hN n))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem activeOuter_force (hN : 2 ≤ N) (n : ℕ) :
    2 + layerForceCost n 13 17 + 2 * (1 + layerForceCost n 13 17) * layerCutCost n 3 7 1 ≤
      advOuterBase * m N n ^ 4 := by
  have hm : 1 ≤ m N n ^ 2 := one_le_pow₀ (adv_m_ge_one hN n)
  have he : 1 ≤ m N n ^ 4 := one_le_pow₀ (adv_m_ge_one hN n)
  have hf := activeForce_scale hN n
  have hf' := hf.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (adv_m_ge_one hN n) (by decide : 2 ≤ 4)) activeForceBase_nonneg)
  have hc := activeCut_scale hN n
  have hz := layerCutCost_nonneg n (by norm_num : (3:ℝ) < 7) 1
  have ha := activeForceBase_nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans he))
  refine (add_le_add (add_le_add (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2) he) hf')
    (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hm hf) (by norm_num : (0:ℝ) ≤ 2))
      hc hz (by positivity))).trans_eq ?_
  ring

theorem advOuterCost_terms (hN : 2 ≤ N) (n : ℕ) (C : ℝ) (hQ : 0 ≤ Q) (hQ' : 0 ≤ Q') :
    advOuterCost n C Q Q' ≤ (2*Q' + advOuterBase * m N n ^ 4 * Q) *
      (advOutsideBase C * m N n ^ 5) := by
  have hm := m_nonneg N n
  have hb := advOuterBase_nonneg
  have ho := outerOldCost_nonneg n C
  have ho' := outerOldCost_scale hN n C
  have hp : 0 ≤ 2*Q' + advOuterBase * m N n ^ 4 * Q := by positivity
  apply max_le
  · refine mul_le_mul ?_ ho' ho hp
    rw [mul_add,← mul_assoc _ (2+_)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (activeOuter_stress hN n) hQ)
  · refine mul_le_mul ?_ ho' ho hp
    refine le_trans ?_ (add_le_add (le_mul_of_one_le_left hQ' (by norm_num : (1:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_right (activeOuter_force hN n) hQ))
    exact le_of_eq (by ring)

theorem advLargeCost_terms (hN : 2 ≤ N) (n : ℕ) (hR : 0 < R) (hRD : R ≤ D)
    (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) (hP : 0 ≤ P) (hP' : 0 ≤ P') :
    advLargeCost n D R P P' ≤
      advGlobalBase * lerayDepth D ℓ * (2*P' + advLargeBase * m N n ^ 4 * P) := by
  have hf := activeForce_pos n
  have hs := activeStress_pos n
  have hv := localVelocityCost_depth hR hRD hℓ hℓR
  have hv' := (le_add_of_nonneg_right velocityGradientCost_nonneg).trans hv
  have hp := (localVelocityCost_nonneg hR hRD).trans hv'
  have hh : 0 ≤ m N n ^ 4 := by positivity
  apply max_le
  · rw [mul_comm (2:ℝ),mul_assoc]
    refine mul_le_mul hv' ?_ (by positivity) hp
    rw [mul_add,← mul_assoc _ (layerStressCost _ _ _)]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hP)
    rw [advLargeBase,max_mul_of_nonneg _ _ hh,mul_assoc]
    exact le_max_of_le_left (mul_le_mul_of_nonneg_left (activeStress_scale hN n) (by norm_num))
  · refine mul_le_mul hv ?_ (by positivity) hp
    refine add_le_add (le_mul_of_one_le_left hP' (by norm_num))
      (mul_le_mul_of_nonneg_right ?_ hP)
    exact (activeForce_scale hN n).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (adv_m_ge_one hN n) (by decide : 2 ≤ 4)) activeForceBase_nonneg).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hh))

end CriticalNS.Fourier
