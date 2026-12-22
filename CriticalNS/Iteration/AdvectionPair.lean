module

public import CriticalNS.Iteration.AdvectionMix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 两个残差范数共享的频带系数。仅合并相同尺度的项，保留近区与远区的不同衰减。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Radial Damped Scale HarmonicMean
open scoped Real

variable {D R B C d h P Q P' Q' M : ℝ} {n : ℕ} {v w z : Slice}

def advInnerCost (n : ℕ) (C Q : ℝ) :=
  max (2 * (innerOldCost C * advVelocity n * Q))
    (max (innerOldCost C * advGradient n * Q) (velocityGradientCost * advVelocity n * Q))

def advOuterCost (n : ℕ) (C Q Q' : ℝ) :=
  max (2 * (Q' + (2 + layerStressCost n 13 17) * Q) * outerOldCost n C)
    ((Q' + (2 + layerForceCost n 13 17) * Q +
      2 * (1 + layerForceCost n 13 17) * layerCutCost n 3 7 1 * Q) * outerOldCost n C)

def advLargeCost (n : ℕ) (D R P P' : ℝ) :=
  max (2 * localVelocityCost D R * (P' + layerStressCost n 13 17 * P))
    ((localVelocityCost D R + velocityGradientCost) * (P' + layerForceCost n 13 17 * P))

theorem advInnerCost_nonneg (n : ℕ) (C : ℝ) (hQ : 0 ≤ Q) : 0 ≤ advInnerCost n C Q :=
  le_max_of_le_left (mul_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (innerOldCost_nonneg _) (advVelocity_nonneg n)) hQ))

theorem advOuterCost_nonneg (n : ℕ) (C : ℝ) (hQ : 0 ≤ Q) (hQ' : 0 ≤ Q') :
    0 ≤ advOuterCost n C Q Q' := by
  have hs := activeStress_pos n
  have ho := outerOldCost_nonneg n C
  unfold advOuterCost
  exact le_max_of_le_left (by positivity)

theorem advLargeCost_nonneg (n : ℕ) (hR : 0 < R) (hr : R ≤ D) (hP : 0 ≤ P) (hP' : 0 ≤ P') :
    0 ≤ advLargeCost n D R P P' := by
  have hs := activeStress_pos n
  have hv := localVelocityCost_nonneg hR hr
  unfold advLargeCost
  exact le_max_of_le_left (by positivity)

theorem AdvectionBase.inner_pair (V : AdvectionBase n D R B C v)
    (hR : 1 ≤ R) (hr : R ≤ D/40) (hb : 0 < B) (hd : 0 < d) (hQ : 0 ≤ Q)
    (Z : LocalizedBounds D d P (Q * bandMass B d) z) (hw : SmoothSlice w)
    (he : w = leray (unitLocal (div_pos (zero_lt_one.trans_le hR)
      (by linarith : 0 < D)) (layerCut n D R 13 17) z)) :
    let I := mixInterior n D R
    2 * mixMass D I v (w-z) ≤ advInnerCost n C Q * advShort B R d ∧
    mixSlope D I v (w-z) ≤ advInnerCost n C Q * advShort B R d := by
  intro I
  have hR₀ := zero_lt_one.trans_le hR
  have hm := advLocal_nonneg hb hR₀ hd
  have hg := advDrift_nonneg hb R hd
  have hk := advInnerCost_nonneg n C hQ
  obtain ⟨h₁,h₂⟩ := V.inner_exact hR₀ hr Z hw he
  constructor
  · refine (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right hg) hm hk
  · refine h₂.trans ?_
    rw [advShort,mul_add]
    exact add_le_add
      (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) (div_le_self hm hR)
        (div_nonneg hm hR₀.le) hk)
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hg)

theorem AdvectionBase.outer_pair (V : AdvectionBase n D R B C v)
    (hD : 0 < D) (hR : 1 ≤ R) (hb : 0 < B) (hd : 0 < d) (hQ : 0 ≤ Q)
    (Z : LocalizedBounds D d P (Q * bandMass B d) z) :
    let J := mixExterior n D R
    mixMass D J v z ≤ outerOldCost n C * Q * advFar B R d ∧
    mixSlope D J v z ≤ outerOldCost n C * Q * advFar B R d := by
  intro J
  have hR₀ := zero_lt_one.trans_le hR
  have hm := advLocal_nonneg hb hR₀ hd
  have hk := mul_nonneg (outerOldCost_nonneg n C) hQ
  obtain ⟨h₁,h₂⟩ := V.outer_exact hD hR₀ Z
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right hm (le_add_of_nonneg_right (inv_nonneg.mpr hd.le))) hk),
    h₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add_left (inv_le_one_of_one_le₀ hR) _) hm) hk)⟩

theorem AdvectionBase.large_pair (V : AdvectionBase n D R B C v)
    (hD : 0 < D) (hR : 1 ≤ R) (hr : R ≤ D) (hb : 0 < B) (hd : 0 < d)
    (hP : 0 ≤ P) (hh : 1 ≤ h) (Z : LocalizedBounds D h (P * bandPeak B d) M z) :
    mixMass D univ v z ≤ localVelocityCost D R * P * advLong B R d ∧
    mixSlope D univ v z ≤ (localVelocityCost D R + velocityGradientCost) * P * advLong B R d := by
  have hR₀ := zero_lt_one.trans_le hR
  obtain ⟨h₁,h₂⟩ := V.large_exact hD hR₀ Z
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add
    (div_le_self (localVelocityCost_nonneg hR₀ hr) hh)
    (div_le_self velocityGradientCost_nonneg hR)) hP) (advLong_nonneg hb R hd))⟩

end CriticalNS.Fourier
