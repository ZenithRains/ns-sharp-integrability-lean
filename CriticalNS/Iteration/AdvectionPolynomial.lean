module

public import CriticalNS.Iteration.AdvectionFloor
public import CriticalNS.Iteration.AdvectionDyadic
public import CriticalNS.Iteration.GridPair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 活动区的对流项。两处对数都以 h 为波长下界，
三个系数分别保留 m^8、m^15、m^14，合并后按 B^(-1/2) 衰减。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open CriticalNS.Fourier
open scoped Real

variable {D R ℓ h b κ A C P Q W : ℝ} {N n j : ℕ}

theorem advCost_mono {I I' O O' G G' : ℝ} (hb : 0 < b) (hr : 0 < R)
    (hi : I ≤ I') (ho : O ≤ O') (hg : G ≤ G') :
    advCost b R I O G ≤ advCost b R I' O' G' := by
  unfold advCost advFactor
  gcongr

theorem advCost_split (hN : 2 ≤ N) (hb : 0 < b) (hκ : 0 < κ) (hR : κ*b ≤ R)
    (hh : 0 < h) (hℓ : h ≤ ℓ) (hD : ℓ ≤ D) (hr : h ≤ R)
    (hA : lerayDepth D h ≤ A * m N n ^ 4) (hA₀ : 0 ≤ A)
    (C : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    let K := layerCutCost n 13 17
    let P' := loczPeakCost D ℓ P K
    let Q' := loczMassCost D ℓ P Q K
    advCost b R (advInnerCost n C Q) (advOuterCost n C Q Q') (advLargeCost n D R P P') ≤
      (2 * (advInnerBase C * m N n ^ 8 * Q +
        2 * (advOuterScale A C * m N n ^ 15 * max Q (π*4/3*P))) +
        8/7 * (advLargeScale A * m N n ^ 14 * P)) * (((κ+1)^((3:ℝ)/4) / κ) * (√b)⁻¹) := by
  have hD₀ := (hh.trans_le hℓ).trans_le hD
  have hA' := (lerayDepth_antitone hD₀ hh hℓ).trans hA
  have hi := advInnerCost_scale hN n C hQ
  have ho := advOuterCost_scale hN (hh.trans_le hℓ) hD hA' C P hQ
  have hg := advLargeCost_floor hN hh hℓ hD hr hA hP
  have hg₀ := advLargeScale_nonneg hA₀
  have hm := m_nonneg N n
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  exact (advCost_mono hb (hh.trans_le hr) hi ho hg).trans (advCost_active hb hκ hR
    ((advInnerCost_nonneg n C hQ).trans hi)
    ((advOuterCost_nonneg n C hQ (loczMassCost_nonneg D ℓ P hQ hK)).trans ho) (by positivity))

def advectionBudget (A C W κ : ℝ) :=
  (2*(advInnerBase C + 2*advOuterScale A C) + 8/7 * advLargeScale A) *
    W * ((κ+1)^((3:ℝ)/4) / κ)

theorem advectionBudget_nonneg (hA : 0 ≤ A) (C : ℝ) (hW : 0 ≤ W) (hκ : 0 < κ) :
    0 ≤ advectionBudget A C W κ := by
  have hi := advInnerBase_nonneg C
  have ho := advOuterScale_nonneg hA C
  have hg := advLargeScale_nonneg hA
  unfold advectionBudget
  positivity

theorem advection_polynomial (hN : 2 ≤ N) (hb : 0 < b) (hκ : 0 < κ) (hR : κ*b ≤ R)
    (hh : 0 < h) (hℓ : h ≤ ℓ) (hD : ℓ ≤ D) (hr : h ≤ R)
    (hA : lerayDepth D h ≤ A * m N n ^ 4) (hA₀ : 0 ≤ A)
    (C : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : max Q (π*4/3*P) ≤ W*m N n^j) :
    let K := layerCutCost n 13 17
    let P' := loczPeakCost D ℓ P K
    let Q' := loczMassCost D ℓ P Q K
    advCost b R (advInnerCost n C Q) (advOuterCost n C Q Q') (advLargeCost n D R P P') ≤
      advectionBudget A C W κ * m N n ^ (j+15) * b^(-(1/2:ℝ)) := by
  have hi := advInnerBase_nonneg C
  have ho := advOuterScale_nonneg hA₀ C
  have hg := advLargeScale_nonneg hA₀
  have hm := adv_m_ge_one hN n
  have hm₀ := m_nonneg N n
  have h₁ := pow_le_pow_right₀ hm (by decide : 8 ≤ 15)
  have h₂ := pow_le_pow_right₀ hm (by decide : 14 ≤ 15)
  have hp := (peak_le_localPair hP Q).trans hPQ
  have hq := (le_max_left _ _).trans hPQ
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left h₁ hi) hq hQ (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hPQ
    (by positivity : 0 ≤ advOuterScale A C * m N n ^ 15)
  have h₅ := mul_le_mul (mul_le_mul_of_nonneg_left h₂ hg) hp hP (by positivity)
  refine (advCost_split hN hb hκ hR hh hℓ hD hr hA hA₀ C hP hQ).trans ?_
  refine (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add h₃ (mul_le_mul_of_nonneg_left h₄ zero_le_two))
      zero_le_two) (mul_le_mul_of_nonneg_left h₅ (by norm_num : (0:ℝ) ≤ 8/7)))
      (by positivity : 0 ≤ ((κ+1)^((3:ℝ)/4) / κ) * (√b)⁻¹)).trans_eq ?_
  rw [advectionBudget, pow_add, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow]
  ring

end CriticalNS.Scale
