module

public import CriticalNS.Iteration.RateBudget
public import CriticalNS.Iteration.GridResidualScale
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 混合应力的旧核预算。只用旧波振幅乘半径的权重和，以及一个统一的对数上界。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill
open scoped Real Topology ENNReal

variable {N n : ℕ} {d Q F H Z R P C J J₀ T T₀ : ℝ}
  {κ : Type*} {I : Finset κ} {S J' : κ → ℝ}

theorem priorPairCoefficient_le {A A' K K' : ℝ}
    (hP : 0 ≤ P) (hC : 0 ≤ C) (hJ : 0 ≤ J) (hj : J ≤ J₀)
    (hA : 0 ≤ A) (ha : A ≤ A') (hK : 0 ≤ K) (hk : K ≤ K') :
    priorPairCoefficient A K P C J ≤ priorPairCoefficient A' K' P C J₀ := by
  have hm := entryMassCost_pos
  have hn := entrySlopeCost_pos
  have hf := farValueCost_pos
  have hg := farFirstCost_pos
  have hp := hK.trans hk
  have ha' := hA.trans ha
  unfold priorPairCoefficient
  gcongr

theorem priorPairCoefficient_sum_le (hP : 0 ≤ P) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hj : J ≤ J₀) (hS : ∀ j ∈ I, 0 ≤ S j) (hs : ∑ j ∈ I, S j ≤ Z)
    (hK : ∀ j ∈ I, 0 ≤ J' j ∧ J' j ≤ J₀) :
    (∑ j ∈ I, priorPairCoefficient (S j) (J' j) P C J) ≤ priorPairCoefficient Z J₀ P C J₀ := by
  calc
    _ ≤ ∑ j ∈ I, priorPairCoefficient (S j) J₀ P C J₀ := Finset.sum_le_sum fun j h =>
      priorPairCoefficient_le hP hC hJ hj (hS j h) le_rfl (hK j h).1 (hK j h).2
    _ = priorPairCoefficient (∑ j ∈ I, S j) J₀ P C J₀ := by
      rw [priorPairCoefficient_sum I S (fun _ => J₀),← Finset.sum_mul]
      unfold priorPairCoefficient
      ring
    _ ≤ _ := priorPairCoefficient_le hP hC (hJ.trans hj) le_rfl (Finset.sum_nonneg hS)
      hs (hJ.trans hj) le_rfl

theorem mixCoefficient_le (C : ℝ) (hP : 0 ≤ P) (hR : 0 ≤ R)
    (hj : J ≤ J₀) (ht : T ≤ T₀) :
    mixCoefficient 48 P C J T R ≤ mixCoefficient 48 P C J₀ T₀ R := by
  have hm := entryMassCost_pos
  have hn := entrySlopeCost_pos
  have hf := farValueCost_pos
  have hg := farFirstCost_pos
  have hw := velocityCost_pos
  unfold mixCoefficient waveMassCost newPairCoefficient
  gcongr

def fixedMix (P C J Z R : ℝ) :=
  mixCoefficient 48 P C J (priorPairCoefficient Z J P C J) R

theorem fixedMix_nonneg (hP : 0 ≤ P) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hZ : 0 ≤ Z) (hR : 0 ≤ R) : 0 ≤ fixedMix P C J Z R := by
  have hm := entryMassCost_pos
  have hn := entrySlopeCost_pos
  have hf := farValueCost_pos
  have hg := farFirstCost_pos
  have hw := velocityCost_pos
  have ho := priorPairCoefficient_nonneg hP hC hJ hZ hJ
  unfold fixedMix mixCoefficient waveMassCost newPairCoefficient
  positivity

theorem fixedMix_scale {x : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C) (hZ : 0 ≤ Z) (hR : 0 ≤ R)
    (hx : 1 ≤ x) : fixedMix P C (J*x) Z R ≤ fixedMix P C J Z R * x := by
  have h := fixedMix_nonneg hP hC (le_refl (0:ℝ)) hZ hR
  refine (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx) h)).trans_eq ?_
  unfold fixedMix mixCoefficient waveMassCost newPairCoefficient priorPairCoefficient
  ring

def gridMixBase (d Q Z R : ℝ) :=
  fixedMix gridMass (gridMass / gridRadiusLower Q) (gridProfileLogBase d γ₁ Q) Z R

theorem gridMixBase_nonneg (d Q : ℝ) (hZ : 0 ≤ Z) (hR : 0 ≤ R) :
    0 ≤ gridMixBase d Q Z R :=
  fixedMix_nonneg gridMass_pos.le (div_nonneg gridMass_pos.le (gridRadiusLower_pos Q).le)
    (gridProfileLogBase_pos d Q γ₁_pos.le).le hZ hR

theorem gridMix_scale (hd : 0 < d) (hN : 2 ≤ N) (hR : 0 ≤ R)
    (hS : ∀ j ∈ I, 0 ≤ S j) (hs : ∑ j ∈ I, S j ≤ Z)
    (hK : ∀ j ∈ I, 0 ≤ J' j ∧ J' j ≤ gridProfileLogBase d γ₁ Q * m N n ^ 4) :
    let P := gridMass
    let C := gridMass / gridRadiusLower Q
    let J := gridProfileLog (pace.L d γ₁ N n) (pace.B N n) Q
    let T := ∑ j ∈ I, priorPairCoefficient (S j) (J' j) P C J
    mixCoefficient 48 P C J T R ≤ gridMixBase d Q Z R * m N n ^ 4 := by
  intro P C J T
  have hP : 0 ≤ P := gridMass_pos.le
  have hC : 0 ≤ C := div_nonneg hP (gridRadiusLower_pos Q).le
  have hJ : 0 ≤ J := zero_le_one.trans (gridProfileLog_ge _ _ _)
  have hm := adv_m_ge_one hN n
  have hj := pace.gridProfileLog_scale hd γ₁_pos.le hm Q
  have ht := priorPairCoefficient_sum_le hP hC hJ hj hS hs hK
  exact (mixCoefficient_le C hP hR hj ht).trans
    (fixedMix_scale hP hC ((Finset.sum_nonneg hS).trans hs) hR (one_le_pow₀ hm))

theorem eventual_grid_mix (hd : 0 < d) (Q : ℝ)
    (hZ : 0 ≤ Z) (hF : 0 ≤ F) (hH : 0 ≤ H) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ {κ : Type*}, ∀ I : Finset κ, ∀ S J' : κ → ℝ,
      let b := pace.B N n
      let P := gridMass
      let C := gridMass / gridRadiusLower Q
      let J := gridProfileLog (pace.L d γ₁ N n) b Q
      let T := ∑ j ∈ I, priorPairCoefficient (S j) (J' j) P C J
      (∀ j ∈ I, 0 ≤ S j) → (∑ j ∈ I, S j ≤ Z) →
      (∀ j ∈ I, 0 ≤ J' j ∧ J' j ≤ gridProfileLogBase d γ₁ Q * m N n ^ 4) →
      mixCoefficient 48 P C J T H * b^(-(1/10:ℝ)) ≤ 1 ∧
      mixCoefficient 48 P C J T (3*F) * b^(-(1/2:ℝ)) ≤ η b γ₂ := by
  have hF' : 0 ≤ 3*F := by positivity
  filter_upwards [eventually_ge_atTop 2,
    eventually_polynomial_decay (pace := pace) (by norm_num : (0:ℝ) < 1/10)
      (gridMixBase_nonneg d Q hZ hH) zero_lt_one 4,
    eventually_polynomial_decay (pace := pace) (by linarith [γ₂_lt_one_twentieth] : γ₂ < 1 / 2)
      (gridMixBase_nonneg d Q hZ hF') zero_lt_one 4] with N hN hf hs
  intro n κ I S J' b P C J T hS hz hK
  constructor
  · refine (mul_le_mul_of_nonneg_right (gridMix_scale (pace := pace) hd hN hH hS hz hK)
      (Real.rpow_pos_of_pos (pace.B_pos N n) _).le).trans ?_
    simpa using (hf n).le
  · refine (mul_le_mul_of_nonneg_right (gridMix_scale (pace := pace) hd hN hF' hS hz hK)
      (Real.rpow_pos_of_pos (pace.B_pos N n) _).le).trans ?_
    simpa [η] using (hs n).le

end CriticalNS.Scheme
