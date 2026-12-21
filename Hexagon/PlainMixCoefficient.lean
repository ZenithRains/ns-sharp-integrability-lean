module

public import Hexagon.PlainGridBound
public import Hexagon.GridMixScale
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 混合应力系数的统一缩放。新核数、质量、斜率与旧核振幅权重独立。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

variable {N n : ℕ} {d c C F H R : ℝ} {κ : Type} {I : Finset κ}
    {level : κ → Fin n} {A r : κ → ℝ} {K : κ → Hill.Kernel} {ξ : κ → Vec}
    {Y : κ → Torus} {u y : Slice} {ι : Type} {J : Finset ℤ}
    {z : ↥J → OptionSpace ι} {t : ℝ} {X : GridIndex J → ℝ → Vec}

variable {P Q Z J₀ J₁ : ℝ} {k : ℕ} {S J' : κ → ℝ}

def mixBase (k : ℕ) (P Q J Z R : ℝ) :=
  mixCoefficient k P Q J (oldPairCoefficient Z J P Q J) R

theorem mixBase_nonneg (k : ℕ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hJ : 0 ≤ J₀)
    (hZ : 0 ≤ Z) (hR : 0 ≤ R) : 0 ≤ mixBase k P Q J₀ Z R := by
  have hm := entryMassCost_pos
  have hn := entrySlopeCost_pos
  have hf := farValueCost_pos
  have hg := farFirstCost_pos
  have hw := velocityCost_pos
  have ho := oldPairCoefficient_nonneg hP hQ hJ hZ hJ
  unfold mixBase mixCoefficient waveMassCost newPairCoefficient
  positivity

theorem mixBase_affine (k : ℕ) (P Q J Z R x : ℝ) :
    mixBase k P Q (J*x) Z R = mixBase k P Q J Z R*x - (x-1)*mixBase k P Q 0 Z R := by
  unfold mixBase mixCoefficient waveMassCost newPairCoefficient oldPairCoefficient
  ring

theorem mixBase_scale (k : ℕ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hJ : 0 ≤ J₁) {x : ℝ} (hx : 1 ≤ x) (hj : J₁ ≤ J₀*x)
    (hS : ∀ j ∈ I, 0 ≤ S j) (hs : ∑ j ∈ I, S j ≤ Z)
    (hK : ∀ j ∈ I, 0 ≤ J' j ∧ J' j ≤ J₀*x) :
    mixCoefficient k P Q J₁ (∑ j ∈ I, oldPairCoefficient (S j) (J' j) P Q J₁) R ≤
      mixBase k P Q J₀ Z R * x := by
  have ht := oldPairCoefficient_sum_le hP hQ hJ hj hS hs hK
  have hz := (Finset.sum_nonneg hS).trans hs
  refine le_trans (b := mixBase k P Q (J₀*x) Z R) ?_ ?_
  · have hm := entryMassCost_pos
    have hn := entrySlopeCost_pos
    have hf := farValueCost_pos
    have hg := farFirstCost_pos
    have hw := velocityCost_pos
    unfold mixBase mixCoefficient waveMassCost newPairCoefficient
    gcongr
  rw [mixBase_affine]
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hx)
    (mixBase_nonneg k hP hQ le_rfl hz hR))

def logBudget (d c Q : ℝ) := max (logBase d c) (gridProfileLogBase d γ₁ Q)

theorem logBudget_pos (d c Q : ℝ) : 0 < logBudget d c Q :=
  lt_max_of_lt_left (logBase_pos d c)

theorem OldSmallAt.mix (h : OldSmallAt d c C N n I level r A K ξ)
    (hd : 0 < d) (hc : 0 < c) (hN : 2 ≤ N) (k : ℕ) (Q : ℝ)
    {P V : ℝ} (hP : 0 ≤ P) (hV : 0 ≤ V) (hR : 0 ≤ R) :
    let b := B N n
    let J := gridProfileLog (L d γ₁ N n) b Q
    let T := ∑ j ∈ I, oldPairCoefficient (ampFactor c C * (B N (level j)/b))
      (oldLog (L d γ₁ N (level j)) (B N (level j)) c) P V J
    mixCoefficient k P V J T R ≤
      mixBase k P V (logBudget d c Q) (96*ampFactor c C) R * m N n^4 := by
  intro b J T
  have hm := adv_m_ge_one hN n
  have hm' := pow_nonneg (m_nonneg N n) 4
  exact mixBase_scale k hP hV hR (zero_le_one.trans (gridProfileLog_ge _ _ _))
    (one_le_pow₀ hm) ((gridProfileLog_scale hd γ₁_pos.le hm Q).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hm'))
    (fun j _ => mul_nonneg (ampFactor_nonneg c C) (div_pos (B_pos N _) (B_pos N _)).le)
    (weight_96 h.count N c C) (fun j _ => ⟨zero_le_one.trans (oldLog_ge _ _ _),
      (oldLog_at hd hc hN (level j)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hm')⟩)

theorem eventual_mix (hd : 0 < d) (hc : 0 < c) (C : ℝ) (k : ℕ) (Q : ℝ)
    {P V : ℝ} (hP : 0 ≤ P) (hV : 0 ≤ V) (hF : 0 ≤ F) (hH : 0 ≤ H) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ {κ : Type} {I : Finset κ} {level : κ → Fin n}
      {r A : κ → ℝ} {K : κ → Hill.Kernel} {ξ : κ → Vec},
      let b := B N n
      let J := gridProfileLog (L d γ₁ N n) b Q
      let T := ∑ j ∈ I, oldPairCoefficient (ampFactor c C * (B N (level j)/b))
        (oldLog (L d γ₁ N (level j)) (B N (level j)) c) P V J
      OldSmallAt d c C N n I level r A K ξ →
      mixCoefficient k P V J T H * b^(-(1/10:ℝ)) ≤ 1 ∧
      mixCoefficient k P V J T (3*F) * b^(-(1/2:ℝ)) ≤ η b γ₂ := by
  have hF' : 0 ≤ 3*F := by positivity
  have hB {R : ℝ} (hR : 0 ≤ R) := mixBase_nonneg k hP hV (logBudget_pos d c Q).le
    (mul_nonneg (by norm_num : 0 ≤ (96:ℝ)) (ampFactor_nonneg c C)) hR
  filter_upwards [eventually_ge_atTop 2,
    eventually_polynomial_decay Pace.cubic (by norm_num : (0:ℝ) < 1/10) (hB hH) zero_lt_one 4,
    eventually_polynomial_decay Pace.cubic (by norm_num [γ₂] : γ₂ < 1/2) (hB hF') zero_lt_one 4]
    with N hN hf hs
  intro n κ I level r A K ξ b J T h
  constructor
  · refine (mul_le_mul_of_nonneg_right (h.mix hd hc hN k Q hP hV hH)
      (Real.rpow_pos_of_pos (B_pos N n) _).le).trans ?_
    simpa [Pace.B,Pace.cubic,Pace.slow] using (hf n).le
  · refine (mul_le_mul_of_nonneg_right (h.mix hd hc hN k Q hP hV hF')
      (Real.rpow_pos_of_pos (B_pos N n) _).le).trans ?_
    simpa [η,Pace.B,Pace.cubic,Pace.slow] using (hs n).le

end Hexagon.Positive.Plain
