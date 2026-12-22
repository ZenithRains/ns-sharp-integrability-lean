module

public import CriticalNS.Correction.BogovskiiSeparated
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 线段远区的截断时间积分。分别保留常权和旋度转置所用的 t 权。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff

variable {δ : ℝ} {w : ℝ → ℝ}

def inverseMoment (δ : ℝ) (k : ℕ) := ((δ^(k+1))⁻¹ - 1) / (k + 1 : ℝ)

def gapMoment (w : ℝ → ℝ) (δ : ℝ) (k : ℕ) :=
  ∫ t in (0:ℝ)..1-δ, ‖w t‖ * ((1-t)^(k+3))⁻¹

theorem gapMoment_nonneg (hδ : 0 < δ) (h₁ : δ ≤ 1) (w : ℝ → ℝ) (k : ℕ) :
    0 ≤ gapMoment w δ k := by
  apply intervalIntegral.integral_nonneg (sub_nonneg.mpr h₁)
  intro t ht
  exact mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (pow_nonneg (by linarith [ht.2]) _))

theorem invPow_continuous (hδ : 0 < δ) (h₁ : δ ≤ 1) (k : ℕ) :
    ContinuousOn (fun t => ((1-t)^k)⁻¹) (uIcc 0 (1-δ)) := by
  rw [uIcc_of_le (sub_nonneg.mpr h₁)]
  exact ((continuousOn_const.sub continuousOn_id).pow _).inv₀
    (fun t ht => (pow_pos (by linarith [ht.2] : 0 < 1-t) k).ne')

theorem invPow_integrable (hδ : 0 < δ) (h₁ : δ ≤ 1) (k : ℕ) :
    IntervalIntegrable (fun t => ((1-t)^k)⁻¹) volume 0 (1-δ) :=
  (invPow_continuous hδ h₁ _).intervalIntegrable

theorem invPow_integral (hδ : 0 < δ) (h₁ : δ ≤ 1) (k : ℕ) :
    (∫ t in (0:ℝ)..1-δ, ((1-t)^(k+2))⁻¹) = inverseMoment δ k := by
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => (t^(k+2))⁻¹) 1,
    sub_sub_cancel,sub_zero]
  have he := integral_zpow (n := -((k+2:ℕ) : ℤ)) (a := δ) (b := 1)
    (Or.inr ⟨by omega,by rw [uIcc_of_le h₁]; exact fun h => hδ.not_ge h.1⟩)
  rw [show -((k+2:ℕ) : ℤ) + 1 = -((k+1:ℕ) : ℤ) by omega] at he
  simp only [zpow_neg,zpow_natCast,one_pow,inv_one] at he
  refine he.trans ?_
  unfold inverseMoment
  push_cast
  rw [show -((k:ℝ)+2)+1 = -(k+1:ℝ) by ring,div_neg_eq_neg_div,← neg_div,neg_sub]

theorem gapMoment_one (hδ : 0 < δ) (h₁ : δ ≤ 1) (k : ℕ) :
    gapMoment (fun _ => 1) δ k = inverseMoment δ (k+1) := by
  simpa only [gapMoment,norm_one,one_mul] using invPow_integral hδ h₁ (k+1)

theorem gapMoment_id (hδ : 0 < δ) (h₁ : δ ≤ 1) (k : ℕ) :
    gapMoment id δ k = inverseMoment δ (k+1) - inverseMoment δ k := by
  rw [← invPow_integral hδ h₁ (k+1),← invPow_integral hδ h₁ k,
    ← intervalIntegral.integral_sub (invPow_integrable hδ h₁ _) (invPow_integrable hδ h₁ _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (sub_nonneg.mpr h₁)]
  intro t ht
  have ht0 : 0 < 1-t := by linarith [ht.2]
  dsimp only [id_eq]
  rw [Real.norm_of_nonneg ht.1,show k+1+2 = k+3 by omega,show k+3 = k+2+1 by omega,pow_succ]
  field_simp
  ring

theorem gapMoment_le (hw : Continuous w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (k : ℕ) :
    gapMoment w δ k ≤ ((δ^(k+2))⁻¹ - 1) / (k + 2 : ℝ) := by
  have hl := sub_nonneg.mpr h₁
  have hc := invPow_continuous hδ h₁ (k+3)
  rw [gapMoment]
  refine le_trans (intervalIntegral.integral_mono_on hl
    ((hw.norm.continuousOn.mul hc).intervalIntegrable) hc.intervalIntegrable ?_) ?_
  · intro t ht
    exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg (by linarith [ht.2]) _))
      (hw₁ _ ⟨ht.1,by linarith [ht.2]⟩)
  · rw [invPow_integral hδ h₁ (k+1),inverseMoment]
    push_cast
    exact le_of_eq (by ring_nf)

theorem norm_integral_gap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {C : ℝ} {k : ℕ}
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hw : Continuous w) (hg : Continuous g)
    (hnear : ∀ t ∈ Ioc (1-δ) 1, g t = 0)
    (hfar : ∀ t ∈ Icc 0 (1-δ), (1-t)^(k+3) * ‖g t‖ ≤ C) :
    ‖∫ t in (0:ℝ)..1, w t • g t‖ ≤ gapMoment w δ k * C := by
  have hl := sub_nonneg.mpr h₁
  have hc : Continuous (fun t => w t • g t) := hw.smul hg
  have hz : (∫ t in (1-δ)..1, w t • g t) = 0 := by
    rw [intervalIntegral.integral_of_le (sub_le_self _ hδ.le)]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (congrArg (w t • ·) (hnear _ ht)).trans (smul_zero _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1-δ))
    (hc.intervalIntegrable _ 1),hz,add_zero,gapMoment,← intervalIntegral.integral_mul_const]
  refine intervalIntegral.norm_integral_le_of_norm_le hl
    (ae_of_all _ fun t ht => ?_)
    (((hw.norm.continuousOn.mul (invPow_continuous hδ h₁ _)).intervalIntegrable).mul_const C)
  rw [norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((le_inv_mul_iff₀ (pow_pos (by linarith [ht.2] : 0 < 1-t) _)).mpr
      (hfar t (Ioc_subset_Icc_self ht))) (norm_nonneg _)

theorem norm_dirs_weighted_gap {ρ f : Vec → ℝ} {A B M N : ℝ} {x : Vec}
    (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 < A+B) (l : List Vec)
    (hM : ∀ y, ‖dirs l ρ y‖ ≤ (l.map norm).prod * M)
    (hN : ∀ m : List Vec, m.length + 1 = l.length →
      ∀ y, ‖dirs m ρ y‖ ≤ (m.map norm).prod * N)
    (hw : ContDiff ℝ ∞ w) (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hsep : ∀ y ∈ tsupport f, δ*(A+B) ≤ ‖y-x‖) :
    ‖dirs l (weighted w ρ f id) x‖ ≤
      gapMoment w δ l.length * ((l.map norm).prod * ((A+B)*M + l.length*N) * mass f) := by
  rw [dirs_weighted_eq hρ hf hsρ hsf contDiff_id hw]
  refine norm_integral_gap hδ h₁ hw.continuous
    (continuous_dirs_slab hρ hf hsρ hsf contDiff_id l x)
    (fun _ ht => dirs_slab_zero_of_gap hρ hf hsρ hsf hAB hsep ht.1 ht.2 contDiff_id l) ?_
  intro t ht
  exact norm_dirs_slab_id_mass hρ hf hsρ hsf hAB.le l hM hN (by linarith [ht.2]) x
end CriticalNS.Bogovskii
