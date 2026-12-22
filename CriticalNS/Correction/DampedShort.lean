module

public import CriticalNS.Correction.DampedIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 时间原子的短原函数

在开启时刻以前取负的已积部分，以后取正的未积部分。
两者的差是源的整段积分。实际支撑重叠时，以两段剩余时间之和
控制总变差，可保留半窗长度作为统一因子。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme MeasureTheory Set
open scoped ENNReal

variable {S : Finset Freq} {a b t s ρ τ α β A L d ℓ : ℝ} {F : ℝ → Residual}

def remainderLength (ρ t s : ℝ) := max (ρ - |t-s|) 0

theorem remainderLength_nonneg (ρ t s : ℝ) : 0 ≤ remainderLength ρ t s :=
  le_max_right _ _

theorem remainderLength_le (hρ : 0 ≤ ρ) (t s : ℝ) : remainderLength ρ t s ≤ ρ :=
  max_le (sub_le_self _ (abs_nonneg _)) hρ

namespace BandSource

def short (h : BandSource S α β A F) (hd : 0 < d) (hL : 0 < L) (a b s t : ℝ) : Slice :=
  if s ≤ t then bandPotential hd hL (h.integral t b)
  else -bandPotential hd hL (h.integral a t)

theorem short_smooth (h : BandSource S α β A F) (hd : 0 < d) (hL : 0 < L) (a b s t : ℝ) :
    SmoothSlice (h.short hd hL a b s t) := by
  unfold short
  split
  · exact smooth_bandPotential hd hL (h.integral_finite _ _)
  · exact smooth_negative (smooth_bandPotential hd hL (h.integral_finite _ _))

theorem short_bound (h : BandSource S α β A F) (hd : 0 < d) (hL : 0 < L)
    (hα : s-ρ ≤ α) (hβ : β ≤ s+ρ) (a b t : ℝ) (k : ℕ) :
    let C := bandPotentialConstant k
    let R := A * remainderLength ρ t s
    sliceNorm L d k 1 (h.short hd hL a b s t) ≤ ENNReal.ofReal (C * (R*d)) ∧
    sliceNorm L d k ∞ (h.short hd hL a b s t) ≤ ENNReal.ofReal (C * (R*(d^2)⁻¹)) := by
  have hR := mul_nonneg h.nonneg (remainderLength_nonneg ρ t s)
  unfold short
  split
  · next hs =>
    apply bandPotential_bound _ _ _ hR
    refine (h.integral_bound t b).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ?_ h.nonneg))
    have hsub : Ioc t b ∩ Ioc α β ⊆ Ioc t (s+ρ) := fun r hr => ⟨hr.1.1, hr.2.2.trans hβ⟩
    apply (measureReal_mono hsub (by simp)).trans_eq
    rw [Real.volume_real_Ioc, remainderLength, abs_of_nonneg (sub_nonneg.mpr hs)]
    congr 1
    ring
  · next hs =>
    have he := smooth_bandPotential hd hL (h.integral_finite a t)
    dsimp only
    rw [sliceNorm_neg _ _ _ _ he, sliceNorm_neg _ _ _ _ he]
    apply bandPotential_bound _ _ _ hR
    refine (h.integral_bound a t).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ?_ h.nonneg))
    have hsub : Ioc a t ∩ Ioc α β ⊆ Ioc (s-ρ) t := fun r hr => ⟨hα.trans_lt hr.2.1, hr.1.2⟩
    apply (measureReal_mono hsub (by simp)).trans_eq
    rw [Real.volume_real_Ioc, remainderLength, abs_of_neg (sub_neg.mpr (lt_of_not_ge hs))]
    congr 1
    ring

theorem short_primitive (h : BandSource (freqBall (ℓ/L) 2) α β A F)
    (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    (ht : t ∈ Icc a b) (s : ℝ) (l : List Axis) (x : Torus) :
    partialsSlice l (h.short hd hL a b s t) x =
      (if s ≤ t then partialsSlice l (bandPotential hd hL (h.integral a b)) x else 0) -
      ∫ r in Ioc a t, partialsSlice l (bandPotential hd hL (F r)) x := by
  unfold short
  split
  · rw [h.integral_bandPotential hd hL hℓ hle, h.integral_bandPotential hd hL hℓ hle,
      ← intervalIntegral.integral_of_le ht.2, ← intervalIntegral.integral_of_le (ht.1.trans ht.2),
      ← intervalIntegral.integral_of_le ht.1]
    refine eq_sub_of_add_eq ?_
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (h.integrable_bandPotential hd hL hℓ hle l x a t))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
        (h.integrable_bandPotential hd hL hℓ hle l x t b))
  · rw [← neg_one_smul ℝ, partialsSlice_smul (smooth_bandPotential hd hL
      (h.integral_finite _ _)), neg_one_smul, Pi.neg_apply, zero_sub,
      h.integral_bandPotential hd hL hℓ hle]

theorem short_zero (h : BandSource (freqBall (ℓ/L) 2) α β A F)
    (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    (hs : s ∈ Icc α β) (ht : t ∉ Ico α β) (a b : ℝ) :
    h.short hd hL a b s t = 0 := by
  unfold short
  split
  · next hst =>
    have hbt : β ≤ t := le_of_not_gt fun h' => ht ⟨hs.1.trans hst, h'⟩
    exact h.potential_disjoint hd hL hℓ hle (Set.disjoint_left.mpr
      fun r hr hr' => (not_lt_of_ge (hr'.2.trans hbt)) hr.1)
  · next hst =>
    have hta : t < α := lt_of_not_ge fun h' => ht ⟨h', (lt_of_not_ge hst).trans_le hs.2⟩
    rw [h.potential_disjoint hd hL hℓ hle (Set.disjoint_left.mpr
      fun r hr hr' => (not_lt_of_ge (hr.2.trans hta.le)) hr'.1), neg_zero]

end BandSource


section Sum
variable {ι : Type*} {I : Finset ι} {u : ι → ℝ}

theorem remainderLength_pair (hρ : 0 ≤ ρ) (h : ρ ≤ |a-b|) (t : ℝ) :
    remainderLength ρ t a + remainderLength ρ t b ≤ ρ := by
  have hp := h.trans (abs_sub_le a t b)
  rw [abs_sub_comm a t] at hp
  unfold remainderLength
  rcases le_total (ρ - |t-a|) 0 with ha | ha
  · rw [max_eq_right ha, zero_add]
    exact remainderLength_le hρ _ _
  rw [max_eq_left ha]
  rcases le_total (ρ - |t-b|) 0 with hb | hb
  · rw [max_eq_right hb, add_zero]
    exact sub_le_self _ (abs_nonneg _)
  rw [max_eq_left hb]
  linarith

/-- 每一侧只有离 t 最近的一项可能不为零。ρ≤τ 时两项相加不超过一个半窗。 -/
theorem Spaced.remainderLength_sum (h : Spaced I u τ) (hρ : 0 ≤ ρ)
    (hle : ρ ≤ τ) (t : ℝ) :
    (∑ j ∈ I, remainderLength ρ t (u j)) ≤ ρ := by
  let J := I.filter (fun j => u j ≤ t)
  let K := I.filter (fun j => ¬u j ≤ t)
  let f (j : ι) := remainderLength ρ t (u j)
  have left (hJ : J.Nonempty) : ∃ i ∈ J, (∑ j ∈ J, f j) = f i := by
    obtain ⟨i,hi,hm⟩ := J.exists_max_image u hJ
    refine ⟨i,hi,Finset.sum_eq_single_of_mem i hi ?_⟩
    intro j hj hji
    obtain ⟨hi',hit⟩ := Finset.mem_filter.mp hi
    have hji' := hm j hj
    have hs := h i hi' j (Finset.mem_filter.mp hj).1 hji.symm
    rw [abs_of_nonneg (sub_nonneg.mpr hji')] at hs
    exact max_eq_right (by linarith [le_abs_self (t-u j)] : ρ - |t-u j| ≤ 0)
  have right (hK : K.Nonempty) : ∃ i ∈ K, (∑ j ∈ K, f j) = f i := by
    obtain ⟨i,hi,hm⟩ := K.exists_min_image u hK
    refine ⟨i,hi,Finset.sum_eq_single_of_mem i hi ?_⟩
    intro j hj hji
    obtain ⟨hi',hit⟩ := Finset.mem_filter.mp hi
    have hji' := hm j hj
    have hs := h j (Finset.mem_filter.mp hj).1 i hi' hji
    rw [abs_of_nonneg (sub_nonneg.mpr hji')] at hs
    exact max_eq_right (by linarith [neg_le_abs (t-u j)] : ρ - |t-u j| ≤ 0)
  rw [← Finset.sum_filter_add_sum_filter_not I (fun j => u j ≤ t) f]
  change (∑ j ∈ J, f j) + (∑ j ∈ K, f j) ≤ ρ
  rcases J.eq_empty_or_nonempty with he | hj
  · rw [he,Finset.sum_empty,zero_add]
    rcases K.eq_empty_or_nonempty with he | hk
    · simpa [he] using hρ
    obtain ⟨j,_,hj⟩ := right hk
    rw [hj]
    exact remainderLength_le hρ _ _
  obtain ⟨i,hi,he⟩ := left hj
  rw [he]
  rcases K.eq_empty_or_nonempty with he | hk
  · rw [he, Finset.sum_empty, add_zero]
    exact remainderLength_le hρ _ _
  obtain ⟨j,hj,he⟩ := right hk
  rw [he]
  obtain ⟨hi',hit⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj',hjt⟩ := Finset.mem_filter.mp hj
  have hij : i ≠ j := by rintro rfl; contradiction
  exact remainderLength_pair hρ (hle.trans (h i hi' j hj' hij)) t

end Sum


section Family

variable {ι : Type} {I : Finset ι} {u : ι → ℝ} {lo hi : ↥I → ℝ}
  {Z : ↥I → ℝ → Residual}

def shortSum (hd : 0 < d) (hL : 0 < L) (a b : ℝ) (u : ι → ℝ)
    (h : ∀ j : ↥I, BandSource S (lo j) (hi j) A (Z j)) (t : ℝ) : Slice :=
  ∑ j : ↥I, (h j).short hd hL a b (u j) t

theorem shortSum_smooth (hd : 0 < d) (hL : 0 < L) (a b : ℝ) (u : ι → ℝ)
    (h : ∀ j : ↥I, BandSource S (lo j) (hi j) A (Z j)) (t : ℝ) :
    SmoothSlice (shortSum hd hL a b u h t) :=
  smoothSlice_sum _ fun j _ => (h j).short_smooth hd hL a b (u j) t

theorem shortSum_bounds (hd : 0 < d) (hL : 0 < L)
    (h : ∀ j : ↥I, BandSource S (lo j) (hi j) A (Z j))
    (hA : 0 ≤ A) (hsp : Spaced I u τ) (hρ : 0 ≤ ρ) (hle : ρ ≤ τ)
    (hlo : ∀ j : ↥I, u j - ρ ≤ lo j) (hhi : ∀ j : ↥I, hi j ≤ u j + ρ)
    (a b t : ℝ) (k : ℕ) :
    let C := bandPotentialConstant k
    let f := shortSum hd hL a b u h t
    sliceNorm L d k 1 f ≤ ENNReal.ofReal (C * (A*ρ*d)) ∧
    sliceNorm L d k ∞ f ≤ ENNReal.ofReal (C * (A*ρ*(d^2)⁻¹)) := by
  let C := bandPotentialConstant k
  have hC := bandPotentialConstant_pos k
  have hh (j : ↥I) := (h j).short_bound hd hL (hlo j) (hhi j) a b t k
  have he {q : ℝ≥0∞} (hq : 1 ≤ q) {r : ℝ} (hr : 0 ≤ r)
      (hb : ∀ j : ↥I, sliceNorm L d k q ((h j).short hd hL a b (u j) t) ≤
        ENNReal.ofReal (C * (A*remainderLength ρ t (u j)*r))) :
      sliceNorm L d k q (shortSum hd hL a b u h t) ≤ ENNReal.ofReal (C * (A*ρ*r)) := by
    refine (sliceNorm_sum_le L d k hq (J := Finset.univ)
      (fun (j : ↥I) _ => (h j).short_smooth hd hL a b (u j) t)).trans
      ((Finset.sum_le_sum (fun j _ => hb j)).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (by
      intro j _
      exact mul_nonneg hC.le (mul_nonneg (mul_nonneg hA (remainderLength_nonneg _ _ _)) hr)),
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort I (fun j => remainderLength ρ t (u j))]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hsp.remainderLength_sum hρ hle t) hA) hr) hC.le)
  exact ⟨he le_rfl hd.le (fun j => (hh j).1),
    he le_top (by positivity) (fun j => (hh j).2)⟩

end Family
end CriticalNS.Damped
