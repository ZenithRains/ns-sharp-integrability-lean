module

public import CriticalNS.Transport.Window
public import CriticalNS.Transport.PulseEnergy
public import CriticalNS.Transport.AmplitudeRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 不同时间格的主脉冲能量。互不重叠使得差商常数与格数无关。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


def weight (m : ℕ) (C γ ℓ : ℝ) := m * C * γ * ℓ

def primary (J : Finset ℤ) (w : ℤ → ℝ) (s : ℝ) : ℝ :=
  ∑ j ∈ J, w j * primaryWindow (s-j)^2

variable {J : Finset ℤ} {w : ℤ → ℝ} {s t C γ ℓ : ℝ} {j : ℤ} {m : ℕ}

theorem small_weight (hm : m ≤ 24) (hC : 0 < C) (hl : ℓ ∈ Icc (0:ℝ) 1)
    (hγ : γ ∈ Icc (0:ℝ) (1 / (384 * C))) : weight m C γ ℓ ∈ Icc (0:ℝ) (1/16) := by
  have hn := hγ.1
  have hl' := hl.1
  have hm' : (m:ℝ) ≤ 24 := by exact_mod_cast hm
  unfold weight
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (24:ℝ) * C * (1 / (384 * C)) * 1 := by
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hm' hC.le) hγ.2 hn
          (by positivity)) hl.2 hl' (by positivity)
    _ = _ := by field_simp; norm_num

theorem primary_local (hj : j ∈ J) (h : |s-j| ≤ 2/3) (w : ℤ → ℝ) :
    primary J w s = w j * primaryWindow (s-j)^2 := by
  refine Finset.sum_eq_single_of_mem j hj (fun k _ hk => ?_)
  simp [window_disjoint (Ne.symm hk) h]

theorem primary_active (ha : primary J w s ≠ 0) :
    ∃ j ∈ J, w j ≠ 0 ∧ |s-j| < 1/4 := by
  by_contra! h
  apply ha
  refine Finset.sum_eq_zero (fun j hj => ?_)
  by_cases hw : w j = 0
  · rw [hw, zero_mul]
  · simp [primaryWindow_zero (h j hj hw)]

theorem primary_nonneg (hw : ∀ j ∈ J, 0 ≤ w j) (s : ℝ) : 0 ≤ primary J w s :=
  Finset.sum_nonneg (fun j hj => mul_nonneg (hw j hj) (sq_nonneg _))

theorem primary_small (hw : ∀ j ∈ J, w j ∈ Icc (0:ℝ) (1/16)) (s : ℝ) :
    primary J w s ∈ Icc (0:ℝ) (1/16) := by
  refine ⟨primary_nonneg (fun j hj => (hw j hj).1) s, ?_⟩
  by_cases ha : primary J w s = 0
  · rw [ha]; norm_num
  obtain ⟨j, hj, _, h⟩ := primary_active ha
  rw [primary_local hj (by linarith : |s-j| ≤ 2/3), primaryWindow]
  refine (mul_le_of_le_one_right (hw j hj).1 ?_).trans (hw j hj).2
  nlinarith [window_nonneg (3*(s-j)), window_le_one (3*(s-j))]

theorem primary_lip_upper (hw : ∀ j ∈ J, w j ∈ Icc (0:ℝ) (1/16))
    {L : NNReal} (hL : LipschitzWith L (fun s => primaryWindow s ^ 2)) (s t : ℝ) :
    primary J w s - primary J w t ≤ (L:ℝ) / 16 * |s-t| := by
  by_cases ha : primary J w s = 0
  · rw [ha]
    exact le_trans (sub_nonpos.mpr (primary_nonneg (fun j hj => (hw j hj).1) _)) (by positivity)
  obtain ⟨j, hj, _, h⟩ := primary_active ha
  rw [primary_local hj (by linarith : |s-j| ≤ 2/3)]
  have ht : w j * primaryWindow (t-j)^2 ≤ primary J w t :=
    Finset.single_le_sum (f := fun k : ℤ => w k * primaryWindow (t-k)^2)
      (fun k hk => mul_nonneg (hw k hk).1 (sq_nonneg _)) hj
  have hle := hL.dist_le_mul (s-j) (t-j)
  simp only [Real.dist_eq, sub_sub_sub_cancel_right] at hle
  refine (sub_le_sub_left ht _).trans ?_
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hle) (hw j hj).1).trans ?_
  calc
    _ ≤ 1/16 * (L * |s-t|) := mul_le_mul_of_nonneg_right (hw j hj).2 (by positivity)
    _ = _ := by ring

theorem primary_lip (hw : ∀ j ∈ J, w j ∈ Icc (0:ℝ) (1/16))
    {L : NNReal} (hL : LipschitzWith L (fun s => primaryWindow s ^ 2)) (s t : ℝ) :
    |primary J w s - primary J w t| ≤ (L:ℝ) / 16 * |s-t| := by
  refine abs_sub_le_iff.mpr ⟨primary_lip_upper hw hL s t, ?_⟩
  rw [abs_sub_comm s t]
  exact primary_lip_upper hw hL t s

/-- 每个有正权重的格子只须有一个高能量点。 -/
theorem primary_clearance {e : ℝ → ℝ}
    (he : ∀ s t, |e s - e t| ≤ (1/4) * |s-t|)
    (hj : ∀ j ∈ J, w j ≠ 0 → ∃ t : ℝ, |t-j| ≤ 1/2 ∧ 2 < e t)
    (hs : primary J w s ≠ 0) : 3/2 ≤ e s := by
  obtain ⟨j, hj', hw, h⟩ := primary_active hs
  obtain ⟨t, ht, ht'⟩ := hj j hj' hw
  have hst := abs_sub_le s (j:ℝ) t
  rw [abs_sub_comm (j:ℝ) t] at hst
  linarith [abs_le.mp (he s t)]


theorem primary_conditions {e : ℝ → ℝ} (hw : ∀ j ∈ J, w j ∈ Icc (0:ℝ) (1/16))
    (he : ∀ s t, |e s - e t| ≤ (1/4) * |s-t|)
    (hj : ∀ j ∈ J, w j ≠ 0 → ∃ t : ℝ, |t-j| ≤ 1/2 ∧ 2 < e t) (s : ℝ) :
    0 ≤ primary J w s ∧ primary J w s ≤ 1/16 ∧ (primary J w s = 0 ∨ 1 ≤ e s) := by
  have h := primary_small hw s
  exact ⟨h.1, h.2, or_iff_not_imp_left.mpr (fun hs => by linarith [primary_clearance he hj hs])⟩

theorem primary_summed (hm : 0 < γ) {τ : ℝ} (ht : 0 < τ) (m : ℕ) (C : ℝ)
    (J : Finset ℤ) (ℓ : ℤ → ℝ) (hl : ∀ j ∈ J, 0 ≤ ℓ j) (s : ℝ) :
    ∑ j ∈ J, nominal m C (primaryRadius γ τ (ℓ j))
      (primaryAmp (ℓ j) τ (primaryWindow (s-j))) =
      primary J (fun j => weight m C γ (ℓ j)) s := by
  apply Finset.sum_congr rfl
  intro j hj
  rcases (hl j hj).eq_or_lt with h | h
  · simp [← h, nominal, primaryAmp, weight]
  · exact primary_nominal hm ht h m C _

def fillValue (η : ℝ) (e d : ℝ → ℝ) (J : Finset ℤ) (w : ℤ → ℝ) (s : ℝ) :=
  Energy.fill η (e s) (d s) (primary J w s)

/-- s 以格长为单位。假设 e 的变化率为 O(√η) 即足以得到常数一致的低段界。 -/
theorem fillValue_lip {η K L₀ : ℝ} {e d : ℝ → ℝ} {L : NNReal}
    (hη : 0 < η) (hsmall : η ≤ 1/16)
    (hK₀ : 0 ≤ K)
    (hK : ∀ a b : ℝ, |Real.smoothTransition a - Real.smoothTransition b| ≤ K * |a-b|)
    (hL : LipschitzWith L (fun s => primaryWindow s ^ 2))
    (hw : ∀ j ∈ J, w j ∈ Icc (0:ℝ) (1/16))
    (hg : ∀ s, min (e s) 1 ≤ d s ∧ d s ≤ 10 ∧ (e s ≤ 1 → d s = e s))
    (he : ∀ s t, |e s - e t| ≤ √η * |s-t|)
    (hd : ∀ s t, |d s - d t| ≤ L₀ * |s-t|)
    (hj : ∀ j ∈ J, w j ≠ 0 → ∃ t : ℝ, |t-j| ≤ 1/2 ∧ 2 < e t) (s t : ℝ) :
    |fillValue η e d J w s - fillValue η e d J w t| ≤
      (9 * ((3*K+1)/2 + L₀) + L/16) * |s-t| := by
  have hr : √η ≤ 1/4 := by nlinarith [Real.sq_sqrt hη.le]
  have he' (s t : ℝ) := (he s t).trans (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
  have h := Energy.fill_rate (I := univ) hη hsmall hK₀ hK (fun s _ => hg s)
    (fun s _ => primary_conditions hw he' hj s) (fun s _ t _ => he s t)
    (fun s _ t _ => hd s t) (fun s _ t _ => primary_lip hw hL s t) s trivial t trivial
  rw [show (3*K+1)*√η/(2*√η) = (3*K+1)/2 by field_simp] at h
  exact h


end CriticalNS.Pulse
