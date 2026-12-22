module

public import CriticalNS.Vortex.DampedNormOps
public import CriticalNS.Scales.Grid
import Mathlib.Tactic.Linarith

/-!
# 有符号前缀的 Abel 求和

权重可在选择后给出。常数使用最后一个权重的绝对值加离散总变差，
空前缀的代价为零。全程只对已合并的前缀取范数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.Fourier Finset
open scoped ENNReal

variable {p q : ℤ} {ω : ℤ → ℝ}

theorem sum_Ico_diff {E : Type*} [AddCommGroup E] (f : ℤ → E) (hpq : p ≤ q) :
    ∑ i ∈ Ico p q, (f i - f (i+1)) = f p - f q := by
  have h : f q + ∑ i ∈ Ico p q, f i = f p + ∑ i ∈ Ioc p q, f i := by
    rw [← sum_insert (by simp), ← sum_insert (by simp), insert_right_Ico hpq,
      insert_left_Ioc hpq]
  rw [sum_sub_distrib, sum_Ico_add' f p q 1, Ico_add_one_add_one_eq_Ioc]
  rw [sub_eq_sub_iff_add_eq_add, add_comm _ (f q)]
  exact h

def abelWeight (q : ℤ) (ω : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i + 1 < q then ω i - ω (i+1) else ω i

def abelMass (p q : ℤ) (ω : ℤ → ℝ) : ℝ := ∑ i ∈ Ico p q, |abelWeight q ω i|

theorem abelMass_nonneg (p q : ℤ) (ω : ℤ → ℝ) : 0 ≤ abelMass p q ω :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem abelMass_eq (hpq : p < q) (ω : ℤ → ℝ) :
    abelMass p q ω = |ω (q-1)| + ∑ i ∈ Ico p (q-1), |ω (i+1) - ω i| := by
  have h : Ico p q = insert (q-1) (Ico p (q-1)) := by
    rw [insert_right_Ico (by omega), ← Ico_add_one_right_eq_Icc, sub_add_cancel]
  rw [abelMass, h, sum_insert (by simp)]
  simp only [abelWeight, sub_add_cancel, lt_self_iff_false, ite_false]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' := (mem_Ico.mp hi).2
  rw [ite_eq_left (by omega), abs_sub_comm]

theorem abelMass_le {W : ℝ} (hpq : p < q) (hw : ∀ i ∈ Ico p q, |ω i| ≤ W) :
    abelMass p q ω ≤ W + ∑ i ∈ Ico p (q-1), |ω (i+1) - ω i| := by
  rw [abelMass_eq hpq]
  exact add_le_add (hw _ (mem_Ico.mpr (by omega))) le_rfl

theorem sum_abelWeight (hpq : p < q) (ω : ℤ → ℝ) :
    ∑ i ∈ Ico p q, abelWeight q ω i = ω p := by
  let f (i : ℤ) := if i < q then ω i else 0
  refine (sum_congr (s₂ := Ico p q) (g := fun i => f i - f (i+1)) rfl ?_).trans
    ((sum_Ico_diff f hpq.le).trans ?_)
  · intro i hi
    simp only [f, ite_eq_left (mem_Ico.mp hi).2, abelWeight]
    split <;> simp
  · simp [f, hpq]

theorem abel_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p q : ℤ) (ω : ℤ → ℝ) (Z : ℤ → E) :
    ∑ j ∈ Ico p q, ω j • Z j =
      ∑ i ∈ Ico p q, abelWeight q ω i • (∑ j ∈ Ico p (i+1), Z j) := by
  have he (i : ℤ) (hi : i ∈ Ico p q) :
      Ico p (i+1) = (Ico p q).filter (fun j => j ≤ i) := by
    obtain ⟨_,hi'⟩ := mem_Ico.mp hi
    ext j; simp only [mem_Ico, mem_filter]; omega
  calc
    _ = ∑ j ∈ Ico p q, ∑ i ∈ Ico p q, if j ≤ i then abelWeight q ω i • Z j else 0 := by
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hp,hq⟩ := mem_Ico.mp hj
      rw [← sum_filter, Ico_filter_le, max_eq_right hp, ← sum_smul, sum_abelWeight hq]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [he i hi, smul_sum, sum_filter]

/-- 差分由递增控制函数的增量支配时，只需两个端点。 -/
theorem abelMass_le_control (hpq : p < q) {F : ℤ → ℝ}
    (h : ∀ i ∈ Ico p (q-1), |ω (i+1) - ω i| ≤ F (i+1) - F i) :
    abelMass p q ω ≤ |ω (q-1)| + (F (q-1) - F p) := by
  rw [abelMass_eq hpq]
  apply add_le_add le_rfl
  refine (sum_le_sum h).trans_eq ?_
  rw [← neg_sub (F p), ← sum_Ico_diff F (by omega), ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => (neg_sub _ _).symm

theorem sliceNorm_abel {Z : ℤ → Slice} {L d C : ℝ} {k : ℕ} {r : ℝ≥0∞}
    (hr : 1 ≤ r) (hC : 0 ≤ C) (ω : ℤ → ℝ)
    (hZ : ∀ j ∈ Ico p q, SmoothSlice (Z j))
    (hb : ∀ i ∈ Ico p q, sliceNorm L d k r (∑ j ∈ Ico p (i+1), Z j) ≤
      ENNReal.ofReal C) :
    sliceNorm L d k r (∑ j ∈ Ico p q, ω j • Z j) ≤
      ENNReal.ofReal (abelMass p q ω * C) := by
  have hs (i : ℤ) (hi : i ∈ Ico p q) : SmoothSlice (∑ j ∈ Ico p (i+1), Z j) := by
    have hi' := (mem_Ico.mp hi).2
    exact smoothSlice_sum _ fun j hj => hZ j (Ico_subset_Ico le_rfl (by omega) hj)
  rw [abel_sum, abelMass, sum_mul]
  refine sliceNorm_sum_of_bounds L d k hr
    (fun i hi => (hs i hi).smul (abelWeight q ω i)) (fun _ _ => mul_nonneg (abs_nonneg _) hC)
    (fun i hi => ?_)
  rw [sliceNorm_smul _ _ _ _ (hs i hi), ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_right (hb i hi) _

end CriticalNS.Damped
