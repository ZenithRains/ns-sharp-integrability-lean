module

public import CriticalNS.Scales.Grid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 整数格上的二进区间

索引 (h,m) 表示从起点 o 平移 m 个长度 2^h 的块。起点可为负。
这些区间同时用于脉冲编号和四个采样轴，每个格子至多属于一个同级块。
-/

@[expose] public section
namespace CriticalNS.DyadicIntervals

open Finset

abbrev Index := ℕ × ℕ

def indices (n : ℕ) : Finset Index :=
  ((range (n+1)) ×ˢ range (2^n)).filter fun z => z.2 < 2^(n-z.1)

@[simp] theorem mem_indices {n : ℕ} {z : Index} :
    z ∈ indices n ↔ z.1 ≤ n ∧ z.2 < 2^(n-z.1) := by
  simp only [indices, mem_filter, mem_product, mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
    ⟨⟨h.1, h.2.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩, h.2⟩⟩

def start (o : ℤ) (h m : ℕ) : ℤ := o + m * 2^h

def block (o : ℤ) (z : Index) : Finset ℤ :=
  Ico (start o z.1 z.2) (start o z.1 (z.2+1))

theorem start_succ (o : ℤ) (h m : ℕ) : start o h (m+1) = start o h m + 2^h := by
  simp only [start, Nat.cast_add, Nat.cast_one]
  ring

theorem start_strictMono (o : ℤ) (h : ℕ) : StrictMono (start o h) :=
  strictMono_nat_of_lt_succ fun m => by rw [start_succ]; exact lt_add_of_pos_right _ (by positivity)

theorem block_nonempty (o : ℤ) (z : Index) : (block o z).Nonempty :=
  ⟨_, mem_Ico.mpr ⟨le_rfl, start_strictMono o z.1 (Nat.lt_succ_self _)⟩⟩

theorem block_last (o : ℤ) (z : Index) (j : ℤ) (hj : j ∈ block o z) :
    start o z.1 (z.2+1) - 1 ∈ block o z ∧ j ≤ start o z.1 (z.2+1) - 1 := by
  rw [block, mem_Ico] at hj ⊢
  omega

theorem block_subset {n : ℕ} (o : ℤ) {z : Index} (hz : z ∈ indices n) :
    block o z ⊆ Ico o (o + 2^n) := by
  obtain ⟨h₁,h₂⟩ := mem_indices.mp hz
  refine Ico_subset_Ico (le_add_of_nonneg_right (by positivity)) ?_
  unfold start
  apply add_le_add_right
  have h : (z.2+1 : ℕ) * 2^z.1 ≤ 2^n := by
    rw [← Nat.sub_add_cancel h₁, pow_add]
    exact Nat.mul_le_mul_right _ h₂
  exact_mod_cast h

theorem eq_of_mem_block {o j : ℤ} {z z' : Index} (hj : j ∈ block o z)
    (hj' : j ∈ block o z') (he : z.1 = z'.1) : z = z' := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hj
  obtain ⟨hc,hd⟩ := mem_Ico.mp hj'
  rw [← he] at hc hd
  have h₁ := (start_strictMono o z.1).lt_iff_lt.mp (ha.trans_lt hd)
  have h₂ := (start_strictMono o z.1).lt_iff_lt.mp (hc.trans_lt hb)
  exact Prod.ext he (by omega)

/-- 一个格子所在的块由高度唯一确定，不需要按全格数估算。 -/
theorem card_containing_le (o j : ℤ) (n : ℕ) :
    ((indices n).filter (fun z => j ∈ block o z)).card ≤ n+1 := by
  refine (card_le_card_of_injOn (t := range (n+1)) Prod.fst ?_ ?_).trans_eq (card_range _)
  · intro z hz
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_indices.mp (mem_filter.mp hz).1).1)
  · intro z hz z' hz' h
    exact eq_of_mem_block (mem_filter.mp hz).2 (mem_filter.mp hz').2 h

structure Covers (o : ℤ) (S : Finset Index) (I : Finset ℤ) : Prop where
  union_eq : S.biUnion (block o) = I
  disjoint : (↑S : Set Index).PairwiseDisjoint (block o)

variable {o p q r : ℤ} {S U : Finset Index} {I : Finset ℤ}

theorem Covers.subset (h : Covers o S I) {z : Index} (hz : z ∈ S) :
    block o z ⊆ I := h.union_eq ▸ subset_biUnion_of_mem (block o) hz

theorem Covers.sum_eq {E : Type*} [AddCommMonoid E] (h : Covers o S I) (f : ℤ → E) :
    ∑ j ∈ I, f j = ∑ z ∈ S, ∑ j ∈ block o z, f j := by
  rw [← h.union_eq, sum_biUnion h.disjoint]

theorem Covers.union (hs : Covers o S (Ico p r)) (hu : Covers o U (Ico r q))
    (hp : p ≤ r) (hq : r ≤ q) : Covers o (S ∪ U) (Ico p q) := by
  constructor
  · rw [union_biUnion, hs.union_eq, hu.union_eq, Ico_union_Ico_eq_Ico hp hq]
  · rw [coe_union]
    exact hs.disjoint.union hu.disjoint fun _ hz _ hz' _ =>
      (Ico_disjoint_Ico_consecutive p r q).mono (hs.subset hz) (hu.subset hz')


/-- 碰到父块左右端点时分别节省一份高度损失。 -/
def budget (h : ℕ) (a b p q : ℤ) : ℕ :=
  1 + (if a < p then h else 0) + (if q < b then h else 0)

theorem budget_le (h : ℕ) (a b p q : ℤ) : budget h a b p q ≤ 2*h+1 := by
  unfold budget
  split_ifs <;> omega

private theorem budget_left (h : ℕ) (a m b p q : ℤ) (hm : m ≤ b) :
    budget h a m p q ≤ budget (h+1) a b p q := by
  unfold budget
  split_ifs <;> omega

private theorem budget_right (h : ℕ) (a m b p q : ℤ) (hm : a ≤ m) :
    budget h m b p q ≤ budget (h+1) a b p q := by
  unfold budget
  split_ifs <;> omega

private theorem budget_both (h : ℕ) (a m b p q : ℤ)
    (hn : a < p ∨ q < b) :
    budget h a m p m + budget h m b m q ≤ budget (h+1) a b p q := by
  simp only [budget, lt_self_iff_false, ite_false]
  split_ifs <;> omega

private theorem cover_full {n h m : ℕ} (o : ℤ) (hz : (h,m) ∈ indices n) :
    ∃ S ⊆ indices n, Covers o S (Ico (start o h m) (start o h (m+1))) ∧
      S.card ≤ budget h (start o h m) (start o h (m+1)) (start o h m) (start o h (m+1)) := by
  refine ⟨{(h,m)}, singleton_subset_iff.mpr hz, ⟨singleton_biUnion, ?_⟩, ?_⟩
  · rw [coe_singleton]
    exact Set.pairwiseDisjoint_singleton _ _
  · simp [budget]

private theorem cover_subinterval {n h m : ℕ} {o p q : ℤ}
    (hz : (h,m) ∈ indices n) (hp : start o h m ≤ p) (hq : q ≤ start o h (m+1)) :
    ∃ S ⊆ indices n, Covers o S (Ico p q) ∧
      S.card ≤ budget h (start o h m) (start o h (m+1)) p q := by
  induction h generalizing m p q with
  | zero =>
    rw [start_succ, pow_zero] at hq
    rcases le_or_gt q p with he | he
    · refine ⟨∅, empty_subset _, ⟨?_, ?_⟩, by simp⟩
      · simp [Ico_eq_empty_of_le he]
      · simp
    · have he₁ : p = start o 0 m := by omega
      have he₂ : q = start o 0 (m+1) := by rw [start_succ, pow_zero]; omega
      rw [he₁, he₂]
      exact cover_full o hz
  | succ h ih =>
    by_cases he : p = start o (h+1) m ∧ q = start o (h+1) (m+1)
    · rw [he.1, he.2]
      exact cover_full o hz
    have hn : start o (h+1) m < p ∨ q < start o (h+1) (m+1) := by omega
    have hl : start o (h+1) m = start o h (2*m) := by
      simp only [start, pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring
    have hr : start o (h+1) (m+1) = start o h (2*m+1+1) := by
      simp only [start, pow_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
    rw [hl] at hp
    rw [hr] at hq
    rw [hl, hr] at hn ⊢
    obtain ⟨h₁,h₂⟩ := mem_indices.mp hz
    change h+1 ≤ n at h₁
    change m < 2^(n-(h+1)) at h₂
    have hpow : 2^(n-h) = 2^(n-(h+1))*2 := by
      rw [← pow_succ, show n-(h+1)+1 = n-h by omega]
    have hleft : (h,2*m) ∈ indices n :=
      mem_indices.mpr ⟨by dsimp; omega, by dsimp; omega⟩
    have hright : (h,2*m+1) ∈ indices n :=
      mem_indices.mpr ⟨by dsimp; omega, by dsimp; omega⟩
    have hm := start_strictMono o h
    rcases le_or_gt q (start o h (2*m+1)) with hq' | hq'
    · obtain ⟨S,hS,hs,hb⟩ := ih hleft hp hq'
      exact ⟨S,hS,hs,hb.trans (budget_left _ _ _ _ _ _ (hm.monotone (by omega)))⟩
    rcases le_or_gt (start o h (2*m+1)) p with hp' | hp'
    · obtain ⟨S,hS,hs,hb⟩ := ih hright hp' hq
      exact ⟨S,hS,hs,hb.trans (budget_right _ _ _ _ _ _ (hm.monotone (by omega)))⟩
    obtain ⟨S,hS,hs,hb⟩ := ih hleft hp le_rfl
    obtain ⟨U,hU,hu,hb'⟩ := ih hright le_rfl hq
    exact ⟨S ∪ U, union_subset hS hU, hs.union hu hp'.le hq'.le,
      (card_union_le S U).trans ((Nat.add_le_add hb hb').trans (budget_both _ _ _ _ _ _ hn))⟩

/-- 任意半开区间的互不相交二进覆盖。空区间允许交换端点。 -/
theorem cover {n : ℕ} (hp : o ≤ p) (hq : q ≤ o + 2^n) :
    ∃ S ⊆ indices n, Covers o S (Ico p q) ∧ S.card ≤ budget n o (o+2^n) p q := by
  have hz : (n,0) ∈ indices n := by simp
  have he : start o n 0 = o := by simp [start]
  have he' : start o n (0+1) = o + 2^n := by rw [start_succ, he]
  simpa only [he, he'] using cover_subinterval (o := o) hz (he.trans_le hp) (hq.trans_eq he'.symm)

theorem cover_card {n : ℕ} (hp : o ≤ p) (hq : q ≤ o + 2^n) :
    ∃ S ⊆ indices n, Covers o S (Ico p q) ∧ S.card ≤ 2*n+1 := by
  obtain ⟨S,hS,hc,hb⟩ := cover hp hq
  exact ⟨S,hS,hc,hb.trans (budget_le _ _ _ _ _)⟩

theorem cover_prefix {n : ℕ} (hq : q ≤ o + 2^n) :
    ∃ S ⊆ indices n, Covers o S (Ico o q) ∧ S.card ≤ n+1 := by
  obtain ⟨S,hS,hc,hb⟩ := cover le_rfl hq
  refine ⟨S,hS,hc,hb.trans ?_⟩
  unfold budget
  split_ifs <;> omega

theorem cover_suffix {n : ℕ} (hp : o ≤ p) :
    ∃ S ⊆ indices n, Covers o S (Ico p (o+2^n)) ∧ S.card ≤ n+1 := by
  obtain ⟨S,hS,hc,hb⟩ := cover (n := n) hp le_rfl
  refine ⟨S,hS,hc,hb.trans ?_⟩
  unfold budget
  split_ifs <;> omega

/-- 同一高度的矩形轴彼此不交。 -/
theorem disjoint_at_level (o : ℤ) (n h : ℕ) :
    (↑((indices n).filter (fun z => z.1 = h)) : Set Index).PairwiseDisjoint (block o) := by
  intro z hz z' hz' hne
  apply Finset.disjoint_left.mpr
  intro j hj hj'
  exact hne (eq_of_mem_block hj hj' ((mem_filter.mp hz).2.trans (mem_filter.mp hz').2.symm))

/-- 各索引块的列质量代价为高度数，与总格数无关。 -/
theorem sum_containing_le {n : ℕ} {F : Index → ℝ} {C : ℝ} (o j : ℤ)
    (hC : 0 ≤ C) (h : ∀ z ∈ indices n, j ∈ block o z → F z ≤ C)
    (hz : ∀ z ∈ indices n, j ∉ block o z → F z = 0) :
    ∑ z ∈ indices n, F z ≤ (n+1 : ℝ) * C := by
  let S := (indices n).filter (fun z => j ∈ block o z)
  have he : S ⊆ indices n := filter_subset _ _
  rw [← sum_subset he (fun z hzn hzs => hz z hzn
    (fun hj => hzs (mem_filter.mpr ⟨hzn,hj⟩)))]
  refine (sum_le_sum (fun z hz => h z (he hz) (mem_filter.mp hz).2)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_containing_le o j n) hC

end CriticalNS.DyadicIntervals
