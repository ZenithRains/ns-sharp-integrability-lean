module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CriticalNS.Correction.Preliminary

/-!
# 引理 3.2 的分组舍入

I 标记全部列，g : I → J 指定组，R 标记行。
只沿守恒方向移动到某个权重为零。组和为一自动控制权重的上界。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Rounding

open Finset
variable {I J R : Type*} [Fintype I] [DecidableEq J] [Fintype R]

def Prob (g : I → J) (p : I → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∀ j, ∑ i with g i = j, p i = 1

def active (p : I → ℝ) : Finset I := univ.filter fun i => 0 < p i ∧ p i < 1

def mass (c : I → R → ℝ) (s : Finset I) (r : R) : ℝ := ∑ i ∈ s, |c i r|

def protectedRows (c : I → R → ℝ) (Λ : ℝ) (s : Finset I) : Finset R :=
  univ.filter fun r => 2 * Λ < mass c s r

def value (c : I → R → ℝ) (p : I → ℝ) (r : R) : ℝ := ∑ i, p i * c i r

variable {g : I → J} {p : I → ℝ} {c : I → R → ℝ} {Λ : ℝ}

@[simp] theorem mem_active {i : I} : i ∈ active p ↔ 0 < p i ∧ p i < 1 := by
  simp [active]

theorem Prob.le_one (hp : Prob g p) (i : I) : p i ≤ 1 := by
  rw [← hp.2 (g i)]
  exact single_le_sum (f := p) (fun k _ => hp.1 k) (by simp)

theorem Prob.pair_le (hp : Prob g p) {i k : I} (h : g k = g i) (hne : k ≠ i) :
    p k + p i ≤ 1 := by
  classical
  let A := univ.filter fun a => g a = g i
  have hi : i ∈ A := by simp [A]
  have hk : k ∈ A.erase i := by simp [A, h, hne]
  calc
    _ ≤ (∑ a ∈ A.erase i, p a) + p i := by
      exact add_le_add_left (single_le_sum (f := p) (fun a _ => hp.1 a) hk) _
    _ = 1 := by rw [sum_erase_add _ _ hi]; exact hp.2 (g i)

theorem Prob.active_group_count (hp : Prob g p) :
    2 * ((active p).image g).card ≤ (active p).card := by
  calc
    _ = ∑ _j ∈ (active p).image g, 2 := by simp [mul_comm]
    _ ≤ ∑ j ∈ (active p).image g, ((active p).filter fun i => g i = j).card := by
      apply sum_le_sum
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      have hi' := mem_active.mp hi
      have he : ∃ k, g k = g i ∧ k ≠ i ∧ p k ≠ 0 := by
        by_contra! hn
        have ht := hp.2 (g i)
        rw [sum_eq_single_of_mem i (by simp)
          (fun k hk hki => hn k (mem_filter.mp hk).2 hki)] at ht
        exact hi'.2.ne ht
      obtain ⟨k, hk, hki, hpk⟩ := he
      have hka : k ∈ active p :=
        mem_active.mpr ⟨(hp.1 k).lt_of_ne hpk.symm, by linarith [hp.pair_le hk hki, hi'.1]⟩
      exact one_lt_card.mpr ⟨k, mem_filter.mpr ⟨hka, hk⟩, i, mem_filter.mpr ⟨hi, rfl⟩, hki⟩
    _ = _ := (card_eq_sum_card_image _ _).symm

omit [Fintype I] in
/-- 质量严格超过阈值的行少于活动列的一半。零阈值也允许。 -/
theorem protected_count (hΛ : 0 ≤ Λ) (hc : ∀ i, ∑ r, |c i r| ≤ Λ)
    (s : Finset I) : (protectedRows c Λ s).card = 0 ∨
      2 * (protectedRows c Λ s).card < s.card := by
  classical
  let T := protectedRows c Λ s
  by_cases ht : T.card = 0
  · exact Or.inl ht
  right
  have hlt : (2 * (T.card : ℝ)) * Λ < (s.card : ℝ) * Λ := by
    calc
      _ = ∑ _r ∈ T, 2 * Λ := by simp; ring
      _ < ∑ r ∈ T, mass c s r :=
        sum_lt_sum_of_nonempty (card_pos.mp (Nat.pos_of_ne_zero ht))
          (fun r hr => (mem_filter.mp hr).2)
      _ ≤ ∑ r, mass c s r :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun r _ _ => sum_nonneg
          (fun _ _ => abs_nonneg _))
      _ = ∑ i ∈ s, ∑ r, |c i r| := by unfold mass; rw [sum_comm]
      _ ≤ ∑ _i ∈ s, Λ := sum_le_sum (fun i _ => hc i)
      _ = _ := by simp
  have hcard := lt_of_mul_lt_mul_right hlt hΛ
  exact_mod_cast hcard

/-- 少于未知数个数的齐次线性方程有一组解含严格正坐标。 -/
theorem positive_kernel {K : Type*} [Fintype K]
    (A : K → I → ℝ) (h : Fintype.card K < Fintype.card I) :
    ∃ d : I → ℝ, (∃ i, 0 < d i) ∧ ∀ k, ∑ i, d i * A k i = 0 := by
  let F : (I → ℝ) →ₗ[ℝ] (K → ℝ) :=
    { toFun := fun x k => ∑ i, x i * A k i
      map_add' := by
        intro x y
        ext k
        simp [add_mul, sum_add_distrib]
      map_smul' := by
        intro a x
        ext k
        simp [mul_assoc, mul_sum] }
  have hn : ¬ Function.Injective F := by
    intro hinj
    have hf := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Module.finrank_pi] at hf
    exact h.not_ge hf
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x, y, he, hne⟩ := hn
  have aux (u v : I → ℝ) (huv : F u = F v) (k : K) :
      ∑ i, (u i - v i) * A k i = 0 := by
    simp_rw [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun huv k)
  rw [Function.ne_iff] at hne
  obtain ⟨i, hi⟩ := hne
  rcases hi.lt_or_gt with hi | hi
  · exact ⟨fun b => y b - x b, ⟨i, sub_pos.mpr hi⟩, aux y x he.symm⟩
  · exact ⟨fun b => x b - y b, ⟨i, sub_pos.mpr hi⟩, aux x y he⟩

omit [Fintype R] in
/-- 取全体列为未知数，对冻结列加零方程，避免扩展子空间上的方向。 -/
theorem direction (s : Finset I) (g : I → J) (c : I → R → ℝ) (T : Finset R)
    (h : (s.image g).card + T.card < s.card) :
    ∃ d : I → ℝ, (∃ i, 0 < d i) ∧ (∀ i ∉ s, d i = 0) ∧
      (∀ j, ∑ i with g i = j, d i = 0) ∧ ∀ r ∈ T, value c d r = 0 := by
  classical
  let K := (↥(sᶜ : Finset I)) ⊕ (↥(s.image g)) ⊕ (↥T)
  let A : K → I → ℝ := fun k i => match k with
    | .inl a => if i = a.val then 1 else 0
    | .inr (.inl j) => if g i = j.val then 1 else 0
    | .inr (.inr r) => c i r.val
  have hk : Fintype.card K < Fintype.card I := by
    have := card_le_univ s
    simp only [K, Fintype.card_sum, Fintype.card_coe, card_compl]
    omega
  obtain ⟨d, hd, hA⟩ := positive_kernel A hk
  have hz (i : I) (hi : i ∉ s) : d i = 0 := by
    simpa [A] using hA (.inl ⟨i, mem_compl.mpr hi⟩)
  refine ⟨d, hd, hz, ?_, fun r hr => hA (.inr (.inr ⟨r, hr⟩))⟩
  intro j
  by_cases hj : j ∈ s.image g
  · simpa [A, sum_filter] using hA (.inr (.inl ⟨j, hj⟩))
  · exact sum_eq_zero fun i hi => hz i fun hsi =>
      hj (mem_image.mpr ⟨i, hsi, (mem_filter.mp hi).2⟩)


omit [Fintype R] in
/-- 步长是正方向各坐标达到零所需步长的最小值。
组和及受保护行的值在这一步中保持。 -/
theorem move (hp : Prob g p) (c : I → R → ℝ) (T : Finset R)
    (h : ((active p).image g).card + T.card < (active p).card) :
    ∃ q : I → ℝ, Prob g q ∧ active q ⊂ active p ∧
      (∀ i ∉ active p, q i = p i) ∧ ∀ r ∈ T, value c q r = value c p r := by
  classical
  obtain ⟨d, ⟨i₀, hi₀⟩, hz, hg, ht⟩ := direction (active p) g c T h
  let S := univ.filter fun i => 0 < d i
  obtain ⟨j, hj, hmin⟩ := S.exists_min_image (fun i => p i / d i)
    ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi₀⟩⟩
  have hdj : 0 < d j := (mem_filter.mp hj).2
  have hja : j ∈ active p := by
    by_contra hh
    exact hdj.ne' (hz j hh)
  let a := p j / d j
  have ha : 0 ≤ a := div_nonneg (hp.1 j) hdj.le
  let q := fun i => p i - a * d i
  have hf (i : I) (hi : i ∉ active p) : q i = p i := by simp [q, hz i hi]
  have hsub : active q ⊆ active p := by
    intro i hi
    by_contra hn
    exact hn (mem_active.mpr (by rw [← hf i hn]; exact mem_active.mp hi))
  have hjq : q j = 0 := by
    dsimp [q, a]
    rw [div_mul_cancel₀ _ hdj.ne', sub_self]
  refine ⟨q, ⟨?_, ?_⟩, ⟨hsub, ?_⟩, hf, ?_⟩
  · intro i
    apply sub_nonneg.mpr
    by_cases hi : 0 < d i
    · exact (le_div_iff₀ hi).mp (hmin i (mem_filter.mpr ⟨mem_univ _, hi⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hi)).trans (hp.1 i)
  · intro b
    simp only [q, sum_sub_distrib, ← mul_sum, hg b, hp.2 b, mul_zero, sub_zero]
  · intro hh
    exact (mem_active.mp (hh hja)).1.ne' hjq
  · intro r hr
    have he := ht r hr
    unfold value at he ⊢
    simp only [q, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, he, mul_zero, sub_zero]

omit [Fintype R] in
/-- 一旦行的活动质量不超过阈值，余下任意冻结延拓都满足偏差界。 -/
theorem released {q : I → ℝ} (hp : Prob g p) (hq : Prob g q)
    (hf : ∀ i ∉ active p, q i = p i) (c : I → R → ℝ) (r : R) :
    |value c q r - value c p r| ≤ mass c (active p) r := by
  classical
  unfold value mass
  rw [← sum_sub_distrib]
  have he : (∑ i, (q i * c i r - p i * c i r)) =
      ∑ i ∈ active p, (q i * c i r - p i * c i r) := by
    symm
    exact sum_subset (subset_univ _) (fun i _ hi => by rw [hf i hi, sub_self])
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [hp.le_one i, hq.1 i], by linarith [hq.le_one i, hp.1 i]⟩)

/-- 归纳按活动列数进行。释放行只估计一次，界与移动次数无关。 -/
theorem round_weights {p : I → ℝ} (hp : Prob g p) (hΛ : 0 ≤ Λ)
    (hc : ∀ i, ∑ r, |c i r| ≤ Λ) :
    ∃ q : I → ℝ, Prob g q ∧ active q = ∅ ∧ (∀ i ∉ active p, q i = p i) ∧
      ∀ r, |value c q r - value c p r| ≤ 2 * Λ := by
  classical
  by_cases hs : active p = ∅
  · exact ⟨p, hp, hs, fun _ _ => rfl, fun r => by simp [hΛ]⟩
  let T := protectedRows c Λ (active p)
  have hdim : ((active p).image g).card + T.card < (active p).card :=
    CriticalNS.freeDirectionCount _ _ _ (card_pos.mpr (nonempty_iff_ne_empty.mpr hs))
      hp.active_group_count (protected_count hΛ hc _)
  obtain ⟨p', hp', hsub, hf, hT⟩ := move hp c T hdim
  obtain ⟨q, hq, hempty, hf', hbound⟩ := round_weights hp' hΛ hc
  have hfix (i : I) (hi : i ∉ active p) : q i = p i :=
    (hf' i (fun h => hi (hsub.1 h))).trans (hf i hi)
  refine ⟨q, hq, hempty, hfix, fun r => ?_⟩
  by_cases hr : r ∈ T
  · rw [← hT r hr]
    exact hbound r
  · apply (released hp hq hfix c r).trans
    exact le_of_not_gt fun h => hr (mem_filter.mpr ⟨mem_univ _, h⟩)
termination_by (active p).card
decreasing_by exact card_lt_card hsub


section
variable [Fintype J] {L : J → Type*} [∀ j, Fintype (L j)]

theorem group_sum (w : (Σ j, L j) → ℝ) (j : J) :
    (∑ i with i.fst = j, w i) = ∑ k, w ⟨j, k⟩ := by
  rw [sum_filter, Fintype.sum_sigma, sum_eq_single j]
  · simp
  · intro j' _ hne
    simp [hne]
  · simp

/-- 已冻结的组恰有一个单位权重。 -/
theorem choose_unit {w : (Σ j, L j) → ℝ} (hw : Prob Sigma.fst w) (hz : active w = ∅)
    (j : J) : ∃ k : L j, w ⟨j, k⟩ = 1 := by
  have he := hw.2 j
  rw [group_sum] at he
  obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero (he ▸ one_ne_zero : (∑ k, w ⟨j, k⟩) ≠ 0)
  refine ⟨k, (hw.le_one _).eq_of_not_lt ?_⟩
  intro h
  have hi := mem_active.mpr ⟨(hw.1 _).lt_of_ne hk.symm, h⟩
  simp [hz] at hi

/-- 公开引理 3.2。各组大小可不同，行集可空，列界允许为零。 -/
theorem grouped_rounding (c : ∀ j, L j → R → ℝ) (p : ∀ j, L j → ℝ)
    (hp : ∀ j l, 0 ≤ p j l) (hs : ∀ j, ∑ l, p j l = 1)
    (hΛ : 0 ≤ Λ) (hc : ∀ j l, ∑ r, |c j l r| ≤ Λ) :
    ∃ k : ∀ j, L j, ∀ r, |∑ j, (c j (k j) r - ∑ l, p j l * c j l r)| ≤ 2 * Λ := by
  classical
  let P : (Σ j, L j) → ℝ := fun i => p i.1 i.2
  let C : (Σ j, L j) → R → ℝ := fun i => c i.1 i.2
  have hP : Prob Sigma.fst P :=
    ⟨fun i => hp _ _, fun j => (group_sum P j).trans (hs j)⟩
  obtain ⟨w, hw, hz, _, h⟩ := round_weights hP hΛ (c := C) (fun i => hc _ _)
  choose k hk using choose_unit hw hz
  refine ⟨k, fun r => ?_⟩
  have hsum (j : J) : (∑ l, w ⟨j, l⟩ * c j l r) = c j (k j) r := by
    rw [sum_eq_single (k j)]
    · rw [hk j, one_mul]
    · intro l _ hl
      have hne : (⟨j, l⟩ : Σ j, L j) ≠ ⟨j, k j⟩ := by simpa
      have hm := hw.pair_le (i := ⟨j, k j⟩) (k := ⟨j, l⟩) rfl hne
      have hl0 : w ⟨j, l⟩ = 0 := by linarith [hw.1 ⟨j, l⟩, hk j]
      rw [hl0, zero_mul]
    · simp
  have hr := h r
  unfold value at hr
  rw [Fintype.sum_sigma, Fintype.sum_sigma] at hr
  rw [sum_sub_distrib]
  simpa only [C, P, hsum] using hr

end


/-- 非空组族中 Λ 的非负性由列界及概率归一化推出。 -/
theorem grouped_rounding_nonempty [Fintype J] [Nonempty J] {L : J → Type*}
    [∀ j, Fintype (L j)] (c : ∀ j, L j → R → ℝ) (p : ∀ j, L j → ℝ)
    (hp : ∀ j l, 0 ≤ p j l) (hs : ∀ j, ∑ l, p j l = 1)
    (hc : ∀ j l, ∑ r, |c j l r| ≤ Λ) :
    ∃ k : ∀ j, L j, ∀ r, |∑ j, (c j (k j) r - ∑ l, p j l * c j l r)| ≤ 2 * Λ := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨l, _, _⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ l, p j l ≠ 0 by rw [hs j]; norm_num)
  exact grouped_rounding c p hp hs ((sum_nonneg fun _ _ => abs_nonneg _).trans (hc j l)) hc

/-- 对有限多个中心化观测量一次选取，可为每一行指定不同的正尺度。 -/
theorem scaled_selection [Fintype J] {L : J → Type*} [∀ j, Fintype (L j)]
    (c : ∀ j, L j → R → ℝ) (p : ∀ j, L j → ℝ) (s : R → ℝ)
    (hp : ∀ j l, 0 ≤ p j l) (hs : ∀ j, ∑ l, p j l = 1)
    (h0 : ∀ j r, ∑ l, p j l * c j l r = 0) (hscale : ∀ r, 0 < s r)
    (hΛ : 0 ≤ Λ) (hc : ∀ j l, ∑ r, |c j l r| / s r ≤ Λ) :
    ∃ k : ∀ j, L j, ∀ r, |∑ j, c j (k j) r| ≤ 2 * Λ * s r := by
  obtain ⟨k, hk⟩ := grouped_rounding (fun j l r => c j l r / s r) p hp hs hΛ
    (fun j l => by simpa only [abs_div, abs_of_pos (hscale _)] using hc j l)
  refine ⟨k, fun r => ?_⟩
  have hr := hk r
  simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul, h0, zero_mul, sub_zero, abs_mul,
    abs_inv, abs_of_pos (hscale r)] at hr
  rw [← div_eq_mul_inv] at hr
  exact (div_le_iff₀ (hscale r)).mp hr


end CriticalNS.Rounding
