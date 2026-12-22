module

public import CriticalNS.Vortex.CurveVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 按相交窗口为有限族轨道同时安放中心

逐个添加新轨道，只排除已安放且窗口相交的邻居。局部条件保留每个旧轨道的
速度与窗口长度，并给出仅依赖局部计数和长度上界的充分条件。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Rotations

open Metric Set
open scoped Classical

variable {ι κ : Type*}

/-- 窗口相交且编号不同的轨道。 -/
def neighbors (I : Finset ι) (T : ι → Set ℝ) (i : ι) : Finset ι :=
  I.filter fun k => k ≠ i ∧ (T i ∩ T k).Nonempty

theorem mem_neighbors {I : Finset ι} {T : ι → Set ℝ} {i k : ι} :
    k ∈ neighbors I T i ↔ k ∈ I ∧ k ≠ i ∧ (T i ∩ T k).Nonempty :=
  Finset.mem_filter

/-- P 是单个选择的条件，R 是相交窗口之间的对称条件。
若每个窗口可避开任意一部分已经选定的邻居，便能同时选定全族。 -/
theorem select_neighbors {V : Type*} [Nonempty V] (I : Finset ι) (T : ι → Set ℝ)
    (P : ι → V → Prop) (R : ι → V → ι → V → Prop)
    (hsymm : ∀ i v k w, R i v k w → R k w i v)
    (hstep : ∀ i ∈ I, ∀ A ⊆ neighbors I T i, ∀ f : ι → V, (∀ k ∈ A, P k (f k)) →
      ∃ v, P i v ∧ ∀ k ∈ A, R i v k (f k)) :
    ∃ f : ι → V, (∀ i ∈ I, P i (f i)) ∧
      ∀ i ∈ I, ∀ k ∈ I, i ≠ k → (T i ∩ T k).Nonempty → R i (f i) k (f k) := by
  suffices h : ∀ S ⊆ I, ∃ f : ι → V, (∀ i ∈ S, P i (f i)) ∧
      ∀ i ∈ S, ∀ k ∈ S, i ≠ k → (T i ∩ T k).Nonempty → R i (f i) k (f k) from
    h I (Finset.Subset.refl I)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => Classical.arbitrary V, by simp, by simp⟩
  | @insert i S hi ih =>
    intro hsub
    obtain ⟨hiI, hSI⟩ := Finset.insert_subset_iff.mp hsub
    obtain ⟨f, hf, hp⟩ := ih hSI
    have hA : neighbors S T i ⊆ neighbors I T i := Finset.filter_subset_filter _ hSI
    obtain ⟨v, hv, hpair⟩ := hstep i hiI _ hA f (fun k hk => hf k (mem_neighbors.mp hk).1)
    let f' := Function.update f i v
    have hfi : f' i = v := Function.update_self _ _ _
    have hfk (k : ι) (hk : k ∈ S) : f' k = f k :=
      Function.update_of_ne (fun he : k = i => hi (he ▸ hk)) _ _
    refine ⟨f', ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [hfi]
        exact hv
      · rw [hfk k hk]
        exact hf k hk
    · intro j hj k hk hjk ht
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · have hk' := (Finset.mem_insert.mp hk).resolve_left hjk.symm
        rw [hfi, hfk k hk']
        exact hpair k (mem_neighbors.mpr ⟨hk', hjk.symm, ht⟩)
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [hfk j hjs, hfi]
        exact hsymm _ _ _ _ (hpair j (mem_neighbors.mpr ⟨hjs, hjk, by rwa [inter_comm]⟩))
      · rw [hfk j hjs, hfk k hk]
        exact hp j hjs k hk hjk ht

/-- 单个待放轨道排除的体积比例上界。m 为相交的新邻居数。 -/
def placementCost (C m ℓ dnew dold : ℝ) (J : Finset κ) (a b Knew Kold : κ → ℝ) : ℝ :=
  (∑ j ∈ J, 81 * dold ^ 2 * ((Knew j + Kold j) * (b j - a j) + dold) / ℓ ^ 3) +
    (C + 384 * m) * dnew / ℓ

/-- H 控制相对路径长度，mNew、mOld 分别控制两类邻居数。 -/
def uniformCost (C mNew mOld H ℓ dnew dold : ℝ) : ℝ :=
  81 * mOld * dold ^ 2 * (H + dold) / ℓ ^ 3 + (C + 384 * mNew) * dnew / ℓ

theorem placementCost_mono {C m m' ℓ dnew dold : ℝ}
    (J : Finset κ) (a b Knew Kold : κ → ℝ) (hℓ : 0 ≤ ℓ) (hd : 0 ≤ dnew) (hm : m ≤ m') :
    placementCost C m ℓ dnew dold J a b Knew Kold ≤
      placementCost C m' ℓ dnew dold J a b Knew Kold := by
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by norm_num))) hd) hℓ)

theorem placementCost_le_uniform {C m mNew mOld H ℓ dnew dold : ℝ}
    {J : Finset κ} {a b Knew Kold : κ → ℝ} (hℓ : 0 ≤ ℓ) (hd : 0 ≤ dnew)
    (hH : 0 ≤ H + dold) (hnew : m ≤ mNew) (hold : (J.card : ℝ) ≤ mOld)
    (hlen : ∀ j ∈ J, (Knew j + Kold j) * (b j - a j) ≤ H) :
    placementCost C m ℓ dnew dold J a b Knew Kold ≤
      uniformCost C mNew mOld H ℓ dnew dold := by
  refine (placementCost_mono J a b Knew Kold hℓ hd hnew).trans ?_
  unfold placementCost uniformCost
  apply add_le_add _ le_rfl
  calc
    _ ≤ ∑ _j ∈ J, 81 * dold ^ 2 * (H + dold) / ℓ ^ 3 := by
      exact Finset.sum_le_sum fun j hj => div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (hlen j hj) le_rfl) (by positivity)) (by positivity)
    _ = (J.card : ℝ) * (81 * dold ^ 2 * (H + dold) / ℓ ^ 3) := by simp
    _ ≤ mOld * (81 * dold ^ 2 * (H + dold) / ℓ ^ 3) :=
      mul_le_mul_of_nonneg_right hold (by positivity)
    _ = _ := by ring

theorem OrbitApart.symm {D : ℝ} {P Q : ℝ → Torus} {T : Set ℝ} (h : OrbitApart D T P Q) :
    OrbitApart D T Q P := by
  intro t ht g k
  rw [flatDist_comm]
  exact h t ht k g

theorem StraightOn.translate {X : ℝ → Vec} {T U : Set ℝ} (h : StraightOn X T)
    (y : Vec) (hU : U ⊆ T) : StraightOn (fun t => X t + y) U := by
  obtain ⟨x, ξ, hx⟩ := h
  refine ⟨x + y, ξ, fun t ht => ?_⟩
  obtain ⟨s, hs⟩ := hx t (hU ht)
  exact ⟨s, by dsimp only; rw [hs, add_right_comm]⟩

/-- 所有时间窗上的分离条件，间距均为物理尺度。 -/
def FamilyApart (I : Finset ι) (J : ι → Finset κ) (T : ι → Set ℝ) (a b : ι → κ → ℝ)
    (Dnew Dold : ℝ) (P : ι → ℝ → Torus) (Y : κ → ℝ → Torus) : Prop :=
  (∀ i ∈ I, SelfApart Dnew (T i) (P i)) ∧
  (∀ i ∈ I, ∀ k ∈ I, i ≠ k → OrbitApart Dnew (T i ∩ T k) (P i) (P k)) ∧
  (∀ i ∈ I, ∀ j ∈ J i, OrbitApart Dold (Icc (a i j) (b i j)) (P i) (Y j))

/-- 新中心的漂移误差至多为 e。新旧之间扣除一次，新新之间扣除两次。 -/
theorem FamilyApart.after_drift {I : Finset ι} {J : ι → Finset κ} {T : ι → Set ℝ}
    {a b : ι → κ → ℝ} {Dnew Dold dnew dold e : ℝ}
    {P P' : ι → ℝ → Torus} {Y : κ → ℝ → Torus}
    (h : FamilyApart I J T a b Dnew Dold P Y)
    (hwin : ∀ i ∈ I, ∀ j ∈ J i, Icc (a i j) (b i j) ⊆ T i)
    (herr : ∀ i ∈ I, ∀ t ∈ T i, flatDist (P i t) (P' i t) ≤ e)
    (hnew : dnew + e + e ≤ Dnew) (hold : dold + e ≤ Dold) :
    FamilyApart I J T a b dnew dold P' Y := by
  refine ⟨fun i hi => (h.1 i hi).after_drift (herr i hi) hnew, ?_, ?_⟩
  · intro i hi k hk hik
    exact (h.2.1 i hi k hk hik).after_drift (fun t ht => herr i hi t ht.1)
      (fun t ht => herr k hk t ht.2) hnew
  · intro i hi j hj
    exact (h.2.2 i hi j hj).after_single_drift
      (fun t ht => herr i hi t (hwin i hi j hj ht)) hold

/-- 新轨道的位移一次选定，在整个窗口内使用。小量条件只含相交窗口的邻居。 -/
theorem exists_family_placement :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι κ : Type*} (I : Finset ι) (J : ι → Finset κ)
      (T : ι → Set ℝ) (X : ι → ℝ → Vec) (Y : κ → ℝ → Torus)
      (a b Knew Kold : ι → κ → ℝ) (l ℓ dnew dold : ℝ),
      0 < l → 0 < ℓ → l * ℓ < 1 / 2 → 0 < dnew → 0 < dold →
      (∀ i ∈ I, StraightOn (X i) (T i)) →
      (∀ i ∈ I, ∀ t ∈ T i, l * (‖X i t‖ + ℓ) ≤ 1 / 4) →
      (∀ i ∈ I, ∀ j ∈ J i, a i j ≤ b i j) →
      (∀ i ∈ I, ∀ j ∈ J i, 0 ≤ Knew i j + Kold i j) →
      (∀ i ∈ I, ∀ j ∈ J i, ∀ s ∈ Icc (a i j) (b i j), ∀ t ∈ Icc (a i j) (b i j),
        dist (X i s) (X i t) ≤ Knew i j * |s - t|) →
      (∀ i ∈ I, ∀ j ∈ J i, TorusLipschitzOn l (Kold i j) (Icc (a i j) (b i j)) (Y j)) →
      (∀ i ∈ I, placementCost C (neighbors I T i).card ℓ dnew dold
        (J i) (a i) (b i) (Knew i) (Kold i) < 1) →
      ∃ y : ι → Vec, (∀ i ∈ I, y i ∈ closedBall (0 : Vec) ℓ) ∧
        FamilyApart I J T a b (l * dnew) (l * dold)
          (fun i t => scaledWrap l (X i t + y i)) Y := by
  obtain ⟨C, hC, chooseOne⟩ := exists_torus_placement
  refine ⟨C, hC, ?_⟩
  intro ι κ I J T X Y a b Knew Kold l ℓ dnew dold hl hℓ hsmall hnew hold
    hline hpos hab hK hX hY hcost
  let path (i : ι) (v : Vec) := fun t => scaledWrap l (X i t + v)
  let P (i : ι) (v : Vec) := v ∈ closedBall (0 : Vec) ℓ ∧
    SelfApart (l * dnew) (T i) (path i v) ∧
    ∀ j ∈ J i, OrbitApart (l * dold) (Icc (a i j) (b i j)) (path i v) (Y j)
  let R (i : ι) (v : Vec) (k : ι) (w : Vec) :=
    OrbitApart (l * dnew) (T i ∩ T k) (path i v) (path k w)
  have hsymm (i : ι) (v : Vec) (k : ι) (w : Vec) (h : R i v k w) : R k w i v := by
    unfold R at h ⊢
    rw [inter_comm]
    exact h.symm
  have hstep (i : ι) (hi : i ∈ I) (A : Finset ι) (hA : A ⊆ neighbors I T i)
      (f : ι → Vec) (hf : ∀ k ∈ A, P k (f k)) : ∃ v, P i v ∧ ∀ k ∈ A, R i v k (f k) := by
    have hkI (k : ι) (hk : k ∈ A) := (mem_neighbors.mp (hA hk)).1
    let Z := fun k t => X k t + f k
    have hZ (k : ι) (hk : k ∈ A) : StraightOn (Z k) (T i ∩ T k) :=
      (hline k (hkI k hk)).translate (f k) inter_subset_right
    have hZpos (k : ι) (hk : k ∈ A) (t : ℝ) (ht : t ∈ T i ∩ T k) :
        l * ‖Z k t‖ ≤ 1 / 4 := by
      have hfk := (hf k hk).1
      rw [mem_closedBall, dist_zero_right] at hfk
      exact (mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add le_rfl hfk)) hl.le).trans
          (hpos k (hkI k hk) t ht.2)
    have hcostA : placementCost C A.card ℓ dnew dold (J i) (a i) (b i) (Knew i) (Kold i) < 1 :=
      lt_of_le_of_lt (placementCost_mono _ _ _ _ _ hℓ.le hnew.le
        (Nat.cast_le.mpr (Finset.card_le_card hA))) (hcost i hi)
    obtain ⟨v, hv, hself, hother, hprev⟩ :=
      chooseOne A (J i) (T i) T (X i) Z Y (a i) (b i) (Knew i) (Kold i) l ℓ dnew dold
        hl hℓ hsmall hnew hold (hline i hi) hZ (hpos i hi) hZpos
        (hab i hi) (hK i hi) (hX i hi) (hY i hi) hcostA
    exact ⟨v, ⟨hv, hself, hprev⟩, hother⟩
  obtain ⟨y, hy, hpair⟩ := select_neighbors I T P R hsymm hstep
  refine ⟨y, fun i hi => (hy i hi).1, fun i hi => (hy i hi).2.1, ?_,
    fun i hi => (hy i hi).2.2⟩
  intro i hi k hk hik t ht
  exact hpair i hi k hk hik ⟨t, ht⟩ t ht


/-- 旧格长 τ₀ 不小于新格长 τ。与一个新窗口相交的旧格编号之差小于 3。 -/
theorem overlap_count {A : Finset ι} (cell : ι → ℤ) {p base τ τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hτ : τ ≤ τ₀) (M : ℕ)
    (hm : ∀ j : ℤ, (A.filter (fun i => cell i = j)).card ≤ M)
    (hwin : ∀ i ∈ A, ∃ t : ℝ, |t - p| ≤ 2 * τ / 3 ∧
      |t - (base + τ₀ * cell i)| ≤ 2 * τ₀ / 3) :
    A.card ≤ M * 3 := by
  have hb (j : ℤ) (hj : j ∈ A.image cell) :
      |base + τ₀ * j - p| ≤ 4 * τ₀ / 3 := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨t, ht, ht'⟩ := hwin i hi
    rw [abs_le] at ht ht' ⊢
    constructor <;> linarith
  refine (Finset.card_le_mul_card_image (f := cell) A M (fun j _ => hm j)).trans
    (Nat.mul_le_mul_left M ?_)
  by_cases h : (A.image cell).Nonempty
  · let m := (A.image cell).min' h
    have hmin := hb m (Finset.min'_mem _ h)
    have hc : A.image cell ⊆ Finset.Icc m (m + 2) := by
      intro j hj
      have hh : (j : ℝ) < (m : ℝ) + 3 := by
        apply (mul_lt_mul_iff_right₀ hτ₀).mp
        linarith [(abs_le.mp hmin).1, (abs_le.mp (hb j hj)).2]
      have hj' : j < m + 3 := by exact_mod_cast hh
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ j hj, by omega⟩
    exact (Finset.card_le_card hc).trans (by rw [Int.card_Icc]; omega)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- 每个新格最多两个轨道，与自身窗口相交的其他轨道最多五个。 -/
theorem neighbors_card_le_five {I : Finset ι} {T : ι → Set ℝ} (cell : ι → ℤ)
    {base τ : ℝ} (hτ : 0 < τ)
    (hm : ∀ j : ℤ, (I.filter (fun i => cell i = j)).card ≤ 2)
    (hwin : ∀ i ∈ I, ∀ t ∈ T i, |t - (base + τ * cell i)| ≤ 2 * τ / 3)
    {i : ι} (hi : i ∈ I) : (neighbors I T i).card ≤ 5 := by
  let A := insert i (neighbors I T i)
  have hsub : A ⊆ I := Finset.insert_subset_iff.mpr ⟨hi, Finset.filter_subset _ _⟩
  have hcount : A.card ≤ 2 * 3 := by
    apply overlap_count (p := base + τ * cell i) (base := base) cell hτ le_rfl 2
    · intro j
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hm j)
    · intro k hk
      rcases Finset.mem_insert.mp hk with hki | hk'
      · subst k
        exact ⟨base + τ * cell i, by simp; positivity, by simp; positivity⟩
      · obtain ⟨hkI, _, t, ht, ht'⟩ := mem_neighbors.mp hk'
        exact ⟨t, hwin i hi t ht, hwin k hkI t ht'⟩
  have hnot : i ∉ neighbors I T i := fun h => (mem_neighbors.mp h).2.1 rfl
  unfold A at hcount
  rw [Finset.card_insert_of_notMem hnot] at hcount
  omega

/-- 将每个旧层的三个相交时间格合并。每个格最多两个完整轨道。 -/
theorem prior_neighbors_card_le {J : Finset κ} {n : ℕ} (layer : κ → ℕ) (cell : κ → ℤ)
    (base τ₀ : ℕ → ℝ) {p τ : ℝ} (hτ : 0 < τ) (hscale : ∀ k < n, τ ≤ τ₀ k)
    (hlayer : ∀ j ∈ J, layer j < n)
    (hm : ∀ k < n, ∀ q : ℤ,
      ((J.filter (fun j => layer j = k)).filter (fun j => cell j = q)).card ≤ 2)
    (hwin : ∀ j ∈ J, ∃ t : ℝ, |t - p| ≤ 2 * τ / 3 ∧
      |t - (base (layer j) + τ₀ (layer j) * cell j)| ≤ 2 * τ₀ (layer j) / 3) :
    J.card ≤ 6 * n := by
  have hmap : ∀ j ∈ J, layer j ∈ Finset.range n :=
    fun j hj => Finset.mem_range.mpr (hlayer j hj)
  rw [← Finset.card_range n]
  refine Finset.card_le_mul_card_image_of_maps_to hmap 6 ?_
  intro k hk
  have hk' := Finset.mem_range.mp hk
  apply overlap_count (p := p) (base := base k) cell (hτ.trans_le (hscale k hk'))
    (hscale k hk') 2 (hm k hk')
  intro j hj
  obtain ⟨hj', hjk⟩ := Finset.mem_filter.mp hj
  simpa only [hjk] using hwin j hj'


theorem overlap_length_le {a b p τ : ℝ} (hab : a ≤ b)
    (hwin : ∀ t ∈ Icc a b, |t - p| ≤ 2 * τ / 3) : b - a ≤ 4 * τ / 3 := by
  linarith [(abs_le.mp (hwin a (left_mem_Icc.mpr hab))).1,
    (abs_le.mp (hwin b (right_mem_Icc.mpr hab))).2]

/-- 若相对速度乘以新格长至多为 H，则每段相对路径长度至多为 4H/3。 -/
theorem placementCost_le_windows {C ℓ dnew dold H p τ : ℝ} {m n : ℕ}
    {J : Finset κ} {a b Knew Kold : κ → ℝ} (hℓ : 0 ≤ ℓ) (hnew : 0 ≤ dnew)
    (hold : 0 ≤ dold) (hH : 0 ≤ H) (hm : m ≤ 5) (hJ : J.card ≤ 6 * n)
    (hab : ∀ j ∈ J, a j ≤ b j)
    (hwin : ∀ j ∈ J, ∀ t ∈ Icc (a j) (b j), |t - p| ≤ 2 * τ / 3)
    (hK : ∀ j ∈ J, 0 ≤ Knew j + Kold j)
    (hspeed : ∀ j ∈ J, (Knew j + Kold j) * τ ≤ H) :
    placementCost C (m : ℝ) ℓ dnew dold J a b Knew Kold ≤
      uniformCost C 5 (6 * n) (4 * H / 3) ℓ dnew dold := by
  refine placementCost_le_uniform hℓ hnew (by positivity) (by exact_mod_cast hm)
    (by exact_mod_cast hJ) ?_
  intro j hj
  have hlen := overlap_length_le (hab j hj) (hwin j hj)
  exact (mul_le_mul_of_nonneg_left hlen (hK j hj)).trans (by linarith [hspeed j hj])

end CriticalNS.Rotations
