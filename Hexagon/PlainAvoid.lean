module

public import Hexagon.OrbitPlacement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 无等变条件时对全部障碍统一使用环面曲线管估计。不限制全局提升的位置和直线性。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open Set Rotations
open scoped Real Topology ENNReal

open Metric
open scoped NNReal Classical


variable {l ℓ r a b K H s t : ℝ} {X : ℝ → Vec} {Y : ℝ → Torus}

/-- 截取参数只用于延拓障碍曲线，不修改任何原轨道。 -/
def clip (a b t : ℝ) := min (max t a) b

theorem clip_mem (hab : a ≤ b) (t : ℝ) : clip a b t ∈ Icc a b :=
  ⟨le_min (le_max_right _ _) hab,min_le_right _ _⟩

theorem clip_self (ht : t ∈ Icc a b) : clip a b t = t := by
  rw [clip,max_eq_left ht.1,min_eq_left ht.2]

theorem clip_lip (a b s t : ℝ) : |clip a b s - clip a b t| ≤ |s-t| := by
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  exact max_le (abs_max_sub_max_le_abs _ _ _) (by simp)

theorem clip_torus (hab : a ≤ b) (h : TorusLipschitzOn l K (Icc a b) Y)
    (hl : 0 < l) (hK : 0 ≤ K) :
    TorusLipschitzOn l K univ (fun t => Y (clip a b t)) :=
  fun s _ t _ => (h _ (clip_mem hab s) _ (clip_mem hab t)).trans
    (mul_le_mul_of_nonneg_left (clip_lip _ _ _ _) (mul_nonneg hl.le hK))

def tube (l ℓ r a b : ℝ) (X : ℝ → Vec) (Y : ℝ → Torus) :=
  curveBad l ℓ r a b (fun t => Y t - scaledWrap l (X t))

def tubeCost (ℓ r H : ℝ) := 27/8 * r^2 * (H+r) / ℓ^3

theorem tubeCost_nonneg (hℓ : 0 < ℓ) (hr : 0 < r) (hH : 0 ≤ H) :
    0 ≤ tubeCost ℓ r H := by unfold tubeCost; positivity

theorem tube_bound {K₀ : ℝ} (hl : 0 < l) (hℓ : 0 < ℓ) (hsmall : l*ℓ < 1/2) (hr : 0 < r)
    (hab : a ≤ b) (hK : 0 ≤ K+K₀) (hH : (K+K₀)*(b-a) ≤ H)
    (hX : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (X s) (X t) ≤ K * |s-t|)
    (hY : TorusLipschitzOn l K₀ univ Y) :
    fraction ℓ (tube l ℓ r a b X Y) ≤ tubeCost ℓ r H := by
  have hrel : TorusLipschitzOn l (K+K₀) (Icc a b) (fun t => Y t - scaledWrap l (X t)) := by
    intro s hs t ht
    apply (flatDist_sub_le _ _ _ _).trans
    rw [mul_add,add_mul,add_comm (l*K*|s-t|)]
    exact add_le_add (hY s (mem_univ _) t (mem_univ _))
      (torusLipschitzOn_scaledWrap hl hX s hs t ht)
  apply (curveBad_fraction hl hℓ hsmall hr hK hab hrel).trans
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left hH r) (by positivity)) (by positivity)

theorem tube_avoid {v : Vec} (hv : v ∈ closedBall (0:Vec) ℓ)
    (h : v ∉ tube l ℓ r a b X Y) (t : ℝ) (ht : t ∈ Icc a b) :
    l*r ≤ flatDist (scaledWrap l (X t + v)) (Y t) := by
  rw [scaledWrap_add,← flatDist_sub _ _ (scaledWrap l (X t)),add_sub_cancel_left]
  exact le_of_not_gt (fun hh => h ⟨hv,t,ht,hh⟩)

theorem simultaneous {ι κ : Type*} {I : Finset ι} {J : ι → Finset κ}
    {a b : ι → ℝ} {X : ι → ℝ → Vec} {Y : κ → ℝ → Torus} {M H₀ : ℝ}
    (hl : 0 < l) (hℓ : 0 < ℓ) (hsmall : l*ℓ < 1/2) (hr : 0 < r)
    (hab : ∀ i ∈ I, a i ≤ b i)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hrel : ∀ i ∈ I, (K+K)*(b i-a i) ≤ H)
    (hrel₀ : ∀ i ∈ I, (K+M)*(b i-a i) ≤ H₀)
    (hX : ∀ i ∈ I, ∀ s ∈ Icc (a i) (b i), ∀ t ∈ Icc (a i) (b i),
      dist (X i s) (X i t) ≤ K * |s-t|)
    (hY : ∀ i ∈ I, ∀ j ∈ J i, TorusLipschitzOn l M univ (Y j))
    (hcost : ∀ i ∈ I, ((neighbors I (fun i => Icc (a i) (b i)) i).card:ℝ) * tubeCost ℓ r H +
      ((J i).card:ℝ) * tubeCost ℓ r H₀ < 1) :
    ∃ v : ι → Vec, (∀ i ∈ I, ‖v i‖ ≤ ℓ) ∧
      (∀ i ∈ I, ∀ k ∈ I, k ≠ i → ∀ t ∈ Icc (a i) (b i), t ∈ Icc (a k) (b k) →
        l*r ≤ flatDist (scaledWrap l (X i t + v i)) (scaledWrap l (X k t + v k))) ∧
      (∀ i ∈ I, ∀ j ∈ J i, ∀ t ∈ Icc (a i) (b i),
        l*r ≤ flatDist (scaledWrap l (X i t + v i)) (Y j t)) := by
  let T (i : ι) := Icc (a i) (b i)
  let P (i : ι) (v : Vec) := ‖v‖ ≤ ℓ ∧ ∀ j ∈ J i, ∀ t ∈ T i,
    l*r ≤ flatDist (scaledWrap l (X i t + v)) (Y j t)
  let R (i : ι) (v : Vec) (k : ι) (w : Vec) :=
    ∀ t ∈ T i, t ∈ T k → l*r ≤ flatDist (scaledWrap l (X i t + v)) (scaledWrap l (X k t + w))
  have hsym (i v k w) (h : R i v k w) : R k w i v :=
    fun t hk hi => (h t hi hk).trans_eq (flatDist_comm _ _)
  suffices hstep : ∀ i ∈ I, ∀ A ⊆ neighbors I T i, ∀ f : ι → Vec, (∀ k ∈ A, P k (f k)) →
      ∃ v, P i v ∧ ∀ k ∈ A, R i v k (f k) by
    obtain ⟨v,hv,hh⟩ := select_neighbors I T P R hsym hstep
    exact ⟨v,fun i hi => (hv i hi).1,
      fun i hi k hk hki t ht ht' => hh i hi k hk hki.symm ⟨t,ht,ht'⟩ t ht ht',
      fun i hi => (hv i hi).2⟩
  intro i hi A hA f _
  let U (k : ι) (t : ℝ) := scaledWrap l (X k (clip (a k) (b k) t) + f k)
  have hU (k : ι) (hk : k ∈ A) : TorusLipschitzOn l K univ (U k) := by
    have hk' := (mem_neighbors.mp (hA hk)).1
    apply clip_torus (Y := fun t => scaledWrap l (X k t + f k)) (hab k hk') _ hl hK
    apply torusLipschitzOn_scaledWrap hl
    exact fun s hs t ht => by simpa using hX k hk' s hs t ht
  let F := tube l ℓ r (a i) (b i) (X i)
  let S := ⋃ k ∈ A, F (U k)
  let D := ⋃ j ∈ J i, F (Y j)
  have hs : S ⊆ closedBall (0:Vec) ℓ := iUnion₂_subset fun _ _ _ h => h.1
  have hd : D ⊆ closedBall (0:Vec) ℓ := iUnion₂_subset fun _ _ _ h => h.1
  have h₁ : fraction ℓ S ≤ (A.card:ℝ) * tubeCost ℓ r H :=
    fraction_biUnion_le _ _ _ fun k hk =>
      tube_bound hl hℓ hsmall hr (hab i hi) (add_nonneg hK hK) (hrel i hi) (hX i hi) (hU k hk)
  have h₂ : fraction ℓ D ≤ ((J i).card:ℝ) * tubeCost ℓ r H₀ :=
    fraction_biUnion_le _ _ _ fun j hj =>
      tube_bound hl hℓ hsmall hr (hab i hi) (add_nonneg hK hM) (hrel₀ i hi) (hX i hi) (hY i hi j hj)
  have hb : fraction ℓ (S ∪ D) < 1 :=
    (fraction_union_le _ _ _).trans_lt ((add_le_add (h₁.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card hA)) (tubeCost_nonneg hℓ hr hH))) h₂).trans_lt
      (hcost i hi))
  obtain ⟨v,hv,hnot⟩ := exists_outside_of_fraction_lt_one hℓ (union_subset hs hd) hb
  have hs' : v ∉ S := fun h => hnot (Or.inl h)
  have hd' : v ∉ D := fun h => hnot (Or.inr h)
  refine ⟨v,⟨by simpa using hv,fun j hj =>
    tube_avoid (X := X i) (Y := Y j) (r := r) (l := l)
      (a := a i) (b := b i) hv (fun h => hd' (mem_iUnion₂.mpr ⟨j,hj,h⟩))⟩,?_⟩
  intro k hk t ht ht'
  have havoid : v ∉ F (U k) := fun h => hs' (mem_iUnion₂.mpr ⟨k,hk,h⟩)
  have hv' := tube_avoid hv havoid t ht
  simpa only [U,clip_self ht'] using hv'

end Hexagon.Positive.Plain
