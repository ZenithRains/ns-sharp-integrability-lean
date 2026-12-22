module

public import CriticalNS.Foundation.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 闭区间能量的线性延拓

两侧都取斜率大小 L。若要求在 [-1,T+1] 以外为零，取原 Lipschitz
常数与两个端点值中的最大值即已足够。端点允许有单零点。
-/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter
open scoped Topology NNReal

variable {T t : ℝ} {E : ℝ → ℝ} {K L : ℝ≥0}

/-- 投影到原区间后按离开区间的距离线性下降，降到零便保持为零。 -/
def joinedEnergy (hT : 0 ≤ T) (L : ℝ≥0) (E : ℝ → ℝ) (t : ℝ) :=
  let s : ℝ := projIcc 0 T hT t
  max 0 (E s - L * |t-s|)

def joinSlope (T : ℝ) (K : ℝ≥0) (E : ℝ → ℝ) := max K (max (E 0) (E T)).toNNReal

theorem joinedEnergy_nonneg (hT : 0 ≤ T) (L : ℝ≥0) (E : ℝ → ℝ) (t : ℝ) :
    0 ≤ joinedEnergy hT L E t := le_max_left _ _

theorem joinedEnergy_eq (hT : 0 ≤ T) (L : ℝ≥0) (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) :
    EqOn (joinedEnergy hT L E) E (Icc 0 T) := by
  intro t ht
  simp only [joinedEnergy,projIcc_of_mem hT ht,sub_self,abs_zero,mul_zero,sub_zero,
    max_eq_right (hE t ht)]

theorem joinedEnergy_left (hT : 0 ≤ T) (L : ℝ≥0) (E : ℝ → ℝ) (ht : t ≤ 0) :
    joinedEnergy hT L E t = max 0 (E 0 + L*t) := by
  simp only [joinedEnergy,projIcc_of_le_left hT ht,sub_zero,abs_of_nonpos ht,mul_neg,sub_neg_eq_add]

theorem joinedEnergy_right (hT : 0 ≤ T) (L : ℝ≥0) (E : ℝ → ℝ) (ht : T ≤ t) :
    joinedEnergy hT L E t = max 0 (E T - L*(t-T)) := by
  simp only [joinedEnergy,projIcc_of_right_le hT ht,abs_of_nonneg (sub_nonneg.mpr ht)]

/-- 直线投影将位移无损分成区间内的位移和两端的法向位移。 -/
theorem split_clamped_distance (hT : 0 ≤ T) (x y : ℝ) :
    let p := fun t : ℝ => (projIcc 0 T hT t : ℝ)
    dist (p x) (p y) + dist (x-p x) (y-p y) = dist x y := by
  intro p
  have he (s t : ℝ) (hst : s ≤ t) :
      dist (p s) (p t) + dist (s-p s) (t-p t) = dist s t := by
    have hp : p s ≤ p t := monotone_projIcc hT hst
    have h₁ : dist (p s) (p t) ≤ dist s t := by
      simpa only [NNReal.coe_one,one_mul,Subtype.dist_eq,p] using (LipschitzWith.projIcc hT).dist_le_mul s t
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hp),Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr hst)] at h₁
    simp only [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hp),
      abs_of_nonpos (show s-p s - (t-p t) ≤ 0 by linarith),abs_of_nonpos (sub_nonpos.mpr hst)]
    ring
  rcases le_total x y with h | h
  · exact he x y h
  rw [dist_comm (p x),dist_comm (x-p x),dist_comm x]
  exact he y x h

theorem joinedEnergy_lipschitz (hT : 0 ≤ T) (hK : LipschitzOnWith K E (Icc 0 T))
    (hKL : K ≤ L) : LipschitzWith L (joinedEnergy hT L E) := by
  let p := fun t : ℝ => (projIcc 0 T hT t : ℝ)
  have hi (t : ℝ) : p t ∈ Icc 0 T := (projIcc 0 T hT t).property
  have hs : LipschitzWith L (fun t : ℝ => E (p t) - L * |t-p t|) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (dist_sub_sub_le _ _ _ _).trans ?_
    have h₁ := (hK.dist_le_mul _ (hi x) _ (hi y)).trans
      (mul_le_mul_of_nonneg_right (show (K:ℝ) ≤ L from hKL) (dist_nonneg))
    have h₂ : dist ((L:ℝ) * |x-p x|) ((L:ℝ) * |y-p y|) ≤ L * dist (x-p x) (y-p y) := by
      rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg L.coe_nonneg,Real.dist_eq]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) L.coe_nonneg
    exact (add_le_add h₁ h₂).trans_eq (by rw [← mul_add,show dist (p x) (p y) +
      dist (x-p x) (y-p y) = dist x y from split_clamped_distance hT x y])
  exact ((LipschitzWith.const (0:ℝ)).max hs).weaken (max_le (show 0 ≤ L from bot_le) le_rfl)

theorem joinSlope_left (T : ℝ) (K : ℝ≥0) (E : ℝ → ℝ) : E 0 ≤ (joinSlope T K E : ℝ) := by
  simp only [joinSlope,NNReal.coe_max]
  exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem joinSlope_right (T : ℝ) (K : ℝ≥0) (E : ℝ → ℝ) : E T ≤ (joinSlope T K E : ℝ) := by
  simp only [joinSlope,NNReal.coe_max]
  exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem joinedEnergy_support (hT : 0 ≤ T) (h₀ : E 0 ≤ L) (h₁ : E T ≤ L) :
    Function.support (joinedEnergy hT L E) ⊆ Ioo (-1) (T+1) := by
  intro t ht
  constructor
  · by_contra! hh
    refine ht ?_
    rw [joinedEnergy_left hT L E (by linarith),max_eq_left]
    linarith [mul_le_mul_of_nonneg_left hh L.coe_nonneg]
  by_contra! hh
  refine ht ?_
  rw [joinedEnergy_right hT L E (by linarith),max_eq_left]
  linarith [mul_le_mul_of_nonneg_left (show 1 ≤ t-T by linarith) L.coe_nonneg]

theorem joinedEnergy_lipEnergy (hT : 0 ≤ T) (hK : LipschitzOnWith K E (Icc 0 T)) :
    LipEnergy (joinedEnergy hT (joinSlope T K E) E) :=
  ⟨joinedEnergy_nonneg _ _ _,HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((joinedEnergy_support hT (joinSlope_left T K E) (joinSlope_right T K E)).trans
      Ioo_subset_Icc_self),⟨_,joinedEnergy_lipschitz hT hK (le_max_left _ _)⟩⟩

/-- 从闭区间内侧到两个端点都能取到正的零能量宽度。 -/
def VanishesNearEndpoints (T : ℝ) (E : ℝ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc 0 T, t < ε ∨ T-ε < t → E t = 0

theorem vanishesNearEndpoints_of_support {F : ℝ → ℝ} (he : EqOn F E (Icc 0 T))
    (hs : tsupport F ⊆ Ioo 0 T) : VanishesNearEndpoints T E := by
  have h₀ : (0:ℝ) ∉ tsupport F := fun h => lt_irrefl _ (hs h).1
  have h₁ : T ∉ tsupport F := fun h => lt_irrefl _ (hs h).2
  obtain ⟨a,ha,hf⟩ := Metric.eventually_nhds_iff.mp (notMem_tsupport_iff_eventuallyEq.mp h₀)
  obtain ⟨b,hb,hg⟩ := Metric.eventually_nhds_iff.mp (notMem_tsupport_iff_eventuallyEq.mp h₁)
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro t ht h
  rw [← he ht]
  rcases h with hl | hr
  · exact hf (by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; exact hl.trans_le (min_le_left _ _))
  exact hg (by
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith [min_le_right a b])

theorem VanishesNearEndpoints.support (h : VanishesNearEndpoints T E)
    (hT : 0 ≤ T) (L : ℝ≥0) :
    tsupport (joinedEnergy hT L E) ⊆ Ioo 0 T := by
  obtain ⟨ε,hε,h⟩ := h
  have h₀ := h 0 (left_mem_Icc.mpr hT) (.inl hε)
  have h₁ := h T (right_mem_Icc.mpr hT) (.inr (sub_lt_self T hε))
  have hs : Function.support (joinedEnergy hT L E) ⊆ Icc ε (T-ε) := by
    intro t ht
    have hi : t ∈ Icc 0 T := by
      constructor
      · by_contra! hn
        refine ht ?_
        rw [joinedEnergy_left hT L E hn.le,h₀,zero_add,
          max_eq_left (mul_nonpos_of_nonneg_of_nonpos L.coe_nonneg hn.le)]
      by_contra! hn
      refine ht ?_
      rw [joinedEnergy_right hT L E hn.le,h₁,max_eq_left
        (sub_nonpos.mpr (mul_nonneg L.coe_nonneg (sub_nonneg.mpr hn.le)))]
    by_contra hn
    have he : t < ε ∨ T-ε < t := by
      by_cases hl : t < ε
      · exact .inl hl
      exact .inr (lt_of_not_ge (fun hr => hn ⟨le_of_not_gt hl,hr⟩))
    refine ht ?_
    simp only [joinedEnergy,projIcc_of_mem hT hi,h t hi he,sub_self,abs_zero,mul_zero,max_self]
  exact (closure_minimal hs isClosed_Icc).trans
    (fun t ht => ⟨hε.trans_le ht.1,ht.2.trans_lt (sub_lt_self T hε)⟩)

theorem joinedEnergy_support_iff (hT : 0 ≤ T) (L : ℝ≥0) (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) :
    tsupport (joinedEnergy hT L E) ⊆ Ioo 0 T ↔ VanishesNearEndpoints T E :=
  ⟨vanishesNearEndpoints_of_support (joinedEnergy_eq hT L hE),fun h => h.support hT L⟩

end CriticalNS
