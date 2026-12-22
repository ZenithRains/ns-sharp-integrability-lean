module

public import CriticalNS.Iteration.DampedCurlTime
public import CriticalNS.Iteration.BogovskiiRateZero
import Mathlib.Tactic.Positivity

/-!
# 正半径沿 Lipschitz 路径的空间光滑性

先用对数坐标把正半径写成光滑的全实线参数。只对这个参数和紧球
应用一次有限 Lipschitz 界，不要求半径本身有二阶时间导数。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open MeasureTheory Set Metric Filter Bogovskii
open scoped Topology NNReal ContDiff

variable {a b r : ℝ} {R : ℝ → ℝ} {K : ℝ≥0}

theorem radius_log_lipschitz (hR : ∀ s, 0 < R s)
    (h : LipschitzOnWith K R (Icc a b)) :
    ∃ C, LipschitzOnWith C (fun s => Real.log (R s)) (Icc a b) := by
  by_cases hab : a ≤ b
  · obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) h.continuousOn
    obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) h.continuousOn
    have hc : ContDiffOn ℝ 1 Real.log (Icc (R s) (R t)) :=
      Real.contDiffOn_log.mono fun _ hx => ne_of_gt ((hR s).trans_le hx.1)
    obtain ⟨C,hC⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
    exact ⟨C*K,hC.comp h (fun _ hx => ⟨hs hx,ht hx⟩)⟩
  rw [Icc_eq_empty_of_lt (lt_of_not_ge hab)]
  exact ⟨0,fun _ h => h.elim⟩

theorem TimeControl.of_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Vec → E} (hf : ContDiff ℝ ∞ (Function.uncurry F))
    (h : LipschitzOnWith K R (Icc a b))
    (hs : ∀ t ∈ Icc a b, tsupport (F (R t)) ⊆ closedBall 0 r) :
    TimeControl (Icc a b) (fun t => F (R t)) := by
  have hc := isCompact_Icc.image_of_continuousOn h.continuousOn
  obtain ⟨l,hl⟩ := hc.bddBelow
  obtain ⟨u,hu⟩ := hc.bddAbove
  let J := Icc l u ×ˢ closedBall (0:Vec) r
  have hj (t) (ht : t ∈ Icc a b) (x) (hx : x ∈ closedBall (0:Vec) r) : (R t,x) ∈ J :=
    ⟨⟨hl (mem_image_of_mem _ ht),hu (mem_image_of_mem _ ht)⟩,hx⟩
  have hJ : IsCompact J := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨L,hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp)
    ((convex_Icc _ _).prod (convex_closedBall _ _)) hJ
  obtain ⟨A,hA⟩ := hJ.exists_bound_of_continuousOn hf.continuous.continuousOn
  have he t ht x (hx : x ∉ closedBall (0:Vec) r) : F (R t) x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h' => hx (hs t ht h'))
  refine TimeControl.of_bounds (A := |A|) (C := (L:ℝ)*K) ?_ ?_
  · intro t ht x
    by_cases hx : x ∈ closedBall (0:Vec) r
    · exact (hA _ (hj t ht x hx)).trans (le_abs_self _)
    simp [he t ht x hx]
  intro s hs t ht x
  by_cases hx : x ∈ closedBall (0:Vec) r
  · have hw := hL.dist_le_mul _ (hj s hs x hx) _ (hj t ht x hx)
    rw [dist_prod_same_right,dist_eq_norm_sub] at hw
    rw [mul_assoc]
    exact hw.trans (mul_le_mul_of_nonneg_left (h.dist_le_mul s hs t ht) L.coe_nonneg)
  simp only [he s hs x hx,he t ht x hx,sub_zero,norm_zero]
  positivity

theorem smooth_path_dirs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Vec → E} (hf : ContDiff ℝ ∞ (Function.uncurry F)) (l : List Vec) :
    ContDiff ℝ ∞ (Function.uncurry fun r => dirs l (F r)) := by
  induction l with
  | nil => exact hf
  | cons v l ih =>
    have h : ContDiff ℝ ∞ (Function.uncurry fun p : ℝ × Vec => dirs l (F p.1)) :=
      ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact (h.fderiv contDiff_snd (by simp)).clm_apply (contDiff_const (c := v))

theorem density_derivatives_control (hR : ∀ s, 0 < R s)
    (h : LipschitzOnWith K R (Icc a b)) (hs : ∀ t ∈ Icc a b, R t/16 ≤ r) (l : List Vec) :
    TimeControl (Icc a b) (fun t => dirs l (density (hR t))) := by
  obtain ⟨C,hC⟩ := radius_log_lipschitz hR h
  let F (s : ℝ) := density (Real.exp_pos s)
  have hf : ContDiff ℝ ∞ (Function.uncurry F) :=
    density_path_smooth Real.exp_pos Real.contDiff_exp
  have he (s) : F (Real.log (R s)) = density (hR s) := by
    unfold F
    congr
    exact Real.exp_log (hR s)
  refine (TimeControl.of_path (r := r) (smooth_path_dirs hf l) hC ?_).congr ?_
  · intro t ht
    rw [he]
    exact (tsupport_dirs _ _).trans ((density_tsupport _).subset.trans
      (closedBall_subset_closedBall (hs t ht)))
  intro t _ x
  rw [he]

theorem density_time_control (hR : ∀ s, 0 < R s)
    (h : LipschitzOnWith K R (Icc a b)) (hs : ∀ t ∈ Icc a b, R t/16 ≤ r) :
    TimeControl (Icc a b) (fun t => density (hR t)) :=
  density_derivatives_control hR h hs []

end CriticalNS.Damped
