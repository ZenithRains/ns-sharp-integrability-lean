module

public import Hexagon.PlainAvoid
public import Hexagon.OldWindow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! 公开旧窗假设的接口。导数仅几乎处处受控，零延拓保持振幅的 Lipschitz 常数，环面距离只产生空间尺度因子。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Rotations Pulse Scale
open scoped Real Topology ENNReal

open scoped NNReal Classical


variable {a b l B C : ℝ} {K : ℝ≥0} {X : ℝ → Vec}

theorem closed_speed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : ℝ → E}
    (h : LipschitzOnWith K P (Icc a b)) (hd : ∀ᵐ r ∂volume.restrict (Icc a b), ‖deriv P r‖ ≤ C)
    (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) :
    dist (P s) (P t) ≤ C * |s-t| := by
  obtain ⟨p,hp,he⟩ := exists_dual_vector'' ℝ (P s-P t)
  have hac := ((p.lipschitzWith.comp_lipschitzOnWith h).mono
    (uIcc_subset_Icc ht hs)).absolutelyContinuousOnInterval
  have hnt : ∀ᵐ r ∂volume.restrict (Icc a b), r ∈ Ioo a b := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hpd : ∀ᵐ r ∂volume.restrict (Icc a b), ‖deriv (p ∘ P) r‖ ≤ C := by
    filter_upwards [h.ae_differentiableWithinAt_real measurableSet_Icc,hnt,hd] with r hr ht' hd'
    have hd₀ := (hr.differentiableAt (Icc_mem_nhds ht'.1 ht'.2)).hasDerivAt
    rw [(p.hasFDerivAt.comp_hasDerivAt r hd₀).deriv]
    exact (p.le_of_opNorm_le hp _).trans (by rw [one_mul]; exact hd')
  change p (P s - P t) = ‖P s-P t‖ at he
  rw [dist_eq_norm_sub,← he,map_sub]
  change (p ∘ P) s - (p ∘ P) t ≤ _
  rw [← hac.integral_deriv_eq_sub]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hpd] with r hr
  exact fun h => hr (uIcc_subset_Icc ht hs (uIoc_subset_uIcc h))

theorem closed_torus_speed (hl : 0 < l) (hb : 0 < B) (h : LipschitzOnWith K X (Icc a b))
    (hd : ∀ᵐ r ∂volume.restrict (Icc a b), ‖deriv X r‖ ≤ C * B^(3/2:ℝ)) :
    TorusLipschitzOn l (C/τ B) (Icc a b) (fun t => scaledWrap l (X t)) := by
  intro s hs t ht
  refine (flatDist_scaledWrap_le hl _ _).trans
    ((mul_le_mul_of_nonneg_left (closed_speed h hd s hs t ht) hl.le).trans_eq ?_)
  rw [τ_rpow hb,Real.rpow_neg hb.le,div_inv_eq_mul,mul_assoc l]

theorem lip_window_zero {E : Type*} [PseudoMetricSpace E] [Zero E] {P : ℝ → E}
    (hab : a ≤ b) (h : LipschitzOnWith K P (Icc a b)) (ha : P a = 0) (hb : P b = 0) :
    LipschitzWith K ((Icc a b).indicator P) := by
  classical
  have hclip (t : ℝ) : (Icc a b).indicator P t = P (clip a b t) := by
    by_cases ht : t ∈ Icc a b
    · rw [indicator_of_mem ht,clip_self ht]
    rw [indicator_of_notMem ht]
    rcases lt_or_ge t a with hl|hl
    · rw [clip,max_eq_right hl.le,min_eq_left hab,ha]
    · have hr : b < t := lt_of_not_ge fun h => ht ⟨hl,h⟩
      rw [clip,max_eq_left hl,min_eq_right hr.le,hb]
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro s t
  rw [hclip,hclip,Real.dist_eq]
  refine (h.dist_le_mul _ (clip_mem hab s) _ (clip_mem hab t)).trans ?_
  rw [Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (clip_lip _ _ _ _) K.coe_nonneg

theorem lip_full_of_window {E : Type*} [PseudoMetricSpace E] [Zero E] {P : ℝ → E}
    (hab : a ≤ b) (h : LipschitzOnWith K P (Icc a b))
    (hz : ∀ s, s ≤ a ∨ b ≤ s → P s = 0) : LipschitzWith K P := by
  have hh := lip_window_zero hab h (hz _ (Or.inl le_rfl)) (hz _ (Or.inr le_rfl))
  have he : (Icc a b).indicator P = P := by
    funext s
    by_cases hs : s ∈ Icc a b
    · exact indicator_of_mem hs _
    rw [indicator_of_notMem hs]
    exact (hz s (or_iff_not_imp_left.mpr fun h =>
      le_of_not_ge fun h' => hs ⟨(not_le.mp h).le,h'⟩)).symm
  rwa [he] at hh

end Hexagon.Positive.Plain
