module

public import CriticalNS.Vortex.BogovskiiParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 时间参数上的分段估计。远段 t/(1−t) 的积分精确保留 log(1/δ)−1+δ。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii

open Set Metric MeasureTheory
open scoped ContDiff Topology

variable {δ J H N : ℝ} {ρ f : Vec → ℝ} {A B : ℝ} {w : ℝ → ℝ}

/-- 分段时可以独立选择 δ。J 对应位移因子的导数，H 对应密度的导数。 -/
theorem split_log_bound {g : ℝ → ℝ}
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hg : IntervalIntegrable g volume 0 1)
    (hfar : ∀ t ∈ Icc 0 (1-δ), (1-t) * g t ≤ J + t*H)
    (hnear : ∀ t ∈ Icc (1-δ) 1, g t ≤ N) :
    (∫ t in (0:ℝ)..1, g t) ≤
      Real.log (1/δ) * J + (Real.log (1/δ) - 1 + δ) * H + δ * N := by
  have hlo : 0 ≤ 1-δ := sub_nonneg.mpr h₁
  have hhi : 1-δ ≤ 1 := sub_le_self _ hδ.le
  have ha : IntervalIntegrable g volume 0 (1-δ) := hg.mono_set (by
    rw [uIcc_of_le hlo,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hhi)
  have hb : IntervalIntegrable g volume (1-δ) 1 := hg.mono_set (by
    rw [uIcc_of_le hhi,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hlo le_rfl)
  have hpos (t : ℝ) (ht : t ∈ Icc 0 (1-δ)) : 0 < 1-t := by linarith [ht.2]
  have hi : IntervalIntegrable (fun t : ℝ => (1-t)⁻¹) volume 0 (1-δ) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlo]
    exact (continuousOn_const.sub continuousOn_id).inv₀ (fun t ht => (hpos t ht).ne')
  have hA : (∫ t in (0:ℝ)..1-δ, g t) ≤
      ∫ t in (0:ℝ)..1-δ, (1-t)⁻¹ * (J+H) - H := by
    refine intervalIntegral.integral_mono_on hlo ha
      ((hi.mul_const _).sub intervalIntegrable_const) ?_
    intro t ht
    rw [le_sub_iff_add_le,le_inv_mul_iff₀ (hpos t ht)]
    linarith [hfar t ht]
  have hB : (∫ t in (1-δ)..1, g t) ≤ ∫ _ in (1-δ)..1, N :=
    intervalIntegral.integral_mono_on hhi hb intervalIntegrable_const hnear
  have he : (∫ t in (0:ℝ)..1-δ, (1-t)⁻¹) = Real.log (1/δ) := by
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t⁻¹) 1,
      sub_sub_cancel,sub_zero,integral_inv_of_pos hδ zero_lt_one]
  rw [← intervalIntegral.integral_add_adjacent_intervals ha hb]
  refine (add_le_add hA hB).trans_eq ?_
  rw [intervalIntegral.integral_sub (hi.mul_const _) intervalIntegrable_const,
    intervalIntegral.integral_mul_const, he, intervalIntegral.integral_const,
    intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  ring

theorem intervalIntegrable_mass {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ → Vec → F} {C : Set Vec} (hG : Continuous G.uncurry)
    (hC : IsCompact C) (hs : ∀ t ∈ Ioc (0:ℝ) 1, Function.support (G t) ⊆ C) :
    IntervalIntegrable (fun t => mass (G t)) volume 0 1 := by
  have hi : Integrable G.uncurry ((volume.restrict (Ioc 0 1)).prod volume) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure Vec)),Measure.prod_restrict]
    refine IntegrableOn.of_inter_support (measurableSet_Ioc.prod .univ) ?_
    have hI : IsCompact (Icc (0:ℝ) 1) := isCompact_Icc
    refine (hG.continuousOn.integrableOn_compact (hI.prod hC)).mono_set ?_
    exact fun q hq => ⟨Ioc_subset_Icc_self hq.1.1,hs _ hq.1.1 hq.2⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hi.norm.integral_prod_left

/-- 单个输入导数的对数估计。两种权重 1 与 t 可共用，保留任意方向范数。 -/
theorem mass_weighted_dir_input (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A+B) (hw : Continuous w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (v : Vec) :
    mass (weighted w ρ (dir v f) id) ≤
      Real.log (1/δ) * (mass ρ * ‖v‖ * mass f) +
      (Real.log (1/δ) - 1 + δ) * ((A+B) * mass (dir v ρ) * mass f) +
      δ * (mass ρ * mass (dir v f) * (A+B)) := by
  let G := fun t => w t • slab ρ (dir v f) id t
  have hs := (tsupport_dir v f).trans hsf
  have hc : Continuous G.uncurry :=
    (hw.comp continuous_fst).smul
      ((contDiff_slab hρ (contDiff_dir v hf) hsρ hs contDiff_id).continuous.comp continuous_swap)
  have hρc : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsρ)
  have hfc : HasCompactSupport (dir v f) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hs)
  have hS (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      Function.support (G t) ⊆ segJoin (tsupport ρ) (tsupport (dir v f)) := by
    intro x hx
    refine support_slab ρ (dir v f) id (Ioc_subset_Icc_self ht) ?_
    intro he
    exact hx (by simp only [G,Pi.smul_apply,he,smul_zero])
  have hC := isCompact_segJoin hρc hfc
  have hbound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      mass (G t) ≤ mass (slab ρ (dir v f) id t) := by
    unfold G
    rw [mass_smul]
    exact mul_le_of_le_one_left (mass_nonneg _) (hw₁ _ ht)
  refine (integral_norm_time zero_le_one hc hC hS).trans
    (split_log_bound hδ h₁ (intervalIntegrable_mass hc hC hS) ?_ ?_)
  · intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans (sub_le_self _ hδ.le)⟩
    refine (mul_le_mul_of_nonneg_left (hbound _ ht') (sub_nonneg.mpr ht'.2)).trans ?_
    exact (mass_slab_far hρ hf hsρ hsf hAB v ht').trans_eq (by ring)
  · intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨(sub_nonneg.mpr h₁).trans ht.1,ht.2⟩
    exact (hbound _ ht').trans (mass_slab_near hρ hf hsρ hsf hAB v t)

theorem integrable_weighted {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Vec → F} (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) :
    Integrable (weighted w ρ f K) := by
  have hρc : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsρ)
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsf)
  exact (contDiff_weighted hρ hf hsρ hsf hK hw).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_segJoin hρc hfc)
      (support_weighted w ρ f K))

theorem mass_dir_weighted_le (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hw : ContDiff ℝ ∞ w) (v : Vec) :
    mass (dir v (weighted w ρ f id)) ≤
      mass (weighted w ρ (dir v f) id) + mass (weighted w (dir v ρ) f id) := by
  have he : dir v (weighted w ρ f id) =
      weighted w ρ (dir v f) id + weighted w (dir v ρ) f id :=
    funext (dir_weighted hρ hf hsρ hsf contDiff_id hw v)
  rw [he]
  exact mass_add_le
    (integrable_weighted hρ (contDiff_dir v hf) hsρ
      ((tsupport_dir v f).trans hsf) contDiff_id hw)
    (integrable_weighted (contDiff_dir v hρ) hf ((tsupport_dir v ρ).trans hsρ)
      hsf contDiff_id hw)

theorem mass_dir_weighted_raw (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A+B) (hw : ContDiff ℝ ∞ w) (v : Vec) :
    mass (dir v (weighted w ρ f id)) ≤
      (∫ t in (0:ℝ)..1, ‖w t‖) * (A+B) *
        (mass ρ * mass (dir v f) + mass (dir v ρ) * mass f) := by
  refine (mass_dir_weighted_le hρ hf hsρ hsf hw v).trans ?_
  have h := integral_norm_weighted_id hρ (contDiff_dir v hf) hsρ
    ((tsupport_dir v f).trans hsf) hAB hw.continuous
  have h' := integral_norm_weighted_id (contDiff_dir v hρ) hf
    ((tsupport_dir v ρ).trans hsρ) hsf hAB hw.continuous
  exact (add_le_add h h').trans_eq (by unfold mass; ring)

theorem mass_dir_weighted_log (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A+B) (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (v : Vec) :
    mass (dir v (weighted w ρ f id)) ≤
      Real.log (1/δ) * (mass ρ * ‖v‖ * mass f) +
      (Real.log (1/δ) - 1 + δ + (∫ t in (0:ℝ)..1, ‖w t‖)) *
        ((A+B) * mass (dir v ρ) * mass f) +
      δ * (mass ρ * mass (dir v f) * (A+B)) := by
  refine (mass_dir_weighted_le hρ hf hsρ hsf hw v).trans ?_
  have h := mass_weighted_dir_input hρ hf hsρ hsf hAB hw.continuous hw₁ hδ h₁ v
  have h' := integral_norm_weighted_id (contDiff_dir v hρ) hf
    ((tsupport_dir v ρ).trans hsρ) hsf hAB hw.continuous
  exact (add_le_add h h').trans_eq (by unfold mass; ring)

end CriticalNS.Bogovskii
