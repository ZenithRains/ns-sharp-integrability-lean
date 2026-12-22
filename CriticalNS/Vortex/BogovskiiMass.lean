module

public import CriticalNS.Vortex.BogovskiiShear
public import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-! 线段坐标由两个保持 Lebesgue 测度的平移给出。算子的 L¹ 与逐点界
分别保留 K 在位移球上的上界和积分。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii

open Set Filter Metric MeasureTheory
open scoped ContDiff Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ρ f : Vec → ℝ} {K : Vec → F} {w : ℝ → ℝ} {A B t : ℝ}

def endPoints (t : ℝ) : Vec × Vec ≃ᵐ Vec × Vec where
  toFun p := (p.1+t • p.2, p.1+(t-1) • p.2)
  invFun p := ((1-t) • p.1 + t • p.2, p.1-p.2)
  left_inv p := by
    exact Prod.ext (affine_ends _ _ _) (ends_sub _ _ _)
  right_inv p := by
    ext1 <;> dsimp <;> module
  measurable_toFun := by
    change Measurable (fun p : Vec × Vec => (p.1+t • p.2,p.1+(t-1) • p.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : Vec × Vec => ((1-t) • p.1+t • p.2,p.1-p.2))
    fun_prop

theorem measurePreserving_endPoints (t : ℝ) :
    MeasurePreserving (endPoints t) (volume.prod volume) (volume.prod volume) := by
  have hs : MeasurePreserving (fun p : Vec × Vec => (p.1, p.2 + (t-1) • p.1))
      (volume.prod volume) (volume.prod volume) :=
    MeasurePreserving.skew_product (g := fun x y => y + (t-1) • x)
      (MeasurePreserving.id _) (by fun_prop)
      (Eventually.of_forall fun x => map_add_right_eq_self _ _)
  have he : (endPoints t : Vec × Vec → Vec × Vec) =
      (fun p : Vec × Vec => (p.1 + p.2, p.2)) ∘
      (fun p : Vec × Vec => (p.1, p.2 + (t-1) • p.1)) ∘ Prod.swap := by
    funext p
    ext1
    · change p.1 + t • p.2 = p.2 + (p.1 + (t-1) • p.2)
      module
    · rfl
  rw [he]
  exact (measurePreserving_add_prod _ _).comp (hs.comp Measure.measurePreserving_swap)

theorem integral_ends (t : ℝ) (g : Vec × Vec → F)
    (hg : Integrable g (volume.prod volume)) :
    (∫ x, ∫ z, g (x + t • z, x + (t-1) • z)) = ∫ u, ∫ y, g (u,y) := by
  have h := measurePreserving_endPoints t
  rw [← integral_prod g hg, ← h.integral_comp' g]
  exact (integral_prod _ (h.integrable_comp_of_integrable hg)).symm

theorem integral_ends_mul (t : ℝ) (hρ : Integrable ρ) (hf : Integrable f) :
    (∫ x, ∫ z, ρ (x+t • z) * f (x+(t-1) • z)) = (∫ u, ρ u) * ∫ y, f y := by
  rw [integral_ends t (fun p => ρ p.1 * f p.2) (hρ.mul_prod hf),
    ← integral_prod _ (hρ.mul_prod hf), integral_prod_mul]

theorem integral_norm_slab (hρ : Integrable ρ) (hf : Integrable f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    {M : ℝ} (hM : 0 ≤ M) (hK : ∀ z, ‖z‖ ≤ A+B → ‖K z‖ ≤ M) (t : ℝ) :
    (∫ x, ‖slab ρ f K t x‖) ≤ ((∫ u, ‖ρ u‖) * ∫ y, ‖f y‖) * M := by
  let g := fun p : Vec × Vec => (‖ρ p.1‖ * ‖f p.2‖) * M
  have hg : Integrable g (volume.prod volume) := (hρ.norm.mul_prod hf.norm).mul_const M
  have he : (∫ u, ∫ y, g (u,y)) = ((∫ u, ‖ρ u‖) * ∫ y, ‖f y‖) * M := by
    rw [← integral_prod g hg]
    unfold g
    rw [integral_mul_const, integral_prod_mul (fun u => ‖ρ u‖) (fun y => ‖f y‖)]
  rw [← he, ← integral_ends t g hg]
  have hp := (measurePreserving_endPoints t).integrable_comp_of_integrable hg
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    hp.integral_prod_left
  filter_upwards [hp.prod_right_ae] with x hx
  refine norm_integral_le_of_norm_le hx (Eventually.of_forall fun z => ?_)
  change ‖fiber ρ f K t x z‖ ≤ (‖ρ (x+t • z)‖ * ‖f (x+(t-1) • z)‖) * M
  by_cases hz : fiber ρ f K t x z = 0
  · rw [hz, norm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM
  · have h := hK z (displacement_le hsρ hsf hz)
    rw [fiber,norm_smul,norm_mul]
    exact mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem norm_slab (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    {U V : ℝ} (hρ : ∀ x, ‖ρ x‖ ≤ U) (hf : ∀ x, ‖f x‖ ≤ V)
    (hK : Continuous K) (t : ℝ) (x : Vec) :
    ‖slab ρ f K t x‖ ≤ (U*V) * ∫ z in closedBall (0 : Vec) (A+B), ‖K z‖ := by
  rw [slab_eq_setIntegral hsρ hsf, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((hK.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).const_mul _)
    (Eventually.of_forall fun z => ?_)
  rw [fiber, norm_smul, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hρ _) (hf _) (norm_nonneg _) ((norm_nonneg _).trans (hρ 0))) (norm_nonneg _)

theorem norm_slab_const (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    {U V M : ℝ} (hρ : ∀ x, ‖ρ x‖ ≤ U) (hf : ∀ x, ‖f x‖ ≤ V)
    (hK : ∀ z, ‖z‖ ≤ A+B → ‖K z‖ ≤ M) (t : ℝ) (x : Vec) :
    ‖slab ρ f K t x‖ ≤ U*V*M * volume.real (closedBall (0 : Vec) (A+B)) := by
  rw [slab_eq_setIntegral hsρ hsf]
  refine norm_setIntegral_le_of_norm_le_const
    (isCompact_closedBall _ _).measure_lt_top fun z hz => ?_
  rw [fiber,norm_smul,norm_mul]
  rw [mem_closedBall,dist_zero_right] at hz
  have hU := (norm_nonneg _).trans (hρ 0)
  have hV := (norm_nonneg _).trans (hf 0)
  exact mul_le_mul (mul_le_mul (hρ _) (hf _) (norm_nonneg _) hU)
    (hK _ hz) (norm_nonneg _) (mul_nonneg hU hV)

theorem integral_norm_time {G : ℝ → Vec → F} {a b : ℝ} {C : Set Vec}
    (hab : a ≤ b) (hG : Continuous G.uncurry) (hC : IsCompact C)
    (hs : ∀ t ∈ Ioc a b, Function.support (G t) ⊆ C) :
    (∫ x, ‖∫ t in a..b, G t x‖) ≤ ∫ t in a..b, ∫ x, ‖G t x‖ := by
  have hi : Integrable G.uncurry ((volume.restrict (Ioc a b)).prod volume) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure Vec)), Measure.prod_restrict]
    refine IntegrableOn.of_inter_support (measurableSet_Ioc.prod .univ) ?_
    refine (hG.continuousOn.integrableOn_compact ((show IsCompact (Icc a b) from isCompact_Icc).prod hC)).mono_set ?_
    exact fun q hq => ⟨Ioc_subset_Icc_self hq.1.1, hs _ hq.1.1 hq.2⟩
  rw [intervalIntegral.integral_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hab]
  refine le_trans ?_ (integral_integral_swap (f := fun t x => ‖G t x‖) hi.norm).symm.le
  exact integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
    hi.norm.integral_prod_right (Eventually.of_forall fun x => norm_integral_le_integral_norm _)

theorem norm_weighted_of_uniform (hw : Continuous w) (x : Vec) {C : ℝ}
    (hC : ∀ t ∈ Icc (0:ℝ) 1, ‖slab ρ f K t x‖ ≤ C) :
    ‖weighted w ρ f K x‖ ≤ (∫ t in (0:ℝ)..1, ‖w t‖) * C := by
  rw [weighted, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((hw.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_const C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC _ (Ioc_subset_Icc_self ht)) (norm_nonneg _)

theorem integral_norm_weighted (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : Continuous w)
    {M : ℝ} (hM : 0 ≤ M) (hKM : ∀ z, ‖z‖ ≤ A+B → ‖K z‖ ≤ M) :
    (∫ x, ‖weighted w ρ f K x‖) ≤ (∫ t in (0:ℝ)..1, ‖w t‖) *
      (((∫ u, ‖ρ u‖) * ∫ y, ‖f y‖) * M) := by
  have hρc : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsρ)
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsf)
  have hc : Continuous (Function.uncurry (fun (t : ℝ) (x : Vec) => w t • slab ρ f K t x)) :=
    (hw.comp continuous_fst).smul
      ((contDiff_slab hρ hf hsρ hsf hK).continuous.comp continuous_swap)
  refine le_trans (integral_norm_time zero_le_one hc (isCompact_segJoin hρc hfc) ?_) ?_
  · intro t ht x hx
    apply support_slab ρ f K (Ioc_subset_Icc_self ht)
    intro he
    exact hx (by simp only [he, smul_zero])
  · rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← integral_mul_const]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
      integral_nonneg (fun _ => norm_nonneg _))
      ((hw.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_const _) ?_
    filter_upwards with t
    simp only [norm_smul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_norm_slab
      (hρ.continuous.integrable_of_hasCompactSupport hρc)
      (hf.continuous.integrable_of_hasCompactSupport hfc) hsρ hsf hM hKM t) (norm_nonneg _)

theorem norm_weighted (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    {U V : ℝ} (hρ : ∀ x, ‖ρ x‖ ≤ U) (hf : ∀ x, ‖f x‖ ≤ V)
    (hK : Continuous K) (hw : Continuous w) (x : Vec) :
    ‖weighted w ρ f K x‖ ≤ (∫ t in (0:ℝ)..1, ‖w t‖) *
      ((U*V) * ∫ z in closedBall (0 : Vec) (A+B), ‖K z‖) :=
  norm_weighted_of_uniform hw x fun t _ => norm_slab hsρ hsf hρ hf hK t x

theorem integral_norm_weighted_id (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A+B) (hw : Continuous w) :
    (∫ x, ‖weighted w ρ f id x‖) ≤ (∫ t in (0:ℝ)..1, ‖w t‖) *
      (((∫ u, ‖ρ u‖) * ∫ y, ‖f y‖) * (A+B)) :=
  integral_norm_weighted hρ hf hsρ hsf contDiff_id hw hAB (fun _ hz => hz)

theorem integral_weight_one : (∫ _ in (0:ℝ)..1, ‖(1:ℝ)‖) = 1 := by simp

theorem integral_weight_id : (∫ t in (0:ℝ)..1, ‖id t‖) = 1/2 := by
  have h : (∫ t in (0:ℝ)..1, ‖id t‖) = ∫ t in (0:ℝ)..1, t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => Real.norm_of_nonneg ht.1
  rw [h,integral_id]
  norm_num

end CriticalNS.Bogovskii
