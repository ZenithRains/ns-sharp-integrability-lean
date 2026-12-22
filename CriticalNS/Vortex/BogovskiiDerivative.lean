module

public import CriticalNS.Vortex.BogovskiiScale
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! 固定 t 时，对 x 的导数只落在两个端点函数上，无需微分任何奇异核。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii

open Set Filter Metric MeasureTheory
open scoped ContDiff Topology

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ρ f : Vec → ℝ} {K : Vec → F} {w : ℝ → ℝ} {A B : ℝ}

def dir (v : Vec) (g : Vec → F) (x : Vec) := fderiv ℝ g x v

theorem contDiff_dir (v : Vec) {g : Vec → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (dir v g) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

theorem tsupport_dir (v : Vec) (g : Vec → F) :
    tsupport (dir v g) ⊆ tsupport g := tsupport_fderiv_apply_subset ℝ v

theorem contDiff_fiber (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hK : ContDiff ℝ ∞ K) (t : ℝ) :
    ContDiff ℝ ∞ (fun q : Vec × Vec => fiber ρ f K t q.1 q.2) := by
  unfold fiber
  fun_prop

variable [CompleteSpace F] [CompleteSpace G]

theorem fderiv_slab_map (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (L : (Vec →L[ℝ] F) →L[ℝ] G) (t : ℝ) (x : Vec) :
    L (fderiv ℝ (slab ρ f K t) x) =
      ∫ z in closedBall 0 (A+B), L (fderiv ℝ (fun y => fiber ρ f K t y z) x) := by
  have hC := isCompact_closedBall (0 : Vec) (A+B)
  have h := contDiff_fiber hρ hf hK t
  have hd := hasFDerivAt_integral_of_contDiffOn (x₀ := x) (μ := volume)
    (f := fiber ρ f K t) univ_mem hC hC.measure_lt_top.ne Subset.rfl
    (h.of_le (by simp)).contDiffOn
  rw [show slab ρ f K t = _ from funext (slab_eq_setIntegral hsρ hsf K t),hd.fderiv]
  exact (L.integral_comp_comm
    ((continuous_partial_fderiv h x).continuousOn.integrableOn_compact hC)).symm

theorem fderiv_weighted_map (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w)
    (L : (Vec →L[ℝ] F) →L[ℝ] G) (x : Vec) :
    L (fderiv ℝ (weighted w ρ f K) x) =
      ∫ t in (0:ℝ)..1, w t • L (fderiv ℝ (slab ρ f K t) x) := by
  have hs := contDiff_slab hρ hf hsρ hsf hK
  have h : ContDiff ℝ ∞ (fun p : Vec × ℝ => w p.2 • slab ρ f K p.2 p.1) :=
    (hw.comp contDiff_snd).smul hs
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (x₀ := x) (μ := volume)
    (a := 0) (b := 1) (f := fun y t => w t • slab ρ f K t y) univ_mem
    (h.of_le (by simp)).contDiffOn
  unfold weighted
  rw [hd.fderiv,← L.intervalIntegral_comp_comm
    ((continuous_partial_fderiv h x).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have ht : ContDiff ℝ ∞ (slab ρ f K t) := hs.comp (contDiff_id.prodMk contDiff_const)
  change L (fderiv ℝ (w t • slab ρ f K t) x) = _
  rw [((ht.differentiable (by simp) x).hasFDerivAt.const_smul (w t)).fderiv,map_smul]

omit [CompleteSpace F] in
theorem dir_fiber (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f) (K : Vec → F)
    (v : Vec) (t : ℝ) (x z : Vec) :
    dir v (fun y => fiber ρ f K t y z) x =
      fiber ρ (dir v f) K t x z + fiber (dir v ρ) f K t x z := by
  have h₁ : DifferentiableAt ℝ (fun y => ρ (y+t • z)) x :=
    (hρ.differentiable (by simp) _).comp x (by fun_prop)
  have h₂ : DifferentiableAt ℝ (fun y => f (y+(t-1) • z)) x :=
    (hf.differentiable (by simp) _).comp x (by fun_prop)
  unfold dir fiber
  rw [fderiv_smul_const (h₁.fun_mul h₂),fderiv_fun_mul h₁ h₂,fderiv_comp_add_right,
    fderiv_comp_add_right,ContinuousLinearMap.smulRight_apply,add_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    add_smul,mul_comm (f _)]

omit [CompleteSpace F] in
theorem integrableOn_fiber (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hK : ContDiff ℝ ∞ K) (t : ℝ) (x : Vec) (R : ℝ) :
    IntegrableOn (fiber ρ f K t x) (closedBall (0:Vec) R) := by
  have hc : Continuous (fiber ρ f K t x) :=
    (contDiff_fiber hρ hf hK t).continuous.comp (continuous_const.prodMk continuous_id)
  exact hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

theorem dir_slab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (v : Vec) (t : ℝ) (x : Vec) :
    dir v (slab ρ f K t) x =
      slab ρ (dir v f) K t x + slab (dir v ρ) f K t x := by
  have h := fderiv_slab_map hρ hf hsρ hsf hK (ContinuousLinearMap.apply ℝ F v) t x
  change dir v (slab ρ f K t) x =
    ∫ z in closedBall 0 (A+B), dir v (fun y => fiber ρ f K t y z) x at h
  rw [h,slab_eq_setIntegral hsρ ((tsupport_dir v f).trans hsf),
    slab_eq_setIntegral ((tsupport_dir v ρ).trans hsρ) hsf]
  simp_rw [dir_fiber hρ hf]
  exact integral_add (integrableOn_fiber hρ (contDiff_dir v hf) hK t x _)
    (integrableOn_fiber (contDiff_dir v hρ) hf hK t x _)

omit [CompleteSpace F] in
theorem continuous_slab_time (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (x : Vec) : Continuous (fun t => slab ρ f K t x) :=
  (contDiff_slab hρ hf hsρ hsf hK).continuous.comp (continuous_const.prodMk continuous_id)

theorem dir_weighted (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) (v x : Vec) :
    dir v (weighted w ρ f K) x =
      weighted w ρ (dir v f) K x + weighted w (dir v ρ) f K x := by
  have h := fderiv_weighted_map hρ hf hsρ hsf hK hw (ContinuousLinearMap.apply ℝ F v) x
  change dir v (weighted w ρ f K) x = ∫ t in (0:ℝ)..1,
    w t • dir v (slab ρ f K t) x at h
  rw [h]
  simp_rw [dir_slab hρ hf hsρ hsf hK,smul_add]
  exact intervalIntegral.integral_add
    ((hw.continuous.smul (continuous_slab_time hρ (contDiff_dir v hf) hsρ
      ((tsupport_dir v f).trans hsf) hK x)).intervalIntegrable _ _)
    ((hw.continuous.smul (continuous_slab_time (contDiff_dir v hρ) hf
      ((tsupport_dir v ρ).trans hsρ) hsf hK x)).intervalIntegrable _ _)

end CriticalNS.Bogovskii
