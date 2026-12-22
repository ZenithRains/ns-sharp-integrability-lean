module

public import CriticalNS.Vortex.BogovskiiDerivative
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! 位移变量固定时，散度是端点密度乘积对 t 的导数。两端分别给出两种质量项。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff

variable {ρ f : Vec → ℝ} {A B R : ℝ}

private def flux (ρ f : Vec → ℝ) (x : Vec) (t : ℝ) (z : Vec) :=
  ρ (x+t • z) * dir z f (x+(t-1) • z) + f (x+(t-1) • z) * dir z ρ (x+t • z)

private theorem continuous_flux (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (x : Vec) : Continuous (flux ρ f x).uncurry := by
  have hρ' := hρ.continuous_fderiv (by simp)
  have hf' := hf.continuous_fderiv (by simp)
  have h₁ := hρ.continuous
  have h₂ := hf.continuous
  unfold Function.uncurry flux dir
  fun_prop

private theorem hasDerivAt_flux (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (x z : Vec) (t : ℝ) :
    HasDerivAt (fun s => ρ (x+s • z) * f (x+(s-1) • z)) (flux ρ f x t z) t := by
  have h₁ : HasDerivAt (fun s : ℝ => x+s • z) z t := by
    simpa using ((hasDerivAt_id' t).smul_const z).const_add x
  have h₂ : HasDerivAt (fun s : ℝ => x+(s-1) • z) z t := by
    simpa using (((hasDerivAt_id' t).sub_const 1).smul_const z).const_add x
  have hρ' := (hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h₁
  have hf' := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h₂
  refine (hρ'.mul hf').congr_deriv ?_
  simp only [flux,dir,Function.comp_apply]
  ring

private theorem trace_fiber (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (x z : Vec) (t : ℝ) :
    traceCLM ℝ Vec (fderiv ℝ (fun y => fiber ρ f id t y z) x) = flux ρ f x t z := by
  have h₁ : DifferentiableAt ℝ (fun y => ρ (y+t • z)) x :=
    (hρ.differentiable (by simp) _).comp x (by fun_prop)
  have h₂ : DifferentiableAt ℝ (fun y => f (y+(t-1) • z)) x :=
    (hf.differentiable (by simp) _).comp x (by fun_prop)
  have he (L : Vec →L[ℝ] ℝ) : traceCLM ℝ Vec (L.smulRight z) = L z := by
    change LinearMap.trace ℝ Vec (L.toLinearMap.smulRight z) = _
    exact LinearMap.trace_smulRight _ _
  unfold fiber
  rw [id_eq,fderiv_smul_const (h₁.fun_mul h₂),he,fderiv_fun_mul h₁ h₂,
    fderiv_comp_add_right,fderiv_comp_add_right,add_apply,smul_apply,smul_apply]
  rfl

private theorem integral_endpoint (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 B) (x : Vec) (t : ℝ) :
    (∫ z in closedBall 0 (A+B), ρ (x+t • z) * f (x+(t-1) • z)) =
     ∫ z, ρ (x+t • z) * f (x+(t-1) • z) := by
  simpa only [slab, fiber, smul_eq_mul,mul_one] using
    (slab_eq_setIntegral hsρ hsf (fun _ => (1:ℝ)) t x).symm

theorem div_weighted_one (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (x : Vec) :
    LinearMap.trace ℝ Vec (fderiv ℝ (weighted (fun _ => 1) ρ f id) x).toLinearMap =
      (∫ z, ρ z) * f x - ρ x * ∫ z, f z := by
  let C := closedBall (0 : Vec) (A+B)
  have hC : IsCompact C := isCompact_closedBall _ _
  have hc := continuous_flux hρ hf x
  have hI : Integrable (flux ρ f x).uncurry
      ((volume.restrict (uIoc (0:ℝ) 1)).prod (volume.restrict C)) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod hC)).mono_set
      (prod_mono_left uIoc_subset_uIcc)
  have hut (z : Vec) : (∫ t in (0:ℝ)..1, flux ρ f x t z) =
      ρ (x+(1:ℝ) • z) * f (x+((1:ℝ)-1) • z) -
      ρ (x+(0:ℝ) • z) * f (x+((0:ℝ)-1) • z) := by
    have ht : Continuous (fun t => flux ρ f x t z) :=
      hc.comp (continuous_id.prodMk continuous_const)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_flux hρ hf x z t) (ht.intervalIntegrable _ _)
  have hEnd (t : ℝ) :
      IntegrableOn (fun z => ρ (x+t • z) * f (x+(t-1) • z)) C := by
    have h₁ := hρ.continuous
    have h₂ := hf.continuous
    exact ContinuousOn.integrableOn_compact hC (by fun_prop)
  rw [← traceCLM_apply, fderiv_weighted_map hρ hf hsρ hsf contDiff_id contDiff_const]
  simp_rw [one_smul,fderiv_slab_map hρ hf hsρ hsf contDiff_id,trace_fiber hρ hf]
  rw [intervalIntegral_integral_swap hI]
  simp_rw [hut]
  rw [integral_sub (hEnd 1) (hEnd 0),integral_endpoint hsρ hsf,integral_endpoint hsρ hsf]
  simp only [sub_self,zero_sub,one_smul,zero_smul,neg_smul,add_zero,← sub_eq_add_neg]
  rw [integral_mul_const,integral_const_mul,integral_add_left_eq_self,integral_sub_left_eq_self]

theorem div_weighted_density (hR : 0 < R) (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ closedBall 0 R) (x : Vec) :
    LinearMap.trace ℝ Vec (fderiv ℝ (weighted (fun _ => 1) (density hR) f id) x).toLinearMap =
      f x - density hR x * ∫ z, f z := by
  rw [div_weighted_one (density_smooth hR) hf (density_tsupport hR).subset hs,
    density_unit,one_mul]

end CriticalNS.Bogovskii
