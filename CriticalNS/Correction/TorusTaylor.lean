module

public import CriticalNS.Vortex.TensorTranslation
public import CriticalNS.Vortex.CurveVolume
public import CriticalNS.Correction.UnitTest
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
环面上的二阶平移余项。先沿最短位移积分，再把一阶平移估计用于梯度。
二次余项的系数 1/2 来自整段积分，与环面尺寸无关。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Set
open scoped Real ContDiff RealInnerProductSpace

variable {f g : Torus → ℝ}

theorem gradientX_dual (hf : SmoothScalar f) (x v : Vec) :
    fderiv ℝ (f ∘ wrap) x v = ⟪gradientX f (wrap x), v⟫ := by
  have h := congrArg (fderiv ℝ (f ∘ wrap) x) (axis_decomposition v)
  rw [map_sum] at h
  rw [← h, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Real.inner_apply, mul_comm]
  change v j * fderiv ℝ (f ∘ wrap) x (Hill.axis j) = v j * partialX j f (wrap x)
  rw [partialX_lift (v := f ∘ wrap) (fun _ => rfl)
    ((Damped.smooth_wrap hf).differentiable (by simp))]

def torusTaylor (f : Torus → ℝ) (x a : Torus) : ℝ :=
  f (x-a) - f x + ⟪gradientX f x, rep a⟫

theorem torusTaylor_eq (hf : SmoothScalar f) (x a : Torus) :
    torusTaylor f x a = ∫ t in Ioc (0:ℝ) 1,
      ⟪gradientX f x - gradientX f (x - wrap (t • rep a)), rep a⟫ := by
  let p (t : ℝ) := rep x - t • rep a
  let q (t : ℝ) := ⟪gradientX f x - gradientX f (x - wrap (t • rep a)), rep a⟫
  have hd (t : ℝ) : HasDerivAt p (-rep a) t := by
    exact ((hasDerivAt_const t (rep x)).sub
      ((hasDerivAt_id' t).smul_const (rep a))).congr_deriv (by simp)
  have hq : Continuous q := (continuous_const.sub ((smooth_gradientX hf).continuous.comp
    (continuous_const.sub (wrap_continuous.comp (continuous_id.smul continuous_const))))).inner
      continuous_const
  have h (t : ℝ) : HasDerivAt
      (fun s => f (wrap (p s)) + s * ⟪gradientX f x, rep a⟫) (q t) t := by
    have h₁ := (((Damped.smooth_wrap hf).differentiable (by simp) (p t)).hasFDerivAt.comp_hasDerivAt t (hd t))
    refine (h₁.add ((hasDerivAt_id' t).mul_const ⟪gradientX f x, rep a⟫)).congr_deriv ?_
    simp only [gradientX_dual hf, inner_neg_right, one_mul, q, inner_sub_left, p, wrap_sub, wrap_rep]
    ring
  change torusTaylor f x a = ∫ t in Ioc (0:ℝ) 1, q t
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (hq.intervalIntegrable _ _)]
  simp only [torusTaylor, p, one_smul, zero_smul, sub_zero, wrap_sub, wrap_rep, one_mul, zero_mul,
    add_zero]
  ring

theorem norm_torusTaylor_le (hf : SmoothScalar f) (x a : Torus) :
    ‖torusTaylor f x a‖ ≤
      (∫ t in Ioc (0:ℝ) 1, ‖gradientX f x - gradientX f (x - wrap (t • rep a))‖) * flatDist a 0 := by
  let q (t : ℝ) := gradientX f x - gradientX f (x - wrap (t • rep a))
  have hq : Continuous q := continuous_const.sub ((smooth_gradientX hf).continuous.comp
    (continuous_const.sub (wrap_continuous.comp (continuous_id.smul continuous_const))))
  rw [torusTaylor_eq hf, ← rep_norm a, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) ?_ (ae_of_all _ fun _ => norm_inner_le_norm _ _))
  exact (hq.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_const _

theorem integral_torusTaylor_le (hf : SmoothScalar f) (hg : Continuous g)
    (hb : ∀ x, ‖fderiv ℝ (gradientX f ∘ wrap) x‖ ≤ g (wrap x)) (a : Torus) :
    (∫ x, ‖torusTaylor f x a‖ ∂dx) ≤ (flatDist a 0)^2 / 2 * ∫ x, g x ∂dx := by
  let G : C(Torus, Vec) := ⟨gradientX f,(smooth_gradientX hf).continuous⟩
  let q (x : Torus) (t : ℝ) := ‖gradientX f x - gradientX f (x - wrap (t • rep a))‖
  have hq : Continuous (fun z : Torus × ℝ => q z.1 z.2) :=
    ((G.continuous.comp continuous_fst).sub (G.continuous.comp
      (continuous_fst.sub (wrap_continuous.comp (continuous_snd.smul continuous_const))))).norm
  have hi : Integrable (fun z : Torus × ℝ => q z.1 z.2)
      (dx.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    refine (integrable_const (‖G‖ + ‖G‖)).mono' hq.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    change ‖‖G z.1 - G (z.1 - wrap (z.2 • rep a))‖‖ ≤ _
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (G.norm_coe_le_norm _) (G.norm_coe_le_norm _))
  have ha : 0 ≤ flatDist a 0 := by rw [← rep_norm]; exact norm_nonneg _
  have hG : 0 ≤ ∫ x, g x ∂dx := by
    refine integral_nonneg fun x => ?_
    exact (norm_nonneg _).trans ((hb (rep x)).trans_eq (by rw [wrap_rep]))
  have ht (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      (∫ x, q x t ∂dx) ≤ t * flatDist a 0 * ∫ x, g x ∂dx := by
    have hw := Rotations.flatDist_wrap_le (t • rep a) 0
    rw [wrap_zero, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le, rep_norm] at hw
    have hu (x : Torus) : q x t = ‖gradientX f (x - wrap (t • rep a)) - gradientX f x‖ :=
      norm_sub_rev _ _
    simp_rw [hu]
    exact (integral_torus_shift_le (smooth_slice_wrap (smooth_gradientX hf) |>.of_le (by simp))
      hg hb _).trans (mul_le_mul_of_nonneg_right hw hG)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hi.integral_prod_left.mul_const (flatDist a 0))
    (ae_of_all _ fun x => norm_torusTaylor_le hf x a)).trans ?_
  rw [integral_mul_const, integral_integral_swap hi]
  have hc : Continuous (fun t : ℝ => t * flatDist a 0 * ∫ x, g x ∂dx) :=
    (continuous_id.mul continuous_const).mul continuous_const
  refine (mul_le_mul_of_nonneg_right (integral_mono_ae hi.integral_prod_right
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_mem measurableSet_Ioc).mono ht)) ha).trans_eq ?_
  rw [integral_mul_const, integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one,
    integral_id]
  ring

theorem integral_torusTaylor_hessian (hf : SmoothScalar f) (a : Torus) :
    (∫ x, ‖torusTaylor f x a‖ ∂dx) ≤
      (flatDist a 0)^2 / 2 * ∫ x, ‖spatialGradient 1 (gradientX f) x‖ ∂dx := by
  refine integral_torusTaylor_le hf (continuous_spatialGradient 1 (smooth_gradientX hf)).norm ?_ a
  intro x
  simpa only [one_mul] using norm_fderiv_wrap_le zero_lt_one (smooth_gradientX hf) x

end CriticalNS.Fourier
