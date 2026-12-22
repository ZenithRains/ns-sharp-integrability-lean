module

public import CriticalNS.Correction.HarmonicPrimitive
public import CriticalNS.Foundation.BandPotential
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Ring

/-! 单位环面上的光滑平均与方向分部积分。缩放参数可取任意实数。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped RealInnerProductSpace ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Torus → ℝ}
  {u : Slice} {K : Vec → ℝ}

def mean (K : Vec → ℝ) (t : ℝ) (f : Torus → E) (x : Torus) :=
  ∫ y : Vec, K y • f (x + wrap (t • y))

theorem mean_zero [CompleteSpace E] (f : Torus → E) (x : Torus) : mean weight 0 f x = f x := by
  simp only [mean,zero_smul,wrap_zero,add_zero,integral_smul_const,weight_integral,one_smul]

theorem mean_eq_zero_of (hs : tsupport K ⊆ closedBall 0 1)
    {t : ℝ} {x : Torus} {g : Torus → E}
    (h : ∀ y : Vec, ‖y‖ ≤ 1 → g (x + wrap (t • y)) = 0) : mean K t g x = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  change K y • g (x + wrap (t • y)) = 0
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · rw [h _ hy,smul_zero]
  · rw [zero_outside hs hy,zero_smul]

theorem mean_integrable (hK : Continuous K) (hs : HasCompactSupport K)
    {g : Torus → E} (hg : Continuous g) (t : ℝ) (x : Torus) :
    Integrable (fun y : Vec => K y • g (x + wrap (t • y))) := by
  have h : Continuous (fun y : Vec => g (x + wrap (t • y))) :=
    hg.comp (continuous_const.add (wrap_continuous.comp (f := fun y : Vec => t • y) (by fun_prop)))
  exact (hK.smul h).integrable_of_hasCompactSupport
    (hs.smul_right (f' := fun y : Vec => g (x + wrap (t • y))))

theorem mean_apply (hK : Continuous K) (hs : HasCompactSupport K) (hu : SmoothSlice u)
    (t : ℝ) (x : Torus) (i : Axis) : mean K t u x i = mean K t (fun y => u y i) x := by
  let P : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change P (∫ y : Vec, K y • u (x + wrap (t • y))) = _
  rw [← P.integral_comp_comm (mean_integrable hK hs hu.continuous t x)]
  simp only [map_smul]
  rfl

theorem smooth_wrap (hf : SmoothScalar f) : ContDiff ℝ ∞ (f ∘ wrap) :=
  ContDiff.comp (g := fun y => f (project y)) hf PiLp.contDiff_ofLp

theorem dir_wrap (hf : SmoothScalar f) (j : Axis) (z : Vec) :
    dir (axis j) (f ∘ wrap) z = partialX j f (wrap z) :=
  (partialX_lift (v := f ∘ wrap) (fun _ => rfl) ((smooth_wrap hf).differentiable (by simp)) z j).symm

theorem smooth_translate_wrap (hf : SmoothScalar f) (t : ℝ) (x : Torus) :
    ContDiff ℝ ∞ (fun y : Vec => f (x + wrap (t • y))) := by
  have he (y : Vec) : f (x + wrap (t • y)) = (f ∘ wrap) (rep x + t • y) := by
    rw [Function.comp_apply,wrap_add,wrap_rep]
  rw [funext he]
  exact (smooth_wrap hf).comp (contDiff_const.add (contDiff_id.const_smul _))

theorem dir_translate_wrap (hf : SmoothScalar f) (j : Axis) (t : ℝ) (x : Torus) (y : Vec) :
    dir (axis j) (fun z => f (x + wrap (t • z))) y =
      t * partialX j f (x + wrap (t • y)) := by
  have he (z : Vec) : f (x + wrap (t • z)) = (f ∘ wrap) (rep x + t • z) := by
    rw [Function.comp_apply,wrap_add,wrap_rep]
  rw [funext he,dir_shift (smooth_wrap hf),dir_wrap hf,wrap_add,wrap_rep]

theorem dir_integrable (hK : ContDiff ℝ ∞ K) (hs : HasCompactSupport K)
    {g : Vec → ℝ} (hg : Continuous g) (v : Vec) :
    Integrable (fun z => dir v K z * g z) := by
  have hc : HasCompactSupport (dir v K) := HasCompactSupport.of_support_subset_isCompact
    hs.isCompact ((subset_tsupport _).trans (tsupport_dir _ _))
  exact ((contDiff_dir _ hK).continuous.mul hg).integrable_of_hasCompactSupport
    (hc.mul_right (f' := g))

theorem integrate_dir (hK : ContDiff ℝ ∞ K) (hs : HasCompactSupport K)
    {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) (v : Vec) :
    (∫ y, K y * dir v g y) = -(∫ y, dir v K y * g y) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact dir_integrable hK hs hg.continuous v
  · exact (hK.continuous.mul (contDiff_dir v hg).continuous).integrable_of_hasCompactSupport
      (hs.mul_right (f' := dir v g))
  · exact (hK.continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hs.mul_right (f' := g))
  · exact fun _ _ => hK.differentiable (by simp) _
  · exact fun _ _ => hg.differentiable (by simp) _

theorem mean_partial (hK : ContDiff ℝ ∞ K) (hs : HasCompactSupport K)
    (hf : SmoothScalar f) (j : Axis) (t : ℝ) (x : Torus) :
    t * mean K t (partialX j f) x = -mean (dir (axis j) K) t f x := by
  have he := integrate_dir hK hs (smooth_translate_wrap hf t x) (axis j)
  simp_rw [dir_translate_wrap hf,mul_left_comm _ t,integral_const_mul] at he
  exact he

theorem dir_compact (hs : HasCompactSupport K) (v : Vec) : HasCompactSupport (dir v K) :=
  HasCompactSupport.of_support_subset_isCompact hs.isCompact
    ((subset_tsupport _).trans (tsupport_dir _ _))

theorem mean_partial_slice (hK : ContDiff ℝ ∞ K) (hs : HasCompactSupport K)
    (hu : SmoothSlice u) (j : Axis) (t : ℝ) (x : Torus) :
    t • mean K t (partialSlice j u) x = -mean (dir (axis j) K) t u x := by
  ext i
  rw [PiLp.smul_apply,PiLp.neg_apply,
    mean_apply hK.continuous hs (smooth_partialSlice hu j),
    mean_apply (contDiff_dir _ hK).continuous (dir_compact hs _) hu]
  exact mean_partial hK hs (hu i) j t x

theorem mean_partial_weight (hf : SmoothScalar f) (j : Axis) (t : ℝ) (x : Torus) :
    t * mean potential t (partialX j f) x =
      mean (fun y => weight y * y j) t f x := by
  rw [mean_partial potential_smooth potential_compact hf,mean,mean,← integral_neg]
  simp only [dir_potential,inner_axis,smul_eq_mul,neg_mul,neg_neg]

theorem mean_laplacian (hf : SmoothScalar f) (t : ℝ) (x : Torus) :
    t * mean potential t (laplacianX f) x =
      ∑ j, mean (fun y => weight y * y j) t (partialX j f) x := by
  have h (j : Axis) := mean_integrable potential_smooth.continuous potential_compact
    ((hf.partialX j).partialX j).continuous t x
  simp_rw [← fun j => mean_partial_weight (hf.partialX j) j t x,← Finset.mul_sum]
  simp only [mean,laplacianX,Finset.smul_sum]
  rw [integral_finsetSum _ (fun j _ => h j)]
end CriticalNS.HarmonicMean
