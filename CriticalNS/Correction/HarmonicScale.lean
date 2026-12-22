module

public import CriticalNS.Correction.HarmonicMean
public import CriticalNS.Transport.HeatDensity
public import CriticalNS.Vortex.CurveVolume
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! 以缩放平均的导数同时得到调和均值公式和局部非调和余项。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped RealInnerProductSpace ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Torus → ℝ} {u : Slice} {K : Vec → ℝ} {t : ℝ}

theorem scale_deriv_compact [CompleteSpace E] {A : ℝ → Vec → E} {B : Vec → E}
    (hA : ContDiff ℝ ∞ A.uncurry) (hs : ∀ s y, 1 < ‖y‖ → A s y = 0)
    (hB : ∀ y, HasDerivAt (fun s => A s y) (B y) t) :
    HasDerivAt (fun s => ∫ y, A s y) (∫ y, B y) t := by
  let C := closedBall (0:Vec) 1
  have hC : IsCompact C := isCompact_closedBall _ _
  have h₁ (s : ℝ) : (∫ y in C, A s y) = ∫ y, A s y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact hs _ _ (by simpa only [C,mem_closedBall,dist_zero_right,not_le] using hy)
  have h₂ : (∫ y in C, B y) = ∫ y, B y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have he : 1 < ‖y‖ := by simpa only [C,mem_closedBall,dist_zero_right,not_le] using hy
    have h := hB y
    simp_rw [fun s => hs s y he] at h
    exact h.unique (hasDerivAt_const _ _)
  have hd := hasFDerivAt_integral_of_contDiffOn (x₀ := t) (μ := volume) (f := A)
    Filter.univ_mem hC hC.measure_lt_top.ne Subset.rfl (hA.of_le (by simp)).contDiffOn
  have hc : Continuous (fun p : Vec => fderiv ℝ (fun s => A s p) t) :=
    continuous_partial_fderiv hA t
  rw [← funext h₁,← h₂]
  refine hd.hasDerivAt.congr_deriv ?_
  rw [ContinuousLinearMap.integral_apply (hc.continuousOn.integrableOn_compact hC)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hy : DifferentiableAt ℝ (fun s => A s y) t :=
    ((hA.comp (f := fun s : ℝ => (s,y)) (by fun_prop)).differentiable (by simp)) _
  exact hy.hasFDerivAt.hasDerivAt.unique (hB y)

theorem smooth_scale_weight (hf : SmoothScalar f) (hK : ContDiff ℝ ∞ K) (x : Torus) :
    ContDiff ℝ ∞ (fun p : ℝ × Vec => K p.2 * f (x + wrap (p.1 • p.2))) := by
  have he (p : ℝ × Vec) : f (x + wrap (p.1 • p.2)) =
      (f ∘ wrap) (rep x + p.1 • p.2) := by
    rw [Function.comp_apply,wrap_add,wrap_rep]
  simp_rw [he]
  exact (hK.comp contDiff_snd).mul ((smooth_wrap hf).comp
    (f := fun p : ℝ × Vec => rep x + p.1 • p.2) (by fun_prop))

theorem hasDerivAt_scale_point (hf : SmoothScalar f) (x : Torus) (y : Vec) (t : ℝ) :
    HasDerivAt (fun s => f (x + wrap (s • y)))
      (∑ j, y j * partialX j f (x + wrap (t • y))) t := by
  have he (s : ℝ) : f (x + wrap (s • y)) = (f ∘ wrap) (rep x + s • y) := by
    rw [Function.comp_apply,wrap_add,wrap_rep]
  rw [funext he]
  have h : HasDerivAt (fun s => rep x + s • y) y t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const y).const_add (rep x)
  let T := fderiv ℝ (f ∘ wrap) (rep x + t • y)
  refine (((smooth_wrap hf).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h).congr_deriv ?_
  have hc := congrArg T (axis_decomposition y)
  rw [map_sum] at hc
  change T y = _
  rw [← hc]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul]
  change y j * dir (axis j) (f ∘ wrap) _ = _
  rw [dir_wrap hf,wrap_add,wrap_rep]

theorem mean_deriv (hf : SmoothScalar f) (t : ℝ) (x : Torus) :
    HasDerivAt (fun s => mean weight s f x) (t * mean potential t (laplacianX f) x) t := by
  rw [mean_laplacian hf]
  have hj (j : Axis) : Integrable (fun y => (weight y * y j) • partialX j f
      (x + wrap (t • y))) :=
    mean_integrable (weight_smooth.continuous.mul (EuclideanSpace.proj j).continuous)
      (weight_compact.mul_right (f' := fun y => y j)) (hf.partialX j).continuous t x
  rw [show (∑ j, mean (fun y => weight y * y j) t (partialX j f) x) =
      ∫ y, ∑ j, (weight y * y j) • partialX j f (x + wrap (t • y)) from
    (integral_finsetSum _ (fun j _ => hj j)).symm]
  refine scale_deriv_compact (A := fun s y => weight y * f (x + wrap (s • y)))
    (smooth_scale_weight hf weight_smooth x) (fun _ y hy => ?_) (fun y => ?_)
  · rw [zero_outside weight_tsupport.subset hy,zero_mul]
  refine ((hasDerivAt_scale_point hf x y t).const_mul (weight y)).congr_deriv ?_
  simp only [Finset.mul_sum,smul_eq_mul,mul_assoc]

theorem mean_deriv_slice (hu : SmoothSlice u) (t : ℝ) (x : Torus) :
    HasDerivAt (fun s => mean weight s u x) (t • mean potential t (laplacianSlice u) x) t := by
  apply hasDerivAt_vec
  intro i
  simp only [PiLp.smul_apply,mean_apply weight_smooth.continuous weight_compact hu,
    mean_apply potential_smooth.continuous potential_compact (smooth_laplacianSlice hu),
    laplacianSlice_apply]
  exact mean_deriv (hu i) t x

theorem smooth_mean (hf : SmoothScalar f) (hK : ContDiff ℝ ∞ K)
    (hs : HasCompactSupport K) (x : Torus) : ContDiff ℝ ∞ (fun t => mean K t f x) := by
  have he (t : ℝ) : mean K t f x = ∫ y in tsupport K, K y * f (x + wrap (t • y)) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun y => K y * f (x + wrap (t • y)))
      (fun y hy => ?_)
    rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  rw [funext he]
  exact ContDiff.parametric_integral (μ := volume) (f := fun t y => K y * f (x + wrap (t • y)))
    hs.isCompact Subset.rfl hs.isCompact.measure_lt_top.ne (smooth_scale_weight hf hK x)

theorem smooth_mean_slice (hu : SmoothSlice u) (hK : ContDiff ℝ ∞ K)
    (hs : HasCompactSupport K) (x : Torus) : ContDiff ℝ ∞ (fun t => mean K t u x) := by
  refine (contDiff_piLp 2).mpr (fun i => ?_)
  simp only [mean_apply hK.continuous hs hu]
  exact smooth_mean (hu i) hK hs x

theorem mean_sub (hf : SmoothScalar f) (t : ℝ) (x : Torus) :
    mean weight t f x - f x = ∫ a in (0:ℝ)..t, a * mean potential a (laplacianX f) x := by
  have hc := (smooth_mean (smooth_laplacianX hf) potential_smooth potential_compact x).continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => mean_deriv hf a x)
    ((continuous_id'.mul hc).intervalIntegrable _ _),mean_zero]

theorem mean_sub_slice (hu : SmoothSlice u) (t : ℝ) (x : Torus) :
    mean weight t u x - u x = ∫ a in (0:ℝ)..t, a • mean potential a (laplacianSlice u) x := by
  have hc := (smooth_mean_slice (smooth_laplacianSlice hu) potential_smooth potential_compact x).continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => mean_deriv_slice hu a x)
    ((continuous_id'.smul hc).intervalIntegrable _ _),mean_zero]

theorem flatDist_scale (x : Torus) (y : Vec) {a : ℝ} (ha : 0 ≤ a) :
    flatDist (x + wrap (a • y)) x ≤ a * ‖y‖ := by
  rw [← flatDist_sub _ _ x,add_sub_cancel_left,sub_self]
  have h := Rotations.flatDist_wrap_le (a • y) 0
  rwa [wrap_zero,dist_zero_right,norm_smul,Real.norm_of_nonneg ha] at h

theorem mean_potential_zero {x : Torus} {g : Torus → E} (ht : 0 < t)
    (hz : ∀ z, flatDist z x < t → g z = 0) {a : ℝ} (ha : a ∈ Icc 0 t) :
    mean potential a g x = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  change potential y • g (x + wrap (a • y)) = 0
  rcases lt_or_ge ‖y‖ 1 with hy | hy
  · have hx := (flatDist_scale x y ha.1).trans
      (mul_le_mul_of_nonneg_right ha.2 (norm_nonneg _))
    rw [hz _ (hx.trans_lt (mul_lt_of_lt_one_right ht hy)),smul_zero]
  rw [potential_zero hy,zero_smul]

theorem harmonic_mean (hf : SmoothScalar f) {x : Torus} (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → laplacianX f z = 0) : mean weight t f x = f x := by
  rw [← sub_eq_zero,mean_sub hf]
  have he : (∫ a in (0:ℝ)..t, a * mean potential a (laplacianX f) x) =
      ∫ _ in (0:ℝ)..t, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.le]
    intro a ha
    dsimp only
    rw [mean_potential_zero ht h ha,mul_zero]
  rw [he]
  simp

theorem harmonic_mean_slice (hu : SmoothSlice u) {x : Torus} (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → laplacianSlice u z = 0) : mean weight t u x = u x := by
  ext i
  rw [mean_apply weight_smooth.continuous weight_compact hu]
  exact harmonic_mean (hu i) ht fun z hz => by
    rw [← laplacianSlice_apply,h z hz,PiLp.zero_apply]
end CriticalNS.HarmonicMean
