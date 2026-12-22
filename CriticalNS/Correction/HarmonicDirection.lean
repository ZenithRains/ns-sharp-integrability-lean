module

public import CriticalNS.Correction.HarmonicScale
public import CriticalNS.Foundation.Pairing
public import CriticalNS.Vortex.ResidualCutoff
import Mathlib.Tactic.Ring

/-! 球内调和函数的任意方向导数可以直接转移到固定光滑核。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped RealInnerProductSpace ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Torus → ℝ} {u : Slice} {K : Vec → ℝ} {t : ℝ} {x : Torus}

theorem laplacian_partial (hf : SmoothScalar f) (i : Axis) :
    laplacianX (partialX i f) = partialX i (laplacianX f) := by
  unfold laplacianX
  rw [partialX_sum Finset.univ (g := fun j => partialX j (partialX j f))
    (fun j _=> (hf.partialX j).partialX j)]
  funext z
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partialX_comm (hf.partialX j) i j,partialX_comm hf i j]

theorem laplacian_partial_slice (hu : SmoothSlice u) (i : Axis) :
    laplacianSlice (partialSlice i u) = partialSlice i (laplacianSlice u) := by
  ext z j
  simp only [laplacianSlice_apply,partialSlice_apply,laplacian_partial (hu j)]

theorem partial_vanish (h : ∀ z, flatDist z x < t → f z = 0) (i : Axis)
    {z : Torus} (hz : flatDist z x < t) : partialX i f z = 0 := by
  have hs : tsupport f ⊆ {y | t ≤ flatDist y x} := closure_minimal
    (fun y hy => le_of_not_gt fun he => hy (h y he))
    (isClosed_le continuous_const (continuous_flatDist x))
  exact partialX_of_notMem_tsupport (fun hm => hz.not_ge (hs hm)) i

theorem partial_slice_vanish (h : ∀ z, flatDist z x < t → u z = 0) (i : Axis)
    {z : Torus} (hz : flatDist z x < t) : partialSlice i u z = 0 := by
  ext j
  rw [partialSlice_apply, PiLp.zero_apply]
  exact partial_vanish (fun z hz => by rw [h z hz,PiLp.zero_apply]) i hz

theorem harmonic_partial (hf : SmoothScalar f) (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → laplacianX f z = 0) (i : Axis) :
    t * partialX i f x = -mean (dir (axis i) weight) t f x := by
  have hh : ∀ z, flatDist z x < t → laplacianX (partialX i f) z = 0 := by
    rw [laplacian_partial hf]
    exact fun _ hz => partial_vanish h i hz
  rw [← mean_partial weight_smooth weight_compact hf,harmonic_mean (hf.partialX i) ht hh]

theorem harmonic_partial_slice (hu : SmoothSlice u) (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → laplacianSlice u z = 0) (i : Axis) :
    t • partialSlice i u x = -mean (dir (axis i) weight) t u x := by
  have hh : ∀ z, flatDist z x < t → laplacianSlice (partialSlice i u) z = 0 := by
    rw [laplacian_partial_slice hu]
    exact fun _ hz => partial_slice_vanish h i hz
  rw [← mean_partial_slice weight_smooth weight_compact hu,
    harmonic_mean_slice (smooth_partialSlice hu i) ht hh]

theorem dir_axis_sum (K : Vec → ℝ) (v y : Vec) :
    dir v K y = ∑ j, v j * dir (axis j) K y := by
  have h := congrArg (fderiv ℝ K y) (axis_decomposition v)
  rw [map_sum] at h
  simpa only [dir,map_smul,smul_eq_mul] using h.symm

theorem mean_dir_axis_sum [CompleteSpace E] (hK : ContDiff ℝ ∞ K) (hs : HasCompactSupport K)
    {g : Torus → E} (hg : Continuous g) (v : Vec) (t : ℝ) (x : Torus) :
    mean (dir v K) t g x = ∑ j, v j • mean (dir (axis j) K) t g x := by
  simp only [mean,dir_axis_sum K v,Finset.sum_smul,mul_smul]
  rw [integral_finsetSum _ (fun j _ => show Integrable (fun y => v j • dir (axis j) K y • g (x + wrap (t • y))) from
    (mean_integrable (contDiff_dir (axis j) hK).continuous
    (dir_compact hs _) hg t x).smul (v j))]
  simp only [integral_smul]

theorem harmonic_direction (hf : SmoothScalar f) (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → laplacianX f z = 0) (v : Vec) :
    t * fderiv ℝ (f ∘ wrap) (rep x) v = -mean (dir v weight) t f x := by
  have hv := congrArg (fderiv ℝ (f ∘ wrap) (rep x)) (axis_decomposition v)
  rw [map_sum] at hv
  rw [mean_dir_axis_sum weight_smooth weight_compact hf.continuous,← hv,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm,← mul_neg,← harmonic_partial hf ht h]
  change v j * (t * dir (axis j) (f ∘ wrap) (rep x)) = _
  rw [dir_wrap hf,wrap_rep]

theorem harmonic_direction_slice (hu : SmoothSlice u) (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → laplacianSlice u z = 0) (v : Vec) :
    t • fderiv ℝ (u ∘ wrap) (rep x) v = -mean (dir v weight) t u x := by
  have hv := congrArg (fderiv ℝ (u ∘ wrap) (rep x)) (axis_decomposition v)
  rw [map_sum] at hv
  rw [mean_dir_axis_sum weight_smooth weight_compact hu.continuous,← hv,
    Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_comm t,← smul_neg,← harmonic_partial_slice hu ht h,
    fderiv_wrap_axis hu,wrap_rep]
end CriticalNS.HarmonicMean
