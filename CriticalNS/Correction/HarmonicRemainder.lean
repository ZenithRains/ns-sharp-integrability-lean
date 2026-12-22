module

public import CriticalNS.Correction.HarmonicDirection
public import CriticalNS.Vortex.BogovskiiParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! 局部 Poisson 余项。梯度只作用于固定核，源项只需在开球内逐点有界。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier
open scoped RealInnerProductSpace ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Slice} {K : Vec → ℝ} {t a M : ℝ} {x : Torus}

theorem mean_direction_coordinate (hu : SmoothSlice u) (j : Axis) (t : ℝ) (x : Torus) :
    t • partialSlice j u x = -mean (dir (axis j) weight) t u x +
      t • ∫ a in (0:ℝ)..t, mean (dir (axis j) potential) a (laplacianSlice u) x := by
  have he := mean_sub_slice (smooth_partialSlice hu j) t x
  simp only [laplacian_partial_slice hu,mean_partial_slice potential_smooth potential_compact
    (smooth_laplacianSlice hu),intervalIntegral.integral_neg] at he
  rw [← mean_partial_slice weight_smooth weight_compact hu,← smul_add]
  exact congrArg (t • ·) (by rw [sub_eq_iff_eq_add.mp he]; abel)

theorem mean_direction (hu : SmoothSlice u) (v : Vec) (t : ℝ) (x : Torus) :
    t • fderiv ℝ (u ∘ wrap) (rep x) v = -mean (dir v weight) t u x +
      t • ∫ a in (0:ℝ)..t, mean (dir v potential) a (laplacianSlice u) x := by
  have hv := congrArg (fderiv ℝ (u ∘ wrap) (rep x)) (axis_decomposition v)
  rw [map_sum] at hv
  have hi (j : Axis) : Continuous (fun a => v j •
      mean (dir (axis j) potential) a (laplacianSlice u) x) :=
    (continuous_const (y := v j)).smul (smooth_mean_slice (smooth_laplacianSlice hu)
      (contDiff_dir (axis j) potential_smooth) (dir_compact potential_compact _) x).continuous
  simp only [mean_dir_axis_sum weight_smooth weight_compact hu.continuous v,
    mean_dir_axis_sum potential_smooth potential_compact (smooth_laplacianSlice hu).continuous v]
  rw [intervalIntegral.integral_finsetSum (f := fun j a =>
      v j • mean (dir (axis j) potential) a (laplacianSlice u) x)
      (fun j _ => (hi j).intervalIntegrable _ _),
    ← hv,Finset.smul_sum,← Finset.sum_neg_distrib,Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_comm t,fderiv_wrap_axis hu,wrap_rep,mean_direction_coordinate hu,
    smul_add,smul_neg,intervalIntegral.integral_smul,smul_comm t]

theorem norm_mean_local (hK : Continuous K) (hc : HasCompactSupport K)
    (hs : ∀ y, 1 ≤ ‖y‖ → K y = 0) {f : Torus → E} (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → ‖f z‖ ≤ M) (ha : a ∈ Icc 0 t) :
    ‖mean K a f x‖ ≤ mass K * M := by
  rw [mean,mass,← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((hK.integrable_of_hasCompactSupport hc).norm.mul_const M) (ae_of_all _ fun y => ?_)
  rw [norm_smul]
  rcases lt_or_ge ‖y‖ 1 with hy | hy
  · have hx := (flatDist_scale x y ha.1).trans
      (mul_le_mul_of_nonneg_right ha.2 (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left
      (h _ (hx.trans_lt (mul_lt_of_lt_one_right ht hy))) (norm_nonneg _)
  rw [hs y hy,norm_zero,zero_mul,zero_mul]

theorem dir_potential_zero (v y : Vec) (hy : 1 ≤ ‖y‖) : dir v potential y = 0 := by
  have hs : y ∉ Function.support weight := by
    rw [weight_support,mem_ball_zero_iff]
    exact not_lt.mpr hy
  rw [dir_potential,Function.notMem_support.mp hs,neg_zero,zero_mul]

theorem norm_mean_sub_slice (hu : SmoothSlice u) (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice u z‖ ≤ M) :
    ‖mean weight t u x - u x‖ ≤ t^2/2 * (mass potential * M) := by
  rw [mean_sub_slice hu]
  have hc : Continuous (fun a : ℝ => a * (mass potential * M)) := by fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le ht.le
    (g := fun a => a * (mass potential * M)) (ae_of_all _ fun a ha => ?_)
    (hc.intervalIntegrable _ _)).trans_eq ?_
  · rw [norm_smul,Real.norm_of_nonneg ha.1.le]
    exact mul_le_mul_of_nonneg_left
      (norm_mean_local potential_smooth.continuous potential_compact
        (fun _ hy => potential_zero hy) ht h (Ioc_subset_Icc_self ha)) ha.1.le
  · rw [intervalIntegral.integral_mul_const,integral_id]
    ring

theorem norm_slice_le_mean (hu : SmoothSlice u) (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice u z‖ ≤ M) :
    ‖u x‖ ≤ ‖mean weight t u x‖ + t^2/2 * (mass potential * M) := by
  have he := norm_mean_sub_slice hu ht h
  rw [norm_sub_rev] at he
  exact (norm_le_norm_sub_add (u x) (mean weight t u x)).trans
    ((add_le_add_left he _).trans_eq (add_comm _ _))

theorem norm_direction_le_mean (hu : SmoothSlice u) (ht : 0 < t)
    (h : ∀ z, flatDist z x < t → ‖laplacianSlice u z‖ ≤ M) (v : Vec) :
    t * ‖fderiv ℝ (u ∘ wrap) (rep x) v‖ ≤
      ‖mean (dir v weight) t u x‖ + t^2 * (mass (dir v potential) * M) := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun a => mean (dir v potential) a (laplacianSlice u) x)
    (fun a ha => norm_mean_local (contDiff_dir _ potential_smooth).continuous
      (dir_compact potential_compact _) (dir_potential_zero _) ht h
      (Ioc_subset_Icc_self (by rwa [uIoc_of_le ht.le] at ha)))
  rw [sub_zero,abs_of_nonneg ht.le] at he
  rw [← Real.norm_of_nonneg ht.le,← norm_smul,mean_direction hu,Real.norm_of_nonneg ht.le]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg,norm_smul,Real.norm_of_nonneg ht.le]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left he ht.le).trans_eq (by ring))
end CriticalNS.HarmonicMean
