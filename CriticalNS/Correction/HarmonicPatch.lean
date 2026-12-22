module

public import CriticalNS.Correction.HarmonicJets
public import CriticalNS.Vortex.RadialShell
public import CriticalNS.Vortex.LocalPeriod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 将欧氏局部调和场放入单位环面上的固定小球。平移后直接在小球内取欧氏导数，坐标截断从不接触取值点。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.HarmonicMean

open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier Filter
open scoped RealInnerProductSpace ContDiff Topology


open Radial
variable {f : Vec → ℝ} {x y : Vec} {t M : ℝ}

def cutPatch (f : Vec → ℝ) (x : Vec) (y : Vec) := shell (1/3) (1/12) y * f (x+y)
def patch (f : Vec → ℝ) (x : Vec) := period (cutPatch f x)

theorem cutPatch_support (f : Vec → ℝ) (x : Vec) :
    tsupport (cutPatch f x) ⊆ closedBall 0 (1/3+1/12:ℝ) :=
  (tsupport_mul_subset_left (f := shell (1/3) (1/12)) (g := fun y => f (x+y))).trans
    (shell_support (by norm_num))

theorem patch_smooth (hf : ContDiff ℝ ∞ f) (x : Vec) : SmoothScalar (patch f x) :=
  contDiff_local_period (by norm_num : (1/3+1/12:ℝ) < 1/2) (cutPatch_support _ _)
    ((shell_smooth (by norm_num) (by norm_num)).mul
      (hf.comp (contDiff_const.add contDiff_id)))

theorem patch_eq (f : Vec → ℝ) (x : Vec) (hy : ‖y‖ < 1/3) :
    patch f x (wrap y) = f (x+y) := by
  rw [patch,period_eq_rep (by norm_num : (1/3+1/12:ℝ) < 1/2) (cutPatch_support _ _),
    rep_wrap (cube_of_norm_lt (by linarith)),cutPatch,shell_one (by norm_num) hy.le,one_mul]

theorem patch_partials (hf : ContDiff ℝ ∞ f) (x : Vec) (js : List Axis) (hy : ‖y‖ < 1/3) :
    partials js (patch f x) (wrap y) = dirs (js.map axis) f (x+y) := by
  induction js generalizing y with
  | nil => exact patch_eq f x hy
  | cons i js ih =>
    have h : partials js (patch f x) ∘ wrap =ᶠ[𝓝 y]
        fun z => dirs (js.map axis) f (x + (1:ℝ) • z) := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hy)] with z hz
      rw [one_smul]
      exact ih hz
    rw [partials_cons,← dir_wrap ((patch_smooth hf x).partials js),dir,h.fderiv_eq,
      ← dir,dir_shift (contDiff_dirs hf _),one_smul,one_mul,List.map_cons,dirs_cons]

def euclideanLaplace (f : Vec → ℝ) (x : Vec) :=
  ∑ i, dir (axis i) (dir (axis i) f) x

theorem patch_laplacian (hf : ContDiff ℝ ∞ f) (x : Vec) {z : Torus}
    (hz : flatDist z 0 < 1/3) :
    laplacianX (patch f x) z = euclideanLaplace f (x + rep z) := by
  have hy : ‖rep z‖ < 1/3 := by rwa [rep_norm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [wrap_rep,partials_cons,partials_nil,List.map_cons,List.map_nil,
    dirs_cons,dirs_nil] using patch_partials hf x [i,i] hy

theorem euclidean_jets (hf : ContDiff ℝ ∞ f) (ht : 0 < t) (ht' : t < 1/3)
    (h : ∀ y : Vec, ‖y‖ < t → euclideanLaplace f (x+y) = 0)
    (hb : ∀ y : Vec, ‖y‖ ≤ t → ‖f (x+y)‖ ≤ M) (js : List Axis) :
    t^js.length * ‖dirs (js.map axis) f x‖ ≤ jetMass js.length * M := by
  have hh (z : Torus) (hz : flatDist z 0 < t) : laplacianX (patch f x) z = 0 := by
    rw [patch_laplacian hf x (hz.trans ht')]
    exact h _ (by rwa [rep_norm])
  have hu (z : Torus) (hz : flatDist z 0 ≤ t) : ‖patch f x z‖ ≤ M := by
    have hi : ‖rep z‖ ≤ t := by rwa [rep_norm]
    have he := patch_eq f x (hi.trans_lt ht')
    rw [wrap_rep] at he
    rw [he]
    exact hb _ hi
  have he := patch_partials hf x js (show ‖(0:Vec)‖ < 1/3 by norm_num)
  rw [wrap_zero,add_zero] at he
  rw [← he]
  exact harmonic_jets (patch_smooth hf x) ht hh hu js


theorem euclidean_mean (hf : ContDiff ℝ ∞ f) (ht : 0 < t) (ht' : t < 1/3)
    (h : ∀ y : Vec, ‖y‖ < t → euclideanLaplace f (x+y) = 0) :
    (∫ y, weight y * f (x + t • y)) = f x := by
  have hh (z : Torus) (hz : flatDist z 0 < t) : laplacianX (patch f x) z = 0 := by
    rw [patch_laplacian hf x (hz.trans ht')]
    exact h _ (by rwa [rep_norm])
  have he := harmonic_mean (patch_smooth hf x) ht hh
  have hx := patch_eq f x (show ‖(0:Vec)‖ < 1/3 by norm_num)
  rw [wrap_zero,add_zero] at hx
  refine Eq.trans ?_ (he.trans hx)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [zero_add,smul_eq_mul]
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · have hty : ‖t • y‖ < 1/3 := by
      rw [norm_smul,Real.norm_of_nonneg ht.le]
      exact (mul_le_of_le_one_right ht.le hy).trans_lt ht'
    rw [patch_eq f x hty]
  rw [zero_outside weight_tsupport.subset hy,zero_mul,zero_mul]


theorem dir_symm_of_gradient {F : Axis → Vec → ℝ} {G : Vec → ℝ} {c : Axis → ℝ}
    (hG : ContDiff ℝ ∞ G)
    (h : ∀ i, F i =ᶠ[𝓝 x] fun y => dir (axis i) G y - c i) (i j : Axis) :
    dir (axis j) (F i) =ᶠ[𝓝 x] dir (axis i) (F j) := by
  filter_upwards [(h i).eventuallyEq_nhds,(h j).eventuallyEq_nhds] with y hi hj
  change fderiv ℝ (F i) y (axis j) = fderiv ℝ (F j) y (axis i)
  rw [hi.fderiv_eq,hj.fderiv_eq,fderiv_sub_const,fderiv_sub_const]
  exact congrFun (dir_comm hG (axis j) (axis i)) y

theorem harmonic_of_symm_div {F : Axis → Vec → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (F i))
    (hs : ∀ i j, dir (axis j) (F i) =ᶠ[𝓝 x] dir (axis i) (F j))
    (hd : ∀ y, ∑ j, dir (axis j) (F j) y = 0) (i : Axis) :
    euclideanLaplace (F i) x = 0 := by
  have hz : ∑ j, dir (axis j) (F j) = 0 := by
    funext y
    rw [Finset.sum_apply]
    exact hd y
  have h : dir (axis i) (∑ j, dir (axis j) (F j)) x = 0 := by
    rw [hz]
    simp [dir]
  have h' : ∑ j, dir (axis i) (dir (axis j) (F j)) x = 0 := by
    simpa only [dir,fderiv_sum (fun j _ =>
      (contDiff_dir (axis j) (hf j)).differentiable (by simp) x),
      sum_apply] using h
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h'
  rw [dir_comm (hf j)]
  exact congrArg (fun L : Vec →L[ℝ] ℝ => L (axis j)) (hs i j).fderiv_eq


end CriticalNS.HarmonicMean
