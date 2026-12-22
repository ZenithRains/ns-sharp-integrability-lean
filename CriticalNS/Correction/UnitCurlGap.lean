module

public import CriticalNS.Correction.BogovskiiGapScale
public import CriticalNS.Correction.UnitTestDual
public import CriticalNS.Vortex.CurveVolume
public import CriticalNS.Vortex.ResidualCutoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 线段旋度转置的分离界。先保留任意方向，再专门取坐标偏导。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open Set Metric MeasureTheory Hill Bogovskii Chart Rotations
open scoped ContDiff Real Topology

variable {r b δ : ℝ} {u : Slice} {x : Torus}

theorem dirs_period_wrap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Vec → F}
    (hb : b < 1/2) (hs : tsupport g ⊆ closedBall 0 b) (l : List Vec) :
    dirs l (period g ∘ wrap) = period (dirs l g) ∘ wrap := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [dirs_cons,ih,dirs_cons]
    funext y
    have ht := (tsupport_dirs g l).trans hs
    rw [dir,show period (dirs l g) ∘ wrap = periodSum (dirs l g) from funext (period_wrap _),
      fderiv_periodSum hb ht,Function.comp_apply,period_eq_rep hb ((tsupport_dir _ _).trans ht)]
    rfl

theorem dirs_axis_wrap (hu : SmoothSlice u) (js : List Axis) :
    dirs (js.map axis) (u ∘ wrap) = (partialsSlice js u) ∘ wrap := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    rw [List.map_cons,dirs_cons,ih,partialsSlice_cons]
    exact funext fun y => fderiv_wrap_axis (smooth_partialsSlice hu js) y i

theorem product_axes (js : List Axis) : ((js.map axis).map norm).prod = 1 := by
  induction js with
  | nil => rfl
  | cons i js ih => rw [List.map_cons,List.map_cons,List.prod_cons,axis_norm,ih,one_mul]

theorem compactVectorLift_gap (hsep : ∀ z, flatDist z x < δ → u z = 0) :
    ∀ y ∈ tsupport (compactVectorLift u), δ ≤ ‖y-rep x‖ := by
  have hs : tsupport (compactVectorLift u) ⊆ {y | δ ≤ ‖y-rep x‖} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop))
    intro y hy
    change δ ≤ ‖y-rep x‖
    apply le_of_not_gt
    intro he
    have h := flatDist_wrap_le y (rep x)
    rw [wrap_rep,dist_eq_norm] at h
    exact hy (by rw [compactVectorLift_apply,hsep _ (h.trans_lt he),ite_self])
  exact fun _ hy => hs hy

theorem compactVectorLift_mass (hb : b < 1/2) (hs : ∀ z, b < flatDist z 0 → u z = 0) :
    mass (compactVectorLift u) = ∫ z, ‖u z‖ ∂dx := by
  have he := integral_local_rep (g := fun y => ‖compactVectorLift u y‖) hb (by
    intro y hy
    have hn : y ∉ tsupport (compactVectorLift u) := fun hm =>
      hy.not_ge (by simpa only [mem_closedBall,dist_zero_right] using (compactVectorLift_support hs hm))
    rw [image_eq_zero_of_notMem_tsupport hn,norm_zero])
  rw [mass,← he]
  simp only [compactVectorLift_rep hb hs]

theorem dirs_unitCurlAdj_gap (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ z, b < flatDist z 0 → u z = 0)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hsep : ∀ z, flatDist z x < δ*(r/16+b) → u z = 0)
    (l : List Vec) (i : Axis) :
    ‖dirs l (unitCurlAdj hr u ∘ wrap) (rep x) i‖ ≤
      gapCost id δ (b/r) 0 l.length * (l.map norm).prod / r^(l.length+2) *
        (2 * ∫ z, ‖u z‖ ∂dx) := by
  have h := curlAdj_lift_support hr h₀ hs
  rw [unitCurlAdj_eq_period hr h₀ hb hs,dirs_period_wrap hb h,Function.comp_apply,wrap_rep,
    period_eq_rep hb ((tsupport_dirs _ _).trans h),← compactVectorLift_mass hb hs]
  exact norm_dirs_curlAdj_gap hr (by linarith) (compactVectorLift_smooth hb hu hs)
    (compactVectorLift_support hs) hδ h₁ (compactVectorLift_gap hsep) l i

theorem partials_unitCurlAdj_gap (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ z, b < flatDist z 0 → u z = 0)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hsep : ∀ z, flatDist z x < δ*(r/16+b) → u z = 0)
    (js : List Axis) (i : Axis) :
    ‖partialsSlice js (unitCurlAdj hr u) x i‖ ≤
      gapCost id δ (b/r) 0 js.length / r^(js.length+2) * (2 * ∫ z, ‖u z‖ ∂dx) := by
  have h := dirs_unitCurlAdj_gap hr h₀ hb hu hs hδ h₁ hsep (js.map axis) i
  rwa [dirs_axis_wrap (unitCurlAdj_smooth hr h₀ hb hu hs),Function.comp_apply,wrap_rep,
    List.length_map,product_axes,mul_one] at h

theorem dirs_congr_germ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Vec → F} {y : Vec} (he : f =ᶠ[𝓝 y] g) (l : List Vec) :
    dirs l f =ᶠ[𝓝 y] dirs l g := by
  induction l with
  | nil => exact he
  | cons v l ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with z hz
    exact congrArg (fun T : Vec →L[ℝ] F => T v) hz

theorem dirs_congr_ball {v : Slice} {a : ℝ}
    (h : ∀ z, flatDist z 0 ≤ a → u z = v z) (hx : flatDist x 0 < a) (l : List Vec) :
    dirs l (u ∘ wrap) (rep x) = dirs l (v ∘ wrap) (rep x) := by
  have hc := (continuous_flatDist 0).comp wrap_continuous
  have he : (u ∘ wrap) =ᶠ[𝓝 (rep x)] (v ∘ wrap) := by
    have hx' : flatDist (wrap (rep x)) 0 < a := by rwa [wrap_rep]
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx')] with y hy
    exact h _ (le_of_lt hy)
  exact (dirs_congr_germ he l).eq_of_nhds
end CriticalNS.Fourier
