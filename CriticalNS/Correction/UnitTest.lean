module

public import CriticalNS.Vortex.UnitLocalization
public import CriticalNS.Correction.BogovskiiCurlRay
public import CriticalNS.Foundation.VectorPotential
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Ring

/-! 环面上测试场的局域化。仅在乘上紧支撑截断后周期化，避免跨基本域边界求导。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open Set MeasureTheory Metric Chart Bogovskii Hill
open scoped ContDiff RealInnerProductSpace

variable {r b : ℝ} {χ : Torus → ℝ} {φ : Slice} {H : Vec → Vec}

def unitTest (hr : 0 < r) (χ : Torus → ℝ) (φ : Slice) (x : Torus) : Vec :=
  χ x • φ x + crossVec (gradientX χ x) (curlLift (density hr) (φ ∘ wrap) (rep x))

theorem smooth_slice_wrap (hφ : SmoothSlice φ) : ContDiff ℝ ∞ (φ ∘ wrap) :=
  ContDiff.comp (g := fun y => φ (project y)) hφ.contDiff PiLp.contDiff_ofLp

theorem solenoidal_wrap (hφ : SmoothSlice φ) (hd : divergenceX φ = 0) :
    Solenoidal (φ ∘ wrap) := by
  intro y
  rw [Bogovskii.div, ← Damped.trace_coord, Damped.trace_wrap hφ, hd]
  rfl

theorem curlX_period (hb : b < 1/2) (hs : tsupport H ⊆ closedBall 0 b)
    (hH : ContDiff ℝ ∞ H) (x : Torus) :
    curlX (period H) x = Bogovskii.curl H (rep x) := by
  have he (i : Axis) : partialSlice i (period H) x = dir (axis i) H (rep x) := by
    rw [partialSlice_period hb hs hH,period_eq_rep hb ((tsupport_dir _ _).trans hs)]
  ext i
  rw [curlX_apply, ← partialSlice_apply, ← partialSlice_apply, he, he]
  rfl

theorem curl_smul_euclidean {η : Vec → ℝ} (hη : ContDiff ℝ ∞ η)
    (hH : ContDiff ℝ ∞ H) (y : Vec) :
    Bogovskii.curl (η • H) y = η y • Bogovskii.curl H y +
      crossVec (WithLp.toLp 2 fun i => dir (axis i) η y) (H y) := by
  ext i
  rw [Bogovskii.curl, ((hη.differentiable (by simp) y).hasFDerivAt.smul
    (hH.differentiable (by simp) y).hasFDerivAt).fderiv]
  simp only [Bogovskii.curl,curlL_apply,cross_coord,add_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,dir]
  ring

theorem gradient_compactLift (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (x : Torus) :
    (WithLp.toLp 2 fun i => dir (axis i) (compactLift χ) (rep x)) = gradientX χ x := by
  ext i
  change dir (axis i) (compactLift χ) (rep x) = partialX i χ x
  rw [dir_compactLift hb hχ hc,compactLift_rep hb (fun _ hx => partialX_outside hc hx i)]

theorem smooth_curlLift_wrap (hr : 0 < r) (hφ : SmoothSlice φ) :
    ContDiff ℝ ∞ (curlLift (density hr) (φ ∘ wrap)) :=
  contDiff_curlLift (density_smooth hr) (density_tsupport hr).subset (smooth_slice_wrap hφ)

theorem unitTest_smooth (hr : 0 < r) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hφ : SmoothSlice φ) :
    SmoothSlice (unitTest hr χ φ) := by
  let G := compactVectorLift (gradientX χ)
  let U := curlLift (density hr) (φ ∘ wrap)
  let V := fun y => crossVec (G y) (U y)
  have hg : ∀ x, b < flatDist x 0 → gradientX χ x = 0 :=
    fun _ hx => gradientX_outside hc hx
  have hG : ContDiff ℝ ∞ G := compactVectorLift_smooth hb (smooth_gradientX hχ) hg
  have hV : ContDiff ℝ ∞ V := contDiff_cross.comp (hG.prodMk (smooth_curlLift_wrap hr hφ))
  have hs : tsupport V ⊆ closedBall 0 b := by
    refine closure_minimal (fun y hy => compactVectorLift_support hg (subset_tsupport _ ?_))
      isClosed_closedBall
    intro h
    apply hy
    change crossL (compactVectorLift (gradientX χ) y) (U y) = 0
    rw [h,map_zero]
    rfl
  have he : unitTest hr χ φ = (fun x => χ x • φ x) + period V := by
    funext x
    rw [Pi.add_apply,period_eq_rep hb hs]
    simp only [V,G,compactVectorLift_rep hb hg,unitTest,U]
  rw [he]
  have h : SmoothSlice (fun x => χ x • φ x) := fun i => ContDiff.mul hχ (hφ i)
  exact h.add (smooth_period_slice hb hs hV)

theorem unitTest_outside (hr : 0 < r) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (φ : Slice) (x : Torus) (hx : b < flatDist x 0) : unitTest hr χ φ x = 0 := by
  rw [unitTest,hc x hx,zero_smul,zero_add,gradientX_outside hc hx,← crossL_apply,map_zero]
  rfl

theorem gradientX_inside {a : ℝ} (hi : ∀ x, flatDist x 0 < a → χ x = 1)
    {x : Torus} (hx : flatDist x 0 < a) : gradientX χ x = 0 := by
  have hs : tsupport (fun y => χ y - 1) ⊆ {y | a ≤ flatDist y 0} :=
    closure_minimal (fun y hy => le_of_not_gt (fun hh => hy (sub_eq_zero.mpr (hi y hh))))
      (isClosed_le continuous_const (continuous_flatDist 0))
  ext i
  have h := partialX_of_notMem_tsupport (fun hm => hx.not_ge (hs hm)) i
  rw [partialX_sub_const] at h
  exact h

theorem unitTest_inside (hr : 0 < r) {a : ℝ} (hi : ∀ x, flatDist x 0 < a → χ x = 1)
    (φ : Slice) (x : Torus) (hx : flatDist x 0 < a) : unitTest hr χ φ x = φ x := by
  rw [unitTest,hi x hx,one_smul,gradientX_inside hi hx,← crossL_apply,map_zero]
  exact add_zero _

def unitTestPotential (hr : 0 < r) (χ : Torus → ℝ) (φ : Slice) : Slice :=
  period (compactLift χ • curlLift (density hr) (φ ∘ wrap))

theorem compactLift_smul_support (hc : ∀ x, b < flatDist x 0 → χ x = 0) (H : Vec → Vec) :
    tsupport (compactLift χ • H) ⊆ closedBall 0 b := by
  refine closure_minimal (fun y hy => ?_) isClosed_closedBall
  rw [mem_closedBall,dist_zero_right]
  refine le_of_not_gt fun h => hy ?_
  change compactLift χ y • H y = 0
  rw [compactLift_zero hc h,zero_smul]

theorem unitTestPotential_smooth (hr : 0 < r) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hφ : SmoothSlice φ) :
    SmoothSlice (unitTestPotential hr χ φ) :=
  smooth_period_slice hb (compactLift_smul_support hc _)
    ((compactLift_smooth hb hχ hc).smul (smooth_curlLift_wrap hr hφ))

theorem unitTest_eq_curlX (hr : 0 < r) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hφ : SmoothSlice φ) (hd : divergenceX φ = 0) :
    unitTest hr χ φ = curlX (unitTestPotential hr χ φ) := by
  funext x
  have hη := compactLift_smooth hb hχ hc
  have hU := smooth_curlLift_wrap hr hφ
  rw [unitTestPotential,curlX_period hb (compactLift_smul_support hc _) (hη.smul hU),
    curl_smul_euclidean hη hU,compactLift_rep hb hc,gradient_compactLift hb hχ hc,
    curl_curlLift hr (smooth_slice_wrap hφ) (solenoidal_wrap hφ hd),Function.comp_apply,wrap_rep]
  rfl

theorem unitTest_divergence (hr : 0 < r) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hφ : SmoothSlice φ) (hd : divergenceX φ = 0) :
    divergenceX (unitTest hr χ φ) = 0 := by
  rw [unitTest_eq_curlX hr hb hχ hc hφ hd]
  exact divergenceX_curlX (unitTestPotential_smooth hr hb hχ hc hφ)

theorem unitTest_integral (hr : 0 < r) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hφ : SmoothSlice φ) (hd : divergenceX φ = 0) :
    (∫ x, unitTest hr χ φ x ∂dx) = 0 := by
  rw [unitTest_eq_curlX hr hb hχ hc hφ hd]
  exact integral_curlX (unitTestPotential_smooth hr hb hχ hc hφ)

theorem leray_unitTest (hr : 0 < r) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hφ : SmoothSlice φ) (hd : divergenceX φ = 0) :
    leray (unitTest hr χ φ) = unitTest hr χ φ := by
  rw [unitTest_eq_curlX hr hb hχ hc hφ hd]
  exact leray_curlX (unitTestPotential_smooth hr hb hχ hc hφ)
end CriticalNS.Fourier
