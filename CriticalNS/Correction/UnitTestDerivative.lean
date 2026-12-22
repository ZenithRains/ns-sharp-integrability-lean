module

public import CriticalNS.Correction.UnitResidual
public import CriticalNS.Correction.BogovskiiRayNorm
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! 环面测试局域化的一阶导数。在截断支撑内对完整公式求导，支撑外由局部为零处理。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open Set MeasureTheory Metric Chart Bogovskii Rotations Filter Hill
open scoped ContDiff Topology

variable {r b : ℝ} {χ : Torus → ℝ} {φ : Slice}

theorem partialSlice_rep_local (hφ : SmoothSlice φ) {x : Torus} {V : Vec → Vec}
    (he : φ ∘ wrap =ᶠ[𝓝 (rep x)] V) (j : Axis) :
    partialSlice j φ x = dir (axis j) V (rep x) := by
  rw [dir,← he.fderiv_eq,fderiv_wrap_axis hφ,wrap_rep]

theorem dir_wrap_axis (hφ : SmoothSlice φ) (x : Torus) (j : Axis) :
    dir (axis j) (φ ∘ wrap) (rep x) = partialSlice j φ x := by
  rw [dir,fderiv_wrap_axis hφ,wrap_rep]

theorem dir_smul_vec {η : Vec → ℝ} {U : Vec → Vec}
    (hη : ContDiff ℝ ∞ η) (hU : ContDiff ℝ ∞ U) (v y : Vec) :
    dir v (fun z => η z • U z) y = dir v η y • U y + η y • dir v U y := by
  change fderiv ℝ (η • U) y v = _
  rw [((hη.differentiable (by simp) y).hasFDerivAt.smul
    (hU.differentiable (by simp) y).hasFDerivAt).fderiv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,dir]
  abel

theorem dir_cross_vec {G U : Vec → Vec} (hG : ContDiff ℝ ∞ G)
    (hU : ContDiff ℝ ∞ U) (v y : Vec) :
    dir v (fun z => crossVec (G z) (U z)) y =
      crossVec (dir v G y) (U y) + crossVec (G y) (dir v U y) := by
  have h := (crossL.hasFDerivAt.comp y ((hG.differentiable (by simp) y).hasFDerivAt)).clm_apply
    (hU.differentiable (by simp) y).hasFDerivAt
  change fderiv ℝ (fun z => (crossL ∘ G) z (U z)) y v = _
  rw [h.fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    Function.comp_apply,dir,crossL_apply]
  abel

theorem partialSlice_unitTest (hr : 0 < r) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hφ : SmoothSlice φ)
    (j : Axis) (x : Torus) (hx : flatDist x 0 < 1/2) :
    partialSlice j (unitTest hr χ φ) x =
      (partialX j χ x • φ x + χ x • partialSlice j φ x) +
      (crossVec (partialSlice j (gradientX χ) x) (curlLift (density hr) (φ ∘ wrap) (rep x)) +
       crossVec (gradientX χ x) (dir (axis j) (curlLift (density hr) (φ ∘ wrap)) (rep x))) := by
  let A := fun y => (χ ∘ wrap) y • (φ ∘ wrap) y
  let B := fun y => crossVec ((gradientX χ ∘ wrap) y) (curlLift (density hr) (φ ∘ wrap) y)
  have he : unitTest hr χ φ ∘ wrap =ᶠ[𝓝 (rep x)] A + B := by
    have h : ‖rep x‖ < 1/2 := by rwa [rep_norm]
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
    rw [Function.comp_apply,unitTest,rep_wrap (cube_of_norm_lt hy)]
    rfl
  have hη := Damped.smooth_wrap hχ
  have hU := smooth_curlLift_wrap hr hφ
  have hG := smooth_slice_wrap (smooth_gradientX hχ)
  have hA : ContDiff ℝ ∞ A := hη.smul (smooth_slice_wrap hφ)
  have hB : ContDiff ℝ ∞ B := contDiff_cross.comp (hG.prodMk hU)
  have hχ' : dir (axis j) (χ ∘ wrap) (rep x) = partialX j χ x := by
    rw [dir,← partialX_lift (g := χ) (v := χ ∘ wrap) (fun _ => rfl) (hη.differentiable (by simp)),wrap_rep]
  rw [partialSlice_rep_local (unitTest_smooth hr hb hχ hc hφ) he,dir,
    fderiv_add (hA.differentiable (by simp) _) (hB.differentiable (by simp) _),add_apply]
  change dir (axis j) A (rep x) + dir (axis j) B (rep x) = _
  rw [dir_smul_vec hη (smooth_slice_wrap hφ),dir_cross_vec hG hU,hχ',dir_wrap_axis hφ,
    dir_wrap_axis (smooth_gradientX hχ)]
  simp only [Function.comp_apply,wrap_rep]

theorem partialSlice_outside (hs : ∀ x, b < flatDist x 0 → φ x = 0)
    (j : Axis) (x : Torus) (hx : b < flatDist x 0) : partialSlice j φ x = 0 := by
  ext i
  exact partialX_outside (component_outside hs i) hx j

variable {M N : ℝ}

theorem norm_curlLift_rep (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M)
    (x : Torus) (hx : flatDist x 0 ≤ b) :
    ‖curlLift (density hr) (φ ∘ wrap) (rep x)‖ ≤ M*(flatDist x 0+r/16)/2 := by
  rw [← rep_norm]
  apply norm_curlLift_le hr h₀ _ (by rwa [rep_norm])
  intro y hy
  have h := flatDist_wrap_le y 0
  rw [wrap_zero,dist_zero_right] at h
  exact hM _ (h.trans hy)

theorem norm_dir_curlLift_rep (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hφ : SmoothSlice φ) (j : Axis) (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M)
    (hN : ∀ z, flatDist z 0 ≤ b → ‖partialSlice j φ z‖ ≤ N)
    (x : Torus) (hx : flatDist x 0 ≤ b) :
    ‖dir (axis j) (curlLift (density hr) (φ ∘ wrap)) (rep x)‖ ≤
      M/2 + N*(flatDist x 0+r/16)/3 := by
  have hh (y : Vec) (hy : ‖y‖ ≤ b) : flatDist (wrap y) 0 ≤ b := by
    have h := flatDist_wrap_le y 0
    rw [wrap_zero,dist_zero_right] at h
    exact h.trans hy
  have h := norm_dir_curlLift_le hr h₀ (smooth_slice_wrap hφ) (axis j)
    (fun y hy => hM _ (hh y hy)) (N := N) (y := rep x) (by
      intro y hy
      rw [dir,fderiv_wrap_axis hφ]
      exact hN _ (hh y hy)) (by rwa [rep_norm])
  simpa only [axis_norm,mul_one,rep_norm] using h

theorem norm_unitTest_remainder (hr : 0 < r) (h₀ : r/16 ≤ b)
    (χ : Torus → ℝ) (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M)
    (x : Torus) (hx : flatDist x 0 ≤ b) :
    ‖unitTest hr χ φ x - χ x • φ x‖ ≤ ‖gradientX χ x‖ * (M*(flatDist x 0+r/16)/2) := by
  rw [unitTest,add_sub_cancel_left]
  exact (norm_crossVec_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_curlLift_rep hr h₀ hM x hx) (norm_nonneg _))

theorem norm_unitTest_le (hr : 0 < r) (h₀ : r/16 ≤ b)
    (χ : Torus → ℝ) (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M)
    (x : Torus) (hx : flatDist x 0 ≤ b) :
    ‖unitTest hr χ φ x‖ ≤ |χ x| * ‖φ x‖ + ‖gradientX χ x‖ * (M*(flatDist x 0+r/16)/2) := by
  rw [unitTest]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_smul _ _).trans_le (by rw [Real.norm_eq_abs])
  · exact (norm_crossVec_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_curlLift_rep hr h₀ hM x hx) (norm_nonneg _))

theorem norm_partialSlice_unitTest (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hφ : SmoothSlice φ)
    (j : Axis) (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M)
    (hN : ∀ z, flatDist z 0 ≤ b → ‖partialSlice j φ z‖ ≤ N)
    (x : Torus) (hx : flatDist x 0 ≤ b) :
    ‖partialSlice j (unitTest hr χ φ) x‖ ≤
      (|partialX j χ x| * ‖φ x‖ + |χ x| * ‖partialSlice j φ x‖) +
      (‖partialSlice j (gradientX χ) x‖ * (M*(flatDist x 0+r/16)/2) +
       ‖gradientX χ x‖ * (M/2+N*(flatDist x 0+r/16)/3)) := by
  rw [partialSlice_unitTest hr hb hχ hc hφ j x (hx.trans_lt hb)]
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _ |>.trans_eq ?_)
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
  · rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  · exact (norm_crossVec_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_curlLift_rep hr h₀ hM x hx) (norm_nonneg _))
  · exact (norm_crossVec_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_dir_curlLift_rep hr h₀ hφ j hM hN x hx) (norm_nonneg _))
end CriticalNS.Fourier
