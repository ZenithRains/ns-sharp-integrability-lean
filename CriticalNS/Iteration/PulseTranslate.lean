module

public import CriticalNS.Iteration.PulseSlope
public import CriticalNS.Vortex.OrbitFlow
public import CriticalNS.Vortex.ResidualCutoff
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 带漂移脉冲的真实时间导数。先在环面上对任意光滑剖面作平移，
再把欧氏中心方程代入。平移坐标的长度倍率 l 只出现一次。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


open Chart CriticalNS.Fourier Rotations Hill
variable {l r a b t d : ℝ} {u : Slice} {X : ℝ → Vec} {A : ℝ → ℝ}
    {K : Hill.Kernel} {V : Velocity} {ξ : Vec}

def shifted (u : Slice) (p : Torus) : Slice := fun x => u (x-p)

theorem shifted_smooth (hu : SmoothSlice u) (p : Torus) : SmoothSlice (shifted u p) := by
  intro i
  simpa only [shifted,sub_eq_add_neg] using smooth_translate (hu i) (-p)

theorem shifted_partial (u : Slice) (p : Torus) (j : Axis) :
    partialSlice j (shifted u p) = shifted (partialSlice j u) p := by
  ext x i
  simpa only [partialSlice_apply,shifted,sub_eq_add_neg] using
    congrFun (partialX_translate (fun y => u y i) (-p) j) x

theorem shifted_partials (u : Slice) (p : Torus) (L : List Axis) :
    partialsSlice L (shifted u p) = shifted (partialsSlice L u) p := by
  induction L with
  | nil => rfl
  | cons j L ih => rw [partialsSlice_cons,ih,shifted_partial,partialsSlice_cons]

theorem shifted_along (u : Slice) (p : Torus) (v : Vec) :
    along v (shifted u p) = shifted (along v u) p := by
  funext x
  simp only [along,Finset.sum_apply,Pi.smul_apply,shifted_partial]
  rfl

theorem along_smul_input (hu : SmoothSlice u) (A : ℝ) (v : Vec) :
    along v (A • u) = A • along v u := by
  simp only [along,partialSlice_smul hu, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem fderiv_along (hu : SmoothSlice u) (x v : Vec) :
    fderiv ℝ (u ∘ wrap) x v = along v u (wrap x) := by
  have h := congrArg (fderiv ℝ (u ∘ wrap) x) (axis_decomposition v)
  rw [← h]
  simp only [map_sum,map_smul,fderiv_wrap_axis hu,along,Finset.sum_apply,Pi.smul_apply]

theorem shifted_hasDerivAt (hu : SmoothSlice u) {v : Vec} (hX : HasDerivAt X v t)
    (l : ℝ) (x : Torus) :
    HasDerivAt (fun s => shifted u (scaledWrap l (X s)) x)
      (-(l • along v (shifted u (scaledWrap l (X t))) x)) t := by
  have hf : ContDiff ℝ ∞ (u ∘ wrap) :=
    ContDiff.comp (g := fun y => u (project y)) hu.contDiff PiLp.contDiff_ofLp
  have ht : HasDerivAt (fun s => rep x - l • X s) (-(l • v)) t := by
    simpa using ((hX.const_smul l).hasFDerivAt.const_sub (rep x)).hasDerivAt
  have h := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ht
  rw [map_neg,map_smul,fderiv_along hu] at h
  simp only [Function.comp_def,wrap_sub,wrap_rep] at h
  rw [shifted_along]
  exact h

theorem scaled_shift_hasDerivAt (hu : SmoothSlice u) {v : Vec} (hX : HasDerivAt X v t)
    (hA : HasDerivAt A d t) (l : ℝ) (x : Torus) :
    HasDerivAt (fun s => A s • shifted u (scaledWrap l (X s)) x)
      (d • shifted u (scaledWrap l (X t)) x -
       l • along v (A t • shifted u (scaledWrap l (X t))) x) t := by
  refine (hA.smul (shifted_hasDerivAt hu hX l x)).congr_deriv ?_
  rw [along_smul_input (shifted_smooth hu _),Pi.smul_apply,smul_neg,smul_comm (A t)]
  abel

def movingInput (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (A : ℝ → ℝ) (X : ℝ → Vec)
    (s : ℝ) : Slice := A s • inputProfile l r K ξ (scaledWrap l (X s))

theorem movingInput_derivative (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (hX : CenterMotion l (Icc a b) V A ξ X) (ht : t ∈ Ioo a b) (hA : HasDerivAt A d t)
    (x : Torus) :
    HasDerivAt (fun s => movingInput l r K ξ A X s x)
      (inputSlope l r K ξ (scaledWrap l (X t)) (A t) d (V t) x) t :=
  scaled_shift_hasDerivAt (smooth_periodInput (mul_pos hl hr) hk ξ) (hX.interior ht) hA l x


end CriticalNS.Pulse
