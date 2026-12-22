module

public import CriticalNS.Foundation.TorusFourier
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! 环面沿单个坐标轴的一维切片、平移恒等式与逐轴导数。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.Fourier Set MeasureTheory
open scoped ContDiff

variable {f : Torus → ℝ} {i j : Axis}

def axisSet (j : Axis) (x : Torus) (t : ℝ) : Torus :=
  Function.update x j (t : UnitAddCircle)

theorem axisSet_project (j : Axis) (x : Axis → ℝ) (t : ℝ) :
    axisSet j (project x) t = project (Function.update x j t) := by
  funext i
  by_cases h : i = j
  · subst i; simp [axisSet, project]
  · simp [axisSet, project, Function.update_of_ne h]

theorem smooth_axisSet (hf : SmoothScalar f) (j : Axis) (t : ℝ) :
    SmoothScalar (fun x => f (axisSet j x t)) := by
  have hs : ContDiff ℝ ∞ (fun x : Axis → ℝ => Function.update x j t) := by
    apply contDiff_pi.mpr
    intro i
    by_cases h : i = j
    · subst i; simp only [Function.update_self]; exact contDiff_const
    · simp only [Function.update_of_ne h]; exact contDiff_apply ℝ _ _
  unfold SmoothScalar at hf ⊢
  simp_rw [axisSet_project]
  exact hf.comp hs

theorem axisSet_eq (j : Axis) (x : Torus) (t : ℝ) :
    axisSet j x t = axisSet j x 0 + project (Pi.single j t) := by
  funext i
  by_cases h : i = j
  · subst i; simp [axisSet, project]
  · simp [axisSet, project, Function.update_of_ne h, Pi.single_eq_of_ne h]

theorem hasDerivAt_axisSet (hf : SmoothScalar f) (j : Axis) (x : Torus) (t : ℝ) :
    HasDerivAt (fun s => f (axisSet j x s)) (partialX j f (axisSet j x t)) t := by
  simpa only [← axisSet_eq] using hasDerivAt_shift hf j (axisSet j x 0) t

theorem axisSet_shift (hij : i ≠ j) (x : Torus) (t r : ℝ) :
    axisSet j (x + project (Pi.single i r)) t =
      axisSet j x t + project (Pi.single i r) := by
  funext k
  by_cases h : k = j
  · subst k; simp [axisSet, project, Pi.single_eq_of_ne hij.symm]
  · simp [axisSet, Function.update_of_ne h]

theorem axisSet_comm (hij : i ≠ j) (x : Torus) (s t : ℝ) :
    axisSet i (axisSet j x s) t = axisSet j (axisSet i x t) s :=
  Function.update_comm hij.symm _ _ _

theorem axisSet_idem (i : Axis) (x : Torus) (s t : ℝ) :
    axisSet i (axisSet i x s) t = axisSet i x t :=
  Function.update_idem _ _ _

end CriticalNS.Damped
