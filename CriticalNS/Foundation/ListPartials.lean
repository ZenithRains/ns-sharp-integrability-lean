module

public import CriticalNS.Foundation.ProjectionSymmetry

/-! 环面空间偏导顺序从右至左施加。保留偏导次序，允许直接连接逐阶弱导数。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open Fourier

def partials : List Axis → (Torus → ℝ) → Torus → ℝ
  | [] => id
  | j :: l => fun f ↦ partialX j (partials l f)

@[simp] theorem partials_nil (f : Torus → ℝ) : partials [] f = f := rfl

@[simp] theorem partials_cons (j : Axis) (l : List Axis) (f : Torus → ℝ) :
    partials (j :: l) f = partialX j (partials l f) := rfl

theorem SmoothScalar.partials {f : Torus → ℝ} (hf : SmoothScalar f) (l : List Axis) :
    SmoothScalar (CriticalNS.partials l f) := by
  induction l with
  | nil => exact hf
  | cons j _ ih => exact ih.partialX j

theorem SmoothScalar.hasDerivAt_partials {f : Torus → ℝ} (hf : SmoothScalar f)
    (j : Axis) (l : List Axis) (x : Torus) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ CriticalNS.partials l f (x + project (Pi.single j s)))
      (CriticalNS.partials (j :: l) f (x + project (Pi.single j t))) t :=
  hasDerivAt_shift (hf.partials l) j x t

def partialsSlice : List Axis → Slice → Slice
  | [] => id
  | j :: l => fun u ↦ partialSlice j (partialsSlice l u)

@[simp] theorem partialsSlice_nil (u : Slice) : partialsSlice [] u = u := rfl

@[simp] theorem partialsSlice_cons (j : Axis) (l : List Axis) (u : Slice) :
    partialsSlice (j :: l) u = partialSlice j (partialsSlice l u) := rfl

theorem partialsSlice_apply (l : List Axis) (u : Slice) (x : Torus) (i : Axis) :
    partialsSlice l u x i = partials l (fun y ↦ u y i) x := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih => simp only [partialsSlice_cons, partialSlice_apply, partials_cons, ih]

theorem smooth_partialsSlice {u : Slice} (hu : SmoothSlice u) (l : List Axis) :
    SmoothSlice (partialsSlice l u) := by
  induction l with
  | nil => exact hu
  | cons j _ ih => exact smooth_partialSlice ih j

theorem weakPartial_partialsSlice {u : Slice} (hu : SmoothSlice u) (j : Axis) (l : List Axis) :
    WeakPartial j (partialsSlice l u) (partialsSlice (j :: l) u) :=
  weakPartial_partialSlice (smooth_partialsSlice hu l) j

end CriticalNS
