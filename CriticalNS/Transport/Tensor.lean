module

public import CriticalNS.Foundation.ProjectionSymmetry
public import CriticalNS.Transport.Hill
import Mathlib.Tactic.Ring

/-! 张量取行散度。方向导数与投影在全部光滑向量场上交换。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter
open scoped ContDiff

open Fourier

abbrev TensorField := Axis → Axis → Torus → ℝ

def SmoothTensor (F : TensorField) : Prop := ∀ i j, SmoothScalar (F i j)

def column (F : TensorField) (j : Axis) : Slice := fun x => WithLp.toLp 2 fun i => F i j x

def tensorDiv (F : TensorField) : Slice := ∑ j, partialSlice j (column F j)

def along (ξ : Vec) (u : Slice) : Slice := ∑ j, ξ j • partialSlice j u

def directionalTensor (u : Slice) (ξ : Vec) : TensorField := fun i j x => ξ j * u x i

def isotropic (p : Torus → ℝ) : TensorField := fun i j x => Hill.axis i j * p x

variable {u : Slice} {F G : TensorField} {p : Torus → ℝ}

theorem SmoothTensor.sub (hf : SmoothTensor F) (hg : SmoothTensor G) :
    SmoothTensor (F-G) := fun i j => (hf i j).sub (hg i j)

theorem SmoothTensor.column (hf : SmoothTensor F) (j : Axis) : SmoothSlice (column F j) :=
  fun i => hf i j

theorem SmoothTensor.div (hf : SmoothTensor F) : SmoothSlice (tensorDiv F) :=
  smoothSlice_sum _ (fun j _ => smooth_partialSlice (hf.column j) j)

theorem smooth_along (hu : SmoothSlice u) (ξ : Vec) : SmoothSlice (along ξ u) :=
  smoothSlice_sum _ (fun j _ => (smooth_partialSlice hu j).smul (ξ j))

theorem smooth_directionalTensor (hu : SmoothSlice u) (ξ : Vec) :
    SmoothTensor (directionalTensor u ξ) := fun i _ => contDiff_const.mul (hu i)

theorem smooth_isotropic (hp : SmoothScalar p) : SmoothTensor (isotropic p) :=
  fun _ _ => contDiff_const.mul hp

theorem tensorDiv_apply (F : TensorField) (x : Torus) (i : Axis) :
    tensorDiv F x i = ∑ j, partialX j (F i j) x := by
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (tensorDiv F x) = _
  rw [tensorDiv, Finset.sum_apply, map_sum]
  rfl

theorem along_apply (ξ : Vec) (u : Slice) (x : Torus) (i : Axis) :
    along ξ u x i = ∑ j, ξ j * partialX j (fun y => u y i) x := by
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (along ξ u x) = _
  rw [along, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, map_smul]; rfl

theorem tensorDiv_sub (hf : SmoothTensor F) (hg : SmoothTensor G) :
    tensorDiv (F-G) = tensorDiv F - tensorDiv G := by
  ext x i
  change tensorDiv (F-G) x i = tensorDiv F x i - tensorDiv G x i
  rw [tensorDiv_apply, tensorDiv_apply, tensorDiv_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrFun (partialX_sub (hf i j) (hg i j) j) x

theorem tensorDiv_directionalTensor (hu : SmoothSlice u) (ξ : Vec) :
    tensorDiv (directionalTensor u ξ) = along ξ u := by
  ext x i
  rw [tensorDiv_apply, along_apply]
  exact Finset.sum_congr rfl fun j _ => congrFun (partialX_const_mul (hu i) (ξ j) j) x

theorem tensorDiv_isotropic (hp : SmoothScalar p) : tensorDiv (isotropic p) = gradientX p := by
  ext x i
  rw [tensorDiv_apply]
  change (∑ j, partialX j (fun y => Hill.axis i j * p y) x) = partialX i p x
  simp_rw [partialX_const_mul hp]
  simp [Hill.axis_apply]

theorem leray_along (hu : SmoothSlice u) (ξ : Vec) :
    leray (along ξ u) = along ξ (leray u) := by
  unfold along
  rw [leray_sum _ (w := fun j => ξ j • partialSlice j u)
    (fun j _ => (smooth_partialSlice hu j).smul _)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [leray_smul (smooth_partialSlice hu j), leray_partialSlice hu]

theorem project_travel (hF : SmoothTensor F) (hu : SmoothSlice u) (hp : SmoothScalar p)
    (ξ : Vec) (hd : tensorDiv (F - directionalTensor u ξ - isotropic p) = 0) :
    leray (tensorDiv F) = along ξ (leray u) := by
  rw [tensorDiv_sub (hF.sub (smooth_directionalTensor hu ξ)) (smooth_isotropic hp),
    tensorDiv_sub hF (smooth_directionalTensor hu ξ), tensorDiv_directionalTensor hu,
    tensorDiv_isotropic hp, sub_eq_zero] at hd
  rw [← leray_along hu, ← sub_eq_zero, ← leray_sub hF.div (smooth_along hu ξ), hd, leray_gradientX hp]


end CriticalNS
