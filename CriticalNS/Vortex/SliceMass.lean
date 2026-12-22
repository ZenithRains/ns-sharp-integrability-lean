module

public import CriticalNS.Vortex.UnitLocalization
import CriticalNS.Foundation.SobolevApprox

/-!
向量偏导取欧氏范数的 L¹ 质量。旋度原像的转置按坐标轴叉积相加，
每个标量输入只计一次线段算子的向量质量。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii
open scoped Real

variable {u v : Slice} {r b : ℝ}

def sliceMass (js : List Axis) (u : Slice) : ℝ := ∫ x, ‖partialsSlice js u x‖ ∂dx

theorem sliceMass_smul (hu : SmoothSlice u) (a : ℝ) (js : List Axis) :
    sliceMass js (a • u) = |a| * sliceMass js u := by
  simp only [sliceMass, partialsSlice_smul hu, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    integral_const_mul]

theorem sliceMass_sub_le (hu : SmoothSlice u) (hv : SmoothSlice v) (js : List Axis) :
    sliceMass js (u-v) ≤ sliceMass js u + sliceMass js v := by
  have hi := (smooth_partialsSlice hu js).integrable.norm
  have hj := (smooth_partialsSlice hv js).integrable.norm
  simp only [sliceMass, partialsSlice_sub hu hv, Pi.sub_apply]
  rw [← integral_add hi hj]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.add hj)
    (ae_of_all _ fun _ => norm_sub_le _ _)

theorem sliceMass_sum_le {ι : Type*} [Fintype ι] {V : ι → Slice}
    (hV : ∀ i, SmoothSlice (V i)) (js : List Axis) :
    sliceMass js (∑ i, V i) ≤ ∑ i, sliceMass js (V i) := by
  rw [sliceMass, partialsSlice_sum hV]
  simpa only [sliceMass, physicalL1, one_pow, one_mul] using
    physicalL1_sum_le (D := 1) one_pos (V := fun i => partialsSlice js (V i))
      (fun i => (smooth_partialsSlice (hV i) js).integrable)

theorem sliceMass_components (hu : SmoothSlice u) (js : List Axis) :
    sliceMass js u ≤ ∑ i, partialMass js (fun x => u x i) := by
  have hi (i : Axis) := integrable_partialMass (hu i) js
  simp only [partialMass]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun i _ => hi i)) (ae_of_all _ fun x => ?_)
  simpa only [partialsSlice_apply] using norm_three_le_sum (partialsSlice js u x)

theorem sum_axis_cross_apply (w : Axis → Vec) (i : Axis) :
    (∑ j, crossVec (Hill.axis j) (w j)) i =
      w (i+1) (i+2) - w (i+2) (i+1) := by
  have he : (∑ j, crossVec (Hill.axis j) (w j)) i =
      ∑ j, crossVec (Hill.axis j) (w j) i :=
    map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (fun j => crossVec (Hill.axis j) (w j)) Finset.univ
  rw [he]
  change (∑ j, crossProduct (Hill.axis j).ofLp (w j).ofLp i) = _
  simp [cross_apply_cyclic, Finset.sum_sub_distrib, ite_mul]

theorem partials_unitCurlAdj (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (js : List Axis) (x : Torus) :
    partialsSlice js (unitCurlAdj hr u) x =
      ∑ j, crossVec (Hill.axis j) (partialsSlice js (localSegment hr id (fun y => u y j)) x) := by
  have ht (j : Axis) := localSegment_smooth hr h₀ hb contDiff_id (hu j) (component_outside hs j)
  ext i
  rw [partialsSlice_apply, sum_axis_cross_apply, partialsSlice_apply, partialsSlice_apply]
  exact congrFun (partials_sub (ht (i+1) (i+2)) (ht (i+2) (i+1)) js) x

theorem sliceMass_unitCurlAdj (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (js : List Axis) :
    sliceMass js (unitCurlAdj hr u) ≤
      ∑ j, sliceMass js (localSegment hr id (fun y => u y j)) := by
  have hi (j : Axis) := (smooth_partialsSlice
    (localSegment_smooth hr h₀ hb contDiff_id (hu j) (component_outside hs j)) js).integrable.norm
  unfold sliceMass
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun j _ => hi j)) (ae_of_all _ fun x => ?_)
  change ‖partialsSlice js (unitCurlAdj hr u) x‖ ≤ ∑ j, ‖partialsSlice js (localSegment hr id (fun y => u y j)) x‖
  rw [partials_unitCurlAdj hr h₀ hb hu hs]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (norm_crossVec_le _ _).trans_eq (by rw [Hill.axis_norm, one_mul])

end CriticalNS.Fourier
