module

public import CriticalNS.Vortex.CompactPatch
public import CriticalNS.Vortex.BogovskiiCurlAdj
public import CriticalNS.Vortex.OrbitHill
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
将欧氏旋度原像的转置移到单位环面。空间增益按单位坐标计算。
对旋转后的每个标量列先同时旋转两个积分变量，再用叉积的保向性。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii Rotations Set Metric
open scoped Real ContDiff

variable {u : Slice} {f : Torus → ℝ} {r b : ℝ}

def compactVectorLift (u : Slice) (x : Vec) : Vec :=
  WithLp.toLp 2 fun i => compactLift (fun y => u y i) x

theorem compactVectorLift_rep (hb : b < 1/2) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (x : Torus) : compactVectorLift u (rep x) = u x := by
  ext i
  exact compactLift_rep hb (component_outside hs i) x

theorem compactVectorLift_support (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    tsupport (compactVectorLift u) ⊆ closedBall 0 b := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_zero_right]
  refine le_of_not_gt fun h => hx ?_
  ext i
  exact compactLift_zero (component_outside hs i) h

theorem compactVectorLift_smooth (hb : b < 1/2) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    ContDiff ℝ ∞ (compactVectorLift u) :=
  (contDiff_piLp 2).mpr fun i => compactLift_smooth hb (hu i) (component_outside hs i)

def unitCurlAdj (hr : 0 < r) (u : Slice) : Slice :=
  fun x => WithLp.toLp 2 fun i =>
    localSegment hr id (fun y => u y (i+1)) x (i+2) -
    localSegment hr id (fun y => u y (i+2)) x (i+1)

theorem unitCurlAdj_apply (hr : 0 < r) (u : Slice) (x : Torus) (i : Axis) :
    unitCurlAdj hr u x i = localSegment hr id (fun y => u y (i+1)) x (i+2) -
      localSegment hr id (fun y => u y (i+2)) x (i+1) := rfl

theorem curlAdj_lift_support (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    tsupport (curlAdj (density hr) (compactVectorLift u)) ⊆ closedBall 0 b := by
  have hV := compactVectorLift_support hs
  have hc := (isCompact_closedBall _ b).of_isClosed_subset (isClosed_tsupport _) hV
  exact (tsupport_curlAdj (density_compact hr) hc).trans
    (segJoin_subset_convex (convex_closedBall _ _)
      ((density_tsupport hr).subset.trans (closedBall_subset_closedBall h₀)) hV)

theorem unitCurlAdj_eq_period (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    unitCurlAdj hr u = period (curlAdj (density hr) (compactVectorLift u)) := by
  have ht := curlAdj_lift_support hr h₀ hs
  ext x i
  rw [unitCurlAdj_apply, period_eq_rep hb ht, curlAdj_apply, localSegment, localSegment,
    period_eq_rep hb (segmentLift_support hr h₀ (component_outside hs (i+1)) _),
    period_eq_rep hb (segmentLift_support hr h₀ (component_outside hs (i+2)) _)]
  rfl

theorem unitCurlAdj_smooth (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    SmoothSlice (unitCurlAdj hr u) := by
  have h (i : Axis) := localSegment_smooth hr h₀ hb contDiff_id (hu i) (component_outside hs i)
  intro i
  exact ContDiff.sub (h (i+1) (i+2)) (h (i+2) (i+1))

theorem unitCurlAdj_outside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (x : Torus) (hx : b < flatDist x 0) :
    unitCurlAdj hr u x = 0 := by
  ext i
  have h (j : Axis) := localSegment_outside hr h₀ hb id (component_outside hs j) x hx
  rw [unitCurlAdj_apply, h (i+1), h (i+2), PiLp.zero_apply, PiLp.zero_apply, sub_zero,
    PiLp.zero_apply]

theorem compactLift_act (g : Gamma) (f : Torus → ℝ) (x : Vec) :
    compactLift (fun y => f (act g⁻¹ y)) (rotate g x) = compactLift f x := by
  simp only [compactLift, LinearIsometryEquiv.norm_map, wrap_rotate, act_inv_act]

theorem segment_slab_rotate (hr : 0 < r) (g : Gamma) (f : Torus → ℝ) (t : ℝ) (x : Vec) :
    Bogovskii.slab (density hr) (compactLift (fun y => f (act g⁻¹ y))) id t (rotate g x) =
      rotate g (Bogovskii.slab (density hr) (compactLift f) id t x) := by
  let R := (rotate g).toContinuousLinearEquiv
  rw [Bogovskii.slab, Bogovskii.slab, ← (rotate g).measurePreserving.integral_comp
    (rotate g).toMeasurableEquiv.measurableEmbedding
    (fun z => fiber (density hr) (compactLift (fun y => f (act g⁻¹ y))) id t (rotate g x) z)]
  change _ = R (∫ z, fiber (density hr) (compactLift f) id t x z)
  rw [← R.integral_comp_comm]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change fiber _ _ _ _ _ (rotate g z) = rotate g (fiber _ _ _ _ _ z)
  simp only [fiber, id_eq, ← map_smul, ← map_add, density_radial, compactLift_act]

theorem localSegment_push (hr : 0 < r) (w : ℝ → ℝ) (g : Gamma) (f : Torus → ℝ) :
    localSegment hr w (fun y => f (act g⁻¹ y)) = push g (localSegment hr w f) := by
  have he (x : Vec) :
      weighted w (density hr) (compactLift (fun y => f (act g⁻¹ y))) id (rotate g x) =
        rotate g (weighted w (density hr) (compactLift f) id x) := by
    rw [weighted, weighted, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    simp_rw [segment_slab_rotate hr g, ← map_smul]
    exact (rotate g).toLinearIsometry.integral_comp_comm _
  funext x
  obtain ⟨y, rfl⟩ := (actEquiv (A := UnitAddCircle) g).surjective x
  change _ = rotate g (localSegment hr w f (act g⁻¹ (act g y)))
  rw [act_inv_act]
  exact period_rotate g (rotate g).toContinuousLinearEquiv he y

theorem localSegment_sign (hr : 0 < r) (w : ℝ → ℝ) (ε : ℤˣ) (f : Torus → ℝ) :
    localSegment hr w (fun x => ((ε : ℤ) : ℝ) * f x) = ((ε : ℤ) : ℝ) • localSegment hr w f := by
  rcases Int.units_eq_one_or ε with h | h
  · simp [h]
  simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_one_smul]
  exact localSegment_neg hr w f

theorem localSegment_push_component (hr : 0 < r) (w : ℝ → ℝ) (g : Gamma) (u : Slice)
    (x : Torus) (i : Axis) :
    localSegment hr w (fun y => push g u y i) x = ((g.ε i : ℤ) : ℝ) •
      rotate g (localSegment hr w (fun y => u y (g.perm i)) (act g⁻¹ x)) := by
  simp only [push, rotate_apply]
  rw [localSegment_sign, localSegment_push hr w g (fun y => u y (g.perm i))]
  rfl

theorem unitCurlAdj_sum (hr : 0 < r) (u : Slice) (x : Torus) :
    unitCurlAdj hr u x =
      ∑ i, crossVec (EuclideanSpace.single i 1) (localSegment hr id (fun y => u y i) x) := by
  ext i
  let P : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change unitCurlAdj hr u x i = P (∑ j,
    crossVec (EuclideanSpace.single j 1) (localSegment hr id (fun y => u y j) x))
  rw [map_sum]
  change unitCurlAdj hr u x i = ∑ j,
    crossVec (EuclideanSpace.single j 1) (localSegment hr id (fun y => u y j) x) i
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [unitCurlAdj_apply, crossVec, cross_apply] <;> abel

theorem unitCurlAdj_push (hr : 0 < r) (g : Gamma) (u : Slice) :
    unitCurlAdj hr (push g u) = push g (unitCurlAdj hr u) := by
  funext x
  rw [unitCurlAdj_sum, push, unitCurlAdj_sum, map_sum]
  rw [← Equiv.sum_comp g.perm (fun j => rotate g
    (crossVec (EuclideanSpace.single j 1) (localSegment hr id (fun y => u y j) (act g⁻¹ x))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [localSegment_push_component, crossVec_smul_swap, ← rotate_single, rotate_crossVec]

theorem unitCurlAdj_equivariant (hr : 0 < r) (he : Equivariant u) :
    Equivariant (unitCurlAdj hr u) := by
  rw [equivariant_iff_push] at he ⊢
  intro g
  rw [← unitCurlAdj_push, he g]

theorem unitCurlAdj_eq_rep (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (x : Torus) :
    unitCurlAdj hr u x = curlAdj (density hr) (compactVectorLift u) (rep x) := by
  have ht := curlAdj_lift_support hr h₀ hs
  rw [unitCurlAdj_eq_period hr h₀ hb hs, period_eq_rep hb ht]

theorem compactVectorLift_apply (u : Slice) (x : Vec) :
    compactVectorLift u x = if ‖x‖ < 1/2 then u (wrap x) else 0 := by
  ext i
  split <;> simp only [compactVectorLift, compactLift, PiLp.zero_apply] <;>
    first | rw [ite_eq_left (by assumption)] | rw [ite_eq_right (by assumption)]

end CriticalNS.Fourier
