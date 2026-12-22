module

public import CriticalNS.Transport.DampedTorus
public import CriticalNS.Vortex.BogovskiiOperator
public import CriticalNS.Vortex.DirectionEnvelope
public import CriticalNS.Vortex.OrbitGeometry
public import CriticalNS.Vortex.PrimaryWindows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Tensor Moments, Compact Divergence Inversion, and Scaled Tensor Cutoffs

Monograph chapter `CriticalNS.Vortex.CompactInverse` consolidating 10 topological layer sections.
-/

public section
noncomputable section

open MeasureTheory Set Metric
open scoped Real ContDiff

namespace CriticalNS.Fourier

open Rotations Chart Bogovskii

/-!
## Compact Moments

Two compatibility conditions for the compactly supported symmetric divergence
inverse. A row-wise divergence inverse is constructed first and then averaged
over the group; after averaging, the off-diagonal components have zero mean,
so each input to the second divergence inverse also has zero mean. Working
entirely on the torus avoids branch choices for coordinate moments and local
integrations by parts.
-/

section

variable {u : Slice} {M : TensorField} {D b : ℝ} {T : (Torus → ℝ) → Slice}

private theorem equivariant_component_mean_zero (hu : Integrable u dx) (he : Equivariant u) (i : Axis) :
    (∫ x, u x i ∂dx) = 0 := by
  change (∫ x, (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (u x) ∂dx) = 0
  rw [(EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integral_comp_comm hu, he.integral_eq_zero, map_zero]

private theorem EquivariantTensor.offDiagonal_zero (he : EquivariantTensor M) {i j : Axis} (hij : i ≠ j) :
    (∫ x, M i j x ∂dx) = 0 := by
  have hcomp (g : Gamma) : (∫ x, M i j x ∂dx) = ((g.ε i : ℤ) : ℝ) * (((g.ε j : ℤ) : ℝ) *
      ∫ x, M (g.perm i) (g.perm j) x ∂dx) := by
    conv_lhs => rw [← he g]
    simp_rw [pushTensor_apply, integral_const_mul, integral_act]
  have h₁ := hcomp (fromSigns 1 (-1) 1); have h₂ := hcomp (fromSigns 1 1 (-1))
  fin_cases i <;> fin_cases j <;> simp [fromSigns] at hij h₁ h₂ ⊢ <;> linarith

@[expose] def skewEntry (M : TensorField) (i j : Axis) : Torus → ℝ := M i j - M j i

private theorem EquivariantTensor.skewEntry_zero (he : EquivariantTensor M) (hM : SmoothTensor M) (i j : Axis) :
    (∫ x, skewEntry M i j x ∂dx) = 0 := by
  by_cases h : i = j
  · subst j; simp [skewEntry]
  simp only [skewEntry, Pi.sub_apply]
  rw [integral_sub (((hM i j).memLp 1).integrable le_rfl) (((hM j i).memLp 1).integrable le_rfl),
    he.offDiagonal_zero h, he.offDiagonal_zero (Ne.symm h), sub_zero]

/-! Since T solves the divergence equation in unit coordinates, the row potential at physical period D acquires an extra factor of D. -/
@[expose] def rowPotential (D : ℝ) (T : (Torus → ℝ) → Slice) (u : Slice) : TensorField :=
  fun i j x => D * T (fun y => u y i) x j

@[expose] def averagedRows (D : ℝ) (T : (Torus → ℝ) → Slice) (u : Slice) : TensorField :=
  tensorAverage (rowPotential D T u)

private theorem smooth_rowPotential (D : ℝ) (hs : ∀ i, SmoothSlice (T (fun y => u y i))) :
    SmoothTensor (rowPotential D T u) := fun i j => ContDiff.mul contDiff_const (hs i j)

private theorem averagedRows_div (hD : 0 < D) (he : Equivariant u)
    (hs : ∀ i, SmoothSlice (T (fun y => u y i))) (hd : ∀ i, divergenceX (T (fun y => u y i)) = (fun y => u y i)) :
    D⁻¹ • tensorDiv (averagedRows D T u) = u := by
  have hdiv : tensorDiv (rowPotential D T u) = D • u := by
    ext x i; rw [tensorDiv_apply]
    change (∑ j, partialX j (fun y => D * T (fun z => u z i) y j) x) = D * u x i
    simp only [partialX_const_mul (hs i _), ← Finset.mul_sum]
    exact congrArg (D * ·) (congrFun (hd i) x)
  have h : Equivariant (D • u) := fun g x => by simp only [Pi.smul_apply, he g, map_smul]
  rw [averagedRows, tensorDiv_average (smooth_rowPotential D hs), hdiv, h.average_eq_self, inv_smul_smul₀ hD.ne']

private theorem averagedRows_outside (D : ℝ) (ht : ∀ i x, b < flatDist x 0 → T (fun y => u y i) x = 0)
    (x : Torus) (hx : b < flatDist x 0) (i j : Axis) : averagedRows D T u i j x = 0 :=
  congrArg (fun A : StressSpace => A j i) <| tensorAverage_zero_of_radius
    (fun y hy => by
      ext l k; change D * T (fun z => u z k) y l = 0
      rw [ht k y (by rwa [one_mul] at hy), PiLp.zero_apply, mul_zero])
    (by rwa [one_mul])

/-!
## Compact Symmetry

Permuting indices of the third-order tensor so that its row divergence cancels
the skew-symmetric part of the first-order potential. Antisymmetry in the last
two indices ensures that the iterated divergence vanishes. Since the second
right inverse uses unit coordinates, its preceding physical period factor cancels
the subsequent physical derivative factor.
-/

abbrev Tensor3 := Axis → Axis → Axis → Torus → ℝ
private def SmoothTensor3 (C : Tensor3) : Prop := ∀ i j k, SmoothScalar (C i j k)
@[expose] def thirdDiv (C : Tensor3) : TensorField := fun i j x => ∑ k, partialX k (C i j k) x
@[expose] def cyclicTensor (C : Tensor3) : Tensor3 :=
  fun i j k x => (1 / 2) * (C i j k x - C j k i x + C k i j x)
@[expose] def correctedStress (M : TensorField) (C : Tensor3) : TensorField := M - thirdDiv (cyclicTensor C)
@[expose] def skewPotential (T : (Torus → ℝ) → Slice) (M : TensorField) : Tensor3 :=
  fun i j k x => T (skewEntry M i j) x k

variable {C : Tensor3}

private theorem smooth_thirdDiv (hC : SmoothTensor3 C) : SmoothTensor (thirdDiv C) :=
  fun i j => ContDiff.sum fun k _ => (hC i j k).partialX k

private theorem smooth_cyclicTensor (hC : SmoothTensor3 C) : SmoothTensor3 (cyclicTensor C) :=
  fun i j k => contDiff_const.mul (((hC i j k).sub (hC j k i)).add (hC k i j))

private theorem cyclicTensor_skew (hs : ∀ i j k, C i j k = -C j i k) (i j k : Axis) :
    cyclicTensor C i j k = -cyclicTensor C i k j := funext fun x => by
  simp only [cyclicTensor, Pi.neg_apply]; rw [hs i j k, hs j k i, hs k i j]; simp only [Pi.neg_apply]; ring

private theorem skew_diag_zero {f : Torus → ℝ} (h : f = -f) : f = 0 := funext fun x => by
  have hx := congrFun h x; rw [Pi.neg_apply] at hx; rw [Pi.zero_apply]; linarith

private theorem partialX_neg {f : Torus → ℝ} (hf : SmoothScalar f) (i : Axis) : partialX i (-f) = -partialX i f := by
  rw [← neg_one_smul ℝ f, ← neg_one_smul ℝ (partialX i f)]; exact partialX_const_mul hf _ _

private theorem tensorDiv_thirdDiv (hC : SmoothTensor3 C) (hs : ∀ i j k, C i j k = -C i k j) :
    tensorDiv (thirdDiv C) = 0 := by
  ext x i; rw [tensorDiv_apply]
  have hpart (j : Axis) : partialX j (thirdDiv C i j) x = ∑ k, partialX j (partialX k (C i j k)) x :=
    congrFun (partialX_sum _ (g := fun k => partialX k (C i j k)) (fun k _ => (hC i j k).partialX k) j) x
  let A (j k : Axis) := partialX j (partialX k (C i j k)) x
  have ha (j k : Axis) : A j k = -A k j := by
    unfold A; rw [hs i j k, partialX_neg (hC _ _ _), partialX_neg ((hC _ _ _).partialX _),
      Pi.neg_apply, partialX_comm (hC _ _ _) j k]
  simp only [hpart]; change (∑ j, ∑ k, A j k) = 0
  have he : (∑ j, ∑ k, A j k) = -(∑ j, ∑ k, A j k) := by
    conv_lhs => rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib, ← ha]
  linarith

private theorem correctedStress_symmetric (hC : SmoothTensor3 C) (hs : ∀ i j k, C i j k = -C j i k)
    (hd : ∀ i j, thirdDiv C i j = skewEntry M i j) (x : Torus) (i j : Axis) :
    correctedStress M C i j x = correctedStress M C j i x := by
  have ht := smooth_cyclicTensor hC
  have hdiff (k : Axis) : cyclicTensor C i j k - cyclicTensor C j i k = C i j k := funext fun y => by
    simp only [cyclicTensor, Pi.sub_apply]; rw [hs j i k, hs i k j, hs k j i]; simp only [Pi.neg_apply]; ring
  have hskew : skewEntry (thirdDiv (cyclicTensor C)) i j x = thirdDiv C i j x := by
    simp only [skewEntry, Pi.sub_apply, thirdDiv, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      rw [← congrFun (partialX_sub (ht i j k) (ht j i k) k) x, ← hdiff k]; rfl
  have he := hskew.trans (congrFun (hd i j) x)
  simp only [skewEntry, correctedStress, Pi.sub_apply] at he ⊢; linarith

private theorem correctedStress_div (hM : SmoothTensor M) (hC : SmoothTensor3 C)
    (hs : ∀ i j k, C i j k = -C j i k) : tensorDiv (correctedStress M C) = tensorDiv M := by
  rw [correctedStress, tensorDiv_sub hM (smooth_thirdDiv (smooth_cyclicTensor hC)),
    tensorDiv_thirdDiv (smooth_cyclicTensor hC) (cyclicTensor_skew hs), sub_zero]

theorem partialX_outside {f : Torus → ℝ} (h : ∀ x, b < flatDist x 0 → f x = 0)
    {x : Torus} (hx : b < flatDist x 0) (j : Axis) : partialX j f x = 0 :=
  partialX_of_notMem_tsupport (fun hm => hx.not_ge (closure_minimal (s := Function.support f)
    (fun y hy => le_of_not_gt fun hh => hy (h y hh)) (isClosed_le (continuous_flatDist 0) continuous_const) hm)) j

private theorem correctedStress_outside (hM : ∀ x, b < flatDist x 0 → ∀ i j, M i j x = 0)
    (hC : ∀ x, b < flatDist x 0 → ∀ i j k, C i j k x = 0)
    (x : Torus) (hx : b < flatDist x 0) (i j : Axis) : correctedStress M C i j x = 0 := by
  have hb (k : Axis) (y : Torus) (hy : b < flatDist y 0) : cyclicTensor C i j k y = 0 := by
    simp only [cyclicTensor, hC y hy, sub_self, add_zero, mul_zero]
  simp only [correctedStress, Pi.sub_apply, hM x hx, thirdDiv, partialX_outside (hb _) hx,
    Finset.sum_const_zero, sub_zero]

end

/-!
## Compact Lift

Lifts functions supported in a local ball on the unit torus to Euclidean space,
inverting local periodization. The lift vanishes outside the ball of radius 1/2
with closed support strictly separated from its boundary, preserving the L¹
mass of ordered coordinate derivatives at every order.
-/

section

open Filter
open scoped Topology

variable {b : ℝ} {f : Torus → ℝ} {u : Vec → Vec}

@[expose] def compactLift (f : Torus → ℝ) (x : Vec) : ℝ := if ‖x‖ < 1 / 2 then f (wrap x) else 0

theorem compactLift_zero (hs : ∀ x, b < flatDist x 0 → f x = 0) {x : Vec} (hx : b < ‖x‖) :
    compactLift f x = 0 := by
  rw [compactLift]; split
  · next h => exact hs (wrap x) (by rw [wrap_flatDist (cube_of_norm_lt h)]; exact hx)
  · rfl

theorem compactLift_support (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    tsupport (compactLift f) ⊆ closedBall 0 b :=
  closure_minimal (fun _ hx => mem_closedBall_zero_iff.mpr <| le_of_not_gt fun h => hx (compactLift_zero hs h))
    isClosed_closedBall

private theorem compactLift_inside {x : Vec} (hx : ‖x‖ < 1 / 2) : compactLift f =ᶠ[𝓝 x] f ∘ wrap :=
  (continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ hy => ite_eq_left hy

private theorem compactLift_outside (hs : ∀ x, b < flatDist x 0 → f x = 0) {x : Vec} (hx : b < ‖x‖) :
    compactLift f =ᶠ[𝓝 x] fun _ => 0 :=
  (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hy => compactLift_zero hs hy

theorem compactLift_smooth (hb : b < 1 / 2) (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    ContDiff ℝ ∞ (compactLift f) :=
  contDiff_iff_contDiffAt.mpr fun x => by
    rcases lt_or_ge ‖x‖ (1 / 2) with hx | hx
    · exact (Damped.smooth_wrap hf).contDiffAt.congr_of_eventuallyEq (compactLift_inside hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (compactLift_outside hs (hb.trans_le hx))

theorem compactLift_rep (hb : b < 1 / 2) (hs : ∀ x, b < flatDist x 0 → f x = 0) (x : Torus) :
    compactLift f (rep x) = f x := by
  rw [compactLift, rep_norm, wrap_rep]; split
  · rfl
  · next h => exact (hs x (hb.trans_le (le_of_not_gt h))).symm

theorem compactLift_period (hb : b < 1 / 2) (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    period (compactLift f) = f :=
  funext fun x => by rw [period_eq_rep hb (compactLift_support hs), compactLift_rep hb hs]

private theorem compactLift_mass (hb : b < 1 / 2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) : (∫ x, ‖compactLift f x‖) = ∫ x, ‖f x‖ ∂dx := by
  rw [← integral_norm_period hb (compactLift_support hs)
    (integrable_supported (compactLift_smooth hb hf hs).continuous (compactLift_support hs)),
    compactLift_period hb hs]

theorem dir_compactLift (hb : b < 1 / 2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (j : Axis) :
    dir (Hill.axis j) (compactLift f) = compactLift (partialX j f) := funext fun x => by
  rw [dir]; rcases lt_or_ge ‖x‖ (1 / 2) with hx | hx
  · rw [(compactLift_inside (f := f) hx).fderiv_eq, compactLift, ite_eq_left hx]
    exact (partialX_lift (v := f ∘ wrap) (fun _ => rfl) ((Damped.smooth_wrap hf).differentiable (by simp)) x j).symm
  · rw [(compactLift_outside hs (hb.trans_le hx)).fderiv_eq, compactLift, ite_eq_right hx.not_gt]; simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : Vec → E}

@[expose] def coordDerivs (js : List Axis) (v : Vec → E) : Vec → E := dirs (js.map Hill.axis) v

theorem coordDerivs_eq_dirs (js : List Axis) (v : Vec → E) :
    coordDerivs js v = dirs (js.map Hill.axis) v := rfl

theorem support_coordDerivs (v : Vec → E) (js : List Axis) : tsupport (coordDerivs js v) ⊆ tsupport v :=
  tsupport_dirs v _

theorem partials_outside (hs : ∀ x, b < flatDist x 0 → f x = 0) (js : List Axis) :
    ∀ x, b < flatDist x 0 → partials js f x = 0 := by
  induction js with | nil => exact hs | cons j _ ih => exact fun _ hx => partialX_outside ih hx j

theorem coordDerivs_compactLift (hb : b < 1 / 2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (js : List Axis) :
    coordDerivs js (compactLift f) = compactLift (partials js f) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change dir (Hill.axis j) (coordDerivs js (compactLift f)) = _
    rw [ih, dir_compactLift hb (hf.partials js) (partials_outside hs js), partials_cons]

theorem compactLift_deriv_mass (hb : b < 1 / 2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (js : List Axis) :
    (∫ x, ‖coordDerivs js (compactLift f) x‖) = ∫ x, ‖partials js f x‖ ∂dx := by
  rw [coordDerivs_compactLift hb hf hs, compactLift_mass hb (hf.partials js) (partials_outside hs js)]

theorem smooth_period_slice (hb : b < 1 / 2) (hs : tsupport u ⊆ closedBall 0 b) (hu : ContDiff ℝ ∞ u) :
    SmoothSlice (period u) := (contDiff_piLp 2).mp (contDiff_local_period hb hs hu)

private theorem fderiv_period_wrap (hb : b < 1 / 2) (hs : tsupport u ⊆ closedBall 0 b) (x : Torus) :
    fderiv ℝ (period u ∘ wrap) (rep x) = fderiv ℝ u (rep x) := by
  rw [show period u ∘ wrap = periodSum u from funext (period_wrap u), fderiv_periodSum hb hs, wrap_rep]

theorem partialSlice_period (hb : b < 1 / 2) (hs : tsupport u ⊆ closedBall 0 b)
    (hu : ContDiff ℝ ∞ u) (j : Axis) : partialSlice j (period u) = period (dir (Hill.axis j) u) := funext fun x => by
  have he := fderiv_wrap_axis (smooth_period_slice hb hs hu) (rep x) j
  rw [fderiv_period_wrap hb hs, wrap_rep] at he
  rw [period_eq_rep hb ((tsupport_dir _ _).trans hs)]; exact he.symm

theorem partialsSlice_period (hb : b < 1 / 2) (hs : tsupport u ⊆ closedBall 0 b)
    (hu : ContDiff ℝ ∞ u) (js : List Axis) : partialsSlice js (period u) = period (coordDerivs js u) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [partialsSlice_cons, ih, partialSlice_period hb ((support_coordDerivs u js).trans hs)
      (contDiff_dirs hu _)]; rfl

theorem partialsSlice_period_mass (hb : b < 1 / 2) (hs : tsupport u ⊆ closedBall 0 b)
    (hu : ContDiff ℝ ∞ u) (js : List Axis) :
    (∫ x, ‖partialsSlice js (period u) x‖ ∂dx) = ∫ x, ‖coordDerivs js u x‖ := by
  have ht := (support_coordDerivs u js).trans hs
  rw [partialsSlice_period hb hs hu, integral_norm_period hb ht (integrable_supported (contDiff_dirs hu _).continuous ht)]

end

/-!
## Compact Inverse

Local segment operator on the unit torus, with density radius r/16 and input
radius b. Requiring only r/16 ≤ b < 1/2 preserves support and yields the
divergence identity. Mass constants retain the sum of both radii, and time
weights 1 and t correspond respectively to the divergence inverse and the
transpose of the curl preimage.
-/

section

variable {b r : ℝ} {f : Torus → ℝ} {w : ℝ → ℝ}

@[expose] def localSegment (hr : 0 < r) (w : ℝ → ℝ) (f : Torus → ℝ) : Slice :=
  period (weighted w (density hr) (compactLift f) id)
@[expose] def segmentInverse (hr : 0 < r) (f : Torus → ℝ) : Slice := localSegment hr (fun _ => 1) f

theorem localSegment_neg (hr : 0 < r) (w : ℝ → ℝ) (f : Torus → ℝ) :
    localSegment hr w (-f) = -localSegment hr w f := by
  have hneg : compactLift (-f) = -compactLift f := funext fun x => by
    simp only [compactLift, Pi.neg_apply]; split <;> simp
  funext x
  simp only [localSegment, period, periodSum, hneg, weighted, Bogovskii.slab, fiber,
    Pi.neg_apply, mul_neg, neg_smul, integral_neg, smul_neg, intervalIntegral.integral_neg, tsum_neg]

theorem segmentLift_support (hr : 0 < r) (h₀ : r / 16 ≤ b)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (w : ℝ → ℝ) :
    tsupport (weighted w (density hr) (compactLift f) id) ⊆ closedBall 0 b :=
  (tsupport_weighted w (density_compact hr) (hasCompactSupport_of_tsupport_subset_closedBall (compactLift_support hs)) id).trans
    (segJoin_subset_convex (convex_closedBall _ _)
      ((density_tsupport hr).subset.trans (closedBall_subset_closedBall h₀)) (compactLift_support hs))

private theorem segmentLift_smooth (hr : 0 < r) (hb : b < 1 / 2) (hw : ContDiff ℝ ∞ w)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    ContDiff ℝ ∞ (weighted w (density hr) (compactLift f) id) :=
  contDiff_weighted (density_smooth hr) (compactLift_smooth hb hf hs)
    (density_tsupport hr).subset (compactLift_support hs) contDiff_id hw

theorem localSegment_outside (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2) (w : ℝ → ℝ)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (x : Torus) (hx : b < flatDist x 0) :
    localSegment hr w f x = 0 := period_zero_of_dist_gt hb (segmentLift_support hr h₀ hs w) hx

theorem localSegment_smooth (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2) (hw : ContDiff ℝ ∞ w)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) : SmoothSlice (localSegment hr w f) :=
  smooth_period_slice hb (segmentLift_support hr h₀ hs w) (segmentLift_smooth hr hb hw hf hs)

private theorem segmentInverse_div (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) (hz : (∫ x, f x ∂dx) = 0) :
    divergenceX (segmentInverse hr f) = f := by
  have hint : (∫ x, compactLift f x) = ∫ x, f x ∂dx := by
    rw [← integral_period (integrable_supported (compactLift_smooth hb hf hs).continuous (compactLift_support hs)),
      compactLift_period hb hs]
  funext x
  have hdiv := Damped.trace_wrap (localSegment_smooth (w := fun _ => 1) hr h₀ hb contDiff_const hf hs) (rep x)
  rw [localSegment, fderiv_period_wrap hb (segmentLift_support hr h₀ hs _), wrap_rep] at hdiv
  rw [segmentInverse, localSegment, ← hdiv,
    div_weighted_one (density_smooth hr) (compactLift_smooth hb hf hs)
      (density_tsupport hr).subset (compactLift_support hs),
    density_unit, one_mul, compactLift_rep hb hs, hint, hz, mul_zero, sub_zero]

theorem localSegment_deriv_mass (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2) (hw : ContDiff ℝ ∞ w)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) (js : List Axis) :
    (∫ x, ‖partialsSlice js (localSegment hr w f) x‖ ∂dx) =
      ∫ x, ‖coordDerivs js (weighted w (density hr) (compactLift f) id) x‖ :=
  partialsSlice_period_mass hb (segmentLift_support hr h₀ hs w) (segmentLift_smooth hr hb hw hf hs) js

theorem localSegment_mass (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2) (hw : ContDiff ℝ ∞ w)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    (∫ x, ‖localSegment hr w f x‖ ∂dx) ≤ (∫ t in (0 : ℝ)..1, ‖w t‖) * (r / 16 + b) * ∫ x, ‖f x‖ ∂dx := by
  have h := integral_norm_weighted_id (density_smooth hr) (compactLift_smooth hb hf hs)
    (density_tsupport hr).subset (compactLift_support hs) (by linarith) hw.continuous
  rw [integral_norm_density, compactLift_mass hb hf hs] at h
  exact (localSegment_deriv_mass hr h₀ hb hw hf hs []).le.trans (h.trans_eq (by ring))

/-!
## Compact Correction

Explicit solution of the local symmetric divergence inverse. The first segment
integral is applied rowwise, followed by group averaging to eliminate
off-diagonal means, and the second is applied only to the skew-symmetric part;
the resulting divergence equals the input pointwise even before projection.
-/

variable {D b r : ℝ} {u : Slice}

@[expose] def compactRows (D : ℝ) (hr : 0 < r) (u : Slice) : TensorField := averagedRows D (segmentInverse hr) u
@[expose] def compactSkew (D : ℝ) (hr : 0 < r) (u : Slice) : Tensor3 :=
  skewPotential (segmentInverse hr) (compactRows D hr u)
@[expose] def compactCorrection (D : ℝ) (hr : 0 < r) (u : Slice) : TensorField :=
  correctedStress (compactRows D hr u) (compactSkew D hr u)

theorem component_outside (hs : ∀ x, b < flatDist x 0 → u x = 0) (i : Axis) (x : Torus)
    (hx : b < flatDist x 0) : u x i = 0 := by rw [hs x hx, PiLp.zero_apply]

private theorem compactRows_smooth (D : ℝ) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) : SmoothTensor (compactRows D hr u) :=
  smooth_tensorAverage (smooth_rowPotential D fun i =>
    localSegment_smooth hr h₀ hb contDiff_const (hu i) (component_outside hs i))

private theorem compactRows_outside (D : ℝ) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) : ∀ x, b < flatDist x 0 → ∀ i j, compactRows D hr u i j x = 0 :=
  averagedRows_outside D fun i => localSegment_outside hr h₀ hb _ (component_outside hs i)

private theorem skewEntry_outside {M : TensorField} (hM : ∀ x, b < flatDist x 0 → ∀ i j, M i j x = 0)
    (i j : Axis) (x : Torus) (hx : b < flatDist x 0) : skewEntry M i j x = 0 := by
  rw [skewEntry, Pi.sub_apply, hM x hx, hM x hx, sub_zero]

private theorem compactSkew_smooth (D : ℝ) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) : SmoothTensor3 (compactSkew D hr u) := fun i j =>
  localSegment_smooth hr h₀ hb contDiff_const
    ((compactRows_smooth D hr h₀ hb hu hs i j).sub (compactRows_smooth D hr h₀ hb hu hs j i))
    (skewEntry_outside (compactRows_outside D hr h₀ hb hs) i j)

private theorem compactSkew_antisymmetric (D : ℝ) (hr : 0 < r) (u : Slice) (i j k : Axis) :
    compactSkew D hr u i j k = -compactSkew D hr u j i k := funext fun x => by
  rw [Pi.neg_apply]; unfold compactSkew skewPotential segmentInverse
  rw [show skewEntry (compactRows D hr u) j i = -skewEntry (compactRows D hr u) i j from (neg_sub _ _).symm,
    localSegment_neg, Pi.neg_apply, PiLp.neg_apply, neg_neg]

theorem compactCorrection_smooth (D : ℝ) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) : SmoothTensor (compactCorrection D hr u) :=
  (compactRows_smooth D hr h₀ hb hu hs).sub
    (smooth_thirdDiv (smooth_cyclicTensor (compactSkew_smooth D hr h₀ hb hu hs)))

theorem compactCorrection_outside (D : ℝ) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) : ∀ x, b < flatDist x 0 → ∀ i j, compactCorrection D hr u i j x = 0 :=
  correctedStress_outside (compactRows_outside D hr h₀ hb hs) fun x hx i j k => by
    unfold compactSkew skewPotential segmentInverse
    rw [localSegment_outside hr h₀ hb _ (skewEntry_outside (compactRows_outside D hr h₀ hb hs) i j) x hx,
      PiLp.zero_apply]

theorem compactCorrection_symmetric (D : ℝ) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    ∀ x i j, compactCorrection D hr u i j x = compactCorrection D hr u j i x := by
  have hm := compactRows_smooth D hr h₀ hb hu hs
  exact correctedStress_symmetric (compactSkew_smooth D hr h₀ hb hu hs) (compactSkew_antisymmetric D hr u)
    fun i j => segmentInverse_div hr h₀ hb ((hm i j).sub (hm j i))
      (skewEntry_outside (compactRows_outside D hr h₀ hb hs) i j)
      ((tensorAverage_equivariant _).skewEntry_zero hm i j)

theorem compactCorrection_div (hD : 0 < D) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (he : Equivariant u) :
    D⁻¹ • tensorDiv (compactCorrection D hr u) = u := by
  rw [compactCorrection, correctedStress_div (compactRows_smooth D hr h₀ hb hu hs)
    (compactSkew_smooth D hr h₀ hb hu hs) (compactSkew_antisymmetric D hr u)]
  exact averagedRows_div hD he
    (fun i => localSegment_smooth hr h₀ hb contDiff_const (hu i) (component_outside hs i))
    (fun i => segmentInverse_div hr h₀ hb (hu i) (component_outside hs i)
      (equivariant_component_mean_zero hu.integrable he i))

/-!
## Compact Budget

Termwise mass of ordered partial derivatives of arbitrary order. Antisymmetry in
the last two indices of the third-order tensor leaves only two terms in each
divergence component; integration constants and coordinate-sum factors are kept
separate.
-/

variable {f g : Torus → ℝ} {M : TensorField} {C : Tensor3} {A B D : ℝ}

@[expose] def partialMass (js : List Axis) (f : Torus → ℝ) : ℝ := ∫ x, ‖partials js f x‖ ∂dx

theorem partials_append (js ks : List Axis) (f : Torus → ℝ) : partials (js ++ ks) f = partials js (partials ks f) := by
  induction js with | nil => rfl | cons _ _ ih => rw [List.cons_append, partials_cons, ih, partials_cons]

theorem partials_const_mul (hf : SmoothScalar f) (a : ℝ) (js : List Axis) :
    partials js (fun x => a * f x) = fun x => a * partials js f x := by
  induction js with | nil => rfl | cons _ js ih => rw [partials_cons, ih, partialX_const_mul (hf.partials js), partials_cons]

theorem partials_add (hf : SmoothScalar f) (hg : SmoothScalar g) (js : List Axis) :
    partials js (f + g) = partials js f + partials js g := by
  induction js with | nil => rfl | cons _ js ih => rw [partials_cons, ih, partialX_add (hf.partials js) (hg.partials js)]; rfl

theorem partials_sub (hf : SmoothScalar f) (hg : SmoothScalar g) (js : List Axis) :
    partials js (f - g) = partials js f - partials js g := by
  induction js with | nil => rfl | cons j js ih => rw [partials_cons, ih]; exact partialX_sub (hf.partials js) (hg.partials js) j

private theorem partials_sum {ι : Type*} (s : Finset ι) {V : ι → Torus → ℝ}
    (hV : ∀ a ∈ s, SmoothScalar (V a)) (js : List Axis) :
    partials js (fun x => ∑ a ∈ s, V a x) = fun x => ∑ a ∈ s, partials js (V a) x := by
  induction js with
  | nil => rfl
  | cons _ js ih => rw [partials_cons, ih, partialX_sum _ (g := fun a => partials js (V a)) (fun a ha => (hV a ha).partials js)]; rfl

theorem integrable_partialMass (hf : SmoothScalar f) (js : List Axis) : Integrable (fun x => ‖partials js f x‖) dx :=
  (hf.partials js).continuous.norm.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem partialMass_const_mul (hf : SmoothScalar f) (a : ℝ) (js : List Axis) :
    partialMass js (fun x => a * f x) = |a| * partialMass js f := by
  simp only [partialMass, partials_const_mul hf, norm_mul, Real.norm_eq_abs, integral_const_mul]

private theorem partialMass_add_le (hf : SmoothScalar f) (hg : SmoothScalar g) (js : List Axis) :
    partialMass js (f + g) ≤ partialMass js f + partialMass js g := by
  have hi := integrable_partialMass hf js; have hj := integrable_partialMass hg js
  simp only [partialMass, partials_add hf hg, Pi.add_apply]; rw [← integral_add hi hj]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.add hj) (ae_of_all _ fun _ => norm_add_le _ _)

private theorem partialMass_sub_le (hf : SmoothScalar f) (hg : SmoothScalar g) (js : List Axis) :
    partialMass js (f - g) ≤ partialMass js f + partialMass js g := by
  have hi := integrable_partialMass hf js; have hj := integrable_partialMass hg js
  simp only [partialMass, partials_sub hf hg, Pi.sub_apply]; rw [← integral_add hi hj]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.add hj) (ae_of_all _ fun _ => norm_sub_le _ _)

theorem partialMass_sum_le {ι : Type*} (s : Finset ι) {V : ι → Torus → ℝ}
    (hV : ∀ a ∈ s, SmoothScalar (V a)) (js : List Axis) :
    partialMass js (fun x => ∑ a ∈ s, V a x) ≤ ∑ a ∈ s, partialMass js (V a) := by
  have hi (a : ι) (ha : a ∈ s) := integrable_partialMass (hV a ha) js
  simp only [partialMass, partials_sum s hV]; rw [← integral_finsetSum _ hi]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_finsetSum _ hi)
    (ae_of_all _ fun _ => norm_sum_le _ _)

private theorem partialMass_cyclicTensor (hC : SmoothTensor3 C) (i j k : Axis) (js : List Axis) :
    partialMass js (cyclicTensor C i j k) ≤
      (1 / 2) * (partialMass js (C i j k) + partialMass js (C j k i) + partialMass js (C k i j)) := by
  have hf : SmoothScalar (C i j k - C j k i) := (hC i j k).sub (hC j k i)
  have hg : SmoothScalar (C i j k - C j k i + C k i j) := ContDiff.add hf (hC k i j)
  change partialMass js (fun x => (1 / 2) * (C i j k - C j k i + C k i j) x) ≤ _
  rw [partialMass_const_mul hg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [partialMass_add_le hf (hC k i j) js, partialMass_sub_le (hC i j k) (hC j k i) js]

private theorem partialMass_zero (js : List Axis) : partialMass js 0 = 0 := by
  have hz : partials js 0 = 0 := by
    induction js with | nil => rfl | cons j _ ih => rw [partials_cons, ih]; funext x; simp [partialX]
  simp [partialMass, hz]

private theorem partialMass_correctedStress_le (hM : SmoothTensor M) (hC : SmoothTensor3 C)
    (hs : ∀ i j k, C i j k = -C j i k) (i j : Axis) (js : List Axis)
    (ha : partialMass js (M i j) ≤ A) (hb : ∀ i j k l, partialMass (js ++ [l]) (C i j k) ≤ B) :
    partialMass js (correctedStress M C i j) ≤ A + (5 / 2) * B := by
  have ht := smooth_cyclicTensor hC
  have hdiv : partialMass js (thirdDiv (cyclicTensor C) i j) ≤
      ∑ k ∈ Finset.univ.erase j, partialMass (js ++ [k]) (cyclicTensor C i j k) := by
    rw [show thirdDiv (cyclicTensor C) i j = fun x => ∑ k ∈ Finset.univ.erase j, partialX k (cyclicTensor C i j k) x from
      funext fun x => by
        rw [thirdDiv, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), skew_diag_zero (cyclicTensor_skew hs i j j)]
        simp [partialX]]
    refine (partialMass_sum_le _ (fun k _ => (ht i j k).partialX k) js).trans_eq ?_
    simp only [partialMass, partials_append, partials_cons, partials_nil]
  have hB : 0 ≤ B := (integral_nonneg fun _ => norm_nonneg _).trans (hb i j i i)
  have hf (k : Axis) : partialMass (js ++ [k]) (cyclicTensor C i j k) ≤ (3 / 2) * B := by
    linarith [partialMass_cyclicTensor hC i j k (js ++ [k]), hb i j k k, hb j k i k, hb k i j k]
  have hdiag (k : Axis) (hd : i = j ∨ k = i) : partialMass (js ++ [k]) (cyclicTensor C i j k) ≤ B := by
    have := partialMass_cyclicTensor hC i j k (js ++ [k])
    rcases hd with rfl | rfl
    · rw [skew_diag_zero (hs i i k), partialMass_zero] at this; linarith [hb i k i k, hb k i i k]
    · rw [skew_diag_zero (hs k k j), partialMass_zero] at this; linarith [hb k j k k, hb j k k k]
  have hcard : (Finset.univ.erase j).card = 2 := by simp [Axis]
  have hsum : (∑ k ∈ Finset.univ.erase j, partialMass (js ++ [k]) (cyclicTensor C i j k)) ≤ (5 / 2) * B := by
    by_cases hij : i = j
    · calc _ ≤ ∑ _ ∈ Finset.univ.erase j, B := Finset.sum_le_sum fun k _ => hdiag k (Or.inl hij)
        _ = 2 * B := by rw [Finset.sum_const, hcard]; norm_num
        _ ≤ (5 / 2) * B := by linarith
    · have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hi]
      refine (add_le_add (hdiag i (Or.inr rfl)) (Finset.sum_le_sum fun k _ => hf k)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem hi, hcard]; norm_num; ring
  exact (partialMass_sub_le (hM i j) (smooth_thirdDiv ht i j) js).trans (add_le_add ha (hdiv.trans hsum))

/-!
## Compact Entries

Averaging the first-order potential permutes ordered partial derivatives while
preserving the L¹ norm of each term, so uniform termwise estimates transfer
unaltered through the averaging step to the second divergence inverse.
-/

variable {f : Torus → ℝ} {u : Slice} {M : TensorField} {A B D b r : ℝ}

private theorem partialMass_append_singleton (f : Torus → ℝ) (js : List Axis) (i : Axis) :
    partialMass (js ++ [i]) f = partialMass js (partialX i f) := by
  simp only [partialMass, partials_append, partials_cons, partials_nil]

private theorem partialMass_sign (hf : SmoothScalar f) (ε : ℤˣ) (js : List Axis) :
    partialMass js (fun x => ((ε : ℤ) : ℝ) * f x) = partialMass js f := by
  rw [partialMass_const_mul hf]; rcases Int.units_eq_one_or ε with h | h <;> simp [h]

private theorem partialMass_act_inv (hf : SmoothScalar f) (g : Gamma) (js : List Axis) :
    partialMass js (fun x => f (act g⁻¹ x)) = partialMass (js.map g.perm) f := by
  induction js using List.reverseRecOn generalizing f with
  | nil => exact integral_act g⁻¹ (fun x => ‖f x‖)
  | append_singleton js i ih =>
    rw [partialMass_append_singleton, partialX_act_inv hf g,
      partialMass_sign (smooth_act (hf.partialX _) g⁻¹), ih (hf.partialX _)]
    simp only [List.map_append, List.map_cons, List.map_nil, partialMass_append_singleton]

private theorem partialMass_tensorAverage_le (hM : SmoothTensor M) (js : List Axis)
    (h : ∀ ks : List Axis, ks.length = js.length → ∀ i j, partialMass ks (M i j) ≤ A) (i j : Axis) :
    partialMass js (tensorAverage M i j) ≤ A := by
  have ht (g : Gamma) := smooth_pushTensor hM g i j
  have hpush (g : Gamma) : partialMass js (pushTensor g M i j) =
      partialMass (js.map g.perm) (M (g.perm i) (g.perm j)) := by
    have hs := smooth_act (hM (g.perm i) (g.perm j)) g⁻¹
    rw [funext (pushTensor_apply g M i j),
      partialMass_sign (show SmoothScalar (fun y => ((g.ε j : ℤ) : ℝ) * M (g.perm i) (g.perm j) (act g⁻¹ y)) from
        ContDiff.mul contDiff_const hs), partialMass_sign hs, partialMass_act_inv (hM _ _)]
  have hsum : SmoothScalar (fun x => ∑ g, pushTensor g M i j x) := ContDiff.sum fun g _ => ht g
  rw [tensorAverage_apply, Pi.smul_apply, Pi.smul_apply, tensorSum_entry]
  change partialMass js (fun x => (24 : ℝ)⁻¹ * ∑ g, pushTensor g M i j x) ≤ _
  rw [partialMass_const_mul hsum, abs_of_pos (by positivity : (0 : ℝ) < 24⁻¹)]
  calc _ ≤ (24 : ℝ)⁻¹ * ∑ g : Gamma, partialMass js (pushTensor g M i j) := by
        gcongr; exact partialMass_sum_le _ (fun g _ => ht g) js
    _ ≤ (24 : ℝ)⁻¹ * ∑ _g : Gamma, A := by
        gcongr with g; rw [hpush]; exact h _ (List.length_map _) (g.perm i) (g.perm j)
    _ = A := by simp [card_gamma]

private theorem partialMass_component (hu : SmoothSlice u) (js : List Axis) (i : Axis) :
    partialMass js (fun x => u x i) ≤ ∫ x, ‖partialsSlice js u x‖ ∂dx :=
  integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (smooth_partialsSlice hu js).integrable.norm
    (ae_of_all _ fun x => (congrArg norm (partialsSlice_apply js u x i).symm).le.trans (PiLp.norm_apply_le _ _))

private theorem partialMass_compactRows (hD : 0 < D) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (js : List Axis)
    (ha : ∀ ks : List Axis, ks.length = js.length → ∀ i,
      (∫ x, ‖partialsSlice ks (segmentInverse hr (fun y => u y i)) x‖ ∂dx) ≤ A) (i j : Axis) :
    partialMass js (compactRows D hr u i j) ≤ D * A := by
  have hv (a : Axis) : SmoothSlice (segmentInverse hr (fun y => u y a)) :=
    localSegment_smooth hr h₀ hb contDiff_const (hu a) (component_outside hs a)
  refine partialMass_tensorAverage_le (smooth_rowPotential D hv) js (fun ks hk a c => ?_) i j
  change partialMass ks (fun x => D * segmentInverse hr (fun y => u y a) x c) ≤ _
  rw [partialMass_const_mul (hv a c), abs_of_pos hD]
  exact mul_le_mul_of_nonneg_left ((partialMass_component (hv a) ks c).trans (ha ks hk a)) hD.le

private theorem partialMass_compactCorrection (D : ℝ) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (js : List Axis)
    (ha : ∀ i j, partialMass js (compactRows D hr u i j) ≤ A)
    (hc : ∀ i j l, (∫ x, ‖partialsSlice (js ++ [l])
      (segmentInverse hr (skewEntry (compactRows D hr u) i j)) x‖ ∂dx) ≤ B) (i j : Axis) :
    partialMass js (compactCorrection D hr u i j) ≤ A + (5 / 2) * B :=
  partialMass_correctedStress_le (compactRows_smooth D hr h₀ hb hu hs)
    (compactSkew_smooth D hr h₀ hb hu hs) (compactSkew_antisymmetric D hr u) i j js (ha i j)
    fun i j k l => (partialMass_component (compactSkew_smooth D hr h₀ hb hu hs i j) (js ++ [l]) k).trans (hc i j l)

theorem norm_three_le_sum {E : Type*} [NormedAddCommGroup E] (v : PiLp 2 (fun _ : Axis => E)) :
    ‖v‖ ≤ ∑ j, ‖v j‖ :=
  le_of_sq_le_sq (by rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg (v j))
    (by positivity)

theorem norm_tensorValue_entries (M : TensorField) (x : Torus) : ‖tensorValue M x‖ ≤ ∑ j, ∑ i, ‖M i j x‖ :=
  (norm_three_le_sum (tensorValue M x)).trans (Finset.sum_le_sum fun j _ => norm_three_le_sum (column M j x))

private theorem physicalTensorMass_entries (hD : 0 < D) (hM : SmoothTensor M) (js : List Axis)
    (h : ∀ i j, partialMass js (M i j) ≤ A) :
    tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js M) ≤ 9 * D ^ 3 / D ^ js.length * A := by
  have hi (j i : Axis) := integrable_partialMass (hM i j) js
  have hj (j : Axis) := integrable_finsetSum Finset.univ fun i _ => hi j i
  have hent : tensorMass dx (partialsTensor js M) ≤ ∑ j, ∑ i, partialMass js (M i j) := by
    simp only [partialMass, ← integral_finsetSum _ (fun i _ => hi _ i), ← integral_finsetSum _ (fun j _ => hj j)]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (integrable_finsetSum _ fun j _ => hj j) (ae_of_all _ (norm_tensorValue_entries _))
  rw [physicalTensorPartial, tensorMass_smul, tensorMass_box hD, abs_of_pos (inv_pos.mpr (pow_pos hD _))]
  calc (D ^ js.length)⁻¹ * (D ^ 3 * tensorMass dx (partialsTensor js M))
      ≤ (D ^ js.length)⁻¹ * (D ^ 3 * ∑ _j : Axis, ∑ _i : Axis, A) := by
        gcongr; exact hent.trans (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => h i j)
    _ = 9 * D ^ 3 / D ^ js.length * A := by simp [Axis]; ring

theorem tensorMass_of_entries (hD : 0 < D) (hM : SmoothTensor M) (h : ∀ i j, partialMass [] (M i j) ≤ A) :
    tensorMass (boxVolume D⁻¹) M ≤ 9 * D ^ 3 * A := by
  simpa only [physicalTensorPartial_nil, List.length_nil, pow_zero, div_one] using physicalTensorMass_entries hD hM [] h

theorem tensorGradientMass_of_entries (hD : 0 < D) (hM : SmoothTensor M)
    (h : ∀ l i j, partialMass [l] (M i j) ≤ A) : tensorGradientMass D M ≤ 27 * D ^ 2 * A :=
  (tensorGradientMass_le_sum hM D).trans <|
    (Finset.sum_le_sum fun l _ => (physicalTensorMass_entries hD hM [l] (h l)).trans_eq
      (show _ = 9 * D ^ 2 * A by rw [List.length_singleton, pow_one]; field_simp)).trans_eq (by simp [Axis]; ring)

/-!
## Compact Derivatives

First- and second-order divergence-inverse estimates on the unit torus. The
first inverse retains the radius gain, while the second uses the logarithmic
estimate to cancel the ratio of the radius to the small scale; all coordinate
orders are tracked explicitly.
-/

variable {f : Torus → ℝ} {u : Slice} {r b s D A₀ A₁ A₂ : ℝ} {w : ℝ → ℝ}

private theorem skewEntryMass_le {M : TensorField} (hM : SmoothTensor M) (js : List Axis)
    (ha : ∀ i j, partialMass js (M i j) ≤ A₀) (i j : Axis) : partialMass js (skewEntry M i j) ≤ 2 * A₀ :=
  (partialMass_sub_le (hM i j) (hM j i) js).trans (by linarith [ha i j, ha j i])

private theorem compactCorrection_zero (D : ℝ) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hbr : b ≤ r) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (hp : 0 < s) (hsr : s ≤ r)
    (ha : ∀ i j, partialMass [] (compactRows D hr u i j) ≤ A₀)
    (ha₁ : ∀ l i j, partialMass [l] (compactRows D hr u i j) ≤ A₁) (i j : Axis) :
    partialMass [] (compactCorrection D hr u i j) ≤
      A₀ + 5 * inverseCost * ((1 + Real.log (r / s)) * A₀ + s * A₁) := by
  have hM := compactRows_smooth D hr h₀ hb hu hs
  have hl := Real.log_nonneg ((one_le_div hp).mpr hsr); have hinv := inverseCost_pos.le
  refine (partialMass_compactCorrection (B := inverseCost * ((1 + Real.log (r / s)) * (2 * A₀) + s * (2 * A₁)))
    D hr h₀ hb hu hs [] ha (fun a c l => ?_) i j).trans_eq (by ring)
  have hsk : SmoothScalar (skewEntry (compactRows D hr u) a c) := (hM a c).sub (hM c a)
  have hso := skewEntry_outside (compactRows_outside D hr h₀ hb hs) a c
  have h1 : (∫ x, ‖partialsSlice [l] (segmentInverse hr (skewEntry (compactRows D hr u) a c)) x‖ ∂dx) ≤
      inverseCost * ((1 + Real.log (r / s)) * partialMass [] (skewEntry (compactRows D hr u) a c) +
        s * partialMass [l] (skewEntry (compactRows D hr u) a c)) := by
    simp only [segmentInverse, localSegment_deriv_mass hr h₀ hb contDiff_const hsk hso, partialMass,
      ← compactLift_deriv_mass hb hsk hso]
    exact mass_first_log hr (compactLift_smooth hb hsk hso)
      ((compactLift_support hso).trans (closedBall_subset_closedBall hbr)) contDiff_const (by simp) (Hill.axis_norm l).le hp hsr
  exact h1.trans (by gcongr; exact skewEntryMass_le hM [] ha a c; exact skewEntryMass_le hM [l] (ha₁ l) a c)

private theorem compactCorrection_first (D : ℝ) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hbr : b ≤ r) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (hp : 0 < s) (hsr : s ≤ r)
    (ha : ∀ i j, partialMass [] (compactRows D hr u i j) ≤ A₀)
    (ha₁ : ∀ l i j, partialMass [l] (compactRows D hr u i j) ≤ A₁)
    (ha₂ : ∀ l m i j, partialMass [l, m] (compactRows D hr u i j) ≤ A₂) (l i j : Axis) :
    partialMass [l] (compactCorrection D hr u i j) ≤
      A₁ + 5 * inverseCost * ((1 + Real.log (r / s)) * (A₁ + r⁻¹ * A₀) + s * (A₂ + r⁻¹ * A₁)) := by
  have hM := compactRows_smooth D hr h₀ hb hu hs
  have hl := Real.log_nonneg ((one_le_div hp).mpr hsr); have hinv := inverseCost_pos.le
  refine (partialMass_compactCorrection
    (B := inverseCost * ((1 + Real.log (r / s)) * (2 * A₁ + r⁻¹ * (2 * A₀)) + s * (2 * A₂ + r⁻¹ * (2 * A₁))))
    D hr h₀ hb hu hs [l] (ha₁ l) (fun a c k => ?_) i j).trans_eq (by ring)
  have hsk : SmoothScalar (skewEntry (compactRows D hr u) a c) := (hM a c).sub (hM c a)
  have hso := skewEntry_outside (compactRows_outside D hr h₀ hb hs) a c
  have h2 : (∫ x, ‖partialsSlice [l, k] (segmentInverse hr (skewEntry (compactRows D hr u) a c)) x‖ ∂dx) ≤
      inverseCost * ((1 + Real.log (r / s)) * (partialMass [k] (skewEntry (compactRows D hr u) a c) +
          r⁻¹ * partialMass [] (skewEntry (compactRows D hr u) a c)) +
        s * (partialMass [l, k] (skewEntry (compactRows D hr u) a c) +
          r⁻¹ * partialMass [l] (skewEntry (compactRows D hr u) a c))) := by
    simp only [segmentInverse, localSegment_deriv_mass hr h₀ hb contDiff_const hsk hso, partialMass,
      ← compactLift_deriv_mass hb hsk hso]
    exact mass_second_log hr (compactLift_smooth hb hsk hso)
      ((compactLift_support hso).trans (closedBall_subset_closedBall hbr))
      contDiff_const (by simp) (Hill.axis_norm k).le (Hill.axis_norm l).le hp hsr
  refine h2.trans ?_
  gcongr
  · exact skewEntryMass_le hM [k] (ha₁ k) a c
  · exact skewEntryMass_le hM [] ha a c
  · exact skewEntryMass_le hM [l, k] (ha₂ l k) a c
  · exact skewEntryMass_le hM [l] (ha₁ l) a c

/-!
## Partial Leibniz

Abstract Leibniz bound for iterated bilinear derivations, specialized to ordered
coordinate derivatives of scalar products and (downstream) Bogovskii curl-adjoint jets.
-/

/-- Abstract Leibniz induction for a bilinear family `T` under a subadditive seminorm `M`. -/
theorem leibniz_deriv_bound {ι α β γ : Type*} {E : Set ι}
    (P : α → Prop) (Q : β → Prop)
    (d₁ : ι → α → α) (d₂ : ι → β → β)
    (T : α → β → γ) (D : List ι → γ → γ) (M : γ → ℝ)
    (hd₁ : ∀ v ∈ E, ∀ a, P a → P (d₁ v a))
    (hd₂ : ∀ v ∈ E, ∀ b, Q b → Q (d₂ v b))
    (hDnil : ∀ a b, P a → Q b → D [] (T a b) = T a b)
    (hDstep : ∀ l v a b, v ∈ E → P a → Q b →
      M (D (l ++ [v]) (T a b)) ≤ M (D l (T a (d₂ v b))) + M (D l (T (d₁ v a) b)))
    {a : α} {b : β} (ha : P a) (hb : Q b)
    {l : List ι} (hl : ∀ v ∈ l, v ∈ E) (C : ℕ → ℕ → ℝ)
    (hterm : ∀ (p q : List ι), p.length + q.length = l.length →
      (∀ v ∈ p, v ∈ E) → (∀ v ∈ q, v ∈ E) →
        M (T (p.foldr d₁ a) (q.foldr d₂ b)) ≤ C p.length q.length) :
    M (D l (T a b)) ≤ leibnizSum l.length C := by
  induction l using List.reverseRec generalizing a b C with
  | nil =>
    rw [List.length_nil, leibnizSum_zero, hDnil a b ha hb]
    exact hterm [] [] rfl (by simp) (by simp)
  | append_singleton l v ih =>
    have hv := hl v (by simp)
    have hl' : ∀ z ∈ l, z ∈ E := fun z hz => hl z (by simp [hz])
    rw [List.length_append, List.length_singleton, leibnizSum_succ]
    refine (hDstep l v a b hv ha hb).trans (add_le_add ?_ ?_)
    · refine ih ha (hd₂ v hv b hb) hl' (fun i j => C i (j + 1)) fun p q hpq hp hq => ?_
      have h := hterm p (q ++ [v]) (by simp; omega) hp (by
        simp only [List.forall_mem_append, List.mem_singleton, forall_eq]; exact ⟨hq, hv⟩)
      simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil,
        List.length_append, List.length_singleton] using h
    · refine ih (hd₁ v hv a ha) hb hl' (fun i j => C (i + 1) j) fun p q hpq hp hq => ?_
      have h := hterm (p ++ [v]) q (by simp; omega) (by
        simp only [List.forall_mem_append, List.mem_singleton, forall_eq]; exact ⟨hp, hv⟩) hq
      simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil,
        List.length_append, List.length_singleton] using h

variable {f g : Torus → ℝ}

private theorem partials_eq_foldr (js : List Axis) (f : Torus → ℝ) : partials js f = js.foldr partialX f := by
  induction js with | nil => rfl | cons _ _ ih => rw [partials_cons, ih]; rfl

private theorem partialMass_mul_le (hf : SmoothScalar f) (hg : SmoothScalar g) (js : List Axis) (A B : ℕ → ℝ)
    (hA : ∀ ks : List Axis, ks.length ≤ js.length → ∀ x, |partials ks f x| ≤ A ks.length)
    (hB : ∀ ks : List Axis, ks.length ≤ js.length → partialMass ks g ≤ B ks.length) :
    partialMass js (fun x => f x * g x) ≤ leibnizSum js.length (fun a b => A a * B b) := by
  refine leibniz_deriv_bound (E := Set.univ) SmoothScalar SmoothScalar partialX partialX
    (fun u v x => u x * v x) (fun ks u => partials ks u) (fun u => ∫ x, ‖u x‖ ∂dx)
    (fun v _ _ hu => hu.partialX v) (fun v _ _ hv => hv.partialX v) (fun _ _ _ _ => rfl)
    (fun l v u w _ hu hw => ?_) hf hg (fun _ _ => trivial) (fun a b => A a * B b) fun p q hpq _ _ => ?_
  · change partialMass (l ++ [v]) (fun x => u x * w x) ≤
      partialMass l (fun x => u x * partialX v w x) + partialMass l (fun x => partialX v u x * w x)
    rw [partialMass_append_singleton, funext (partialX_mul hu hw v)]
    exact (partialMass_add_le (show SmoothScalar (fun x => partialX v u x * w x) from (hu.partialX v).mul hw)
      (show SmoothScalar (fun x => u x * partialX v w x) from hu.mul (hw.partialX v)) l).trans_eq (add_comm _ _)
  · simp_rw [← partials_eq_foldr]
    have hAp := hA p (by omega); have hBq := hB q (by omega)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hBq ((abs_nonneg _).trans (hAp 0)))
    unfold partialMass; rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((integrable_partialMass hg q).const_mul _) (ae_of_all _ fun x => by
        dsimp only; rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hAp x) (norm_nonneg _))

theorem leibnizSum_mono {n : ℕ} {A B : ℕ → ℕ → ℝ} (h : ∀ a b, a + b = n → A a b ≤ B a b) :
    leibnizSum n A ≤ leibnizSum n B :=
  Finset.sum_le_sum fun _ hi => mul_le_mul_of_nonneg_left
    (h _ _ (Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))) (by positivity)

theorem leibnizSum_nonneg {n : ℕ} {A : ℕ → ℕ → ℝ} (h : ∀ a b, a + b = n → 0 ≤ A a b) : 0 ≤ leibnizSum n A := by
  simpa [leibnizSum] using leibnizSum_mono (A := fun _ _ => 0) h

theorem leibnizSum_mul (n : ℕ) (A : ℕ → ℕ → ℝ) (t : ℝ) : leibnizSum n (fun a b => A a b * t) = leibnizSum n A * t := by
  simp only [leibnizSum, Finset.sum_mul, mul_assoc]

theorem leibnizSum_congr {n : ℕ} {A B : ℕ → ℕ → ℝ} (h : ∀ a b, a + b = n → A a b = B a b) :
    leibnizSum n A = leibnizSum n B :=
  le_antisymm (leibnizSum_mono fun a b e => (h a b e).le) (leibnizSum_mono fun a b e => (h a b e).ge)

/-! When two differentiation scales s and r coexist, retains termwise the small factor (s/r)^a falling on the first factor. -/
theorem leibnizSum_scale {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (n : ℕ) (A : ℕ → ℕ → ℝ) (t : ℝ) :
    leibnizSum n (fun a b => A a b / r ^ a * (t / s ^ b)) = leibnizSum n (fun a b => (s / r) ^ a * A a b) * (t / s ^ n) := by
  rw [← leibnizSum_mul]; exact leibnizSum_congr fun a b e => by rw [← e, pow_add, div_pow]; field_simp

/-- When the cutoff factor already carries is-order derivatives, subsequent differentiation requires cutoff constants only on the remaining subrange. -/
theorem partialMass_mul_scaled {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (hf : SmoothScalar f) (hg : SmoothScalar g)
    (js is : List Axis) (A B : ℕ → ℝ) (t : ℝ)
    (hA : ∀ ks : List Axis, ks.length ≤ js.length → ∀ x, |partials (ks ++ is) f x| ≤ A (ks.length + is.length) / r ^ (ks.length + is.length))
    (hB : ∀ ks : List Axis, ks.length ≤ js.length → partialMass ks g ≤ B ks.length * (t / s ^ ks.length)) :
    partialMass js (fun x => partials is f x * g x) ≤
      leibnizSum js.length (fun a b => (s / r) ^ a * (A (a + is.length) * B b)) * (t / r ^ is.length / s ^ js.length) := by
  refine (partialMass_mul_le (hf.partials is) hg js (fun a => A (a + is.length) / r ^ (a + is.length))
    (fun b => B b * (t / s ^ b)) (fun ks hk x => by rw [← partials_append]; exact hA ks hk x) hB).trans_eq ?_
  rw [← leibnizSum_scale hs hr js.length (fun a b => A (a + is.length) * B b)]
  exact leibnizSum_congr fun a b _ => by rw [pow_add]; field_simp

/-!
## Compact Scale

Scaling of the compactly supported symmetric divergence inverse, where r and s
are two radii on the unit torus. Both b/r and s/r are retained in the first-order
potential without prematurely replacing s/r by 1; the uniform-constant
corollary incurs only a single factor of 1 + log(r/s).
-/

variable {u : Slice} {D b r s A B₀ B₁ B₂ : ℝ}

/-- Here Bₖ is the k-th order termwise mass of M multiplied by sᵏ, z = s/r, and L = 1 + log(r/s). -/
@[expose] def correctionCost (B₀ B₁ B₂ z L : ℝ) : ℝ :=
  9 * (B₀ + 5 * inverseCost * (L * B₀ + B₁)) +
  27 * (B₁ + 5 * inverseCost * (L * (B₁ + z * B₀) + (B₂ + z * B₁)))

@[expose] def compactConstant : ℝ := correctionCost (17 / 16) (inverseCost * 2) (inverseCost * 2 ^ 2) 1 1

theorem compactConstant_pos : 0 < compactConstant := by
  have := inverseCost_pos; unfold compactConstant correctionCost; positivity

private theorem compactRows_scaled (hD : 0 < D) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hbr : b ≤ r) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (hp : 0 < s)
    (hU : ∀ js : List Axis, js.length ≤ 2 → ∀ i, partialMass js (fun x => u x i) ≤ A / (D * r) / s ^ js.length) :
    (∀ i j, partialMass [] (compactRows D hr u i j) ≤ (r / 16 + b) / r * A) ∧
    (∀ l i j, partialMass [l] (compactRows D hr u i j) ≤ inverseCost * (1 + s / r) * A / s) ∧
    (∀ l m i j, partialMass [l, m] (compactRows D hr u i j) ≤ inverseCost * (1 + s / r) ^ 2 * A / s ^ 2) := by
  have ha (i : Axis) : partialMass [] (fun x => u x i) ≤ A / (D * r) := by
    simpa only [List.length_nil, pow_zero, div_one] using hU [] (by simp) i
  have ha₁ (l i : Axis) : partialMass [l] (fun x => u x i) ≤ A / (D * r) / s := by
    simpa only [List.length_singleton, pow_one] using hU [l] (by simp) i
  have ha₂ (l m i : Axis) : partialMass [l, m] (fun x => u x i) ≤ A / (D * r) / s ^ 2 := hU [l, m] (by simp) i
  have hinv := inverseCost_pos.le; have hrb : 0 ≤ r / 16 + b := by linarith
  refine ⟨fun i j => ?_, fun l i j => ?_, fun l m i j => ?_⟩
  · refine (partialMass_compactRows (A := (r / 16 + b) * (A / (D * r)))
      hD hr h₀ hb hu hs [] (fun ks hk k => ?_) i j).trans_eq (by field_simp)
    rw [List.length_eq_zero_iff.mp hk]
    have h := localSegment_mass hr h₀ hb (w := fun _ => 1) contDiff_const (hu k) (component_outside hs k)
    simp only [integral_weight_one, one_mul] at h
    exact h.trans (by gcongr; exact ha k)
  · refine (partialMass_compactRows (A := inverseCost * (r * (A / (D * r) / s) + A / (D * r)))
      hD hr h₀ hb hu hs [l] (fun ks hk k => ?_) i j).trans_eq (by field_simp)
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hk
    have h1 : (∫ x, ‖partialsSlice [a] (segmentInverse hr (fun y => u y k)) x‖ ∂dx) ≤
        inverseCost * (r * partialMass [a] (fun y => u y k) + partialMass [] (fun y => u y k)) := by
      simp only [segmentInverse, localSegment_deriv_mass hr h₀ hb contDiff_const (hu k) (component_outside hs k),
        partialMass, ← compactLift_deriv_mass hb (hu k) (component_outside hs k)]
      exact mass_first_raw hr (compactLift_smooth hb (hu k) (component_outside hs k))
        ((compactLift_support (component_outside hs k)).trans (closedBall_subset_closedBall hbr))
        contDiff_const (by simp) (Hill.axis_norm a).le
    exact h1.trans (by gcongr; exact ha₁ a k; exact ha k)
  · refine (partialMass_compactRows (A := inverseCost * (r * (A / (D * r) / s ^ 2) + A / (D * r) / s +
        A / (D * r) / s + r⁻¹ * (A / (D * r)))) hD hr h₀ hb hu hs [l, m] (fun ks hk k => ?_) i j).trans_eq
      (by field_simp; ring)
    obtain _ | ⟨a, ks⟩ := ks; · simp at hk
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj hk)
    have h2 : (∫ x, ‖partialsSlice [a, c] (segmentInverse hr (fun y => u y k)) x‖ ∂dx) ≤
        inverseCost * (r * partialMass [a, c] (fun y => u y k) + partialMass [c] (fun y => u y k) +
          partialMass [a] (fun y => u y k) + r⁻¹ * partialMass [] (fun y => u y k)) := by
      simp only [segmentInverse, localSegment_deriv_mass hr h₀ hb contDiff_const (hu k) (component_outside hs k),
        partialMass, ← compactLift_deriv_mass hb (hu k) (component_outside hs k)]
      exact mass_second_raw hr (compactLift_smooth hb (hu k) (component_outside hs k))
        ((compactLift_support (component_outside hs k)).trans (closedBall_subset_closedBall hbr))
        contDiff_const (by simp) (Hill.axis_norm c).le (Hill.axis_norm a).le
    refine h2.trans ?_
    gcongr; · exact ha₂ a c k
    · exact ha₁ c k
    · exact ha₁ a k
    · exact ha k

variable {R S : ℝ}

private theorem compactCorrection_physical (hD : 0 < D) (hR : 0 < R) (h₀ : R / D / 16 ≤ b) (hb : b < 1 / 2)
    (hbr : b ≤ R / D) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (hS : 0 < S) (hsr : S ≤ R) (hA : 0 ≤ A)
    (hU : ∀ js : List Axis, js.length ≤ 2 → physicalL1 D (Damped.physicalPartial D js u) ≤ A / R / S ^ js.length) :
    tensorMass (boxVolume D⁻¹) (compactCorrection D (div_pos hR hD) u) +
      S * tensorGradientMass D (compactCorrection D (div_pos hR hD) u) ≤ compactConstant * (1 + Real.log (R / S)) * A := by
  have hr := div_pos hR hD; have hp := div_pos hS hD; have ht := div_le_div_of_nonneg_right hsr hD.le
  obtain ⟨ha, ha₁, ha₂⟩ := compactRows_scaled (A := A / D ^ 3) hD hr h₀ hb hbr hu hs hp fun js hj i => by
    have h := hU js hj
    rw [Damped.physicalPartial, physicalL1_smul, abs_of_pos (inv_pos.mpr (pow_pos hD _))] at h
    exact (partialMass_component hu js i).trans
      (((le_div_iff₀' (by positivity : 0 < D ^ 3 * (D ^ js.length)⁻¹)).mpr h).trans_eq (by rw [div_pow]; field_simp))
  have hQ := compactCorrection_smooth D hr h₀ hb hu hs
  have hM := tensorMass_of_entries hD hQ (compactCorrection_zero D hr h₀ hb hbr hu hs hp ht ha ha₁)
  have hG := tensorGradientMass_of_entries hD hQ (compactCorrection_first D hr h₀ hb hbr hu hs hp ht ha ha₁ ha₂)
  have hscale : tensorMass (boxVolume D⁻¹) (compactCorrection D hr u) +
      S * tensorGradientMass D (compactCorrection D hr u) ≤
        correctionCost ((R / D / 16 + b) / (R / D)) (inverseCost * (1 + S / R))
          (inverseCost * (1 + S / R) ^ 2) (S / R) (1 + Real.log (R / S)) * A := by
    have := add_le_add hM (mul_le_mul_of_nonneg_left hG (mul_pos hD hp).le)
    rw [mul_div_cancel₀ S hD.ne'] at this
    refine this.trans_eq ?_; rw [div_div_div_cancel_right₀ hD.ne']; unfold correctionCost; field_simp
  have hhi := inverseCost_pos; have hpos : 0 ≤ b := by linarith
  have hB₀ : (R / D / 16 + b) / (R / D) ≤ 17 / 16 := (div_le_iff₀ hr).mpr (by linarith)
  have hSR : S / R ≤ 1 := (div_le_one hR).mpr hsr; have h1SR : 1 + S / R ≤ 2 := by linarith
  have hl := Real.log_nonneg ((one_le_div hS).mpr hsr)
  have hcost : correctionCost ((R / D / 16 + b) / (R / D)) (inverseCost * (1 + S / R))
      (inverseCost * (1 + S / R) ^ 2) (S / R) (1 + Real.log (R / S)) ≤
        compactConstant * (1 + Real.log (R / S)) := by
    have h1 : correctionCost ((R / D / 16 + b) / (R / D)) (inverseCost * (1 + S / R))
        (inverseCost * (1 + S / R) ^ 2) (S / R) (1 + Real.log (R / S)) ≤
        correctionCost ((R / D / 16 + b) / (R / D)) (inverseCost * (1 + S / R))
          (inverseCost * (1 + S / R) ^ 2) (S / R) 1 * (1 + Real.log (R / S)) := by
      have hnn : 0 ≤ 9 * ((R / D / 16 + b) / (R / D) + 5 * inverseCost * (inverseCost * (1 + S / R))) +
          27 * (inverseCost * (1 + S / R) + 5 * inverseCost *
            (inverseCost * (1 + S / R) ^ 2 + S / R * (inverseCost * (1 + S / R)))) := by positivity
      unfold correctionCost; linarith only [mul_nonneg hnn hl]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    unfold compactConstant correctionCost; gcongr
  exact hscale.trans (mul_le_mul_of_nonneg_right hcost hA)

/-- When A = ρ min(d, 1) on each band, comparing the two coefficients together avoids the factor of 2 from estimating them separately. -/
theorem compactCorrection_band {d ρ : ℝ} (hD : 0 < D) (hR : 1 ≤ R)
    (h₀ : R / D / 16 ≤ b) (hb : b < 1 / 2) (hbr : b ≤ R / D)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (hd : 0 < d) (hρ : 0 ≤ ρ)
    (hU : ∀ js : List Axis, js.length ≤ 2 →
      physicalL1 D (Damped.physicalPartial D js u) ≤ ρ * min d 1 / R / (min d R) ^ js.length) :
    tensorMass (boxVolume D⁻¹) (compactCorrection D (div_pos (zero_lt_one.trans_le hR) hD) u) +
      tensorGradientMass D (compactCorrection D (div_pos (zero_lt_one.trans_le hR) hD) u) ≤
        compactConstant * (1 + Real.log (R / min d R)) * ρ := by
  have hr := zero_lt_one.trans_le hR
  have h := compactCorrection_physical hD hr h₀ hb hbr hu hs (lt_min hd hr)
    (min_le_right d R) (mul_nonneg hρ (lt_min hd zero_lt_one).le) hU
  apply le_of_mul_le_mul_left _ (lt_min hd zero_lt_one); rw [mul_add]
  exact (add_le_add (mul_le_of_le_one_left (tensorMass_nonneg _ _) (min_le_right d 1))
    (mul_le_mul_of_nonneg_right (min_le_min le_rfl hR) (tensorGradientMass_nonneg _ _))).trans (h.trans_eq (by ring))

end

end CriticalNS.Fourier
