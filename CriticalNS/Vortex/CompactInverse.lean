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

section Shard_CompactMoments

/-!
Two compatibility conditions for the compactly supported symmetric divergence
inverse. A row-wise divergence inverse is constructed first and then averaged
over the group; after averaging, the off-diagonal components have zero mean,
so each input to the second divergence inverse also has zero mean. Working
entirely on the torus avoids branch choices for coordinate moments and local
integrations by parts.
-/

namespace CriticalNS.Fourier
open MeasureTheory Rotations Chart

variable {u : Slice} {M : TensorField} {D b : ℝ} {T : (Torus → ℝ) → Slice}

private theorem equivariant_component_mean_zero (hu : Integrable u dx) (he : Equivariant u) (i : Axis) :
    (∫ x, u x i ∂dx) = 0 := by
  let P : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change (∫ x, P (u x) ∂dx) = 0
  rw [P.integral_comp_comm hu, he.integral_eq_zero, map_zero]

private theorem EquivariantTensor.component_integral (he : EquivariantTensor M) (g : Gamma) (i j : Axis) :
    (∫ x, M i j x ∂dx) = ((g.ε i : ℤ) : ℝ) * (((g.ε j : ℤ) : ℝ) *
      ∫ x, M (g.perm i) (g.perm j) x ∂dx) := by
  conv_lhs => rw [← he g]
  simp_rw [pushTensor_apply, integral_const_mul, integral_act]

private theorem EquivariantTensor.offDiagonal_zero (he : EquivariantTensor M) {i j : Axis}
    (hij : i ≠ j) : (∫ x, M i j x ∂dx) = 0 := by
  have h₁ := he.component_integral (fromSigns 1 (-1) 1) i j
  have h₂ := he.component_integral (fromSigns 1 1 (-1)) i j
  fin_cases i <;> fin_cases j <;> simp [fromSigns] at hij h₁ h₂ ⊢ <;> linarith

@[expose] def skewEntry (M : TensorField) (i j : Axis) : Torus → ℝ := M i j - M j i

private theorem smooth_skewEntry (hM : SmoothTensor M) (i j : Axis) : SmoothScalar (skewEntry M i j) :=
  (hM i j).sub (hM j i)

private theorem skewEntry_swap (M : TensorField) (i j : Axis) : skewEntry M j i = -skewEntry M i j :=
  (neg_sub _ _).symm

private theorem EquivariantTensor.skewEntry_zero (he : EquivariantTensor M) (hM : SmoothTensor M)
    (i j : Axis) : (∫ x, skewEntry M i j x ∂dx) = 0 := by
  by_cases h : i = j
  · subst j
    simp [skewEntry]
  simp only [skewEntry, Pi.sub_apply]
  rw [integral_sub (((hM i j).memLp 1).integrable le_rfl) (((hM j i).memLp 1).integrable le_rfl),
    he.offDiagonal_zero h, he.offDiagonal_zero (Ne.symm h), sub_zero]

/-! Since T solves the divergence equation in unit coordinates, the row potential at physical period D acquires an extra factor of D. -/
@[expose] def rowPotential (D : ℝ) (T : (Torus → ℝ) → Slice) (u : Slice) : TensorField :=
  fun i j x => D * T (fun y => u y i) x j

private theorem smooth_rowPotential (D : ℝ) (hs : ∀ i, SmoothSlice (T (fun y => u y i))) :
    SmoothTensor (rowPotential D T u) := fun i j => ContDiff.mul contDiff_const (hs i j)

private theorem rowPotential_div (D : ℝ) (hs : ∀ i, SmoothSlice (T (fun y => u y i)))
    (hd : ∀ i, divergenceX (T (fun y => u y i)) = (fun y => u y i)) :
    tensorDiv (rowPotential D T u) = D • u := by
  ext x i
  rw [tensorDiv_apply]
  change (∑ j, partialX j (fun y => D * T (fun z => u z i) y j) x) = D * u x i
  simp only [partialX_const_mul (hs i _), ← Finset.mul_sum]
  exact congrArg (D * ·) (congrFun (hd i) x)

@[expose] def averagedRows (D : ℝ) (T : (Torus → ℝ) → Slice) (u : Slice) : TensorField :=
  tensorAverage (rowPotential D T u)

private theorem smooth_averagedRows (D : ℝ) (hs : ∀ i, SmoothSlice (T (fun y => u y i))) :
    SmoothTensor (averagedRows D T u) := smooth_tensorAverage (smooth_rowPotential D hs)

private theorem averagedRows_div (hD : 0 < D) (he : Equivariant u)
    (hs : ∀ i, SmoothSlice (T (fun y => u y i)))
    (hd : ∀ i, divergenceX (T (fun y => u y i)) = (fun y => u y i)) :
    D⁻¹ • tensorDiv (averagedRows D T u) = u := by
  have h : Equivariant (D • u) := by
    intro g x
    rw [Pi.smul_apply, Pi.smul_apply, he g, map_smul]
  rw [averagedRows, tensorDiv_average (smooth_rowPotential D hs), rowPotential_div D hs hd,
    h.average_eq_self, inv_smul_smul₀ hD.ne']

private theorem averagedRows_skew_mean (D : ℝ) (hs : ∀ i, SmoothSlice (T (fun y => u y i))) (i j : Axis) :
    (∫ x, skewEntry (averagedRows D T u) i j x ∂dx) = 0 :=
  (tensorAverage_equivariant _).skewEntry_zero (smooth_averagedRows D hs) i j

private theorem averagedRows_outside (D : ℝ)
    (ht : ∀ i x, b < flatDist x 0 → T (fun y => u y i) x = 0)
    (x : Torus) (hx : b < flatDist x 0) (i j : Axis) : averagedRows D T u i j x = 0 := by
  have hr (y : Torus) (hy : b < 1 * flatDist y 0) :
      tensorValue (rowPotential D T u) y = 0 := by
    rw [one_mul] at hy
    ext l k
    change D * T (fun z => u z k) y l = 0
    rw [ht k y hy, PiLp.zero_apply, mul_zero]
  exact congrArg (fun A : StressSpace => A j i)
    (tensorAverage_zero_of_radius hr (show b < 1 * flatDist x 0 by rwa [one_mul]))

end CriticalNS.Fourier

end Shard_CompactMoments

section Shard_CompactSymmetry

/-!
Permuting indices of the third-order tensor so that its row divergence cancels
the skew-symmetric part of the first-order potential. Antisymmetry in the last
two indices ensures that the iterated divergence vanishes. Since the second
right inverse uses unit coordinates, its preceding physical period factor cancels
the subsequent physical derivative factor.
-/

namespace CriticalNS.Fourier
open MeasureTheory Rotations Chart Set

abbrev Tensor3 := Axis → Axis → Axis → Torus → ℝ

@[expose] def SmoothTensor3 (C : Tensor3) : Prop := ∀ i j k, SmoothScalar (C i j k)

@[expose] def thirdDiv (C : Tensor3) : TensorField := fun i j x => ∑ k, partialX k (C i j k) x

@[expose] def cyclicTensor (C : Tensor3) : Tensor3 :=
  fun i j k x => (1/2) * (C i j k x - C j k i x + C k i j x)

@[expose] def correctedStress (M : TensorField) (C : Tensor3) : TensorField := M - thirdDiv (cyclicTensor C)

variable {C : Tensor3} {M : TensorField} {D b : ℝ}

private theorem smooth_thirdDiv (hC : SmoothTensor3 C) : SmoothTensor (thirdDiv C) :=
  fun i j => ContDiff.sum (fun k _ => (hC i j k).partialX k)

private theorem smooth_cyclicTensor (hC : SmoothTensor3 C) : SmoothTensor3 (cyclicTensor C) :=
  fun i j k => ContDiff.mul contDiff_const
    (ContDiff.add (ContDiff.sub (hC i j k) (hC j k i)) (hC k i j))

private theorem smooth_correctedStress (hM : SmoothTensor M) (hC : SmoothTensor3 C) :
    SmoothTensor (correctedStress M C) := hM.sub (smooth_thirdDiv (smooth_cyclicTensor hC))

private theorem cyclicTensor_skew (hs : ∀ i j k, C i j k = -C j i k) (i j k : Axis) :
    cyclicTensor C i j k = -cyclicTensor C i k j := by
  funext x
  simp only [cyclicTensor, Pi.neg_apply]
  rw [hs i j k, hs j k i, hs k i j]
  simp only [Pi.neg_apply]
  ring

private theorem cyclicTensor_difference (hs : ∀ i j k, C i j k = -C j i k) (i j k : Axis) :
    cyclicTensor C i j k - cyclicTensor C j i k = C i j k := by
  funext x
  simp only [cyclicTensor, Pi.sub_apply]
  rw [hs j i k, hs i k j, hs k j i]
  simp only [Pi.neg_apply]
  ring

private theorem partialX_neg {f : Torus → ℝ} (hf : SmoothScalar f) (i : Axis) :
    partialX i (-f) = -partialX i f := by
  rw [← neg_one_smul ℝ f, ← neg_one_smul ℝ (partialX i f)]
  exact partialX_const_mul hf _ _

private theorem partialX_thirdDiv (hC : SmoothTensor3 C) (i j l : Axis) (x : Torus) :
    partialX l (thirdDiv C i j) x = ∑ k, partialX l (partialX k (C i j k)) x :=
  congrFun (partialX_sum _ (g := fun k => partialX k (C i j k))
    (fun k _ => (hC i j k).partialX k) l) x

private theorem tensorDiv_thirdDiv (hC : SmoothTensor3 C) (hs : ∀ i j k, C i j k = -C i k j) :
    tensorDiv (thirdDiv C) = 0 := by
  ext x i
  rw [tensorDiv_apply]
  simp only [partialX_thirdDiv hC]
  let A (j k : Axis) := partialX j (partialX k (C i j k)) x
  have ha (j k : Axis) : A j k = -A k j := by
    unfold A
    rw [hs i j k, partialX_neg (hC _ _ _), partialX_neg ((hC _ _ _).partialX _),
      Pi.neg_apply, partialX_comm (hC _ _ _) j k]
  change (∑ j, ∑ k, A j k) = 0
  have he : (∑ j, ∑ k, A j k) = -(∑ j, ∑ k, A j k) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => ha k j
  linarith

private theorem skew_thirdDiv_cyclic (hC : SmoothTensor3 C) (hs : ∀ i j k, C i j k = -C j i k)
    (i j : Axis) :
    skewEntry (thirdDiv (cyclicTensor C)) i j = thirdDiv C i j := by
  have ht := smooth_cyclicTensor hC
  funext x
  simp only [skewEntry, Pi.sub_apply, thirdDiv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← congrFun (partialX_sub (ht i j k) (ht j i k) k) x]
  change partialX k (cyclicTensor C i j k - cyclicTensor C j i k) x = _
  rw [cyclicTensor_difference hs]

private theorem correctedStress_symmetric (hC : SmoothTensor3 C)
    (hs : ∀ i j k, C i j k = -C j i k)
    (hd : ∀ i j, thirdDiv C i j = skewEntry M i j)
    (x : Torus) (i j : Axis) :
    correctedStress M C i j x = correctedStress M C j i x := by
  have he := congrFun ((skew_thirdDiv_cyclic hC hs i j).trans (hd i j)) x
  simp only [skewEntry, correctedStress, Pi.sub_apply] at he ⊢
  linarith

private theorem correctedStress_div (hM : SmoothTensor M) (hC : SmoothTensor3 C)
    (hs : ∀ i j k, C i j k = -C j i k) :
    tensorDiv (correctedStress M C) = tensorDiv M := by
  rw [correctedStress, tensorDiv_sub hM (smooth_thirdDiv (smooth_cyclicTensor hC)),
    tensorDiv_thirdDiv (smooth_cyclicTensor hC) (cyclicTensor_skew hs), sub_zero]

theorem partialX_outside {f : Torus → ℝ} (h : ∀ x, b < flatDist x 0 → f x = 0)
    {x : Torus} (hx : b < flatDist x 0) (j : Axis) : partialX j f x = 0 := by
  have hs : tsupport f ⊆ {y | flatDist y 0 ≤ b} :=
    closure_minimal (fun y hy => le_of_not_gt (fun hh => hy (h y hh)))
      (isClosed_le (continuous_flatDist 0) continuous_const)
  exact partialX_of_notMem_tsupport (fun hm => hx.not_ge (hs hm)) j

private theorem correctedStress_outside (hM : ∀ x, b < flatDist x 0 → ∀ i j, M i j x = 0)
    (hC : ∀ x, b < flatDist x 0 → ∀ i j k, C i j k x = 0)
    (x : Torus) (hx : b < flatDist x 0) (i j : Axis) : correctedStress M C i j x = 0 := by
  have hb (k : Axis) (y : Torus) (hy : b < flatDist y 0) : cyclicTensor C i j k y = 0 := by
    simp only [cyclicTensor, hC y hy, sub_self, add_zero, mul_zero]
  simp only [correctedStress, Pi.sub_apply, hM x hx, thirdDiv,
    partialX_outside (hb _) hx, Finset.sum_const_zero, sub_zero]

variable {T : (Torus → ℝ) → Slice}

@[expose] def skewPotential (T : (Torus → ℝ) → Slice) (M : TensorField) : Tensor3 :=
  fun i j k x => T (skewEntry M i j) x k

private theorem skewPotential_antisymmetric (ht : ∀ f, T (-f) = -T f) (M : TensorField)
    (i j k : Axis) : skewPotential T M i j k = -skewPotential T M j i k := by
  funext x
  rw [Pi.neg_apply, skewPotential, skewPotential, skewEntry_swap M i j, ht,
    Pi.neg_apply, PiLp.neg_apply, neg_neg]

private theorem smooth_skewPotential (hs : ∀ i j, SmoothSlice (T (skewEntry M i j))) :
    SmoothTensor3 (skewPotential T M) := fun i j k => hs i j k

private theorem skewPotential_div (hd : ∀ i j, divergenceX (T (skewEntry M i j)) = skewEntry M i j)
    (i j : Axis) : thirdDiv (skewPotential T M) i j = skewEntry M i j := hd i j

private theorem skewEntry_outside (hM : ∀ x, b < flatDist x 0 → ∀ i j, M i j x = 0)
    (i j : Axis) (x : Torus) (hx : b < flatDist x 0) : skewEntry M i j x = 0 := by
  rw [skewEntry, Pi.sub_apply, hM x hx, hM x hx, sub_zero]

private theorem skewPotential_outside
    (ht : ∀ i j x, b < flatDist x 0 → T (skewEntry M i j) x = 0)
    (x : Torus) (hx : b < flatDist x 0) (i j k : Axis) : skewPotential T M i j k x = 0 := by
  rw [skewPotential, ht i j x hx, PiLp.zero_apply]

end CriticalNS.Fourier

end Shard_CompactSymmetry

section Shard_CompactLift

/-!
Lifts functions supported in a local ball on the unit torus to Euclidean space,
inverting local periodization. The lift vanishes outside the ball of radius 1/2
with closed support strictly separated from its boundary, preserving the L¹
mass of ordered coordinate derivatives at every order.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii Set Metric Filter
open scoped Real ContDiff Topology

variable {b : ℝ} {f : Torus → ℝ} {u : Vec → Vec}

@[expose] def compactLift (f : Torus → ℝ) (x : Vec) : ℝ :=
  if ‖x‖ < 1/2 then f (wrap x) else 0

private theorem compactLift_neg (f : Torus → ℝ) : compactLift (-f) = -compactLift f := by
  funext x
  simp only [compactLift, Pi.neg_apply]
  split <;> simp

theorem compactLift_zero (hs : ∀ x, b < flatDist x 0 → f x = 0)
    {x : Vec} (hx : b < ‖x‖) : compactLift f x = 0 := by
  rw [compactLift]
  split
  · next h => exact hs (wrap x) (by rw [wrap_flatDist (cube_of_norm_lt h)]; exact hx)
  · rfl

theorem compactLift_support (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    tsupport (compactLift f) ⊆ closedBall 0 b := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h => hx (compactLift_zero hs h)

private theorem compactLift_compact (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    HasCompactSupport (compactLift f) :=
  (isCompact_closedBall _ b).of_isClosed_subset (isClosed_tsupport _) (compactLift_support hs)

private theorem compactLift_inside {x : Vec} (hx : ‖x‖ < 1/2) :
    compactLift f =ᶠ[𝓝 x] f ∘ wrap := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact ite_eq_left hy

private theorem compactLift_outside (hs : ∀ x, b < flatDist x 0 → f x = 0)
    {x : Vec} (hx : b < ‖x‖) : compactLift f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact compactLift_zero hs hy

theorem compactLift_smooth (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) : ContDiff ℝ ∞ (compactLift f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rcases lt_or_ge ‖x‖ (1/2) with hx | hx
  · exact (Damped.smooth_wrap hf).contDiffAt.congr_of_eventuallyEq (compactLift_inside hx)
  · exact contDiffAt_const.congr_of_eventuallyEq (compactLift_outside hs (hb.trans_le hx))

theorem compactLift_rep (hb : b < 1/2) (hs : ∀ x, b < flatDist x 0 → f x = 0)
    (x : Torus) : compactLift f (rep x) = f x := by
  rw [compactLift, rep_norm, wrap_rep]
  split
  · rfl
  · next h => exact (hs x (hb.trans_le (le_of_not_gt h))).symm

theorem compactLift_period (hb : b < 1/2) (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    period (compactLift f) = f := by
  funext x
  rw [period_eq_rep hb (compactLift_support hs), compactLift_rep hb hs]

private theorem compactLift_integral (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    (∫ x, compactLift f x) = ∫ x, f x ∂dx := by
  have hi := (compactLift_smooth hb hf hs).continuous.integrable_of_hasCompactSupport
    (μ := volume) (compactLift_compact hs)
  rw [← integral_period hi, compactLift_period hb hs]

private theorem compactLift_mass (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    (∫ x, ‖compactLift f x‖) = ∫ x, ‖f x‖ ∂dx := by
  have hi := (compactLift_smooth hb hf hs).continuous.integrable_of_hasCompactSupport
    (μ := volume) (compactLift_compact hs)
  rw [← integral_norm_period hb (compactLift_support hs) hi, compactLift_period hb hs]

theorem dir_compactLift (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (j : Axis) :
    dir (Hill.axis j) (compactLift f) = compactLift (partialX j f) := by
  funext x
  rw [dir]
  rcases lt_or_ge ‖x‖ (1/2) with hx | hx
  · rw [(compactLift_inside (f := f) hx).fderiv_eq, compactLift, ite_eq_left hx]
    exact (partialX_lift (v := f ∘ wrap) (fun _ => rfl)
      ((Damped.smooth_wrap hf).differentiable (by simp)) x j).symm
  · rw [(compactLift_outside hs (hb.trans_le hx)).fderiv_eq, compactLift, ite_eq_right hx.not_gt]
    simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : Vec → E}

@[expose] def coordDerivs : List Axis → (Vec → E) → Vec → E
  | [] => id
  | i :: js => fun v => dir (Hill.axis i) (coordDerivs js v)

private theorem contDiff_coordDerivs (hv : ContDiff ℝ ∞ v) (js : List Axis) :
    ContDiff ℝ ∞ (coordDerivs js v) := by
  induction js with
  | nil => exact hv
  | cons i js ih => exact contDiff_dir _ ih

theorem support_coordDerivs (v : Vec → E) (js : List Axis) :
    tsupport (coordDerivs js v) ⊆ tsupport v := by
  induction js with
  | nil => exact Subset.rfl
  | cons i js ih => exact (tsupport_dir _ _).trans ih

theorem partials_outside (hs : ∀ x, b < flatDist x 0 → f x = 0) (js : List Axis) :
    ∀ x, b < flatDist x 0 → partials js f x = 0 := by
  induction js with
  | nil => exact hs
  | cons j js ih => exact fun _ hx => partialX_outside ih hx j

theorem coordDerivs_compactLift (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (js : List Axis) :
    coordDerivs js (compactLift f) = compactLift (partials js f) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change dir (Hill.axis j) (coordDerivs js (compactLift f)) = _
    rw [ih, dir_compactLift hb (hf.partials js) (partials_outside hs js), partials_cons]

theorem compactLift_deriv_mass (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (js : List Axis) :
    (∫ x, ‖coordDerivs js (compactLift f) x‖) = ∫ x, ‖partials js f x‖ ∂dx := by
  rw [coordDerivs_compactLift hb hf hs, compactLift_mass hb (hf.partials js) (partials_outside hs js)]

theorem smooth_period_slice (hb : b < 1/2) (hs : tsupport u ⊆ closedBall 0 b)
    (hu : ContDiff ℝ ∞ u) : SmoothSlice (period u) :=
  (contDiff_piLp 2).mp (contDiff_local_period hb hs hu)

private theorem divergence_period_slice (hb : b < 1/2) (hs : tsupport u ⊆ closedBall 0 b)
    (hu : ContDiff ℝ ∞ u) (x : Torus) :
    divergenceX (period u) x = LinearMap.trace ℝ Vec (fderiv ℝ u (rep x)).toLinearMap := by
  have he := Damped.trace_wrap (smooth_period_slice hb hs hu) (rep x)
  rw [show period u ∘ wrap = periodSum u from funext (period_wrap u), fderiv_periodSum hb hs,
    wrap_rep] at he
  exact he.symm

theorem partialSlice_period (hb : b < 1/2) (hs : tsupport u ⊆ closedBall 0 b)
    (hu : ContDiff ℝ ∞ u) (j : Axis) :
    partialSlice j (period u) = period (dir (Hill.axis j) u) := by
  funext x
  have he := fderiv_wrap_axis (smooth_period_slice hb hs hu) (rep x) j
  rw [show period u ∘ wrap = periodSum u from funext (period_wrap u), fderiv_periodSum hb hs,
    wrap_rep] at he
  rw [period_eq_rep hb ((tsupport_dir _ _).trans hs)]
  exact he.symm

theorem partialsSlice_period (hb : b < 1/2) (hs : tsupport u ⊆ closedBall 0 b)
    (hu : ContDiff ℝ ∞ u) (js : List Axis) :
    partialsSlice js (period u) = period (coordDerivs js u) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [partialsSlice_cons, ih, partialSlice_period hb ((support_coordDerivs u js).trans hs)
      (contDiff_coordDerivs hu js), coordDerivs]

theorem partialsSlice_period_mass (hb : b < 1/2) (hs : tsupport u ⊆ closedBall 0 b)
    (hu : ContDiff ℝ ∞ u) (js : List Axis) :
    (∫ x, ‖partialsSlice js (period u) x‖ ∂dx) = ∫ x, ‖coordDerivs js u x‖ := by
  have ht := (support_coordDerivs u js).trans hs
  rw [partialsSlice_period hb hs hu, integral_norm_period hb ht
    ((contDiff_coordDerivs hu js).continuous.integrable_of_hasCompactSupport
      ((isCompact_closedBall _ b).of_isClosed_subset (isClosed_tsupport _) ht))]

end CriticalNS.Fourier

end Shard_CompactLift

section Shard_CompactInverse

/-!
Local segment operator on the unit torus, with density radius r/16 and input
radius b. Requiring only r/16 ≤ b < 1/2 preserves support and yields the
divergence identity. Mass constants retain the sum of both radii, and time
weights 1 and t correspond respectively to the divergence inverse and the
transpose of the curl preimage.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii Set Metric
open scoped Real ContDiff

variable {b r : ℝ} {f : Torus → ℝ} {w : ℝ → ℝ}

@[expose] def localSegment (hr : 0 < r) (w : ℝ → ℝ) (f : Torus → ℝ) : Slice :=
  period (weighted w (density hr) (compactLift f) id)

@[expose] def segmentInverse (hr : 0 < r) (f : Torus → ℝ) : Slice := localSegment hr (fun _ => 1) f

theorem localSegment_neg (hr : 0 < r) (w : ℝ → ℝ) (f : Torus → ℝ) :
    localSegment hr w (-f) = -localSegment hr w f := by
  funext x
  simp only [localSegment, period, periodSum, compactLift_neg, weighted, slab, fiber,
    Pi.neg_apply, mul_neg, neg_smul, integral_neg, smul_neg, intervalIntegral.integral_neg, tsum_neg]

private theorem segmentInverse_neg (hr : 0 < r) (f : Torus → ℝ) :
    segmentInverse hr (-f) = -segmentInverse hr f := localSegment_neg hr _ _

theorem segmentLift_support (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (w : ℝ → ℝ) :
    tsupport (weighted w (density hr) (compactLift f) id) ⊆ closedBall 0 b :=
  (tsupport_weighted w (density_compact hr) (compactLift_compact hs) id).trans
    (segJoin_subset_convex (convex_closedBall _ _)
      ((density_tsupport hr).subset.trans (closedBall_subset_closedBall h₀)) (compactLift_support hs))

private theorem segmentLift_smooth (hr : 0 < r) (hb : b < 1/2) (hw : ContDiff ℝ ∞ w)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    ContDiff ℝ ∞ (weighted w (density hr) (compactLift f) id) :=
  contDiff_weighted (density_smooth hr) (compactLift_smooth hb hf hs)
    (density_tsupport hr).subset (compactLift_support hs) contDiff_id hw

theorem localSegment_outside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (w : ℝ → ℝ)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (x : Torus) (hx : b < flatDist x 0) :
    localSegment hr w f x = 0 :=
  period_zero_of_dist_gt hb (segmentLift_support hr h₀ hs w) hx

theorem localSegment_smooth (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hw : ContDiff ℝ ∞ w)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    SmoothSlice (localSegment hr w f) :=
  smooth_period_slice hb (segmentLift_support hr h₀ hs w) (segmentLift_smooth hr hb hw hf hs)

private theorem segmentInverse_smooth (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    SmoothSlice (segmentInverse hr f) :=
  localSegment_smooth hr h₀ hb contDiff_const hf hs

private theorem segmentInverse_outside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (x : Torus) (hx : b < flatDist x 0) :
    segmentInverse hr f x = 0 := localSegment_outside hr h₀ hb _ hs x hx

private theorem segmentInverse_div_mean (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) (x : Torus) :
    divergenceX (segmentInverse hr f) x = f x - density hr (rep x) * ∫ y, f y ∂dx := by
  rw [segmentInverse, localSegment, divergence_period_slice hb (segmentLift_support hr h₀ hs _)
    (segmentLift_smooth hr hb contDiff_const hf hs),
    div_weighted_one (density_smooth hr) (compactLift_smooth hb hf hs)
      (density_tsupport hr).subset (compactLift_support hs), density_unit, one_mul,
    compactLift_rep hb hs, compactLift_integral hb hf hs]

private theorem segmentInverse_div (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0)
    (hz : (∫ x, f x ∂dx) = 0) : divergenceX (segmentInverse hr f) = f := by
  funext x
  rw [segmentInverse_div_mean hr h₀ hb hf hs, hz, mul_zero, sub_zero]

theorem localSegment_deriv_mass (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hw : ContDiff ℝ ∞ w)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) (js : List Axis) :
    (∫ x, ‖partialsSlice js (localSegment hr w f) x‖ ∂dx) =
      ∫ x, ‖coordDerivs js (weighted w (density hr) (compactLift f) id) x‖ :=
  partialsSlice_period_mass hb (segmentLift_support hr h₀ hs w) (segmentLift_smooth hr hb hw hf hs) js

theorem localSegment_mass (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hw : ContDiff ℝ ∞ w)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    (∫ x, ‖localSegment hr w f x‖ ∂dx) ≤
      (∫ t in (0:ℝ)..1, ‖w t‖) * (r/16 + b) * ∫ x, ‖f x‖ ∂dx := by
  have h := integral_norm_weighted_id (density_smooth hr) (compactLift_smooth hb hf hs)
    (density_tsupport hr).subset (compactLift_support hs) (by linarith) hw.continuous
  rw [integral_norm_density, compactLift_mass hb hf hs] at h
  exact (localSegment_deriv_mass hr h₀ hb hw hf hs []).le.trans (h.trans_eq (by ring))

private theorem segmentInverse_mass (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    (∫ x, ‖segmentInverse hr f x‖ ∂dx) ≤ (r/16 + b) * ∫ x, ‖f x‖ ∂dx := by
  simpa only [integral_weight_one, one_mul, segmentInverse] using
    localSegment_mass hr h₀ hb (w := fun _ => 1) contDiff_const hf hs

end CriticalNS.Fourier

end Shard_CompactInverse

section Shard_CompactCorrection

/-!
Explicit solution of the local symmetric divergence inverse. The first segment
integral is applied rowwise, followed by group averaging to eliminate
off-diagonal means, and the second is applied only to the skew-symmetric part;
the resulting divergence equals the input pointwise even before projection.
-/

namespace CriticalNS.Fourier
open MeasureTheory Rotations Chart

variable {D b r : ℝ} {u : Slice}

@[expose] def compactRows (D : ℝ) (hr : 0 < r) (u : Slice) : TensorField :=
  averagedRows D (segmentInverse hr) u

@[expose] def compactSkew (D : ℝ) (hr : 0 < r) (u : Slice) : Tensor3 :=
  skewPotential (segmentInverse hr) (compactRows D hr u)

@[expose] def compactCorrection (D : ℝ) (hr : 0 < r) (u : Slice) : TensorField :=
  correctedStress (compactRows D hr u) (compactSkew D hr u)

theorem component_outside (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (i : Axis) (x : Torus) (hx : b < flatDist x 0) : u x i = 0 := by
  rw [hs x hx, PiLp.zero_apply]

private theorem rowInverse_smooth (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (i : Axis) :
    SmoothSlice (segmentInverse hr (fun x => u x i)) :=
  segmentInverse_smooth hr h₀ hb (hu i) (component_outside hs i)

private theorem compactRows_smooth (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    SmoothTensor (compactRows D hr u) :=
  smooth_averagedRows D (rowInverse_smooth hr h₀ hb hu hs)

private theorem compactRows_outside (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    ∀ x, b < flatDist x 0 → ∀ i j, compactRows D hr u i j x = 0 :=
  averagedRows_outside D (fun i => segmentInverse_outside hr h₀ hb (component_outside hs i))

private theorem compactRows_equivariant (D : ℝ) (hr : 0 < r) (u : Slice) :
    EquivariantTensor (compactRows D hr u) := tensorAverage_equivariant _

private theorem compactRows_div (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (he : Equivariant u) :
    D⁻¹ • tensorDiv (compactRows D hr u) = u :=
  averagedRows_div hD he (rowInverse_smooth hr h₀ hb hu hs)
    (fun i => segmentInverse_div hr h₀ hb (hu i) (component_outside hs i)
      (equivariant_component_mean_zero hu.integrable he i))

private theorem compactSkew_smooth (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    SmoothTensor3 (compactSkew D hr u) :=
  smooth_skewPotential fun i j => segmentInverse_smooth hr h₀ hb
    (smooth_skewEntry (compactRows_smooth D hr h₀ hb hu hs) i j)
    (skewEntry_outside (compactRows_outside D hr h₀ hb hs) i j)

private theorem compactSkew_outside (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    ∀ x, b < flatDist x 0 → ∀ i j k, compactSkew D hr u i j k x = 0 :=
  skewPotential_outside (fun i j => segmentInverse_outside hr h₀ hb
    (skewEntry_outside (compactRows_outside D hr h₀ hb hs) i j))

private theorem compactSkew_antisymmetric (D : ℝ) (hr : 0 < r) (u : Slice) (i j k : Axis) :
    compactSkew D hr u i j k = -compactSkew D hr u j i k :=
  skewPotential_antisymmetric (segmentInverse_neg hr) _ i j k

private theorem compactSkew_div (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (i j : Axis) :
    thirdDiv (compactSkew D hr u) i j = skewEntry (compactRows D hr u) i j := by
  have hm := compactRows_smooth D hr h₀ hb hu hs
  exact skewPotential_div (T := segmentInverse hr)
    (fun i j => segmentInverse_div hr h₀ hb (smooth_skewEntry hm i j)
      (skewEntry_outside (compactRows_outside D hr h₀ hb hs) i j)
      ((compactRows_equivariant D hr u).skewEntry_zero hm i j)) i j

theorem compactCorrection_smooth (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    SmoothTensor (compactCorrection D hr u) :=
  smooth_correctedStress (compactRows_smooth D hr h₀ hb hu hs)
    (compactSkew_smooth D hr h₀ hb hu hs)

theorem compactCorrection_outside (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    ∀ x, b < flatDist x 0 → ∀ i j, compactCorrection D hr u i j x = 0 :=
  correctedStress_outside (compactRows_outside D hr h₀ hb hs)
    (compactSkew_outside D hr h₀ hb hs)

theorem compactCorrection_symmetric (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    ∀ x i j, compactCorrection D hr u i j x = compactCorrection D hr u j i x :=
  correctedStress_symmetric (compactSkew_smooth D hr h₀ hb hu hs)
    (compactSkew_antisymmetric D hr u) (compactSkew_div D hr h₀ hb hu hs)

theorem compactCorrection_div (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (he : Equivariant u) :
    D⁻¹ • tensorDiv (compactCorrection D hr u) = u := by
  rw [compactCorrection, correctedStress_div (compactRows_smooth D hr h₀ hb hu hs)
    (compactSkew_smooth D hr h₀ hb hu hs) (compactSkew_antisymmetric D hr u),
    compactRows_div hD hr h₀ hb hu hs he]

private theorem compactCorrection_residual (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (he : Equivariant u) :
    stressResidual D (compactCorrection_smooth D hr h₀ hb hu hs) =
      forceAction (boxVolume D⁻¹) u (smooth_integrable_finite hu) := by
  ext φ
  rw [stressResidual_apply]
  have ht (x : Torus) : D⁻¹ • tensorDiv (compactCorrection D hr u) x = u x :=
    congrFun (compactCorrection_div hD hr h₀ hb hu hs he) x
  simp_rw [ht]
  rfl

end CriticalNS.Fourier

end Shard_CompactCorrection

section Shard_CompactBudget

/-!
Termwise mass of ordered partial derivatives of arbitrary order. Antisymmetry in
the last two indices of the third-order tensor leaves only two terms in each
divergence component; integration constants and coordinate-sum factors are kept
separate.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart
open scoped Real

variable {f g : Torus → ℝ} {M : TensorField} {C : Tensor3} {A B D : ℝ}

@[expose] def partialMass (js : List Axis) (f : Torus → ℝ) : ℝ := ∫ x, ‖partials js f x‖ ∂dx

private theorem partialMass_nonneg (js : List Axis) (f : Torus → ℝ) : 0 ≤ partialMass js f :=
  integral_nonneg fun _ => norm_nonneg _

theorem partials_append (js ks : List Axis) (f : Torus → ℝ) :
    partials (js ++ ks) f = partials js (partials ks f) := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [List.cons_append, partials_cons, ih, partials_cons]

theorem partials_const_mul (hf : SmoothScalar f) (a : ℝ) (js : List Axis) :
    partials js (fun x => a * f x) = fun x => a * partials js f x := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [partials_cons, ih, partialX_const_mul (hf.partials js), partials_cons]

theorem partials_add (hf : SmoothScalar f) (hg : SmoothScalar g) (js : List Axis) :
    partials js (f+g) = partials js f + partials js g := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [partials_cons, ih, partialX_add (hf.partials js) (hg.partials js)]; rfl

theorem partials_sub (hf : SmoothScalar f) (hg : SmoothScalar g) (js : List Axis) :
    partials js (f-g) = partials js f - partials js g := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [partials_cons, ih]
    exact partialX_sub (hf.partials js) (hg.partials js) j

private theorem partials_sum {ι : Type*} (s : Finset ι) {V : ι → Torus → ℝ}
    (hV : ∀ a ∈ s, SmoothScalar (V a)) (js : List Axis) :
    partials js (fun x => ∑ a ∈ s, V a x) = fun x => ∑ a ∈ s, partials js (V a) x := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [partials_cons, ih, partialX_sum _ (g := fun a => partials js (V a))
      (fun a ha => (hV a ha).partials js)]
    rfl

theorem integrable_partialMass (hf : SmoothScalar f) (js : List Axis) :
    Integrable (fun x => ‖partials js f x‖) dx :=
  (hf.partials js).continuous.norm.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem partialMass_const_mul (hf : SmoothScalar f) (a : ℝ) (js : List Axis) :
    partialMass js (fun x => a * f x) = |a| * partialMass js f := by
  simp only [partialMass, partials_const_mul hf, norm_mul, Real.norm_eq_abs, integral_const_mul]

private theorem partialMass_add_le (hf : SmoothScalar f) (hg : SmoothScalar g) (js : List Axis) :
    partialMass js (f + g) ≤ partialMass js f + partialMass js g := by
  have hi := integrable_partialMass hf js
  have hj := integrable_partialMass hg js
  simp only [partialMass, partials_add hf hg, Pi.add_apply]
  rw [← integral_add hi hj]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.add hj)
    (ae_of_all _ fun _ => norm_add_le _ _)

private theorem partialMass_sub_le (hf : SmoothScalar f) (hg : SmoothScalar g) (js : List Axis) :
    partialMass js (f - g) ≤ partialMass js f + partialMass js g := by
  have hi := integrable_partialMass hf js
  have hj := integrable_partialMass hg js
  simp only [partialMass, partials_sub hf hg, Pi.sub_apply]
  rw [← integral_add hi hj]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.add hj)
    (ae_of_all _ fun _ => norm_sub_le _ _)

theorem partialMass_sum_le {ι : Type*} (s : Finset ι) {V : ι → Torus → ℝ}
    (hV : ∀ a ∈ s, SmoothScalar (V a)) (js : List Axis) :
    partialMass js (fun x => ∑ a ∈ s, V a x) ≤ ∑ a ∈ s, partialMass js (V a) := by
  have hi (a : ι) (ha : a ∈ s) := integrable_partialMass (hV a ha) js
  simp only [partialMass, partials_sum s hV]
  rw [← integral_finsetSum _ hi]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_finsetSum _ hi)
    (ae_of_all _ fun _ => norm_sum_le _ _)

private theorem partialMass_skewEntry (hM : SmoothTensor M) (i j : Axis) (js : List Axis) :
    partialMass js (skewEntry M i j) ≤ partialMass js (M i j) + partialMass js (M j i) :=
  partialMass_sub_le (hM i j) (hM j i) js

private theorem partialMass_cyclicTensor (hC : SmoothTensor3 C) (i j k : Axis) (js : List Axis) :
    partialMass js (cyclicTensor C i j k) ≤
      (1/2) * (partialMass js (C i j k) + partialMass js (C j k i) + partialMass js (C k i j)) := by
  have hf : SmoothScalar (C i j k - C j k i) := (hC i j k).sub (hC j k i)
  have hg : SmoothScalar (C i j k - C j k i + C k i j) := ContDiff.add hf (hC k i j)
  change partialMass js (fun x => (1/2) * (C i j k - C j k i + C k i j) x) ≤ _
  rw [partialMass_const_mul hg, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact mul_le_mul_of_nonneg_left ((partialMass_add_le hf (hC k i j) js).trans
    (add_le_add_left (partialMass_sub_le (hC i j k) (hC j k i) js) _)) (by norm_num)

private theorem partialMass_zero (js : List Axis) : partialMass js 0 = 0 := by
  have hz : partials js 0 = 0 := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      rw [partials_cons, ih]
      funext x
      simp [partialX]
  simp only [partialMass, hz, Pi.zero_apply, norm_zero, integral_zero]

private theorem thirdDiv_erase (hs : ∀ i j k, C i j k = -C i k j) (i j : Axis) :
    thirdDiv C i j = fun x => ∑ k ∈ Finset.univ.erase j, partialX k (C i j k) x := by
  have hz : C i j j = 0 := by
    funext y
    have he := congrFun (hs i j j) y
    rw [Pi.neg_apply] at he
    rw [Pi.zero_apply]
    linarith
  funext x
  rw [thirdDiv, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hz]
  simp [partialX]

private theorem partialMass_thirdDiv (hC : SmoothTensor3 C) (hs : ∀ i j k, C i j k = -C i k j)
    (i j : Axis) (js : List Axis) :
    partialMass js (thirdDiv C i j) ≤
      ∑ k ∈ Finset.univ.erase j, partialMass (js ++ [k]) (C i j k) := by
  rw [thirdDiv_erase hs]
  refine (partialMass_sum_le _ (V := fun k => partialX k (C i j k))
    (fun k _ => (hC i j k).partialX k) js).trans_eq ?_
  simp only [partialMass, partials_append, partials_cons, partials_nil]

private theorem partialMass_correctedStress (hM : SmoothTensor M) (hC : SmoothTensor3 C)
    (hs : ∀ i j k, C i j k = -C j i k) (i j : Axis) (js : List Axis) :
    partialMass js (correctedStress M C i j) ≤ partialMass js (M i j) +
      ∑ k ∈ Finset.univ.erase j, partialMass (js ++ [k]) (cyclicTensor C i j k) := by
  have ht := smooth_cyclicTensor hC
  exact (partialMass_sub_le (hM i j) (smooth_thirdDiv ht i j) js).trans
    (add_le_add_right (partialMass_thirdDiv ht (cyclicTensor_skew hs) i j js) _)

private theorem partialMass_cyclic_sum (hC : SmoothTensor3 C)
    (hs : ∀ i j k, C i j k = -C j i k) (i j : Axis) (js : List Axis)
    (hb : ∀ i j k l, partialMass (js ++ [l]) (C i j k) ≤ B) :
    (∑ k ∈ Finset.univ.erase j, partialMass (js ++ [k]) (cyclicTensor C i j k)) ≤
      (5/2) * B := by
  have hz (a k : Axis) : C a a k = 0 := by
    funext x
    have he := congrFun (hs a a k) x
    rw [Pi.neg_apply] at he
    rw [Pi.zero_apply]
    linarith
  have hB := (partialMass_nonneg _ _).trans (hb i j i i)
  let f (k : Axis) := partialMass (js ++ [k]) (cyclicTensor C i j k)
  have hf (k : Axis) : f k ≤ (3/2) * B := by
    refine (partialMass_cyclicTensor hC i j k _).trans ?_
    linarith [hb i j k k, hb j k i k, hb k i j k]
  have hcard : (Finset.univ.erase j).card = 2 := by simp [Axis]
  change (∑ k ∈ Finset.univ.erase j, f k) ≤ _
  by_cases hij : i = j
  · subst i
    have hg (k : Axis) : f k ≤ B := by
      refine (partialMass_cyclicTensor hC j j k _).trans ?_
      rw [hz, partialMass_zero]
      linarith [hb j k j k, hb k j j k]
    refine (Finset.sum_le_sum (fun k _ => hg k)).trans ?_
    rw [Finset.sum_const, hcard]
    norm_num
    linarith
  · have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
    have hg : f i ≤ B := by
      refine (partialMass_cyclicTensor hC i j i _).trans ?_
      rw [hz i j, partialMass_zero]
      linarith [hb i j i i, hb j i i i]
    rw [← Finset.add_sum_erase _ _ hi]
    refine (add_le_add hg (Finset.sum_le_sum fun k _ => hf k)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem hi, hcard]
    norm_num
    ring

private theorem partialMass_correctedStress_le (hM : SmoothTensor M) (hC : SmoothTensor3 C)
    (hs : ∀ i j k, C i j k = -C j i k) (i j : Axis) (js : List Axis)
    (ha : partialMass js (M i j) ≤ A)
    (hb : ∀ i j k l, partialMass (js ++ [l]) (C i j k) ≤ B) :
    partialMass js (correctedStress M C i j) ≤ A + (5/2) * B :=
  (partialMass_correctedStress hM hC hs i j js).trans (add_le_add ha
    (partialMass_cyclic_sum hC hs i j js hb))

end CriticalNS.Fourier

end Shard_CompactBudget

section Shard_CompactEntries

/-!
Averaging the first-order potential permutes ordered partial derivatives while
preserving the L¹ norm of each term, so uniform termwise estimates transfer
unaltered through the averaging step to the second divergence inverse.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Rotations
open scoped Real

variable {f : Torus → ℝ} {u : Slice} {M : TensorField} {A B D b r : ℝ}

private theorem partialMass_append_singleton (f : Torus → ℝ) (js : List Axis) (i : Axis) :
    partialMass (js ++ [i]) f = partialMass js (partialX i f) := by
  simp only [partialMass, partials_append, partials_cons, partials_nil]

private theorem partialMass_sign (hf : SmoothScalar f) (ε : ℤˣ) (js : List Axis) :
    partialMass js (fun x => ((ε : ℤ) : ℝ) * f x) = partialMass js f := by
  rw [partialMass_const_mul hf]
  rcases Int.units_eq_one_or ε with h | h <;> simp [h]

private theorem partialMass_act_inv (hf : SmoothScalar f) (g : Gamma) (js : List Axis) :
    partialMass js (fun x => f (act g⁻¹ x)) = partialMass (js.map g.perm) f := by
  induction js using List.reverseRecOn generalizing f with
  | nil =>
    exact integral_act g⁻¹ (fun x => ‖f x‖)
  | append_singleton js i ih =>
    rw [partialMass_append_singleton, partialX_act_inv hf g,
      partialMass_sign (smooth_act (hf.partialX _) g⁻¹), ih (hf.partialX _)]
    simp only [List.map_append, List.map_cons, List.map_nil, partialMass_append_singleton]

private theorem partialMass_pushTensor (hM : SmoothTensor M) (g : Gamma) (js : List Axis) (i j : Axis) :
    partialMass js (pushTensor g M i j) =
      partialMass (js.map g.perm) (M (g.perm i) (g.perm j)) := by
  have hs := smooth_act (hM (g.perm i) (g.perm j)) g⁻¹
  have ht : SmoothScalar (fun y => ((g.ε j : ℤ) : ℝ) * M (g.perm i) (g.perm j) (act g⁻¹ y)) :=
    ContDiff.mul contDiff_const hs
  rw [funext (pushTensor_apply g M i j), partialMass_sign ht, partialMass_sign hs,
    partialMass_act_inv (hM _ _)]

private theorem partialMass_tensorAverage (hM : SmoothTensor M) (js : List Axis) (i j : Axis) :
    partialMass js (tensorAverage M i j) ≤ (24:ℝ)⁻¹ *
      ∑ g : Gamma, partialMass (js.map g.perm) (M (g.perm i) (g.perm j)) := by
  have ht (g : Gamma) := smooth_pushTensor hM g i j
  have hs : SmoothScalar (fun x => ∑ g, pushTensor g M i j x) :=
    ContDiff.sum (fun g _ => ht g)
  rw [tensorAverage_apply, Pi.smul_apply, Pi.smul_apply, tensorSum_entry]
  change partialMass js (fun x => (24:ℝ)⁻¹ * ∑ g, pushTensor g M i j x) ≤ _
  rw [partialMass_const_mul hs, abs_of_pos (by positivity : (0:ℝ) < 24⁻¹)]
  refine mul_le_mul_of_nonneg_left ((partialMass_sum_le _ (V := fun g => pushTensor g M i j)
    (fun g _ => ht g) js).trans_eq ?_) (by positivity)
  exact Finset.sum_congr rfl fun g _ => partialMass_pushTensor hM g js i j

private theorem partialMass_tensorAverage_le (hM : SmoothTensor M) (js : List Axis)
    (h : ∀ ks : List Axis, ks.length = js.length → ∀ i j, partialMass ks (M i j) ≤ A) (i j : Axis) :
    partialMass js (tensorAverage M i j) ≤ A := by
  refine (partialMass_tensorAverage hM js i j).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun (g : Gamma) _ => h (js.map g.perm) (List.length_map _) (g.perm i) (g.perm j)))
    (by norm_num : 0 ≤ (24:ℝ)⁻¹)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, card_gamma, nsmul_eq_mul, Nat.cast_ofNat,
    inv_mul_cancel_left₀ (by norm_num : (24:ℝ) ≠ 0)]

private theorem partialMass_component (hu : SmoothSlice u) (js : List Axis) (i : Axis) :
    partialMass js (fun x => u x i) ≤ ∫ x, ‖partialsSlice js u x‖ ∂dx := by
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (smooth_partialsSlice hu js).integrable.norm (ae_of_all _ fun x => ?_)
  exact (congrArg norm (partialsSlice_apply js u x i).symm).le.trans (PiLp.norm_apply_le _ _)

private theorem partialMass_compactRows (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (js : List Axis)
    (ha : ∀ ks : List Axis, ks.length = js.length → ∀ i,
      (∫ x, ‖partialsSlice ks (segmentInverse hr (fun y => u y i)) x‖ ∂dx) ≤ A)
    (i j : Axis) : partialMass js (compactRows D hr u i j) ≤ D * A := by
  have hv := rowInverse_smooth hr h₀ hb hu hs
  refine partialMass_tensorAverage_le (smooth_rowPotential D hv) js ?_ i j
  intro ks hk a c
  change partialMass ks (fun x => D * segmentInverse hr (fun y => u y a) x c) ≤ _
  rw [partialMass_const_mul (hv a c), abs_of_pos hD]
  exact mul_le_mul_of_nonneg_left ((partialMass_component (hv a) ks c).trans (ha ks hk a)) hD.le

private theorem partialMass_compactSkew (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (i j k : Axis) (js : List Axis) :
    partialMass js (compactSkew D hr u i j k) ≤
      ∫ x, ‖partialsSlice js (segmentInverse hr (skewEntry (compactRows D hr u) i j)) x‖ ∂dx :=
  partialMass_component (segmentInverse_smooth hr h₀ hb
    (smooth_skewEntry (compactRows_smooth D hr h₀ hb hu hs) i j)
    (skewEntry_outside (compactRows_outside D hr h₀ hb hs) i j)) js k

private theorem partialMass_compactCorrection (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (js : List Axis)
    (ha : ∀ i j, partialMass js (compactRows D hr u i j) ≤ A)
    (hc : ∀ i j l, (∫ x, ‖partialsSlice (js ++ [l])
      (segmentInverse hr (skewEntry (compactRows D hr u) i j)) x‖ ∂dx) ≤ B)
    (i j : Axis) : partialMass js (compactCorrection D hr u i j) ≤ A + (5/2) * B :=
  partialMass_correctedStress_le (compactRows_smooth D hr h₀ hb hu hs)
    (compactSkew_smooth D hr h₀ hb hu hs) (compactSkew_antisymmetric D hr u) i j js (ha i j)
    (fun i j k l => (partialMass_compactSkew D hr h₀ hb hu hs i j k _).trans (hc i j l))

theorem norm_three_le_sum {E : Type*} [NormedAddCommGroup E]
    (v : PiLp 2 (fun _ : Axis => E)) : ‖v‖ ≤ ∑ j, ‖v j‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg (v j))

theorem norm_tensorValue_entries (M : TensorField) (x : Torus) :
    ‖tensorValue M x‖ ≤ ∑ j, ∑ i, ‖M i j x‖ :=
  (norm_three_le_sum (tensorValue M x)).trans (Finset.sum_le_sum fun j _ =>
    norm_three_le_sum (column M j x))

private theorem tensorMass_entries (hM : SmoothTensor M) (js : List Axis) :
    tensorMass dx (partialsTensor js M) ≤ ∑ j, ∑ i, partialMass js (M i j) := by
  have hi (j i : Axis) := integrable_partialMass (hM i j) js
  have hj (j : Axis) := integrable_finsetSum Finset.univ (fun i _ => hi j i)
  simp only [partialMass, ← integral_finsetSum _ (fun i _ => hi _ i), ← integral_finsetSum _ (fun j _ => hj j)]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun j _ => hj j)) (ae_of_all _ (norm_tensorValue_entries _))

private theorem physicalTensorMass_entries (hD : 0 < D) (hM : SmoothTensor M) (js : List Axis)
    (h : ∀ i j, partialMass js (M i j) ≤ A) :
    tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js M) ≤ 9 * D^3 / D^js.length * A := by
  rw [physicalTensorPartial, tensorMass_smul, tensorMass_box hD,
    abs_of_pos (inv_pos.mpr (pow_pos hD _))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((tensorMass_entries hM js).trans (Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun i _ => h i j)) (by positivity : 0 ≤ D^3))
    (by positivity : 0 ≤ (D^js.length)⁻¹)).trans_eq ?_
  simp [Axis]
  ring

theorem tensorMass_of_entries (hD : 0 < D) (hM : SmoothTensor M)
    (h : ∀ i j, partialMass [] (M i j) ≤ A) :
    tensorMass (boxVolume D⁻¹) M ≤ 9 * D^3 * A := by
  simpa only [physicalTensorPartial_nil, List.length_nil, pow_zero, div_one] using
    physicalTensorMass_entries hD hM [] h

theorem tensorGradientMass_of_entries (hD : 0 < D) (hM : SmoothTensor M)
    (h : ∀ l i j, partialMass [l] (M i j) ≤ A) :
    tensorGradientMass D M ≤ 27 * D^2 * A := by
  refine (tensorGradientMass_le_sum hM D).trans ?_
  have hb (l : Axis) : tensorMass (boxVolume D⁻¹) (physicalTensorPartial D [l] M) ≤
      9 * D^2 * A := by
    refine (physicalTensorMass_entries hD hM [l] (h l)).trans_eq ?_
    rw [List.length_singleton, pow_one]
    field_simp
  refine (Finset.sum_le_sum (fun l _ => hb l)).trans_eq ?_
  simp [Axis]
  ring

end CriticalNS.Fourier

end Shard_CompactEntries

section Shard_CompactDerivatives

/-!
First- and second-order divergence-inverse estimates on the unit torus. The
first inverse retains the radius gain, while the second uses the logarithmic
estimate to cancel the ratio of the radius to the small scale; all coordinate
orders are tracked explicitly.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii Set Metric
open scoped Real ContDiff

variable {f : Torus → ℝ} {u : Slice} {r b s D A₀ A₁ A₂ : ℝ} {w : ℝ → ℝ}

theorem coordDerivs_eq_dirs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (js : List Axis) (v : Vec → E) : coordDerivs js v = dirs (js.map Hill.axis) v := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [coordDerivs, List.map_cons, dirs_cons, ih]

private theorem localSegment_first_raw (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ r)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) (i : Axis) :
    (∫ x, ‖partialsSlice [i] (localSegment hr w f) x‖ ∂dx) ≤
      inverseCost * (r * partialMass [i] f + partialMass [] f) := by
  rw [localSegment_deriv_mass hr h₀ hb hw hf hs, partialMass, partialMass,
    ← compactLift_deriv_mass hb hf hs [i], ← compactLift_deriv_mass hb hf hs []]
  exact mass_first_raw hr (compactLift_smooth hb hf hs)
    ((compactLift_support hs).trans (closedBall_subset_closedBall hbr)) hw hw₁ (Hill.axis_norm i).le

private theorem localSegment_first_log (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ r)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0)
    (hp : 0 < s) (hsr : s ≤ r) (i : Axis) :
    (∫ x, ‖partialsSlice [i] (localSegment hr w f) x‖ ∂dx) ≤
      inverseCost * ((1 + Real.log (r/s)) * partialMass [] f + s * partialMass [i] f) := by
  rw [localSegment_deriv_mass hr h₀ hb hw hf hs, partialMass, partialMass,
    ← compactLift_deriv_mass hb hf hs [], ← compactLift_deriv_mass hb hf hs [i]]
  exact mass_first_log hr (compactLift_smooth hb hf hs)
    ((compactLift_support hs).trans (closedBall_subset_closedBall hbr))
    hw hw₁ (Hill.axis_norm i).le hp hsr

private theorem localSegment_second_raw (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ r)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) (i j : Axis) :
    (∫ x, ‖partialsSlice [i,j] (localSegment hr w f) x‖ ∂dx) ≤
      inverseCost * (r * partialMass [i,j] f + partialMass [j] f + partialMass [i] f +
        r⁻¹ * partialMass [] f) := by
  simp only [localSegment_deriv_mass hr h₀ hb hw hf hs, partialMass,
    ← compactLift_deriv_mass hb hf hs]
  exact mass_second_raw hr (compactLift_smooth hb hf hs)
    ((compactLift_support hs).trans (closedBall_subset_closedBall hbr))
    hw hw₁ (Hill.axis_norm j).le (Hill.axis_norm i).le

private theorem localSegment_second_log (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ r)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0)
    (hp : 0 < s) (hsr : s ≤ r) (i j : Axis) :
    (∫ x, ‖partialsSlice [i,j] (localSegment hr w f) x‖ ∂dx) ≤
      inverseCost * ((1 + Real.log (r/s)) * (partialMass [j] f + r⁻¹ * partialMass [] f) +
        s * (partialMass [i,j] f + r⁻¹ * partialMass [i] f)) := by
  simp only [localSegment_deriv_mass hr h₀ hb hw hf hs, partialMass,
    ← compactLift_deriv_mass hb hf hs]
  exact mass_second_log hr (compactLift_smooth hb hf hs)
    ((compactLift_support hs).trans (closedBall_subset_closedBall hbr))
    hw hw₁ (Hill.axis_norm j).le (Hill.axis_norm i).le hp hsr

private theorem compactRows_zero (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (ha : ∀ i, partialMass [] (fun x => u x i) ≤ A₀) (i j : Axis) :
    partialMass [] (compactRows D hr u i j) ≤ D * ((r/16+b) * A₀) := by
  refine partialMass_compactRows hD hr h₀ hb hu hs [] ?_ i j
  intro ks hk k
  have he := List.length_eq_zero_iff.mp hk
  subst ks
  exact (segmentInverse_mass hr h₀ hb (hu k) (component_outside hs k)).trans
    (mul_le_mul_of_nonneg_left (ha k) (by linarith))

private theorem compactRows_first (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (ha : ∀ i, partialMass [] (fun x => u x i) ≤ A₀)
    (ha₁ : ∀ l i, partialMass [l] (fun x => u x i) ≤ A₁) (l i j : Axis) :
    partialMass [l] (compactRows D hr u i j) ≤ D * (inverseCost * (r*A₁ + A₀)) := by
  refine partialMass_compactRows hD hr h₀ hb hu hs [l] ?_ i j
  intro ks hk k
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hk
  refine (localSegment_first_raw hr h₀ hb hbr (w := fun _ => 1) contDiff_const
    (by simp) (hu k) (component_outside hs k) a).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (ha₁ a k) hr.le) (ha k)) inverseCost_pos.le

private theorem compactRows_second (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (ha : ∀ i, partialMass [] (fun x => u x i) ≤ A₀)
    (ha₁ : ∀ l i, partialMass [l] (fun x => u x i) ≤ A₁)
    (ha₂ : ∀ l m i, partialMass [l,m] (fun x => u x i) ≤ A₂) (l m i j : Axis) :
    partialMass [l,m] (compactRows D hr u i j) ≤
      D * (inverseCost * (r*A₂ + A₁ + A₁ + r⁻¹*A₀)) := by
  refine partialMass_compactRows hD hr h₀ hb hu hs [l,m] ?_ i j
  intro ks hk k
  obtain _ | ⟨a,ks⟩ := ks
  · simp at hk
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj hk)
  refine (localSegment_second_raw hr h₀ hb hbr (w := fun _ => 1) contDiff_const
    (by simp) (hu k) (component_outside hs k) a c).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (ha₂ a c k) hr.le) (ha₁ c k)) (ha₁ a k))
    (mul_le_mul_of_nonneg_left (ha k) (inv_pos.mpr hr).le)) inverseCost_pos.le

private theorem skewEntryMass_le {M : TensorField} (hM : SmoothTensor M) (js : List Axis)
    (ha : ∀ i j, partialMass js (M i j) ≤ A₀) (i j : Axis) :
    partialMass js (skewEntry M i j) ≤ 2 * A₀ :=
  (partialMass_skewEntry hM i j js).trans ((add_le_add (ha i j) (ha j i)).trans_eq (two_mul _).symm)

private theorem compactCorrection_zero (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (hp : 0 < s) (hsr : s ≤ r)
    (ha : ∀ i j, partialMass [] (compactRows D hr u i j) ≤ A₀)
    (ha₁ : ∀ l i j, partialMass [l] (compactRows D hr u i j) ≤ A₁)
    (i j : Axis) :
    partialMass [] (compactCorrection D hr u i j) ≤
      A₀ + 5 * inverseCost * ((1 + Real.log (r/s)) * A₀ + s * A₁) := by
  have hM := compactRows_smooth D hr h₀ hb hu hs
  have hl := Real.log_nonneg ((one_le_div hp).mpr hsr)
  have hc (a c l : Axis) :
      (∫ x, ‖partialsSlice [l] (segmentInverse hr (skewEntry (compactRows D hr u) a c)) x‖ ∂dx) ≤
        inverseCost * ((1 + Real.log (r/s)) * (2*A₀) + s * (2*A₁)) := by
    refine (localSegment_first_log hr h₀ hb hbr (w := fun _ => 1) contDiff_const (by simp)
      (smooth_skewEntry hM a c) (skewEntry_outside (compactRows_outside D hr h₀ hb hs) a c)
      hp hsr l).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (skewEntryMass_le hM [] ha a c) (by positivity))
      (mul_le_mul_of_nonneg_left (skewEntryMass_le hM [l] (ha₁ l) a c) hp.le)) inverseCost_pos.le
  exact (partialMass_compactCorrection D hr h₀ hb hu hs [] ha hc i j).trans_eq (by ring)

private theorem compactCorrection_first (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (hp : 0 < s) (hsr : s ≤ r)
    (ha : ∀ i j, partialMass [] (compactRows D hr u i j) ≤ A₀)
    (ha₁ : ∀ l i j, partialMass [l] (compactRows D hr u i j) ≤ A₁)
    (ha₂ : ∀ l m i j, partialMass [l,m] (compactRows D hr u i j) ≤ A₂)
    (l i j : Axis) :
    partialMass [l] (compactCorrection D hr u i j) ≤
      A₁ + 5 * inverseCost * ((1 + Real.log (r/s)) * (A₁ + r⁻¹*A₀) +
        s * (A₂ + r⁻¹*A₁)) := by
  have hM := compactRows_smooth D hr h₀ hb hu hs
  have hl := Real.log_nonneg ((one_le_div hp).mpr hsr)
  have hc (a c k : Axis) :
      (∫ x, ‖partialsSlice [l,k] (segmentInverse hr (skewEntry (compactRows D hr u) a c)) x‖ ∂dx) ≤
        inverseCost * ((1 + Real.log (r/s)) * (2*A₁ + r⁻¹*(2*A₀)) +
          s * (2*A₂ + r⁻¹*(2*A₁))) := by
    refine (localSegment_second_log hr h₀ hb hbr (w := fun _ => 1) contDiff_const (by simp)
      (smooth_skewEntry hM a c) (skewEntry_outside (compactRows_outside D hr h₀ hb hs) a c)
      hp hsr l k).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add (skewEntryMass_le hM [k] (ha₁ k) a c)
        (mul_le_mul_of_nonneg_left (skewEntryMass_le hM [] ha a c) (inv_pos.mpr hr).le))
        (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add (skewEntryMass_le hM [l,k] (ha₂ l k) a c)
        (mul_le_mul_of_nonneg_left (skewEntryMass_le hM [l] (ha₁ l) a c) (inv_pos.mpr hr).le))
        hp.le)) inverseCost_pos.le
  exact (partialMass_compactCorrection D hr h₀ hb hu hs [l] (ha₁ l) hc i j).trans_eq (by ring)

end CriticalNS.Fourier

end Shard_CompactDerivatives

section Shard_PartialLeibniz

/-!
Applies uniform binomial coefficients across ordered coordinate derivatives,
bounding one factor pointwise and the other in L¹, requiring bounds only up to
the order actually used.
-/

namespace CriticalNS.Fourier
open MeasureTheory Bogovskii

variable {f g : Torus → ℝ}

private theorem partialMass_mul_le (hf : SmoothScalar f) (hg : SmoothScalar g)
    (js : List Axis) (A B : ℕ → ℝ)
    (hA : ∀ ks : List Axis, ks.length ≤ js.length → ∀ x, |partials ks f x| ≤ A ks.length)
    (hB : ∀ ks : List Axis, ks.length ≤ js.length → partialMass ks g ≤ B ks.length) :
    partialMass js (fun x => f x * g x) ≤ leibnizSum js.length (fun a b => A a * B b) := by
  induction js using List.reverseRec generalizing f g A B with
  | nil =>
    rw [List.length_nil, leibnizSum_zero]
    have hA₀ : 0 ≤ A 0 := (abs_nonneg _).trans (hA [] le_rfl 0)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB [] le_rfl) hA₀)
    unfold partialMass
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((integrable_partialMass hg []).const_mul (A 0)) (ae_of_all _ fun x => ?_)
    change ‖f x * g x‖ ≤ A 0 * ‖g x‖
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hA [] le_rfl x) (norm_nonneg _)
  | append_singleton js j ih =>
    rw [partialMass_append_singleton, funext (partialX_mul hf hg j), List.length_append,
      List.length_singleton, leibnizSum_succ, add_comm]
    refine (partialMass_add_le (f := fun x => partialX j f x * g x)
      (g := fun x => f x * partialX j g x)
      ((hf.partialX j).mul hg) (hf.mul (hg.partialX j)) js).trans (add_le_add ?_ ?_)
    · refine ih (hf.partialX j) hg (fun a => A (a+1)) B ?_ ?_
      · intro ks hk x
        simpa only [partials_append, partials_cons, partials_nil, List.length_append,
          List.length_singleton] using hA (ks++[j]) (by simpa using hk) x
      · exact fun ks hk => hB ks (by simp; omega)
    · refine ih hf (hg.partialX j) A (fun b => B (b+1)) ?_ ?_
      · exact fun ks hk => hA ks (by simp; omega)
      · intro ks hk
        simpa only [partialMass_append_singleton, List.length_append, List.length_singleton]
          using hB (ks++[j]) (by simpa using hk)

theorem leibnizSum_mono {n : ℕ} {A B : ℕ → ℕ → ℝ}
    (h : ∀ a b, a + b = n → A a b ≤ B a b) :
    leibnizSum n A ≤ leibnizSum n B := by
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h _ _ ?_) (by positivity)
  exact Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem leibnizSum_nonneg {n : ℕ} {A : ℕ → ℕ → ℝ}
    (h : ∀ a b, a + b = n → 0 ≤ A a b) :
    0 ≤ leibnizSum n A := by
  refine Finset.sum_nonneg fun i hi => mul_nonneg (by positivity) (h _ _ ?_)
  exact Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem leibnizSum_mul (n : ℕ) (A : ℕ → ℕ → ℝ) (t : ℝ) :
    leibnizSum n (fun a b => A a b * t) = leibnizSum n A * t := by
  simp only [leibnizSum, Finset.sum_mul, mul_assoc]

theorem leibnizSum_congr {n : ℕ} {A B : ℕ → ℕ → ℝ}
    (h : ∀ a b, a + b = n → A a b = B a b) :
    leibnizSum n A = leibnizSum n B :=
  le_antisymm (leibnizSum_mono fun a b e => (h a b e).le)
    (leibnizSum_mono fun a b e => (h a b e).ge)

/-! When two differentiation scales s and r coexist, retains termwise the small factor (s/r)^a falling on the first factor. -/
theorem leibnizSum_scale {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (n : ℕ) (A : ℕ → ℕ → ℝ) (t : ℝ) :
    leibnizSum n (fun a b => A a b / r^a * (t / s^b)) =
      leibnizSum n (fun a b => (s/r)^a * A a b) * (t / s^n) := by
  rw [← leibnizSum_mul]
  refine leibnizSum_congr fun a b e => ?_
  rw [← e, pow_add, div_pow]
  field_simp

/-- When the cutoff factor already carries is-order derivatives, subsequent differentiation requires cutoff constants only on the remaining subrange. -/
theorem partialMass_mul_scaled {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hf : SmoothScalar f) (hg : SmoothScalar g) (js is : List Axis)
    (A B : ℕ → ℝ) (t : ℝ)
    (hA : ∀ ks : List Axis, ks.length ≤ js.length → ∀ x,
      |partials (ks++is) f x| ≤ A (ks.length+is.length) / r^(ks.length+is.length))
    (hB : ∀ ks : List Axis, ks.length ≤ js.length →
      partialMass ks g ≤ B ks.length * (t / s^ks.length)) :
    partialMass js (fun x => partials is f x * g x) ≤
      leibnizSum js.length (fun a b => (s/r)^a * (A (a+is.length) * B b)) *
        (t / r^is.length / s^js.length) := by
  refine (partialMass_mul_le (hf.partials is) hg js
    (fun a => A (a+is.length) / r^(a+is.length)) (fun b => B b * (t / s^b))
    (fun ks hk x => by rw [← partials_append]; exact hA ks hk x) hB).trans_eq ?_
  rw [← leibnizSum_scale hs hr js.length (fun a b => A (a+is.length) * B b)]
  refine leibnizSum_congr fun a b _ => ?_
  rw [pow_add]
  field_simp

end CriticalNS.Fourier

end Shard_PartialLeibniz

section Shard_CompactScale

/-!
Scaling of the compactly supported symmetric divergence inverse, where r and s
are two radii on the unit torus. Both b/r and s/r are retained in the first-order
potential without prematurely replacing s/r by 1; the uniform-constant
corollary incurs only a single factor of 1 + log(r/s).
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii
open scoped Real

variable {u : Slice} {D b r s A B₀ B₁ B₂ : ℝ}

/-- Here Bₖ is the k-th order termwise mass of M multiplied by sᵏ, z = s/r, and L = 1 + log(r/s). -/
@[expose] def correctionCost (B₀ B₁ B₂ z L : ℝ) : ℝ :=
  9 * (B₀ + 5 * inverseCost * (L * B₀ + B₁)) +
  27 * (B₁ + 5 * inverseCost * (L * (B₁ + z * B₀) + (B₂ + z * B₁)))

private theorem compactRows_scaled (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (hp : 0 < s)
    (hU : ∀ js : List Axis, js.length ≤ 2 → ∀ i,
      partialMass js (fun x => u x i) ≤ A / (D*r) / s^js.length) :
    (∀ i j, partialMass [] (compactRows D hr u i j) ≤ (r/16 + b) / r * A) ∧
    (∀ l i j, partialMass [l] (compactRows D hr u i j) ≤
      inverseCost * (1 + s/r) * A / s) ∧
    (∀ l m i j, partialMass [l,m] (compactRows D hr u i j) ≤
      inverseCost * (1 + s/r)^2 * A / s^2) := by
  have ha (i : Axis) : partialMass [] (fun x => u x i) ≤ A / (D*r) := by
    simpa only [List.length_nil, pow_zero, div_one] using hU [] (by simp) i
  have ha₁ (l i : Axis) : partialMass [l] (fun x => u x i) ≤ A / (D*r) / s := by
    simpa only [List.length_singleton, pow_one] using hU [l] (by simp) i
  have ha₂ (l m i : Axis) : partialMass [l,m] (fun x => u x i) ≤ A / (D*r) / s^2 :=
    hU [l,m] (by simp) i
  refine ⟨fun i j => (compactRows_zero hD hr h₀ hb hu hs ha i j).trans_eq ?_,
    fun l i j => (compactRows_first hD hr h₀ hb hbr hu hs ha ha₁ l i j).trans_eq ?_,
    fun l m i j => (compactRows_second hD hr h₀ hb hbr hu hs ha ha₁ ha₂ l m i j).trans_eq ?_⟩
  · field_simp
  · field_simp
  · field_simp
    ring

private theorem compactCorrection_cost (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (hp : 0 < s) (hsr : s ≤ r)
    (ha : ∀ i j, partialMass [] (compactRows D hr u i j) ≤ B₀ * A)
    (ha₁ : ∀ l i j, partialMass [l] (compactRows D hr u i j) ≤ B₁ * A / s)
    (ha₂ : ∀ l m i j, partialMass [l,m] (compactRows D hr u i j) ≤ B₂ * A / s^2) :
    tensorMass (boxVolume D⁻¹) (compactCorrection D hr u) +
      (D*s) * tensorGradientMass D (compactCorrection D hr u) ≤
        correctionCost B₀ B₁ B₂ (s/r) (1 + Real.log (r/s)) * (D^3 * A) := by
  have hQ := compactCorrection_smooth D hr h₀ hb hu hs
  have hA := tensorMass_of_entries hD hQ
    (compactCorrection_zero D hr h₀ hb hbr hu hs hp hsr ha ha₁)
  have hB := tensorGradientMass_of_entries hD hQ
    (compactCorrection_first D hr h₀ hb hbr hu hs hp hsr ha ha₁ ha₂)
  refine (add_le_add hA (mul_le_mul_of_nonneg_left hB (mul_pos hD hp).le)).trans_eq ?_
  unfold correctionCost
  field_simp

private theorem compactCorrection_scale (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (hp : 0 < s) (hsr : s ≤ r)
    (hU : ∀ js : List Axis, js.length ≤ 2 → ∀ i,
      partialMass js (fun x => u x i) ≤ A / (D*r) / s^js.length) :
    tensorMass (boxVolume D⁻¹) (compactCorrection D hr u) +
      (D*s) * tensorGradientMass D (compactCorrection D hr u) ≤
        correctionCost ((r/16 + b)/r) (inverseCost * (1 + s/r)) (inverseCost * (1 + s/r)^2)
          (s/r) (1 + Real.log (r/s)) * (D^3 * A) := by
  obtain ⟨ha, ha₁, ha₂⟩ := compactRows_scaled hD hr h₀ hb hbr hu hs hp hU
  exact compactCorrection_cost hD hr h₀ hb hbr hu hs hp hsr ha ha₁ ha₂

private theorem correctionCost_log {z L : ℝ} (ha : 0 ≤ B₀) (hb : 0 ≤ B₁) (hc : 0 ≤ B₂)
    (hz : 0 ≤ z) (hl : 1 ≤ L) :
    correctionCost B₀ B₁ B₂ z L ≤ correctionCost B₀ B₁ B₂ z 1 * L := by
  have hi := inverseCost_pos
  have h : 0 ≤ 9 * (B₀ + 5 * inverseCost * B₁) +
      27 * (B₁ + 5 * inverseCost * (B₂ + z * B₁)) := by positivity
  unfold correctionCost
  linarith only [mul_nonneg h (sub_nonneg.mpr hl)]

@[expose] def compactConstant : ℝ :=
  correctionCost (17/16) (inverseCost * 2) (inverseCost * 2^2) 1 1

theorem compactConstant_pos : 0 < compactConstant := by
  have hi := inverseCost_pos
  unfold compactConstant correctionCost
  positivity

private theorem correctionCost_uniform (hr : 0 < r) (h₀ : r/16 ≤ b) (hbr : b ≤ r)
    (hp : 0 < s) (hsr : s ≤ r) :
    correctionCost ((r/16 + b)/r) (inverseCost * (1 + s/r)) (inverseCost * (1 + s/r)^2)
      (s/r) (1 + Real.log (r/s)) ≤ compactConstant * (1 + Real.log (r/s)) := by
  have hi := inverseCost_pos
  have hpos : 0 ≤ b := by linarith
  have ha : (r/16 + b)/r ≤ 17/16 := (div_le_iff₀ hr).mpr (by linarith)
  have ht : s/r ≤ 1 := (div_le_one hr).mpr hsr
  have hz : 1 + s/r ≤ 2 := by linarith
  have hl := Real.log_nonneg ((one_le_div hp).mpr hsr)
  refine (correctionCost_log (by positivity) (by positivity) (by positivity)
    (by positivity) (by linarith)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold compactConstant correctionCost
  gcongr

variable {R S : ℝ}

private theorem unit_mass_of_physical (hD : 0 < D) (hR : 0 < R) (hS : 0 < S) (hu : SmoothSlice u)
    (js : List Axis) (h : physicalL1 D (Damped.physicalPartial D js u) ≤ A / R / S^js.length)
    (i : Axis) :
    partialMass js (fun x => u x i) ≤ A / D^3 / (D * (R/D)) / (S/D)^js.length := by
  rw [Damped.physicalPartial, physicalL1_smul,
    abs_of_pos (inv_pos.mpr (pow_pos hD _))] at h
  refine (partialMass_component hu js i).trans
    (((le_div_iff₀' (by positivity : 0 < D^3 * (D^js.length)⁻¹)).mpr h).trans_eq ?_)
  rw [div_pow _ _ js.length]
  field_simp

private theorem compactCorrection_physical (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ R/D)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (hS : 0 < S) (hsr : S ≤ R) (hA : 0 ≤ A)
    (hU : ∀ js : List Axis, js.length ≤ 2 →
      physicalL1 D (Damped.physicalPartial D js u) ≤ A / R / S^js.length) :
    tensorMass (boxVolume D⁻¹) (compactCorrection D (div_pos hR hD) u) +
      S * tensorGradientMass D (compactCorrection D (div_pos hR hD) u) ≤
        compactConstant * (1 + Real.log (R/S)) * A := by
  have hr := div_pos hR hD
  have hp := div_pos hS hD
  have ht := div_le_div_of_nonneg_right hsr hD.le
  have h := compactCorrection_scale hD hr h₀ hb hbr hu hs hp ht
    (fun js hj => unit_mass_of_physical hD hR hS hu js (hU js hj))
  rw [mul_div_cancel₀ S hD.ne', mul_div_cancel₀ A (pow_ne_zero _ hD.ne')] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    ((correctionCost_uniform hr h₀ hbr hp ht).trans_eq (by rw [div_div_div_cancel_right₀ hD.ne'])) hA)

/-- When A = ρ min(d, 1) on each band, comparing the two coefficients together avoids the factor of 2 from estimating them separately. -/
theorem compactCorrection_band {d ρ : ℝ} (hD : 0 < D) (hR : 1 ≤ R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ R/D)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (hd : 0 < d) (hρ : 0 ≤ ρ)
    (hU : ∀ js : List Axis, js.length ≤ 2 →
      physicalL1 D (Damped.physicalPartial D js u) ≤ ρ * min d 1 / R / (min d R)^js.length) :
    tensorMass (boxVolume D⁻¹) (compactCorrection D (div_pos (zero_lt_one.trans_le hR) hD) u) +
      tensorGradientMass D (compactCorrection D (div_pos (zero_lt_one.trans_le hR) hD) u) ≤
        compactConstant * (1 + Real.log (R / min d R)) * ρ := by
  have hr := zero_lt_one.trans_le hR
  have h := compactCorrection_physical hD hr h₀ hb hbr hu hs (lt_min hd hr)
    (min_le_right d R) (mul_nonneg hρ (lt_min hd zero_lt_one).le) hU
  apply le_of_mul_le_mul_left _ (lt_min hd zero_lt_one)
  rw [mul_add]
  exact (add_le_add (mul_le_of_le_one_left (tensorMass_nonneg _ _) (min_le_right d 1))
    (mul_le_mul_of_nonneg_right (min_le_min le_rfl hR) (tensorGradientMass_nonneg _ _))).trans
      (h.trans_eq (by ring))

end CriticalNS.Fourier

end Shard_CompactScale
