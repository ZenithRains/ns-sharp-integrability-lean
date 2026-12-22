module

public import Mathlib.LinearAlgebra.CrossProduct
public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Foundation.TorusFourier
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Equivariant Leray Calculus, Curl, Biot-Savart Vector Potential, and Weak Limits

Monograph chapter `CriticalNS.Foundation.VectorCalculus` consolidating 6 topological layer sections.
-/

public section
noncomputable section

section Shard_ProjectionSymmetry

/-!
Zero-mean Leray projection, spatial translations and partial derivatives, and equivariance under the
orientation-preserving signed permutation group from Section 5.1.
-/

namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Rotations
open scoped Real ContDiff

variable {f : Torus → ℝ} {u v : Slice}

theorem smooth_translate (hf : SmoothScalar f) (a : Torus) :
    SmoothScalar (fun x => f (x + a)) := by
  obtain ⟨b, rfl⟩ := project_surjective a
  unfold SmoothScalar
  simp_rw [← project_add]
  exact ContDiff.comp (g := fun y => f (project y)) (f := fun y : Axis → ℝ => y + b)
    hf (contDiff_id.add contDiff_const)

theorem partialX_translate (f : Torus → ℝ) (a : Torus) (i : Axis) :
    partialX i (fun x => f (x + a)) = fun x => partialX i f (x + a) := by
  funext x
  simp only [partialX, add_right_comm x _ a]

theorem laplacianX_translate (f : Torus → ℝ) (a : Torus) :
    laplacianX (fun x => f (x + a)) = fun x => laplacianX f (x + a) := by
  funext x
  simp only [laplacianX, partialX_translate]

private theorem solvePoisson_translate (hf : SmoothScalar f) (a : Torus) :
    solvePoisson (fun x => f (x + a)) = fun x => solvePoisson f (x + a) := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  symm
  refine solvePoisson_unique (smooth_translate hf a) (smooth_translate (smooth_solvePoisson hf) a)
    ?_ ?_
  · rw [integral_add_right_eq_self, integral_solvePoisson hf]
  · rw [laplacianX_translate, laplacianX_solvePoisson hf, integral_add_right_eq_self]

private theorem gradientX_translate (f : Torus → ℝ) (a : Torus) :
    gradientX (fun x => f (x + a)) = fun x => gradientX f (x + a) := by
  ext x i
  exact congrFun (partialX_translate f a i) x

theorem divergenceX_translate (u : Slice) (a : Torus) :
    divergenceX (fun x => u (x + a)) = fun x => divergenceX u (x + a) := by
  funext x
  exact Finset.sum_congr rfl fun i _ =>
    congrFun (partialX_translate (fun y => u y i) a i) x

theorem leray_translate (hu : SmoothSlice u) (a : Torus) :
    leray (fun x => u (x + a)) = fun x => leray u (x + a) := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  funext x
  rw [leray, integral_add_right_eq_self, divergenceX_translate,
    solvePoisson_translate (smooth_divergenceX hu), gradientX_translate, leray]

theorem partialX_sum {ι : Type*} (s : Finset ι) {g : ι → Torus → ℝ}
    (hg : ∀ i ∈ s, SmoothScalar (g i)) (j : Axis) :
    partialX j (fun x => ∑ i ∈ s, g i x) = fun x => ∑ i ∈ s, partialX j (g i) x := by
  funext x
  have h := (HasDerivAt.fun_sum (u := s) fun i hi => hasDerivAt_shift (hg i hi) j x 0).deriv
  have hzero : project 0 = 0 := by ext i; rfl
  simpa only [Pi.single_zero, hzero, add_zero] using! h

/-! Componentwise spatial partial derivative of a velocity slice along axis `j`. -/
@[expose] def partialSlice (j : Axis) (u : Slice) : Slice :=
  fun x => WithLp.toLp 2 fun i => partialX j (fun y => u y i) x

theorem partialSlice_apply (j : Axis) (u : Slice) (x : Torus) (i : Axis) :
    partialSlice j u x i = partialX j (fun y => u y i) x := rfl

theorem smooth_partialSlice (hu : SmoothSlice u) (j : Axis) :
    SmoothSlice (partialSlice j u) := fun i => (hu i).partialX j

theorem integral_partialSlice (hu : SmoothSlice u) (j : Axis) :
    (∫ x, partialSlice j u x ∂dx) = 0 := by
  ext i
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (∫ x, partialSlice j u x ∂dx) = 0
  rw [← L.integral_comp_comm (smooth_partialSlice hu j).integrable]
  exact integral_partialX_zero (hu i) j

theorem divergenceX_partialSlice (hu : SmoothSlice u) (j : Axis) :
    divergenceX (partialSlice j u) = partialX j (divergenceX u) := by
  unfold divergenceX
  rw [partialX_sum _ (g := fun i => partialX i (fun y => u y i))
    (fun i _ => (hu i).partialX i)]
  funext x
  exact Finset.sum_congr rfl fun i _ => congrFun (partialX_comm (hu i) i j) x

theorem gradientX_partialX (hf : SmoothScalar f) (j : Axis) :
    gradientX (partialX j f) = partialSlice j (gradientX f) := by
  ext x i
  exact congrFun (partialX_comm hf i j) x

theorem leray_partialSlice (hu : SmoothSlice u) (j : Axis) :
    leray (partialSlice j u) = partialSlice j (leray u) := by
  have hp := smooth_solvePoisson (smooth_divergenceX hu)
  ext x i
  rw [leray, integral_partialSlice hu, sub_zero, divergenceX_partialSlice hu,
    solvePoisson_partialX (smooth_divergenceX hu), gradientX_partialX hp]
  have hi : SmoothScalar (fun y => u y i - (∫ z, u z ∂dx) i) :=
    ContDiff.sub (hu i) contDiff_const
  simp only [partialSlice_apply, leray, PiLp.sub_apply, gradientX]
  rw [partialX_sub hi (hp.partialX i), partialX_sub_const]

theorem weakPartial_partialSlice (hu : SmoothSlice u) (j : Axis) :
    WeakPartial j u (partialSlice j u) :=
  fun i _ hψ => integral_partialX_mul (hu i) hψ j

private theorem integral_norm_sq_partialSlice_leray_le (hu : SmoothSlice u) (j : Axis) :
    (∫ x, ‖partialSlice j (leray u) x‖ ^ 2 ∂dx) ≤ ∫ x, ‖partialSlice j u x‖ ^ 2 ∂dx := by
  rw [← leray_partialSlice hu j]
  exact integral_norm_sq_leray_le (smooth_partialSlice hu j)

theorem smoothSlice_sum {ι : Type*} (s : Finset ι) {w : ι → Slice}
    (hw : ∀ i ∈ s, SmoothSlice (w i)) : SmoothSlice (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun _ => contDiff_const
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hw i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hw j (Finset.mem_insert_of_mem hj)))

theorem leray_sum {ι : Type*} (s : Finset ι) {w : ι → Slice}
    (hw : ∀ i ∈ s, SmoothSlice (w i)) : leray (∑ i ∈ s, w i) = ∑ i ∈ s, leray (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact leray_const 0
  | @insert i s hi ih =>
    have h : ∀ j ∈ s, SmoothSlice (w j) := fun j hj => hw j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      leray_add (hw i (Finset.mem_insert_self i s)) (smoothSlice_sum s h), ih h]

@[expose] def laplacianSlice (u : Slice) : Slice := ∑ j, partialSlice j (partialSlice j u)

theorem laplacianSlice_apply (u : Slice) (x : Torus) (i : Axis) :
    laplacianSlice u x i = laplacianX (fun y => u y i) x := by
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (laplacianSlice u x) = _
  rw [laplacianSlice, Finset.sum_apply, map_sum]
  rfl

theorem leray_laplacianSlice (hu : SmoothSlice u) :
    leray (laplacianSlice u) = laplacianSlice (leray u) := by
  have h (j : Axis) := smooth_partialSlice hu j
  unfold laplacianSlice
  rw [leray_sum _ (w := fun j => partialSlice j (partialSlice j u))
    (fun j _ => smooth_partialSlice (h j) j)]
  exact Finset.sum_congr rfl fun j _ => by rw [leray_partialSlice (h j), leray_partialSlice hu]

theorem smooth_act (hf : SmoothScalar f) (g : Gamma) :
    SmoothScalar (fun x => f (act g x)) := by
  unfold SmoothScalar
  simp_rw [← project_act]
  refine ContDiff.comp (g := fun y => f (project y)) (f := act g) hf ?_
  apply contDiff_pi.mpr
  intro i
  exact (contDiff_apply ℝ (fun _ : Axis => ℝ) (g.perm i)).const_smul (g.ε i : ℤ)

theorem smooth_push (hu : SmoothSlice u) (g : Gamma) : SmoothSlice (push g u) := by
  intro i
  simp only [push, rotate_apply]
  exact ContDiff.mul contDiff_const (smooth_act (hu (g.perm i)) g⁻¹)

private theorem act_inv_single (g : Gamma) (i : Axis) (t : ℝ) :
    act g⁻¹ (Pi.single i t : Axis → ℝ) =
      Pi.single (g.perm i) (((g.ε i : ℤ) : ℝ) * t) := by
  funext j
  by_cases h : j = g.perm i
  · subst j
    simp [act]
  · have h' : g.perm.symm j ≠ i := fun he => h (g.perm.symm_apply_eq.mp he)
    simp [act, h, h']

theorem partialX_act_inv (hf : SmoothScalar f) (g : Gamma) (i : Axis) :
    partialX i (fun x => f (act g⁻¹ x)) =
      fun x => ((g.ε i : ℤ) : ℝ) * partialX (g.perm i) f (act g⁻¹ x) := by
  funext x
  let c := ((g.ε i : ℤ) : ℝ)
  have hc : HasDerivAt (fun t : ℝ => c * t) c 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul c
  have h := ((hasDerivAt_shift hf (g.perm i) (act g⁻¹ x) (c * 0)).comp 0 hc).deriv
  have hzero : project 0 = 0 := by ext j; rfl
  change deriv (fun t : ℝ => f (act g⁻¹ (x + project (Pi.single i t)))) 0 = _
  simp_rw [act_add, ← project_act, act_inv_single]
  rw [mul_comm _ c] at h
  simpa only [Function.comp_def, c, mul_zero, Pi.single_zero, hzero, add_zero] using h

theorem partialX_signed_act_inv (hf : SmoothScalar f) (g : Gamma) (i : Axis) :
    partialX i (fun y => ((g.ε i : ℤ) : ℝ) * f (act g⁻¹ y)) =
      fun x => partialX (g.perm i) f (act g⁻¹ x) := by
  rw [partialX_const_mul (smooth_act hf g⁻¹), partialX_act_inv hf]
  funext x
  rcases Int.units_eq_one_or (g.ε i) with h | h <;> simp [h]

private theorem laplacianX_act_inv (hf : SmoothScalar f) (g : Gamma) :
    laplacianX (fun x => f (act g⁻¹ x)) = fun x => laplacianX f (act g⁻¹ x) := by
  funext x
  unfold laplacianX
  rw [← Equiv.sum_comp g.perm (fun i => partialX i (partialX i f) (act g⁻¹ x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partialX_act_inv hf, partialX_signed_act_inv (hf.partialX (g.perm i))]

theorem gradientX_act_inv (hf : SmoothScalar f) (g : Gamma) :
    gradientX (fun x => f (act g⁻¹ x)) = push g (gradientX f) := by
  ext x i
  rw [push, rotate_apply]
  exact congrFun (partialX_act_inv hf g i) x

private theorem divergenceX_push (hu : SmoothSlice u) (g : Gamma) :
    divergenceX (push g u) = fun x => divergenceX u (act g⁻¹ x) := by
  funext x
  unfold divergenceX
  rw [← Equiv.sum_comp g.perm (fun i => partialX i (fun y => u y i) (act g⁻¹ x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [push, rotate_apply]
  exact congrFun (partialX_signed_act_inv (hu (g.perm i)) g i) x

private theorem solvePoisson_act_inv (hf : SmoothScalar f) (g : Gamma) :
    solvePoisson (fun x => f (act g⁻¹ x)) = fun x => solvePoisson f (act g⁻¹ x) := by
  symm
  refine solvePoisson_unique (smooth_act hf g⁻¹) (smooth_act (smooth_solvePoisson hf) g⁻¹)
    ?_ ?_
  · rw [integral_act, integral_solvePoisson hf]
  · rw [laplacianX_act_inv (smooth_solvePoisson hf), laplacianX_solvePoisson hf, integral_act]

private theorem integral_push (u : Slice) (g : Gamma) :
    (∫ x, push g u x ∂dx) = rotate g (∫ x, u x ∂dx) := by
  change (∫ x, (rotate g).toLinearIsometry (u (act g⁻¹ x)) ∂dx) =
    (rotate g).toLinearIsometry (∫ x, u x ∂dx)
  rw [(rotate g).toLinearIsometry.integral_comp_comm (fun x => u (act g⁻¹ x)), integral_act]

theorem leray_push (hu : SmoothSlice u) (g : Gamma) :
    leray (push g u) = push g (leray u) := by
  funext x
  rw [leray, integral_push, divergenceX_push hu, solvePoisson_act_inv (smooth_divergenceX hu),
    gradientX_act_inv (smooth_solvePoisson (smooth_divergenceX hu))]
  simp only [push, leray, map_sub]

theorem equivariant_leray (hu : SmoothSlice u) (he : Equivariant u) :
    Equivariant (leray u) := by
  rw [equivariant_iff_push] at he ⊢
  intro g
  rw [← leray_push hu, he]

theorem orbit_eq_sum (u : Slice) : orbit u = ∑ g, push g u := by
  funext x
  rw [Finset.sum_apply]
  rfl

theorem smooth_orbit (hu : SmoothSlice u) : SmoothSlice (orbit u) := by
  rw [orbit_eq_sum]
  exact smoothSlice_sum Finset.univ (fun g _ => smooth_push hu g)

theorem leray_orbit (hu : SmoothSlice u) : leray (orbit u) = orbit (leray u) := by
  rw [orbit_eq_sum, orbit_eq_sum,
    leray_sum _ (w := fun g => push g u) (fun g _ => smooth_push hu g)]
  exact Finset.sum_congr rfl fun g _ => leray_push hu g

theorem leray_average (hu : SmoothSlice u) : leray (average u) = average (leray u) := by
  unfold Rotations.average
  rw [leray_smul (smooth_orbit hu), leray_orbit hu]

private theorem partialX_at_act (hf : SmoothScalar f) (g : Gamma) (i : Axis) (x : Torus) :
    partialX i f (act g x) =
      ((g.ε i : ℤ) : ℝ) * partialX (g.perm i) (fun y => f (act g y)) x := by
  have h := congrFun (partialX_act_inv (smooth_act hf g) g i) (act g x)
  simpa only [act_act_inv, act_inv_act] using h

/-- Integration-by-parts identity for the `Gamma`-pushforward via pullback of the test function, requiring no smoothness of `u`. -/
private theorem integral_push_mul_partialX (u : Slice) (hf : SmoothScalar f)
    (g : Gamma) (i j : Axis) :
    (∫ y, push g u y j * partialX i f y ∂dx) =
      (((g.ε j : ℤ) : ℝ) * ((g.ε i : ℤ) : ℝ)) *
        ∫ x, u x (g.perm j) * partialX (g.perm i) (fun z => f (act g z)) x ∂dx := by
  rw [← integral_act g (fun y => push g u y j * partialX i f y), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [push, rotate_apply, act_inv_act, partialX_at_act hf g]
  ring

private theorem mem_curlSupport_push_iff (u : Slice) (g : Gamma) (x : Torus) :
    act g x ∈ curlSupport (push g u) ↔ x ∈ curlSupport u := by
  have aux (v : Slice) (h : Gamma) (y : Torus) :
      act h y ∈ curlSupport (push h v) → y ∈ curlSupport v := by
    rintro hv ⟨U, hU, hy, hcurl⟩
    refine hv ⟨act h⁻¹ ⁻¹' U, hU.preimage (continuous_act h⁻¹),
      by simpa only [Set.mem_preimage, act_inv_act] using hy, ?_⟩
    intro ψ hψ hs i j
    have ht : tsupport (fun z => ψ (act h z)) ⊆ U := by
      intro z hz
      have hm : act h⁻¹ (act h z) ∈ U :=
        hs (tsupport_comp_subset_preimage ψ (continuous_act h) hz)
      rwa [act_inv_act] at hm
    rw [integral_push_mul_partialX v hψ, integral_push_mul_partialX v hψ,
      hcurl _ (smooth_act hψ h) ht (h.perm i) (h.perm j), mul_comm ((h.ε j : ℤ) : ℝ)]
  refine ⟨aux u g x, fun hx => aux (push g u) g⁻¹ (act g x) ?_⟩
  simpa only [act_inv_act, ← push_mul, inv_mul_cancel, push_one] using hx

private theorem curlSupport_push (u : Slice) (g : Gamma) :
    curlSupport (push g u) = act g '' curlSupport u := by
  ext y
  obtain ⟨x, rfl⟩ := (actEquiv (A := UnitAddCircle) g).surjective y
  exact (mem_curlSupport_push_iff u g x).trans (actEquiv g).injective.mem_set_image.symm

private theorem curlSupport_equivariant (hu : Equivariant u) (g : Gamma) :
    act g '' curlSupport u = curlSupport u := by
  rw [← curlSupport_push, (equivariant_iff_push u).mp hu g]

private theorem curlSupport_leray_push (hu : SmoothSlice u) (g : Gamma) :
    curlSupport (leray (push g u)) = act g '' curlSupport u := by
  rw [curlSupport_leray (smooth_push hu g), curlSupport_push]

private theorem integral_translate_mul_partialX (u : Slice) (f : Torus → ℝ)
    (a : Torus) (i j : Axis) :
    (∫ y, u (y + a) j * partialX i f y ∂dx) =
      ∫ x, u x j * partialX i (fun z => f (z + -a)) x ∂dx := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  rw [partialX_translate, ← integral_add_right_eq_self
    (fun x => u x j * partialX i f (x + -a)) a]
  simp only [add_neg_cancel_right]

private theorem mem_curlSupport_translate_iff (u : Slice) (a x : Torus) :
    x ∈ curlSupport (fun y => u (y + a)) ↔ x + a ∈ curlSupport u := by
  have aux (v : Slice) (b z : Torus) :
      z ∈ curlSupport (fun y => v (y + b)) → z + b ∈ curlSupport v := by
    rintro hv ⟨U, hU, hz, hcurl⟩
    refine hv ⟨(fun y => y + b) ⁻¹' U, hU.preimage (continuous_id.add continuous_const), hz, ?_⟩
    intro ψ hψ hs i j
    have ht : tsupport (fun w => ψ (w + -b)) ⊆ U := by
      intro w hw
      have hm : w + -b + b ∈ U := hs (tsupport_comp_subset_preimage ψ
        (show Continuous (fun y : Torus => y + -b) from continuous_id.add continuous_const) hw)
      rwa [neg_add_cancel_right] at hm
    rw [integral_translate_mul_partialX, integral_translate_mul_partialX,
      hcurl _ (smooth_translate hψ (-b)) ht i j]
  refine ⟨aux u a x, fun hx => ?_⟩
  have h := aux (fun y => u (y + a)) (-a) (x + a)
  simp only [neg_add_cancel_right, add_neg_cancel_right] at h
  exact h hx

private theorem curlSupport_translate (u : Slice) (a : Torus) :
    curlSupport (fun y => u (y + a)) = (fun x => x + a) ⁻¹' curlSupport u :=
  Set.ext fun x => mem_curlSupport_translate_iff u a x

theorem curlOff_leray_iff (hu : SmoothSlice u) (K : Set Torus) :
    CurlOff K (leray u) ↔ CurlOff K u := by
  unfold CurlOff
  refine forall_congr' fun ψ => forall_congr' fun hψ => forall_congr' fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun j => curlPair_leray_iff hu hψ i j

/-- Translation of `curlOff_leray` to an arbitrary center `x₀`, matching the hypothesis of `StrongLimit.localized`. -/
theorem curlOff_leray_centered (hu : SmoothSlice u) {r : ℝ}
    (hs : ∀ x, r < flatDist x 0 → u x = 0) (x₀ : Torus) :
    CurlOff {x | flatDist x x₀ ≤ r} (fun y => leray u (y - x₀)) := by
  simp only [sub_eq_add_neg, ← leray_translate hu]
  have ht : SmoothSlice (fun y => u (y + -x₀)) := fun i => smooth_translate (hu i) (-x₀)
  apply (curlOff_leray_iff ht _).mpr
  apply curlOff_of_compact
  intro x hx
  apply hs
  rw [← sub_eq_add_neg, ← sub_self x₀, flatDist_sub]
  exact lt_of_not_ge hx

private theorem curlOff_leray_average_centered (hu : SmoothSlice u) {r : ℝ}
    (hs : ∀ x, r < flatDist x 0 → u x = 0) (x₀ : Torus) :
    CurlOff {x | flatDist x x₀ ≤ r} (fun y => leray (Rotations.average u) (y - x₀)) :=
  curlOff_leray_centered ((smooth_orbit hu).smul _) (fun _ hx => average_eq_zero_of_radius hs hx) x₀

theorem mFourier_act (g : Gamma) (k : Axis → ℤ) (x : Torus) :
    mFourier (act g k) (act g x) = mFourier k x := by
  simp only [mFourier, ContinuousMap.coe_mk]
  rw [← Equiv.prod_comp g.perm (fun i => fourier (k i) (x i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases Int.units_eq_one_or (g.ε i) with h | h <;> simp [act, h, fourier_apply]

theorem mFourierCoeff_act_inv (g : Gamma) (F : Torus → ℂ) (k : Axis → ℤ) :
    mFourierCoeff (fun y => F (act g⁻¹ y)) (act g k) = mFourierCoeff F k := by
  rw [mFourierCoeff_eq_integral_dx, mFourierCoeff_eq_integral_dx,
    ← integral_act g (fun x => F (act g⁻¹ x) * mFourier (-(act g k)) x)]
  have hn : -(act g k) = act g (-k) := (map_neg (actEquiv g) k).symm
  simp only [act_inv_act, hn, mFourier_act]

theorem frequencySquare_act (g : Gamma) (k : Axis → ℤ) :
    frequencySquare (act g k) = frequencySquare k := by
  unfold frequencySquare
  rw [← Equiv.sum_comp g.perm (fun i => (2 * π * (k i : ℝ)) ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Int.units_eq_one_or (g.ε i) with h | h <;> simp [act, h]

/-- Commutation of radial Fourier multipliers with `Gamma`-rotations under explicit summability of the weighted series. -/
private theorem hasSum_radial_multiplier_act (g : Gamma) (F : Torus → ℂ) (m : ℝ → ℂ)
    (hm : Summable (fun k => m (frequencySquare k) * mFourierCoeff F k)) (x : Torus) :
    HasSum (fun k => m (frequencySquare k) *
      mFourierCoeff (fun y => F (act g⁻¹ y)) k * mFourier k x)
      (synthesis (fun k => m (frequencySquare k) * mFourierCoeff F k) (act g⁻¹ x)) := by
  rw [← (actEquiv (A := ℤ) g).toEquiv.hasSum_iff]
  change HasSum (fun k => m (frequencySquare (act g k)) *
    mFourierCoeff (fun y => F (act g⁻¹ y)) (act g k) * mFourier (act g k) x) _
  have he (k : Axis → ℤ) : mFourier (act g k) x = mFourier k (act g⁻¹ x) := by
    simpa only [act_act_inv] using mFourier_act g k (act g⁻¹ x)
  simp only [frequencySquare_act, mFourierCoeff_act_inv, he]
  exact (summable_synthesis hm (act g⁻¹ x)).hasSum

end CriticalNS.Fourier

end Shard_ProjectionSymmetry

section Shard_SliceDivergence

/-!
# Time-Slice Divergence-Free Property from Spacetime Testing

For each fixed spatial test function, `L¹`-continuity in time makes the pairing continuous. Product
tests force it to vanish a.e., and continuity removes the null set uniformly across times and tests.
-/

namespace CriticalNS

open MeasureTheory Set Filter Fourier
open scoped Topology ContDiff ENNReal

variable {u : Velocity} {E : ℝ → ℝ} {ψ : Torus → ℝ} {p : ℝ}

theorem ContinuousLp.scalar_pair (h : ContinuousLp p u) (hp : 1 ≤ p)
    (hψ : SmoothScalar ψ) (i : Axis) :
    Continuous (fun t => ∫ x, u t x i * ψ x ∂dx) := by
  have hv := h.mono hp
  have hm (t : ℝ) : MemLp (u t) 1 dx := by simpa only [ENNReal.ofReal_one] using hv.memLp t
  have ht (t : ℝ) : Tendsto (fun s => eLpNorm (u s - u t) 1 dx) (𝓝 t) (𝓝 0) := by
    simpa only [ENNReal.ofReal_one] using hv.tendsto t
  apply continuous_iff_seqContinuous.mpr
  intro f t hft
  have hs : StrongLimit dx 1 (fun n => u (f n)) (u t) :=
    ⟨fun n => hm _, hm t, (ht t).comp hft⟩
  exact hs.pair i (hψ.memLp ∞)

private theorem ContinuousLp.gradient_pair (h : ContinuousLp p u) (hp : 1 ≤ p)
    (hψ : SmoothScalar ψ) :
    Continuous (fun t => ∫ x, ∑ i, u t x i * partialX i ψ x ∂dx) := by
  have hv (t : ℝ) : MemLp (u t) 1 dx := by simpa only [ENNReal.ofReal_one] using (h.mono hp).memLp t
  have hi (t) (i) : Integrable (fun x => u t x i * partialX i ψ x) dx :=
    (memLp_component (hv t) i).integrable_mul ((hψ.partialX i).memLp ∞)
  simp_rw [integral_finsetSum _ fun i _ => hi _ i]
  exact continuous_finsetSum _ fun i _ => h.scalar_pair hp (hψ.partialX i) i

private theorem smooth_time_scalar_test {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hψ : SmoothScalar ψ) : Test univ (fun t x => f t * ψ x) := by
  refine ⟨(hf.comp contDiff_fst).mul (ContDiff.comp (g := fun y => ψ (project y)) hψ contDiff_snd),
    tsupport f,hc,subset_univ _,?_⟩
  intro t ht x
  simp only [image_eq_zero_of_notMem_tsupport ht,zero_mul]

theorem SolvesOn.solenoidal_slice (h : SolvesOn univ u)
    (hu : ContinuousLp p u) (hp : 1 ≤ p) (t : ℝ) (hψ : SmoothScalar ψ) :
    (∫ x, ∑ i, u t x i * partialX i ψ x ∂dx) = 0 := by
  let P := fun t => ∫ x, ∑ i, u t x i * partialX i ψ x ∂dx
  have hc : Continuous P := hu.gradient_pair hp hψ
  have ha : ∀ᵐ t, P t = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable ?_
    intro f hf hs
    obtain ⟨hi,hz⟩ := h.div_free _ (smooth_time_scalar_test hf hs hψ)
    rw [timeSpace,Measure.restrict_univ] at hi hz
    rw [integral_prod _ hi] at hz
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun r => ?_)) hz
    simp only [P,smul_eq_mul,← integral_const_mul,divPair,partialX_const_mul hψ,Finset.mul_sum,
      mul_left_comm (f r)]
  have he : P = fun _ => 0 := Measure.eq_of_ae_eq ha hc continuous_const
  exact congrFun he t

theorem Profile.solenoidal_slice (h : Profile E u) (t : ℝ) (hψ : SmoothScalar ψ) :
    (∫ x, ∑ i, u t x i * partialX i ψ x ∂dx) = 0 :=
  h.solves.solenoidal_slice (h.continuous_lp 1 le_rfl (by norm_num)) le_rfl t hψ

end CriticalNS

end Shard_SliceDivergence

section Shard_ListPartials

/-! Iterated torus partial derivatives applied right-to-left, matching sequential weak derivatives. -/

namespace CriticalNS

open Fourier

@[expose] def partials : List Axis → (Torus → ℝ) → Torus → ℝ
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

private theorem SmoothScalar.hasDerivAt_partials {f : Torus → ℝ} (hf : SmoothScalar f)
    (j : Axis) (l : List Axis) (x : Torus) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ CriticalNS.partials l f (x + project (Pi.single j s)))
      (CriticalNS.partials (j :: l) f (x + project (Pi.single j t))) t :=
  hasDerivAt_shift (hf.partials l) j x t

@[expose] def partialsSlice : List Axis → Slice → Slice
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

private theorem weakPartial_partialsSlice {u : Slice} (hu : SmoothSlice u) (j : Axis) (l : List Axis) :
    WeakPartial j (partialsSlice l u) (partialsSlice (j :: l) u) :=
  weakPartial_partialSlice (smooth_partialsSlice hu l) j

end CriticalNS

end Shard_ListPartials

section Shard_ProfileTranslate

/-! Spatial translation invariance of local integrability, time support, weak partial derivatives, weak solutions, and distribution functions. -/

namespace CriticalNS

open MeasureTheory Set Filter Fourier
open scoped Topology ENNReal ContDiff

variable {E : ℝ → ℝ} {u v : Velocity} {f g : Slice} {p c : ℝ} {I : Set ℝ}

theorem dx_translate (a : Torus) : MeasurePreserving (fun x => x + a) dx dx := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  exact measurePreserving_add_right dx a

private theorem timeSpace_translate (I : Set ℝ) (a : Torus) :
    MeasurePreserving (Prod.map id (fun x => x + a)) (timeSpace I) (timeSpace I) :=
  (MeasurePreserving.id (volume.restrict I)).prod (dx_translate a)

theorem Test.translate {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → Torus → F} (h : Test I φ) (a : Torus) :
    Test I (fun t x => φ t (x+a)) := by
  obtain ⟨hf,K,hK,hI,hz⟩ := h
  refine ⟨?_,K,hK,hI,fun t ht x => hz t ht (x+a)⟩
  obtain ⟨b,rfl⟩ := project_surjective a
  simp_rw [← project_add]
  exact ContDiff.comp (g := fun z : ℝ × (Axis → ℝ) => φ z.1 (project z.2))
    (f := fun z : ℝ × (Axis → ℝ) => (z.1,z.2+b)) hf
    (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))

theorem SolenoidalTest.translate (h : SolenoidalTest v) (a : Torus) :
    SolenoidalTest (fun t x => v t (x+a)) := by
  intro t x
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (h t (x+a))
  exact congrFun (partialX_translate (fun y => v t y i) a i) x

theorem LocalL2.translate (h : LocalL2 I u) (a : Torus) :
    LocalL2 I (fun t x => u t (x+a)) :=
  ⟨h.aestronglyMeasurable.comp_measurePreserving (timeSpace_translate I a),
    fun K hK hI => (h.memLp_compact K hK hI).comp_measurePreserving (timeSpace_translate K a)⟩

private theorem divPair_translate (u : Velocity) (ψ : ℝ → Torus → ℝ) (a : Torus) :
    divPair (fun t x => u t (x+a)) ψ =
      divPair u (fun t x => ψ t (x + -a)) ∘ Prod.map id (fun x => x + a) := by
  funext z
  simp only [Function.comp_apply,divPair,Prod.map_fst,Prod.map_snd,id_eq,
    partialX_translate,add_neg_cancel_right]

private theorem momentumPair_translate (u φ : Velocity) (a : Torus) :
    momentumPair (fun t x => u t (x+a)) φ =
      momentumPair u (fun t x => φ t (x + -a)) ∘ Prod.map id (fun x => x + a) := by
  funext z
  have hx (i j : Axis) := partialX_translate (fun x => φ z.1 x i) (-a) j
  have hΔ (i : Axis) := laplacianX_translate (fun x => φ z.1 x i) (-a)
  simp only [Function.comp_apply,momentumPair,Prod.map_fst,Prod.map_snd,id_eq,
    hx,hΔ,add_neg_cancel_right]

private theorem timeSpace_translate_pair {f : ℝ × Torus → ℝ}
    (h : Integrable f (timeSpace I) ∧ (∫ z, f z ∂timeSpace I) = 0) (a : Torus) :
    let g := f ∘ Prod.map id (fun x => x + a)
    Integrable g (timeSpace I) ∧ (∫ z, g z ∂timeSpace I) = 0 := by
  have hp := timeSpace_translate I a
  have he : MeasurableEmbedding (fun x => x + a) := (MeasurableEquiv.addRight a).measurableEmbedding
  exact ⟨hp.integrable_comp_of_integrable h.1,
    (hp.integral_comp (MeasurableEmbedding.id.prodMap he) f).trans h.2⟩

theorem SolvesOn.translate (h : SolvesOn I u) (a : Torus) :
    SolvesOn I (fun t x => u t (x+a)) := by
  refine ⟨h.local_l2.translate a,?_,?_⟩
  · intro ψ hψ
    rw [divPair_translate]
    exact timeSpace_translate_pair (h.div_free _ (hψ.translate (-a))) a
  · intro φ hφ hd
    rw [momentumPair_translate]
    exact timeSpace_translate_pair (h.momentum _ (hφ.translate (-a)) (hd.translate (-a))) a

theorem MeanZero.translate (h : MeanZero u) (a : Torus) :
    MeanZero (fun t x => u t (x+a)) := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  exact fun t => (integral_add_right_eq_self (u t) a).trans (h t)

private theorem energy_translate (u : Velocity) (a : Torus) (t : ℝ) :
    energy (fun s x => u s (x+a)) t = energy u t := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  exact integral_add_right_eq_self (fun x => ‖u t x‖ ^ 2) a

private theorem atRest_translate_iff (u : Slice) (a : Torus) :
    AtRest (fun x => u (x+a)) ↔ AtRest u := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  unfold AtRest Filter.EventuallyEq
  rw [ae_iff,ae_iff]
  change dx ((fun x => x+a) ⁻¹' {x | ¬u x = 0}) = 0 ↔ dx {x | ¬u x = 0} = 0
  rw [measure_preimage_add_right]

private theorem timeSupport_translate (u : Velocity) (a : Torus) :
    timeSupport (fun t x => u t (x+a)) = timeSupport u := by
  simp only [timeSupport,atRest_translate_iff]

theorem ContinuousLp.translate (h : ContinuousLp p u) (a : Torus) :
    ContinuousLp p (fun t x => u t (x+a)) := by
  refine ⟨fun t => (h.memLp t).comp_measurePreserving (dx_translate a),fun t => ?_⟩
  have he (s : ℝ) : eLpNorm ((fun x => u s (x+a)) - (fun x => u t (x+a))) (ENNReal.ofReal p) dx =
      eLpNorm (u s - u t) (ENNReal.ofReal p) dx :=
    eLpNorm_comp_measurePreserving ((h.memLp s).sub (h.memLp t)).aestronglyMeasurable (dx_translate a)
  simp_rw [he]
  exact h.tendsto t

theorem WeakPartial.translate {i : Axis} (h : WeakPartial i f g) (a : Torus) :
    WeakPartial i (fun x => f (x+a)) (fun x => g (x+a)) := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  intro j ψ hψ
  rw [integral_translate_mul_partialX,← h j _ (smooth_translate hψ (-a)),
    ← integral_add_right_eq_self (fun x => g x j * ψ (x + -a)) a]
  simp only [add_neg_cancel_right]

theorem ContinuousW1p.translate (h : ContinuousW1p p u) (a : Torus) :
    ContinuousW1p p (fun t x => u t (x+a)) := by
  refine ⟨h.continuous_lp.translate a,fun i => ?_⟩
  obtain ⟨g,hg,hd⟩ := h.weak_partials i
  exact ⟨_,hg.translate a,fun t => (hd t).translate a⟩

theorem superlevel_translate (f : Slice) (a : Torus) (r : ℝ) :
    superlevel (fun x => f (x+a)) r = superlevel f r := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  exact congrArg ENNReal.toReal (measure_preimage_add_right dx a {x | r < ‖f x‖})

private theorem weakThreeBound_translate_iff (f : Slice) (a : Torus) (C : ℝ) :
    WeakThreeBound (fun x => f (x+a)) C ↔ WeakThreeBound f C := by
  simp only [WeakThreeBound,superlevel_translate]

theorem WeakThree.translate (h : WeakThree f) (a : Torus) :
    WeakThree (fun x => f (x+a)) := by
  obtain ⟨hm,C,hC⟩ := h
  exact ⟨hm.comp_measurePreserving (dx_translate a),C,(weakThreeBound_translate_iff f a C).mpr hC⟩

private theorem weakThree_translate_iff (f : Slice) (a : Torus) :
    WeakThree (fun x => f (x+a)) ↔ WeakThree f :=
  ⟨fun h => by simpa only [neg_add_cancel_right] using h.translate (-a),fun h => h.translate a⟩

theorem Profile.translate (h : Profile E u) (a : Torus) :
    Profile E (fun t x => u t (x+a)) := by
  obtain ⟨hs,hm,he,ht,hq,hp,hw⟩ := h
  exact ⟨hs.translate a,hm.translate a,fun t => (energy_translate u a t).trans (he t),
    (timeSupport_translate u a).trans ht,fun q h h' => (hq q h h').translate a,
    fun p h h' => (hp p h h').translate a,fun t h => mt (weakThree_translate_iff (u t) a).mp (hw t h)⟩

private theorem curlSupport_translate_subset {r : ℝ} {y : Torus}
    (h : curlSupport f ⊆ closure {x | flatDist x y < r}) (a : Torus) :
    curlSupport (fun x => f (x+a)) ⊆ closure {x | flatDist x (y-a) < r} := by
  have ht : MapsTo (fun x => x-a) {x | flatDist x y < r} {x | flatDist x (y-a) < r} := by
    intro x hx
    exact (flatDist_sub x y a).trans_lt hx
  intro x hx
  have hu := h ((mem_curlSupport_translate_iff f a x).mp hx)
  simpa only [add_sub_cancel_right] using ht.closure (continuous_id.sub continuous_const) hu

theorem Profile.at_center (h : Profile E u)
    (hs : ∀ t, curlSupport (u t) ⊆ closure {x | flatDist x 0 < c * Real.sqrt (E t)})
    (x₀ : Torus) :
    let v := fun t x => u t (x-x₀)
    Profile E v ∧ ∀ t, curlSupport (v t) ⊆ closure {x | flatDist x x₀ < c * Real.sqrt (E t)} := by
  intro v
  refine ⟨by simpa only [v,sub_eq_add_neg] using h.translate (-x₀),fun t => ?_⟩
  simpa only [v,sub_eq_add_neg,neg_neg,zero_add] using curlSupport_translate_subset (hs t) (-x₀)

theorem localized_of_centered
    (h : ∀ E : ℝ → ℝ, LipEnergy E → ∀ c : ℝ, 0 < c →
      c * Real.sqrt (1 + supEnergy E) < 1 / 40 →
      ∃ u : Velocity, Profile E u ∧
        ∀ t, curlSupport (u t) ⊆ closure {x | flatDist x 0 < c * Real.sqrt (E t)})
    (E : ℝ → ℝ) (hE : LipEnergy E) (x₀ : Torus) {c : ℝ} (hc : 0 < c) :
    ∃ u : Velocity, Profile E u ∧
      ∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * Real.sqrt (E t)} := by
  obtain ⟨b, hb, hbc, hs⟩ := small_coefficient (1 + supEnergy E) c hc
  obtain ⟨u, hu, hcurl⟩ := h E hE b hb hs
  obtain ⟨hu', hcurl'⟩ := hu.at_center hcurl x₀
  refine ⟨_, hu', fun t => (hcurl' t).trans (closure_mono ?_)⟩
  exact fun _ hx => lt_of_lt_of_le hx (mul_le_mul_of_nonneg_right hbc (Real.sqrt_nonneg _))

end CriticalNS

end Shard_ProfileTranslate

section Shard_VectorPotential

/-!
Curl and Biot–Savart vector potential on the three-dimensional unit torus `𝕋³`.
Curl is defined in positively oriented cyclic coordinates, and the zero-mean solenoidal
vector potential is given by `curl (-Δ)⁻¹`, vanishing on the zero frequency mode.
-/

namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Rotations
open scoped Real ContDiff RealInnerProductSpace Matrix ComplexConjugate

variable {f : Torus → ℝ} {u v : Slice}

@[expose] def curlX (u : Slice) : Slice := fun x => WithLp.toLp 2 fun i =>
  partialX (i + 1) (fun y => u y (i + 2)) x - partialX (i + 2) (fun y => u y (i + 1)) x

theorem curlX_apply (u : Slice) (x : Torus) (i : Axis) :
    curlX u x i =
      partialX (i + 1) (fun y => u y (i + 2)) x -
      partialX (i + 2) (fun y => u y (i + 1)) x := rfl

theorem smooth_curlX (hu : SmoothSlice u) : SmoothSlice (curlX u) :=
  fun i => ContDiff.sub ((hu (i + 2)).partialX (i + 1)) ((hu (i + 1)).partialX (i + 2))

theorem integral_curlX (hu : SmoothSlice u) : (∫ x, curlX u x ∂dx) = 0 := by
  ext i
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (∫ x, curlX u x ∂dx) = 0
  rw [← L.integral_comp_comm (smooth_curlX hu).integrable]
  change (∫ x, curlX u x i ∂dx) = 0
  simp_rw [curlX_apply]
  rw [integral_sub ((((hu _).partialX _).memLp 1).integrable le_rfl)
    ((((hu _).partialX _).memLp 1).integrable le_rfl), integral_partialX_zero (hu _),
    integral_partialX_zero (hu _), sub_self]

private theorem curlX_gradientX (hf : SmoothScalar f) : curlX (gradientX f) = 0 := by
  ext x i
  exact sub_eq_zero.mpr (congrFun (partialX_comm hf (i + 1) (i + 2)) x)

theorem curlX_sub (hu : SmoothSlice u) (hv : SmoothSlice v) :
    curlX (u - v) = curlX u - curlX v := by
  ext x i
  simp only [curlX_apply, Pi.sub_apply, PiLp.sub_apply, partialX_sub (hu _) (hv _)]
  abel

theorem curlX_smul (hu : SmoothSlice u) (c : ℝ) : curlX (c • u) = c • curlX u := by
  ext x i
  simp only [curlX_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
    partialX_const_mul (hu _), mul_sub]

private theorem curlX_sub_const (u : Slice) (c : Vec) : curlX (fun x => u x - c) = curlX u := by
  ext x i
  simp only [curlX_apply, PiLp.sub_apply, partialX_sub_const]

theorem curlX_leray (hu : SmoothSlice u) : curlX (leray u) = curlX u := by
  have hc : SmoothSlice (fun _ => ∫ y, u y ∂dx) := fun _ => contDiff_const
  have hp := smooth_solvePoisson (smooth_divergenceX hu)
  change curlX ((u - fun _ => ∫ y, u y ∂dx) - gradientX (solvePoisson (divergenceX u))) = _
  rw [curlX_sub (hu.sub hc) (smooth_gradientX hp), curlX_gradientX hp, sub_zero]
  exact curlX_sub_const u _

theorem partialX_curlX_apply (hu : SmoothSlice u) (i j : Axis) (x : Torus) :
    partialX j (fun y => curlX u y i) x =
      partialX j (partialX (i + 1) (fun y => u y (i + 2))) x -
      partialX j (partialX (i + 2) (fun y => u y (i + 1))) x :=
  congrFun (partialX_sub ((hu (i + 2)).partialX (i + 1)) ((hu (i + 1)).partialX (i + 2)) j) x

theorem divergenceX_curlX (hu : SmoothSlice u) : divergenceX (curlX u) = 0 := by
  funext x
  simp only [divergenceX, partialX_curlX_apply hu, Pi.zero_apply, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [← Equiv.sum_comp (Equiv.addRight (1 : Axis))
    (fun i => partialX i (partialX (i + 2) (fun y => u y (i + 1))) x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
  have h₂ : i + 1 + 2 = i := by fin_cases i <;> rfl
  simp only [Equiv.coe_addRight, h₁, h₂]
  exact congrFun (partialX_comm (hu (i + 2)) i (i + 1)) x

theorem leray_curlX (hu : SmoothSlice u) : leray (curlX u) = curlX u :=
  leray_eq_self (integral_curlX hu) (divergenceX_curlX hu)

theorem sum_cyclic (i : Axis) (a : Axis → ℝ) : ∑ j, a j = a i + a (i + 1) + a (i + 2) := by
  rw [← Equiv.sum_comp (Equiv.addLeft i) a, Fin.sum_univ_three]
  simp only [Equiv.coe_addLeft, add_zero]

theorem curlX_curlX (hu : SmoothSlice u) :
    curlX (curlX u) = gradientX (divergenceX u) - laplacianSlice u := by
  ext x i
  change curlX (curlX u) x i = partialX i (divergenceX u) x - laplacianSlice u x i
  rw [curlX_apply, partialX_curlX_apply hu, partialX_curlX_apply hu, laplacianSlice_apply]
  unfold divergenceX laplacianX
  rw [partialX_sum _ (g := fun j => partialX j (fun y => u y j))
    (fun j _ => (hu j).partialX j)]
  simp only [sum_cyclic i]
  have h₁ : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
  have h₂ : i + 1 + 2 = i := by fin_cases i <;> rfl
  have h₃ : i + 2 + 1 = i := by fin_cases i <;> rfl
  have h₄ : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl
  rw [h₁, h₂, h₃, h₄, partialX_comm (hu (i + 1)) (i + 1) i,
    partialX_comm (hu (i + 2)) (i + 2) i]
  abel

theorem neg_curlX_curlX (hu : SmoothSlice u) :
    -curlX (curlX u) = laplacianSlice (leray u) := by
  have h := curlX_curlX (smooth_leray hu)
  rw [curlX_leray hu, divergenceX_leray hu, gradientX_zero, zero_sub] at h
  rw [h, neg_neg]

/-! Vector calculus identity `Δ(ℙ u) = Δ u - ∇(div u)` on smooth periodic slices. -/
private theorem laplacianSlice_leray (hu : SmoothSlice u) :
    laplacianSlice (leray u) = laplacianSlice u - gradientX (divergenceX u) := by
  rw [← neg_curlX_curlX hu, curlX_curlX hu, neg_sub]

@[expose] def poissonSlice (u : Slice) : Slice :=
  fun x => WithLp.toLp 2 fun i => solvePoisson (fun y => u y i) x

theorem poissonSlice_apply (u : Slice) (x : Torus) (i : Axis) :
    poissonSlice u x i = solvePoisson (fun y => u y i) x := rfl

theorem smooth_poissonSlice (hu : SmoothSlice u) : SmoothSlice (poissonSlice u) :=
  fun i => smooth_solvePoisson (hu i)

private theorem laplacianSlice_poissonSlice (hu : SmoothSlice u) :
    laplacianSlice (poissonSlice u) = u - fun _ => ∫ y, u y ∂dx := by
  ext x i
  rw [laplacianSlice_apply]
  simp only [poissonSlice_apply, laplacianX_solvePoisson (hu i), Pi.sub_apply, PiLp.sub_apply]
  exact congrArg (u x i - ·) ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integral_comp_comm hu.integrable)

private theorem poissonSlice_curlX (hu : SmoothSlice u) :
    poissonSlice (curlX u) = curlX (poissonSlice u) := by
  ext x i
  simp only [poissonSlice_apply, curlX_apply,
    solvePoisson_sub ((hu _).partialX _) ((hu _).partialX _), solvePoisson_partialX (hu _)]

/-- Zero-mean Biot–Savart vector potential `curl (-Δ)⁻¹ u = -curl (Δ⁻¹ u)`. -/
@[expose] def vectorPotential (u : Slice) : Slice := -curlX (poissonSlice u)

theorem smooth_vectorPotential (hu : SmoothSlice u) : SmoothSlice (vectorPotential u) :=
  fun i => ContDiff.neg (smooth_curlX (smooth_poissonSlice hu) i)

theorem integral_vectorPotential (hu : SmoothSlice u) :
    (∫ x, vectorPotential u x ∂dx) = 0 := by
  simp only [vectorPotential, Pi.neg_apply, integral_neg, integral_curlX (smooth_poissonSlice hu),
    neg_zero]

theorem divergenceX_vectorPotential (hu : SmoothSlice u) : divergenceX (vectorPotential u) = 0 := by
  rw [vectorPotential, ← neg_one_smul ℝ, divergenceX_smul (smooth_curlX (smooth_poissonSlice hu)),
    divergenceX_curlX (smooth_poissonSlice hu)]
  ext x
  simp only [Pi.zero_apply, mul_zero]

theorem leray_vectorPotential (hu : SmoothSlice u) : leray (vectorPotential u) = vectorPotential u :=
  leray_eq_self (integral_vectorPotential hu) (divergenceX_vectorPotential hu)

theorem vectorPotential_leray (hu : SmoothSlice u) : vectorPotential (leray u) = vectorPotential u := by
  rw [vectorPotential, vectorPotential, ← poissonSlice_curlX (smooth_leray hu), curlX_leray hu,
    poissonSlice_curlX hu]

theorem vectorPotential_curlX (hu : SmoothSlice u) : vectorPotential (curlX u) = leray u := by
  have hc : SmoothSlice (fun _ => ∫ y, u y ∂dx) := fun _ => contDiff_const
  rw [vectorPotential, poissonSlice_curlX hu, neg_curlX_curlX (smooth_poissonSlice hu),
    ← leray_laplacianSlice (smooth_poissonSlice hu), laplacianSlice_poissonSlice hu,
    leray_sub hu hc, leray_const, sub_zero]

theorem curlX_vectorPotential (hu : SmoothSlice u) : curlX (vectorPotential u) = leray u := by
  rw [← vectorPotential_curlX hu, vectorPotential, vectorPotential, poissonSlice_curlX hu,
    ← neg_one_smul ℝ, curlX_smul (smooth_curlX (smooth_poissonSlice hu)), neg_one_smul]

theorem vectorPotential_zero : vectorPotential 0 = 0 := by
  have h : poissonSlice 0 = 0 := by
    ext x i
    change solvePoisson 0 x = 0
    rw [solvePoisson_zero]
    rfl
  rw [vectorPotential, h]
  ext x i
  simp [curlX_apply, partialX]

private theorem vectorPotential_const (v : Vec) : vectorPotential (fun _ => v) = 0 := by
  have h : SmoothSlice (fun _ => v) := fun _ => contDiff_const
  rw [← vectorPotential_leray h, leray_const, vectorPotential_zero]

private theorem vectorPotential_eq_of_curlX (hv : SmoothSlice v) (hm : (∫ x, v x ∂dx) = 0)
    (hd : divergenceX v = 0) (hc : curlX v = u) : vectorPotential u = v := by
  rw [← hc, vectorPotential_curlX hv, leray_eq_self hm hd]

/-- Three-dimensional Euclidean cross product on `Vec = EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def crossVec (x y : Vec) : Vec := WithLp.toLp 2 (crossProduct x.ofLp y.ofLp)

private theorem inner_crossVec (x y z : Vec) :
    ⟪x, crossVec y z⟫ = Matrix.det ![x.ofLp, y.ofLp, z.ofLp] := by
  rw [← triple_product_eq_det]
  simp only [PiLp.inner_apply, Real.inner_apply]
  rfl

/-- Orientation-preserving cube rotations intertwine the three-dimensional cross product. -/
theorem rotate_crossVec (g : Gamma) (y z : Vec) :
    rotate g (crossVec y z) = crossVec (rotate g y) (rotate g z) := by
  apply ext_inner_left ℝ
  intro w
  obtain ⟨x, rfl⟩ := (rotate g).surjective w
  have hr (v : Vec) (j : Axis) : rotate g v j = ∑ k, v k * matrix g j k := by
    rw [← matrix_mulVec g v]
    exact dotProduct_comm _ _
  let M : Matrix Axis Axis ℝ := ![x.ofLp, y.ofLp, z.ofLp]
  have hm : (![(rotate g x).ofLp, (rotate g y).ofLp, (rotate g z).ofLp] :
      Matrix Axis Axis ℝ) = M * (matrix g)ᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    fin_cases i
    · exact hr x j
    · exact hr y j
    · exact hr z j
  rw [rotate_inner, inner_crossVec, inner_crossVec, hm, Matrix.det_mul, Matrix.det_transpose,
    det_matrix, mul_one]

theorem crossVec_smul_swap (x y : Vec) (c : ℝ) : crossVec x (c • y) = crossVec (c • x) y := by
  change WithLp.toLp 2 (crossProduct x.ofLp (c • y.ofLp)) =
    WithLp.toLp 2 (crossProduct (c • x.ofLp) y.ofLp)
  rw [map_smul, LinearMap.map_smul₂]

theorem rotate_single (g : Gamma) (i : Axis) :
    rotate g (EuclideanSpace.single (g.perm i) 1) =
      ((g.ε i : ℤ) : ℝ) • EuclideanSpace.single i 1 := by
  ext j
  rw [rotate_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : j = i <;> simp [h]

theorem curlX_eq_sum (u : Slice) (x : Torus) :
    curlX u x = ∑ j, crossVec (EuclideanSpace.single j 1) (partialSlice j u x) := by
  ext i
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change curlX u x i = L (∑ j, crossVec (EuclideanSpace.single j 1) (partialSlice j u x))
  rw [map_sum]
  change curlX u x i = ∑ j, crossVec (EuclideanSpace.single j 1) (partialSlice j u x) i
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [curlX_apply, crossVec, cross_apply, partialSlice_apply]
    <;> abel

theorem partialSlice_push (hu : SmoothSlice u) (g : Gamma) (i : Axis) (x : Torus) :
    partialSlice i (push g u) x =
      ((g.ε i : ℤ) : ℝ) • rotate g (partialSlice (g.perm i) u (act g⁻¹ x)) := by
  ext j
  simp only [partialSlice_apply, push, rotate_apply, PiLp.smul_apply, smul_eq_mul]
  rw [partialX_const_mul (smooth_act (hu (g.perm j)) g⁻¹),
    partialX_act_inv (hu (g.perm j)), mul_left_comm]

theorem curlX_push (hu : SmoothSlice u) (g : Gamma) :
    curlX (push g u) = push g (curlX u) := by
  funext x
  rw [curlX_eq_sum, push, curlX_eq_sum, map_sum]
  rw [← Equiv.sum_comp g.perm (fun j =>
    rotate g (crossVec (EuclideanSpace.single j 1) (partialSlice j u (act g⁻¹ x))))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partialSlice_push hu, crossVec_smul_swap, ← rotate_single, rotate_crossVec]

private theorem poissonSlice_push (hu : SmoothSlice u) (g : Gamma) :
    poissonSlice (push g u) = push g (poissonSlice u) := by
  ext x i
  simp only [poissonSlice_apply, push, rotate_apply]
  rw [solvePoisson_const_mul (smooth_act (hu (g.perm i)) g⁻¹),
    solvePoisson_act_inv (hu (g.perm i))]

theorem vectorPotential_push (hu : SmoothSlice u) (g : Gamma) :
    vectorPotential (push g u) = push g (vectorPotential u) := by
  rw [vectorPotential, poissonSlice_push hu, curlX_push (smooth_poissonSlice hu), vectorPotential]
  funext x
  simp only [push, Pi.neg_apply, map_neg]

private theorem equivariant_curlX (hu : SmoothSlice u) (he : Equivariant u) :
    Equivariant (curlX u) := by
  rw [equivariant_iff_push] at he ⊢
  intro g
  rw [← curlX_push hu, he]

private theorem equivariant_vectorPotential (hu : SmoothSlice u) (he : Equivariant u) :
    Equivariant (vectorPotential u) := by
  rw [equivariant_iff_push] at he ⊢
  intro g
  rw [← vectorPotential_push hu, he]

private theorem curlX_translate (u : Slice) (a : Torus) :
    curlX (fun x => u (x + a)) = fun x => curlX u (x + a) := by
  ext x i
  exact congrArg₂ (· - ·)
    (congrFun (partialX_translate (fun y => u y (i + 2)) a (i + 1)) x)
    (congrFun (partialX_translate (fun y => u y (i + 1)) a (i + 2)) x)

private theorem poissonSlice_translate (hu : SmoothSlice u) (a : Torus) :
    poissonSlice (fun x => u (x + a)) = fun x => poissonSlice u (x + a) := by
  ext x i
  exact congrFun (solvePoisson_translate (hu i) a) x

theorem vectorPotential_translate (hu : SmoothSlice u) (a : Torus) :
    vectorPotential (fun x => u (x + a)) = fun x => vectorPotential u (x + a) := by
  rw [vectorPotential, poissonSlice_translate hu, curlX_translate]
  rfl

theorem curlX_partialSlice (hu : SmoothSlice u) (j : Axis) :
    curlX (partialSlice j u) = partialSlice j (curlX u) := by
  ext x i
  change curlX (partialSlice j u) x i = partialX j (fun y => curlX u y i) x
  rw [partialX_curlX_apply hu]
  simp only [curlX_apply, partialSlice_apply]
  rw [partialX_comm (hu (i + 2)) (i + 1) j, partialX_comm (hu (i + 1)) (i + 2) j]

private theorem poissonSlice_partialSlice (hu : SmoothSlice u) (j : Axis) :
    poissonSlice (partialSlice j u) = partialSlice j (poissonSlice u) := by
  ext x i
  exact congrFun (solvePoisson_partialX (hu i) j) x

theorem vectorPotential_partialSlice (hu : SmoothSlice u) (j : Axis) :
    vectorPotential (partialSlice j u) = partialSlice j (vectorPotential u) := by
  have h := smooth_curlX (smooth_poissonSlice hu)
  rw [vectorPotential, poissonSlice_partialSlice hu, curlX_partialSlice (smooth_poissonSlice hu),
    vectorPotential, ← neg_one_smul ℝ (partialSlice j (curlX (poissonSlice u))),
    ← neg_one_smul ℝ (curlX (poissonSlice u))]
  ext x i
  exact (congrFun (partialX_const_mul (h i) (-1) j) x).symm

/-- Vector of complex Fourier coefficients of a velocity slice at frequency `k`. -/
@[expose] def sliceCoeff (u : Slice) (k : Axis → ℤ) : Axis → ℂ :=
  fun i => mFourierCoeff (fun x => (u x i : ℂ)) k

theorem sliceCoeff_smul (u : Slice) (k : Axis → ℤ) (c : ℝ) :
    sliceCoeff (c • u) k = (c : ℂ) • sliceCoeff u k := by
  funext i
  exact mFourierCoeff_real_const_mul (fun x => u x i) c k

private theorem sliceCoeff_poissonSlice (hu : SmoothSlice u) (k : Axis → ℤ) :
    sliceCoeff (poissonSlice u) k = poissonSymbol k • sliceCoeff u k := by
  funext i
  exact mFourierCoeff_solvePoisson (hu i) k

theorem cross_apply_cyclic {R : Type*} [CommRing R] (a b : Axis → R) (i : Axis) :
    crossProduct a b i = a (i + 1) * b (i + 2) - a (i + 2) * b (i + 1) := by
  fin_cases i <;> rfl

theorem sliceCoeff_curlX (hu : SmoothSlice u) (k : Axis → ℤ) :
    sliceCoeff (curlX u) k = (2 * (π : ℂ) * Complex.I) •
      crossProduct (fun i => (k i : ℂ)) (sliceCoeff u k) := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, cross_apply_cyclic]
  simp only [sliceCoeff, curlX_apply, mFourierCoeff_real_sub ((hu _).partialX _)
    ((hu _).partialX _), mFourierCoeff_partialX (hu _), mul_sub, mul_assoc]

theorem sliceCoeff_vectorPotential (hu : SmoothSlice u) (k : Axis → ℤ) :
    sliceCoeff (vectorPotential u) k =
      (2 * (π : ℂ) * Complex.I / frequencySquare k) •
        crossProduct (fun i => (k i : ℂ)) (sliceCoeff u k) := by
  rw [vectorPotential, ← neg_one_smul ℝ, sliceCoeff_smul, sliceCoeff_curlX (smooth_poissonSlice hu),
    sliceCoeff_poissonSlice hu, map_smul, smul_smul, smul_smul]
  congr 1
  rw [poissonSymbol, inv_neg, Complex.ofReal_neg, Complex.ofReal_one, div_eq_mul_inv]
  ring

private theorem cross_norm_sq (a b : Axis → ℂ) :
    (∑ i, ‖crossProduct a b i‖ ^ 2) + ‖(conj ∘ a) ⬝ᵥ b‖ ^ 2 =
      (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2 := by
  have h (v : Axis → ℂ) :
      ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = v ⬝ᵥ (conj ∘ v) := by
    simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, dotProduct,
      Function.comp_apply]
  have hc : conj ∘ (crossProduct a b) = crossProduct (conj ∘ a) (conj ∘ b) := by
    funext i
    simp only [Function.comp_apply, cross_apply_cyclic, map_sub, map_mul]
  have hd : conj ((conj ∘ a) ⬝ᵥ b) = a ⬝ᵥ (conj ∘ b) := by
    rw [RingHom.map_dotProduct]
    simp only [Function.comp_def, starRingEnd_self_apply]
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_add, Complex.ofReal_mul, h, h, h, hc, cross_dot_cross, Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self, hd, dotProduct_comm (conj ∘ a), sub_add_cancel]

@[expose] def modeEnergy (u : Slice) (k : Axis → ℤ) : ℝ := ∑ i, ‖sliceCoeff u k i‖ ^ 2

theorem modeEnergy_nonneg (u : Slice) (k : Axis → ℤ) : 0 ≤ modeEnergy u k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Mode-by-mode Pythagoras identity relating curl energy, divergence energy, and gradient energy. -/
private theorem modeEnergy_curlX_add_divergenceX (hu : SmoothSlice u) (k : Axis → ℤ) :
    modeEnergy (curlX u) k +
      ‖mFourierCoeff (fun x => (divergenceX u x : ℂ)) k‖ ^ 2 =
        frequencySquare k * modeEnergy u k := by
  let K : Axis → ℂ := fun i => (k i : ℂ)
  have hk : conj ∘ K = K := by funext i; simp [K]
  have hn : (∑ i, ‖K i‖ ^ 2) = ∑ i, (k i : ℝ) ^ 2 := by
    simp only [K, Complex.norm_intCast, sq_abs]
  have hc : ‖2 * (π : ℂ) * Complex.I‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one]
  have hd : mFourierCoeff (fun x => (divergenceX u x : ℂ)) k =
      (2 * (π : ℂ) * Complex.I) * (K ⬝ᵥ sliceCoeff u k) := mFourierCoeff_divergence hu k
  have h := cross_norm_sq K (sliceCoeff u k)
  rw [hk, hn] at h
  unfold modeEnergy
  rw [sliceCoeff_curlX hu, hd, frequencySquare_eq]
  simp only [Pi.smul_apply, norm_smul, hc, norm_mul, mul_pow]
  rw [← Finset.mul_sum, ← mul_add, mul_assoc (2 ^ 2 * π ^ 2)]
  exact congrArg ((2 ^ 2 * π ^ 2) * ·) h

private theorem modeEnergy_curlX_of_div_zero (hu : SmoothSlice u) (hd : divergenceX u = 0)
    (k : Axis → ℤ) : modeEnergy (curlX u) k = frequencySquare k * modeEnergy u k := by
  simpa [hd, mFourierCoeff_eq_integral_dx] using modeEnergy_curlX_add_divergenceX hu k

private theorem modeEnergy_leray_identity (hu : SmoothSlice u) (k : Axis → ℤ) :
    frequencySquare k * modeEnergy (leray u) k +
      ‖mFourierCoeff (fun x => (divergenceX u x : ℂ)) k‖ ^ 2 =
        frequencySquare k * modeEnergy u k := by
  rw [← modeEnergy_curlX_of_div_zero (smooth_leray hu) (divergenceX_leray hu), curlX_leray hu]
  exact modeEnergy_curlX_add_divergenceX hu k

theorem modeEnergy_leray_le (hu : SmoothSlice u) (k : Axis → ℤ) :
    modeEnergy (leray u) k ≤ modeEnergy u k := by
  by_cases hk : k = 0
  · have hz : modeEnergy (leray u) 0 = 0 := by
      simp [modeEnergy, sliceCoeff, mFourierCoeff_leray hu]
    rw [hk, hz]
    exact modeEnergy_nonneg u _
  exact (mul_le_mul_iff_right₀ (frequencySquare_pos hk)).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (modeEnergy_leray_identity hu k))

private theorem vectorPotential_energy_identity (hu : SmoothSlice u) (k : Axis → ℤ) :
    frequencySquare k * modeEnergy (vectorPotential u) k = modeEnergy (leray u) k := by
  rw [← modeEnergy_curlX_of_div_zero (smooth_vectorPotential hu)
    (divergenceX_vectorPotential hu), curlX_vectorPotential hu]

theorem modeEnergy_vectorPotential (hu : SmoothSlice u) (k : Axis → ℤ) :
    modeEnergy (vectorPotential u) k = ‖poissonSymbol k‖ * modeEnergy (leray u) k := by
  by_cases hk : k = 0
  · simp [hk, modeEnergy, sliceCoeff_vectorPotential hu, frequencySquare_zero, poissonSymbol_zero]
  rw [norm_poissonSymbol, ← vectorPotential_energy_identity hu,
    inv_mul_cancel_left₀ (frequencySquare_pos hk).ne']

private theorem modeEnergy_vectorPotential_le (hu : SmoothSlice u) (k : Axis → ℤ) :
    (1 + ‖k‖) ^ 2 * modeEnergy (vectorPotential u) k ≤ (π ^ 2)⁻¹ * modeEnergy u k := by
  rw [modeEnergy_vectorPotential hu, ← mul_assoc]
  exact mul_le_mul (weighted_poissonSymbol_le k) (modeEnergy_leray_le hu k)
    (modeEnergy_nonneg _ _) (inv_nonneg.mpr (sq_nonneg _))

theorem SmoothSlice.memLp (hu : SmoothSlice u) (p : ENNReal) : MemLp u p dx :=
  hu.continuous.memLp_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem hasSum_modeEnergy (hu : MemLp u 2 dx) :
    HasSum (modeEnergy u) (∫ x, ‖u x‖ ^ 2 ∂dx) := by
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [integral_finsetSum _ (fun i _ => (memLp_component hu i).integrable_sq)]
  exact hasSum_sum (f := fun i k => ‖sliceCoeff u k i‖ ^ 2)
    (fun i _ => hasSum_sq_mFourierCoeff_real (memLp_component hu i))

private theorem modeEnergy_partialSlice (hu : SmoothSlice u) (j : Axis) (k : Axis → ℤ) :
    modeEnergy (partialSlice j u) k = (2 * π * (k j : ℝ)) ^ 2 * modeEnergy u k := by
  unfold modeEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sliceCoeff, partialSlice_apply, mFourierCoeff_partialX (hu i), norm_mul,
    Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
    mul_one, Complex.norm_intCast, mul_pow, sq_abs]

private theorem hasSum_frequencySquare_modeEnergy (hu : SmoothSlice u) :
    HasSum (fun k => frequencySquare k * modeEnergy u k)
      (∑ j, ∫ x, ‖partialSlice j u x‖ ^ 2 ∂dx) := by
  have h := hasSum_sum (s := Finset.univ) (f := fun j => modeEnergy (partialSlice j u))
    (fun j _ => hasSum_modeEnergy ((smooth_partialSlice hu j).memLp 2))
  refine h.congr_fun fun k => ?_
  simp only [frequencySquare, Finset.sum_mul, modeEnergy_partialSlice hu]

private theorem integral_curlX_sq_add_divergenceX_sq (hu : SmoothSlice u) :
    (∫ x, ‖curlX u x‖ ^ 2 ∂dx) + (∫ x, divergenceX u x ^ 2 ∂dx) =
      ∑ j, ∫ x, ‖partialSlice j u x‖ ^ 2 ∂dx := by
  have h := (hasSum_modeEnergy ((smooth_curlX hu).memLp 2)).add
    (hasSum_sq_mFourierCoeff_real ((smooth_divergenceX hu).memLp 2))
  exact h.unique ((hasSum_frequencySquare_modeEnergy hu).congr_fun
    (modeEnergy_curlX_add_divergenceX hu))

private theorem integral_partialSlice_vectorPotential_sq (hu : SmoothSlice u) :
    (∑ j, ∫ x, ‖partialSlice j (vectorPotential u) x‖ ^ 2 ∂dx) =
      ∫ x, ‖leray u x‖ ^ 2 ∂dx :=
  (hasSum_frequencySquare_modeEnergy (smooth_vectorPotential hu)).unique
    ((hasSum_modeEnergy ((smooth_leray hu).memLp 2)).congr_fun
      (vectorPotential_energy_identity hu))

private theorem integral_vectorPotential_sq_le (hu : SmoothSlice u) :
    (∫ x, ‖vectorPotential u x‖ ^ 2 ∂dx) ≤ ((2 * π) ^ 2)⁻¹ * ∫ x, ‖leray u x‖ ^ 2 ∂dx := by
  refine hasSum_le (fun k => ?_) (hasSum_modeEnergy ((smooth_vectorPotential hu).memLp 2))
    ((hasSum_modeEnergy ((smooth_leray hu).memLp 2)).mul_left _)
  rw [modeEnergy_vectorPotential hu]
  exact mul_le_mul_of_nonneg_right (norm_poissonSymbol_le k) (modeEnergy_nonneg _ _)

end CriticalNS.Fourier

end Shard_VectorPotential

section Shard_SobolevLimit

/-!
Endpoint Sobolev bounds on finite-measure spaces via strong `L¹` limits and `StrongLimit.weakPartial`.
Passing the weighted sum first avoids any dimensional loss before extracting individual terms.
-/

namespace CriticalNS

open MeasureTheory Filter Set
open scoped ENNReal Topology

section Limit
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
  {f : ℕ → X → Vec} {u : X → Vec}

private theorem strongLimit_of_cauchy [Fact (1 ≤ p)] (hf : ∀ n, MemLp (f n) p μ)
    (hc : CauchySeq fun n ↦ (hf n).toLp (f n)) : ∃ u, StrongLimit μ p f u := by
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨u,hf,Lp.memLp u,(Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf u (Lp.memLp u)).mp ?_⟩
  simpa using hu

/-- Lower semicontinuity of `eLpNorm` at any exponent `q` along a `StrongLimit` sequence, with no order relation between `p` and `q`. -/
theorem StrongLimit.eLpNorm_le_liminf (h : StrongLimit μ p f u) (hp : p ≠ 0) (q : ℝ≥0∞) :
    eLpNorm u q μ ≤ liminf (fun n ↦ eLpNorm (f n) q μ) atTop := by
  obtain ⟨σ, hσ, htop⟩ := exists_seq_tendsto_liminf
    (f := atTop) (u := fun n ↦ eLpNorm (f n) q μ)
  have ht : TendstoInMeasure μ (f ∘ σ) atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm hp (h.2.2.comp htop)
  obtain ⟨ρ,hρ,hae⟩ := ht.exists_seq_tendsto_ae
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun i ↦ f (σ (ρ i)))
    (fun i ↦ (h.1 _).aestronglyMeasurable) u h.2.1.aestronglyMeasurable hae).trans_eq
      (hσ.comp hρ.tendsto_atTop).liminf_eq

private theorem StrongLimit.eLpNorm_le (h : StrongLimit μ p f u) (hp : p ≠ 0)
    {q C : ℝ≥0∞} (hb : ∀ᶠ n in atTop, eLpNorm (f n) q μ ≤ C) : eLpNorm u q μ ≤ C :=
  (h.eLpNorm_le_liminf hp q).trans (liminf_le_of_frequently_le hb.frequently)

theorem weighted_eLpNorm_le_liminf {ι : Type*} {s : Finset ι}
    {u : ι → X → Vec} {f : ι → ℕ → X → Vec}
    (h : ∀ i ∈ s, StrongLimit μ p (f i) (u i)) (hp : p ≠ 0) (q : ℝ≥0∞) (w : ι → ℝ≥0∞) :
    (∑ i ∈ s, w i * eLpNorm (u i) q μ) ≤
      liminf (fun n ↦ ∑ i ∈ s, w i * eLpNorm (f i n) q μ) atTop := by
  let _ : MeasurableSpace s := ⊤
  let _ : MeasurableSingletonClass s := ⟨fun _ ↦ trivial⟩
  have hf := lintegral_liminf_le (μ := Measure.count) (u := atTop)
    (f := fun n (i : s) ↦ w i * eLpNorm (f i n) q μ) (fun _ ↦ measurable_of_finite _)
  simp only [lintegral_count, tsum_fintype] at hf
  simp_rw [← Finset.sum_coe_sort s]
  refine le_trans (Finset.sum_le_sum ?_) hf
  intro i _
  refine (mul_le_mul_right ((h i i.property).eLpNorm_le_liminf hp q) (w i)).trans ?_
  exact (congrArg (· * liminf (fun n ↦ eLpNorm (f i n) q μ) atTop)
    (liminf_const (f := atTop (α := ℕ)) (w i)).symm).le.trans ENNReal.le_liminf_mul

private theorem weighted_eLpNorm_le {ι : Type*} {s : Finset ι}
    {u : ι → X → Vec} {f : ι → ℕ → X → Vec} {w : ι → ℝ≥0∞} {q C : ℝ≥0∞}
    (h : ∀ i ∈ s, StrongLimit μ p (f i) (u i)) (hp : p ≠ 0)
    (hb : ∀ᶠ n in atTop, (∑ i ∈ s, w i * eLpNorm (f i n) q μ) ≤ C) :
    (∑ i ∈ s, w i * eLpNorm (u i) q μ) ≤ C :=
  (weighted_eLpNorm_le_liminf h hp q w).trans (liminf_le_of_frequently_le hb.frequently)

end Limit

section Pullback
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
  {f : ℕ → X → Vec} {u : X → Vec} {F : X → X} {a : X → ℝ}

/-- Strong `Lᵖ` convergence is preserved under pullback by a measure-preserving flow and multiplication by a damping factor `‖a‖ ≤ 1`. -/
theorem StrongLimit.damped_pullback (h : StrongLimit μ p f u)
    (hF : MeasurePreserving F μ μ) (ha : AEStronglyMeasurable a μ)
    (ha' : ∀ᵐ x ∂μ, ‖a x‖ ≤ 1) :
    StrongLimit μ p (fun n ↦ a • (f n ∘ F)) (a • (u ∘ F)) := by
  have hnorm (v : X → Vec) : ∀ᵐ x ∂μ, ‖(a • v) x‖ ≤ ‖v x‖ := by
    filter_upwards [ha'] with x hx
    change ‖a x • v x‖ ≤ ‖v x‖
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hx
  have hmem {v : X → Vec} (hv : MemLp v p μ) : MemLp (a • (v ∘ F)) p μ :=
    (hv.comp_measurePreserving hF).mono (ha.smul (hv.comp_measurePreserving hF).aestronglyMeasurable) (hnorm _)
  refine ⟨fun n ↦ hmem (h.1 n), hmem h.2.1, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2.2
    (fun _ ↦ bot_le) (fun n ↦ ?_)
  rw [← smul_sub, ← eLpNorm_comp_measurePreserving ((h.1 n).sub h.2.1).aestronglyMeasurable hF]
  exact eLpNorm_mono_ae (hmem ((h.1 n).sub h.2.1)).aestronglyMeasurable (hnorm _)

end Pullback

section Family
open Fourier

/-- Difference estimate on smooth approximations yielding `L¹` convergence for any fixed collection
of spatial partial derivatives, with constant `A` independent of `n`. -/
private theorem strongLimit_of_difference {ι : Type*} {s : Finset ι}
    {u : ι → Slice} {f : ι → ℕ → Slice} {w : ι → ℝ≥0∞} {A : ℝ≥0∞}
    {g : ℕ → Slice} (hf : ∀ i ∈ s, StrongLimit dx 1 (f i) (u i))
    (hw : ∀ i ∈ s, w i ≠ ∞) (hA : A ≠ ∞)
    (hg : ∀ n, MemLp (g n) 1 dx)
    (hbound : ∀ m n, eLpNorm (g m - g n) 1 dx ≤
      A * ∑ i ∈ s, w i * eLpNorm (f i m - f i n) 1 dx) :
    ∃ v, StrongLimit dx 1 g v := by
  have hz : Tendsto (fun n ↦ A * ∑ i ∈ s, w i * eLpNorm (f i n - u i) 1 dx)
      atTop (𝓝 0) := by
    have hc := tendsto_finsetSum s (f := fun i n ↦ w i * eLpNorm (f i n - u i) 1 dx)
      (a := fun i ↦ w i * 0) (fun i hi ↦ ENNReal.Tendsto.const_mul (hf i hi).2.2 (.inr (hw i hi)))
    simpa using ENNReal.Tendsto.const_mul (a := A) hc (.inr hA)
  refine strongLimit_of_cauchy hg (EMetric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  have hsum : Tendsto (fun n ↦ A * (∑ i ∈ s, w i * eLpNorm (f i n - u i) 1 dx)
      + A * (∑ i ∈ s, w i * eLpNorm (f i n - u i) 1 dx)) atTop (𝓝 0) := by
    simpa using hz.add hz
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hsum.eventually (gt_mem_nhds hε))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [Lp.edist_toLp_toLp]
  apply lt_of_le_of_lt (hbound m n)
  have hle (i : ι) : eLpNorm (f i m - f i n) 1 dx ≤
      eLpNorm (f i m - u i) 1 dx + eLpNorm (f i n - u i) 1 dx := by
    simpa only [sub_sub_sub_cancel_right] using
      (eLpNorm_sub_le (μ := dx) (f := f i m - u i) (g := f i n - u i) le_rfl)
  apply lt_of_le_of_lt (mul_le_mul_right (Finset.sum_le_sum
    (fun i (_ : i ∈ s) ↦ mul_le_mul_right (hle i) (w i))) A)
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
  have ht : ∀ a b : ℝ≥0∞, a + a < ε → b + b < ε → a + b < ε := by
    intro a b ha hb
    rcases le_total a b with h|h
    · exact (add_le_add_left h b).trans_lt hb
    · exact (add_le_add_right h a).trans_lt ha
  exact ht _ _ (hN m hm) (hN n hn)

end Family

section Sobolev
open Fourier

/-- Limit step for Lemma 3.1. Here `s` is a finite family of derivative index lists (typically with
weights `w l = d ^ l.length`), smooth approximations need only converge in `L¹`, the zeroth-order
limit is identified via the damped flow formula, and the weighted bound `C` transfers at `p = 1` and `p = ∞`. -/
theorem exists_weak_partials_of_smooth_estimate
    {s : Finset (List Axis)} {w : List Axis → ℝ≥0∞} {p A C : ℝ≥0∞}
    {f : List Axis → ℕ → Slice} {u : List Axis → Slice} {Y : ℕ → Slice} {v : Slice}
    (hs : [] ∈ s) (hw : ∀ l ∈ s, w l ≠ 0 ∧ w l ≠ ∞) (hA : A ≠ ∞) (hC : C ≠ ∞)
    (hf : ∀ l ∈ s, StrongLimit dx 1 (f l) (u l))
    (hY : ∀ n, SmoothSlice (Y n)) (hv : StrongLimit dx 1 Y v)
    (hdiff : ∀ m n, (∑ l ∈ s, w l *
      eLpNorm (partialsSlice l (Y m) - partialsSlice l (Y n)) 1 dx) ≤
      A * ∑ l ∈ s, w l * eLpNorm (f l m - f l n) 1 dx)
    (hb : ∀ᶠ n in atTop, (∑ l ∈ s, w l * eLpNorm (partialsSlice l (Y n)) p dx) ≤ C) :
    ∃ g : List Axis → Slice, g [] = v ∧
      (∀ l ∈ s, StrongLimit dx 1 (fun n ↦ partialsSlice l (Y n)) (g l)) ∧
      (∀ l ∈ s, MemLp (g l) p dx) ∧
      (∀ l ∈ s, ∀ j, j :: l ∈ s → WeakPartial j (g l) (g (j :: l))) ∧
      (∑ l ∈ s, w l * eLpNorm (g l) p dx) ≤ C := by
  have hlim (l : List Axis) (hl : l ∈ s) :
      ∃ z, (l = [] → z = v) ∧ StrongLimit dx 1 (fun n ↦ partialsSlice l (Y n)) z := by
    by_cases he : l = []
    · subst l
      exact ⟨v,fun _ ↦ rfl,hv⟩
    have hcoef : (w l)⁻¹ * A ≠ ∞ := ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (hw l hl).1) hA
    have hm (n : ℕ) : MemLp (partialsSlice l (Y n)) 1 dx :=
      memLp_one_iff_integrable.mpr (smooth_partialsSlice (hY n) l).integrable
    suffices ∃ z, StrongLimit dx 1 (fun n ↦ partialsSlice l (Y n)) z by
      obtain ⟨z,hz⟩ := this
      exact ⟨z,fun hl ↦ (he hl).elim,hz⟩
    apply strongLimit_of_difference hf (fun i hi ↦ (hw i hi).2) hcoef hm
    intro m n
    have h := mul_le_mul_right
      ((Finset.single_le_sum (fun _ _ ↦ bot_le) hl).trans (hdiff m n)) (w l)⁻¹
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel (hw l hl).1 (hw l hl).2, one_mul]
      using h
  choose! g hnil hg using hlim
  have hsum := weighted_eLpNorm_le hg one_ne_zero hb
  refine ⟨g, hnil [] hs rfl, hg, ?_, ?_, hsum⟩
  · intro l hl
    have hle : w l * eLpNorm (g l) p dx < ∞ :=
      ((Finset.single_le_sum (fun _ _ ↦ bot_le) hl).trans hsum).trans_lt
        (lt_top_iff_ne_top.mpr hC)
    by_contra hn
    have he := not_lt.mp hn
    change ∞ ≤ eLpNorm (g l) p dx at he
    rw [top_unique he, ENNReal.mul_top (hw l hl).1] at hle
    exact lt_irrefl _ hle
  · intro l hl j hj
    exact (hg l hl).weakPartial (hg (j :: l) hj) le_rfl j
      (fun n ↦ weakPartial_partialsSlice (hY n) j l)

end Sobolev

end CriticalNS

end Shard_SobolevLimit
