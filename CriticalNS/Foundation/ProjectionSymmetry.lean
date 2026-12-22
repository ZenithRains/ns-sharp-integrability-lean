module

public import CriticalNS.Foundation.Projection
public import CriticalNS.Foundation.Rotations
public import CriticalNS.Foundation.CoreGeometry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-!
零均值 Leray 投影与空间平移、偏导及第 5.1 节的保向带符号置换群作用。
-/

@[expose] public section
noncomputable section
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

theorem solvePoisson_translate (hf : SmoothScalar f) (a : Torus) :
    solvePoisson (fun x => f (x + a)) = fun x => solvePoisson f (x + a) := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  symm
  refine solvePoisson_unique (smooth_translate hf a) (smooth_translate (smooth_solvePoisson hf) a)
    ?_ ?_
  · rw [integral_add_right_eq_self, integral_solvePoisson hf]
  · rw [laplacianX_translate, laplacianX_solvePoisson hf, integral_add_right_eq_self]

theorem gradientX_translate (f : Torus → ℝ) (a : Torus) :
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

/-- 对速度切片逐分量应用第 j 个空间偏导。 -/
def partialSlice (j : Axis) (u : Slice) : Slice :=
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

theorem integral_norm_sq_partialSlice_leray_le (hu : SmoothSlice u) (j : Axis) :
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

def laplacianSlice (u : Slice) : Slice := ∑ j, partialSlice j (partialSlice j u)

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

theorem act_inv_single (g : Gamma) (i : Axis) (t : ℝ) :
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

theorem laplacianX_act_inv (hf : SmoothScalar f) (g : Gamma) :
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

theorem divergenceX_push (hu : SmoothSlice u) (g : Gamma) :
    divergenceX (push g u) = fun x => divergenceX u (act g⁻¹ x) := by
  funext x
  unfold divergenceX
  rw [← Equiv.sum_comp g.perm (fun i => partialX i (fun y => u y i) (act g⁻¹ x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [push, rotate_apply]
  exact congrFun (partialX_signed_act_inv (hu (g.perm i)) g i) x

theorem solvePoisson_act_inv (hf : SmoothScalar f) (g : Gamma) :
    solvePoisson (fun x => f (act g⁻¹ x)) = fun x => solvePoisson f (act g⁻¹ x) := by
  symm
  refine solvePoisson_unique (smooth_act hf g⁻¹) (smooth_act (smooth_solvePoisson hf) g⁻¹)
    ?_ ?_
  · rw [integral_act, integral_solvePoisson hf]
  · rw [laplacianX_act_inv (smooth_solvePoisson hf), laplacianX_solvePoisson hf, integral_act]

theorem integral_push (u : Slice) (g : Gamma) :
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

theorem partialX_at_act (hf : SmoothScalar f) (g : Gamma) (i : Axis) (x : Torus) :
    partialX i f (act g x) =
      ((g.ε i : ℤ) : ℝ) * partialX (g.perm i) (fun y => f (act g y)) x := by
  have h := congrFun (partialX_act_inv (smooth_act hf g) g i) (act g x)
  simpa only [act_act_inv, act_inv_act] using h

/-- 先将测试函数拉回再换元。速度本身无须光滑。 -/
theorem integral_push_mul_partialX (u : Slice) (hf : SmoothScalar f)
    (g : Gamma) (i j : Axis) :
    (∫ y, push g u y j * partialX i f y ∂dx) =
      (((g.ε j : ℤ) : ℝ) * ((g.ε i : ℤ) : ℝ)) *
        ∫ x, u x (g.perm j) * partialX (g.perm i) (fun z => f (act g z)) x ∂dx := by
  rw [← integral_act g (fun y => push g u y j * partialX i f y), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [push, rotate_apply, act_inv_act, partialX_at_act hf g]
  ring

theorem mem_curlSupport_push_iff (u : Slice) (g : Gamma) (x : Torus) :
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

theorem curlSupport_push (u : Slice) (g : Gamma) :
    curlSupport (push g u) = act g '' curlSupport u := by
  ext y
  obtain ⟨x, rfl⟩ := (actEquiv (A := UnitAddCircle) g).surjective y
  exact (mem_curlSupport_push_iff u g x).trans (actEquiv g).injective.mem_set_image.symm

theorem curlSupport_equivariant (hu : Equivariant u) (g : Gamma) :
    act g '' curlSupport u = curlSupport u := by
  rw [← curlSupport_push, (equivariant_iff_push u).mp hu g]

theorem curlSupport_leray_push (hu : SmoothSlice u) (g : Gamma) :
    curlSupport (leray (push g u)) = act g '' curlSupport u := by
  rw [curlSupport_leray (smooth_push hu g), curlSupport_push]

theorem integral_translate_mul_partialX (u : Slice) (f : Torus → ℝ)
    (a : Torus) (i j : Axis) :
    (∫ y, u (y + a) j * partialX i f y ∂dx) =
      ∫ x, u x j * partialX i (fun z => f (z + -a)) x ∂dx := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  rw [partialX_translate, ← integral_add_right_eq_self
    (fun x => u x j * partialX i f (x + -a)) a]
  simp only [add_neg_cancel_right]

theorem mem_curlSupport_translate_iff (u : Slice) (a x : Torus) :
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

theorem curlSupport_translate (u : Slice) (a : Torus) :
    curlSupport (fun y => u (y + a)) = (fun x => x + a) ⁻¹' curlSupport u :=
  Set.ext fun x => mem_curlSupport_translate_iff u a x

theorem curlOff_leray_iff (hu : SmoothSlice u) (K : Set Torus) :
    CurlOff K (leray u) ↔ CurlOff K u := by
  unfold CurlOff
  refine forall_congr' fun ψ => forall_congr' fun hψ => forall_congr' fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun j => curlPair_leray_iff hu hψ i j

/-- 输入在原点附近，按目标中心平移。结论直接用于 StrongLimit.localized。 -/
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

theorem curlOff_leray_average_centered (hu : SmoothSlice u) {r : ℝ}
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

/-- 径向乘子与旋转交换。显式要求加权后的系数可和，同时给出旋转后级数的收敛。 -/
theorem hasSum_radial_multiplier_act (g : Gamma) (F : Torus → ℂ) (m : ℝ → ℂ)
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
