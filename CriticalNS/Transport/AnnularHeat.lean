module

public import CriticalNS.Transport.DampedJets
public import CriticalNS.Transport.HillAveraging
public import CriticalNS.Transport.PulseInteraction
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Annular Heat Kernels, Projected Heat Evolution, and Viscoelastic Heat Stress

Monograph chapter `CriticalNS.Transport.AnnularHeat` consolidating 6 topological layer sections.
-/

public section
noncomputable section

section Shard_HeatProjection

/-!
The vector potential and Leray projection on finite frequency bands commute with
space-time differentiation. All time derivatives hold over the real variable and
thus apply directly at time zero and to signed time increments.
-/

namespace CriticalNS.Fourier
open MeasureTheory
open scoped RealInnerProductSpace Matrix

variable {m : (Axis → ℤ) → ℂ} {μ : Measure Torus} {u : Slice}

private theorem iteratedDeriv_smul_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → ℝ → E) (h : ∀ i t, HasDerivAt (F i) (F (i+1) t) t) (a : ℝ) (i : ℕ) :
    iteratedDeriv i (fun t => a • F 0 t) = fun t => a • F i t := by
  induction i with
  | zero => rw [iteratedDeriv_zero]
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => ((h i t).const_smul a).deriv

theorem partialsSlice_smul (hu : SmoothSlice u) (a : ℝ) (js : List Axis) :
    partialsSlice js (a • u) = a • partialsSlice js u := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [partialsSlice_cons, ih, partialSlice_smul (smooth_partialsSlice hu js), partialsSlice_cons]

theorem partialsSlice_leray (hu : SmoothSlice u) (js : List Axis) :
    partialsSlice js (leray u) = leray (partialsSlice js u) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [partialsSlice_cons, ih, ← leray_partialSlice (smooth_partialsSlice hu js), partialsSlice_cons]

theorem partialsSlice_potential (hu : SmoothSlice u) (js : List Axis) :
    partialsSlice js (vectorPotential u) = vectorPotential (partialsSlice js u) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [partialsSlice_cons, ih, ← vectorPotential_partialSlice (smooth_partialsSlice hu js),
      partialsSlice_cons]

private theorem heatSymbol_deriv (r τ : ℝ) (j : Axis) (m : (Axis → ℤ) → ℂ) :
    heatSymbol r τ (derivSymbol j m) = derivSymbol j (heatSymbol r τ m) :=
  heatSymbol_derivs r τ [j] m

private theorem timeSymbol_deriv (r b : ℝ) (i : ℕ) (j : Axis) (m : (Axis → ℤ) → ℂ) :
    timeSymbol r b i (derivSymbol j m) = derivSymbol j (timeSymbol r b i m) :=
  timeSymbol_derivs r b i [j] m

theorem derivsSymbol_zero_at {k : Axis → ℤ} (hk : m k = 0) (js : List Axis) :
    derivsSymbol js m k = 0 := by
  induction js with
  | nil => exact hk
  | cons j _ ih => rw [derivsSymbol, derivSymbol, ih, mul_zero]

private theorem heat_time_zero_at {k : Axis → ℤ} (hk : m k = 0) (r b t : ℝ) (i : ℕ) :
    heatSymbol r (b*t) (timeSymbol r b i m) k = 0 := by
  rw [heatSymbol, timeSymbol, hk, smul_zero, smul_zero]

private theorem mixedHeatSymbol_zero_at {k : Axis → ℤ} (hk : m k = 0)
    (r b t : ℝ) (i : ℕ) (js : List Axis) :
    mixedHeatSymbol r b t i js m k = 0 :=
  derivsSymbol_zero_at (heat_time_zero_at hk r b t i) js

private theorem FiniteSymbol.hasDerivAt_heat_potential (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b t : ℝ) (i : ℕ) (x : Torus) :
    HasDerivAt (fun s => vectorPotential (vectorDensity
      (heatSymbol r (b*s) (timeSymbol r b i m)) μ u) x)
      (vectorPotential (vectorDensity (heatSymbol r (b*t) (timeSymbol r b (i+1) m)) μ u) x) t := by
  apply hasDerivAt_vec
  intro j
  simp_rw [((hm.time _ _ _).heat _ _).potential_density_apply hu,
    ← heatSymbol_green, ← timeSymbol_green, ← heatSymbol_deriv, ← timeSymbol_deriv]
  exact ((hm.green.deriv (j+1)).hasDerivAt_scalarDensity (integrable_coord hu (j+2)) r b t i x).sub
    ((hm.green.deriv (j+2)).hasDerivAt_scalarDensity (integrable_coord hu (j+1)) r b t i x)

private theorem FiniteSymbol.hasDerivAt_heat_leray (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hu : Integrable u μ) (r b t : ℝ) (i : ℕ) (x : Torus) :
    HasDerivAt (fun s => leray (vectorDensity
      (heatSymbol r (b*s) (timeSymbol r b i m)) μ u) x)
      (leray (vectorDensity (heatSymbol r (b*t) (timeSymbol r b (i+1) m)) μ u) x) t := by
  apply hasDerivAt_vec
  intro j
  simp_rw [((hm.time _ _ _).heat _ _).leray_density_apply (heat_time_zero_at hz _ _ _ _) hu,
    ← heatSymbol_green, ← timeSymbol_green, ← heatSymbol_deriv, ← timeSymbol_deriv]
  refine (hm.hasDerivAt_scalarDensity (integrable_coord hu j) r b t i x).add
    (HasDerivAt.fun_sum fun l _ => ?_)
  exact ((hm.green.deriv l).deriv j).hasDerivAt_scalarDensity (integrable_coord hu l) r b t i x

private theorem FiniteSymbol.iterated_heat_potential (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b a : ℝ) (i : ℕ) (x : Torus) :
    iteratedDeriv i (fun s => a • vectorPotential (vectorDensity (heatSymbol r (b*s) m) μ u) x) =
      fun t => a • vectorPotential (vectorDensity (heatSymbol r (b*t) (timeSymbol r b i m)) μ u) x := by
  have h := iteratedDeriv_smul_family
    (fun n s => vectorPotential (vectorDensity (heatSymbol r (b*s) (timeSymbol r b n m)) μ u) x)
    (fun n t => hm.hasDerivAt_heat_potential hu r b t n x) a i
  rw [timeSymbol_zero] at h
  exact h

private theorem FiniteSymbol.iterated_heat_leray (hm : FiniteSymbol m) (hz : m 0 = 0) (hu : Integrable u μ)
    (r b a : ℝ) (i : ℕ) (x : Torus) :
    iteratedDeriv i (fun s => a • leray (vectorDensity (heatSymbol r (b*s) m) μ u) x) =
      fun t => a • leray (vectorDensity (heatSymbol r (b*t) (timeSymbol r b i m)) μ u) x := by
  have h := iteratedDeriv_smul_family
    (fun n s => leray (vectorDensity (heatSymbol r (b*s) (timeSymbol r b n m)) μ u) x)
    (fun n t => hm.hasDerivAt_heat_leray hz hu r b t n x) a i
  rw [timeSymbol_zero] at h
  exact h

private theorem FiniteSymbol.mixed_smul_potential (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b a : ℝ) (i : ℕ) (js : List Axis) (x : Torus) (t : ℝ) :
    iteratedDeriv i (fun s =>
      partialsSlice js (a • vectorPotential (vectorDensity (heatSymbol r (b*s) m) μ u)) x) t =
      a • vectorPotential (vectorDensity (mixedHeatSymbol r b t i js m) μ u) x := by
  simp_rw [partialsSlice_smul (smooth_vectorPotential ((hm.heat _ _).smooth_vectorDensity hu)),
    partialsSlice_potential ((hm.heat _ _).smooth_vectorDensity hu),
    (hm.heat _ _).partials_vectorDensity hu, Pi.smul_apply, ← heatSymbol_derivs,
    (hm.derivs _).iterated_heat_potential hu, timeSymbol_derivs, heatSymbol_derivs]
  rfl

private theorem FiniteSymbol.mixed_smul_leray (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hu : Integrable u μ) (r b a : ℝ) (i : ℕ) (js : List Axis) (x : Torus) (t : ℝ) :
    iteratedDeriv i (fun s =>
      partialsSlice js (a • leray (vectorDensity (heatSymbol r (b*s) m) μ u)) x) t =
      a • leray (vectorDensity (mixedHeatSymbol r b t i js m) μ u) x := by
  simp_rw [partialsSlice_smul (smooth_leray ((hm.heat _ _).smooth_vectorDensity hu)),
    partialsSlice_leray ((hm.heat _ _).smooth_vectorDensity hu),
    (hm.heat _ _).partials_vectorDensity hu, Pi.smul_apply, ← heatSymbol_derivs,
    (hm.derivs _).iterated_heat_leray (derivsSymbol_zero_at hz _) hu, timeSymbol_derivs,
    heatSymbol_derivs]
  rfl

private theorem FiniteSymbol.mixed_smul_density (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b a : ℝ) (i : ℕ) (js : List Axis) (x : Torus) (t : ℝ) :
    iteratedDeriv i (fun s =>
      partialsSlice js (a • vectorDensity (heatSymbol r (b*s) m) μ u) x) t =
      a • vectorDensity (mixedHeatSymbol r b t i js m) μ u x := by
  have h := iteratedDeriv_smul_family
    (fun n s => vectorDensity (heatSymbol r (b*s) (timeSymbol r b n (derivsSymbol js m))) μ u x)
    (fun n t => (hm.derivs js).hasDerivAt_vectorDensity hu r b t n x) a i
  rw [timeSymbol_zero] at h
  simp_rw [partialsSlice_smul ((hm.heat _ _).smooth_vectorDensity hu),
    (hm.heat _ _).partials_vectorDensity hu, Pi.smul_apply, ← heatSymbol_derivs, h,
    timeSymbol_derivs, heatSymbol_derivs]
  rfl

private theorem derivsSymbol_green (js : List Axis) (m : (Axis → ℤ) → ℂ) :
    derivsSymbol js (greenSymbol m) = greenSymbol (derivsSymbol js m) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [derivsSymbol, ih, derivsSymbol]
    funext k
    rw [derivSymbol, greenSymbol, greenSymbol, derivSymbol, mul_div_assoc]

private theorem mixedHeatSymbol_green (r b t : ℝ) (i : ℕ) (js : List Axis) (m : (Axis → ℤ) → ℂ) :
    mixedHeatSymbol r b t i js (greenSymbol m) = greenSymbol (mixedHeatSymbol r b t i js m) := by
  rw [mixedHeatSymbol, mixedHeatSymbol, timeSymbol_green, heatSymbol_green, derivsSymbol_green]

private theorem FiniteSymbol.mixed_potential_apply (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b t : ℝ) (i : ℕ) (js : List Axis) (x : Torus) (j : Axis) :
    vectorPotential (vectorDensity (mixedHeatSymbol r b t i js m) μ u) x j =
      vectorDensity (mixedHeatSymbol r b t i ((j+1) :: js) (greenSymbol m)) μ u x (j+2) -
      vectorDensity (mixedHeatSymbol r b t i ((j+2) :: js) (greenSymbol m)) μ u x (j+1) := by
  rw [(hm.mixed _ _ _ _ _).potential_density_apply hu,
    (hm.green.mixed _ _ _ _ _).vectorDensity_apply hu,
    (hm.green.mixed _ _ _ _ _).vectorDensity_apply hu]
  rw [← mixedHeatSymbol_green]
  rfl

private theorem FiniteSymbol.mixed_leray_apply (hm : FiniteSymbol m) (hz : m 0 = 0) (hu : Integrable u μ)
    (r b t : ℝ) (i : ℕ) (js : List Axis) (x : Torus) (j : Axis) :
    leray (vectorDensity (mixedHeatSymbol r b t i js m) μ u) x j =
      vectorDensity (mixedHeatSymbol r b t i js m) μ u x j +
      ∑ l, vectorDensity (mixedHeatSymbol r b t i (j :: l :: js) (greenSymbol m)) μ u x l := by
  have h := hm.mixed r b t i js
  rw [h.leray_density_apply (mixedHeatSymbol_zero_at hz _ _ _ _ _) hu, h.vectorDensity_apply hu]
  simp_rw [(hm.green.mixed _ _ _ _ _).vectorDensity_apply hu, ← mixedHeatSymbol_green]
  rfl

private theorem norm_crossVec_sq (x y : Vec) :
    ‖crossVec x y‖^2 + ⟪x, y⟫^2 = ‖x‖^2 * ‖y‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, Hill.inner_sum]
  change crossProduct x.ofLp y.ofLp ⬝ᵥ crossProduct x.ofLp y.ofLp +
    (x.ofLp ⬝ᵥ y.ofLp)^2 = x.ofLp ⬝ᵥ x.ofLp * (y.ofLp ⬝ᵥ y.ofLp)
  rw [cross_dot_cross, dotProduct_comm y.ofLp x.ofLp, sq, sub_add_cancel]

theorem norm_crossVec_le (x y : Vec) : ‖crossVec x y‖ ≤ ‖x‖ * ‖y‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_pow, ← norm_crossVec_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem norm_curlX_le (u : Slice) (x : Torus) :
    ‖curlX u x‖ ≤ ∑ j, ‖partialSlice j u x‖ := by
  rw [curlX_eq_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simpa using norm_crossVec_le (EuclideanSpace.single j (1 : ℝ)) (partialSlice j u x)

theorem norm_vec_le_sum (v : Vec) : ‖v‖ ≤ ∑ j, ‖v j‖ := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)

private theorem FiniteSymbol.norm_mixed_potential (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b t : ℝ) (i : ℕ) (js : List Axis) (x : Torus) :
    ‖vectorPotential (vectorDensity (mixedHeatSymbol r b t i js m) μ u) x‖ ≤
      ∑ j, ‖vectorDensity (mixedHeatSymbol r b t i (j :: js) (greenSymbol m)) μ u x‖ := by
  rw [(hm.mixed _ _ _ _ _).potential_density hu, ← mixedHeatSymbol_green]
  refine (norm_curlX_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  have he := (hm.green.mixed r b t i js).partials_vectorDensity hu [j]
  exact congrArg (fun v : Slice => ‖v x‖) he

private theorem FiniteSymbol.norm_mixed_leray (hm : FiniteSymbol m) (hz : m 0 = 0) (hu : Integrable u μ)
    (r b t : ℝ) (i : ℕ) (js : List Axis) (x : Torus) :
    ‖leray (vectorDensity (mixedHeatSymbol r b t i js m) μ u) x‖ ≤
      ‖vectorDensity (mixedHeatSymbol r b t i js m) μ u x‖ +
      ∑ j, ∑ l, ‖vectorDensity (mixedHeatSymbol r b t i (j :: l :: js) (greenSymbol m)) μ u x‖ := by
  let v := vectorDensity (mixedHeatSymbol r b t i js m) μ u
  have h := norm_le_norm_add_norm_sub (v x) (leray v x)
  rw [norm_sub_rev] at h
  refine h.trans (add_le_add le_rfl
    ((norm_vec_le_sum _).trans (Finset.sum_le_sum fun j _ => ?_)))
  rw [PiLp.sub_apply, hm.mixed_leray_apply hz hu, add_sub_cancel_left]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => PiLp.norm_apply_le _ _)

end CriticalNS.Fourier

end Shard_HeatProjection

section Shard_ProjectionKernel

/-!
Nonnegative kernel upper bounds for the projection and vector potential.
Pointwise convolution estimates for arbitrary integrable densities yield both the
L¹ and L∞ endpoints and transfer to test fields. The row-wise Leray estimate
requires only that the symbol vanish at zero frequency.
-/

namespace CriticalNS.Fourier
open MeasureTheory

variable {m : (Axis → ℤ) → ℂ} {μ : Measure Torus} {u v : Slice} {K : Torus → ℝ}

@[expose] def potentialMajorant (m : (Axis → ℤ) → ℂ) (x : Torus) : ℝ :=
  ∑ j, |kernel (derivSymbol j (greenSymbol m)) x|

@[expose] def lerayMajorant (m : (Axis → ℤ) → ℂ) (x : Torus) : ℝ :=
  |kernel m x| + ∑ j, ∑ l, |kernel (derivSymbol j (derivSymbol l (greenSymbol m))) x|

private theorem potentialMajorant_nonneg (m : (Axis → ℤ) → ℂ) (x : Torus) : 0 ≤ potentialMajorant m x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem lerayMajorant_nonneg (m : (Axis → ℤ) → ℂ) (x : Torus) : 0 ≤ lerayMajorant m x :=
  add_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem FiniteSymbol.continuous_potentialMajorant (hm : FiniteSymbol m) :
    Continuous (potentialMajorant m) :=
  continuous_finsetSum _ fun j _ => (hm.green.deriv j).smooth_kernel.continuous.abs

private theorem FiniteSymbol.continuous_lerayMajorant (hm : FiniteSymbol m) :
    Continuous (lerayMajorant m) :=
  hm.smooth_kernel.continuous.abs.add (continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun l _ => ((hm.green.deriv l).deriv j).smooth_kernel.continuous.abs)

private theorem FiniteSymbol.integrable_abs_smul (hm : FiniteSymbol m) (hu : Integrable u μ) (x : Torus) :
    Integrable (fun y => |kernel m (x-y)| * ‖u y‖) μ := by
  simpa only [norm_smul, Real.norm_eq_abs] using
    (integrable_smul_convolution hm.smooth_kernel.continuous hu x).norm

private theorem norm_vectorDensity_le (m : (Axis → ℤ) → ℂ) (μ : Measure Torus) (u : Slice) (x : Torus) :
    ‖vectorDensity m μ u x‖ ≤ ∫ y, |kernel m (x-y)| * ‖u y‖ ∂μ := by
  simpa only [norm_smul, Real.norm_eq_abs, vectorDensity] using
    norm_integral_le_integral_norm (μ := μ) fun y => kernel m (x-y) • u y

private theorem FiniteSymbol.potential_majorized (hm : FiniteSymbol m) (hu : Integrable u μ) (x : Torus) :
    ‖vectorPotential (vectorDensity m μ u) x‖ ≤ ∫ y, potentialMajorant m (x-y) * ‖u y‖ ∂μ := by
  have h := hm.norm_mixed_potential hu 0 0 0 0 [] x
  simp only [mixedHeatSymbol, derivsSymbol, timeSymbol_zero, zero_mul, heatSymbol_zero] at h
  simp_rw [potentialMajorant, Finset.sum_mul]
  rw [integral_finsetSum _ (fun j _ => (hm.green.deriv j).integrable_abs_smul hu x)]
  exact h.trans (Finset.sum_le_sum fun j _ => norm_vectorDensity_le _ _ _ _)

private theorem FiniteSymbol.leray_majorized (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hu : Integrable u μ) (x : Torus) :
    ‖leray (vectorDensity m μ u) x‖ ≤ ∫ y, lerayMajorant m (x-y) * ‖u y‖ ∂μ := by
  have h := hm.norm_mixed_leray hz hu 0 0 0 0 [] x
  simp only [mixedHeatSymbol, derivsSymbol, timeSymbol_zero, zero_mul, heatSymbol_zero] at h
  simp_rw [lerayMajorant, add_mul, Finset.sum_mul]
  have hi (j l : Axis) := ((hm.green.deriv l).deriv j).integrable_abs_smul hu x
  have hs (j) := integrable_finsetSum (Finset.univ : Finset Axis) fun l _ => hi j l
  rw [integral_add (hm.integrable_abs_smul hu x) (integrable_finsetSum _ fun j _ => hs j),
    integral_finsetSum _ (fun j _ => hs j)]
  refine h.trans (add_le_add (norm_vectorDensity_le _ _ _ _) (Finset.sum_le_sum fun j _ => ?_))
  rw [integral_finsetSum _ (fun l _ => hi j l)]
  exact Finset.sum_le_sum fun l _ => norm_vectorDensity_le _ _ _ _

private theorem integral_norm_majorized [SFinite μ] (hK : Continuous K) (hp : ∀ x, 0 ≤ K x)
    (hu : Integrable u μ) (hv : ∀ x, ‖v x‖ ≤ ∫ y, K (x-y) * ‖u y‖ ∂μ) :
    (∫ x, ‖v x‖ ∂dx) ≤ (∫ z, K z ∂dx) * ∫ y, ‖u y‖ ∂μ := by
  have hi := (integrable_smul_prod hK hu).norm.integral_prod_left
  have he := integral_norm_smul_prod hK hu
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp _)] at hi he
  rw [← he]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi (ae_of_all _ hv)

private theorem norm_majorized_of_bound (hK : Continuous K) (hp : ∀ x, 0 ≤ K x)
    (hv : ∀ x, ‖v x‖ ≤ ∫ y, K (x-y) * ‖u y‖ ∂dx)
    {C : ℝ} (hb : ∀ᵐ y ∂dx, ‖u y‖ ≤ C) (x : Torus) :
    ‖v x‖ ≤ (∫ z, K z ∂dx) * C := by
  have hb' : ∀ᵐ y ∂dx, ‖‖u y‖‖ ≤ C := by simpa only [norm_norm] using hb
  have h := norm_convolution_le hK hb' x
  simp only [abs_of_nonneg (hp _), smul_eq_mul, Real.norm_eq_abs] at h
  exact (hv x).trans ((le_abs_self _).trans h)

private theorem norm_majorized_of_kernel (hu : Integrable u μ)
    (hv : ∀ x, ‖v x‖ ≤ ∫ y, K (x-y) * ‖u y‖ ∂μ)
    (hK : Continuous K) {C : ℝ} (hb : ∀ z, K z ≤ C) (x : Torus) :
    ‖v x‖ ≤ C * ∫ y, ‖u y‖ ∂μ := by
  rw [← integral_const_mul]
  exact (hv x).trans (integral_mono (integrable_smul_convolution hK hu.norm x)
    (hu.norm.const_mul _) fun y => mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))




theorem FiniteSymbol.integral_potential [SFinite μ] (hm : FiniteSymbol m) (hu : Integrable u μ) :
    (∫ x, ‖vectorPotential (vectorDensity m μ u) x‖ ∂dx) ≤
      (∫ z, potentialMajorant m z ∂dx) * ∫ y, ‖u y‖ ∂μ :=
  integral_norm_majorized hm.continuous_potentialMajorant (potentialMajorant_nonneg m) hu
    (hm.potential_majorized hu)

theorem FiniteSymbol.integral_leray [SFinite μ] (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hu : Integrable u μ) :
    (∫ x, ‖leray (vectorDensity m μ u) x‖ ∂dx) ≤
      (∫ z, lerayMajorant m z ∂dx) * ∫ y, ‖u y‖ ∂μ :=
  integral_norm_majorized hm.continuous_lerayMajorant (lerayMajorant_nonneg m) hu
    (hm.leray_majorized hz hu)

private theorem FiniteSymbol.norm_potential_of_kernel (hm : FiniteSymbol m) (hu : Integrable u μ)
    {C : ℝ} (hb : ∀ z, potentialMajorant m z ≤ C) (x : Torus) :
    ‖vectorPotential (vectorDensity m μ u) x‖ ≤ C * ∫ y, ‖u y‖ ∂μ :=
  norm_majorized_of_kernel hu (hm.potential_majorized hu) hm.continuous_potentialMajorant hb x

private theorem FiniteSymbol.norm_leray_of_kernel (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hu : Integrable u μ) {C : ℝ} (hb : ∀ z, lerayMajorant m z ≤ C) (x : Torus) :
    ‖leray (vectorDensity m μ u) x‖ ≤ C * ∫ y, ‖u y‖ ∂μ :=
  norm_majorized_of_kernel hu (hm.leray_majorized hz hu) hm.continuous_lerayMajorant hb x

theorem FiniteSymbol.norm_potential_of_bound (hm : FiniteSymbol m) (hu : Integrable u dx)
    {C : ℝ} (hb : ∀ᵐ y ∂dx, ‖u y‖ ≤ C) (x : Torus) :
    ‖vectorPotential (vectorMultiplier m u) x‖ ≤ (∫ z, potentialMajorant m z ∂dx) * C := by
  rw [← hm.vectorDensity_dx hu]
  exact norm_majorized_of_bound hm.continuous_potentialMajorant (potentialMajorant_nonneg m)
    (hm.potential_majorized hu) hb x

theorem FiniteSymbol.norm_leray_of_bound (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hu : Integrable u dx) {C : ℝ} (hb : ∀ᵐ y ∂dx, ‖u y‖ ≤ C) (x : Torus) :
    ‖leray (vectorMultiplier m u) x‖ ≤ (∫ z, lerayMajorant m z ∂dx) * C := by
  rw [← hm.vectorDensity_dx hu]
  exact norm_majorized_of_bound hm.continuous_lerayMajorant (lerayMajorant_nonneg m)
    (hm.leray_majorized hz hu) hb x

private theorem potentialMajorant_mixed (r b t : ℝ) (i : ℕ) (js : List Axis)
    (m : (Axis → ℤ) → ℂ) (x : Torus) :
    potentialMajorant (mixedHeatSymbol r b t i js m) x =
      ∑ j, |kernel (mixedHeatSymbol r b t i (j :: js) (greenSymbol m)) x| := by
  rw [potentialMajorant, ← mixedHeatSymbol_green]
  rfl

private theorem lerayMajorant_mixed (r b t : ℝ) (i : ℕ) (js : List Axis)
    (m : (Axis → ℤ) → ℂ) (x : Torus) :
    lerayMajorant (mixedHeatSymbol r b t i js m) x =
      |kernel (mixedHeatSymbol r b t i js m) x| +
      ∑ j, ∑ l, |kernel (mixedHeatSymbol r b t i (j :: l :: js) (greenSymbol m)) x| := by
  rw [lerayMajorant, ← mixedHeatSymbol_green]
  rfl

theorem FiniteSymbol.integrable_abs_kernel (hm : FiniteSymbol m) :
    Integrable (fun x => |kernel m x|) dx :=
  ((hm.smooth_kernel.memLp 1).integrable le_rfl).abs

private theorem FiniteSymbol.integral_potentialMajorant (hm : FiniteSymbol m)
    (r b t : ℝ) (i : ℕ) (js : List Axis) :
    (∫ x, potentialMajorant (mixedHeatSymbol r b t i js m) x ∂dx) =
      ∑ j, ∫ x, |kernel (mixedHeatSymbol r b t i (j :: js) (greenSymbol m)) x| ∂dx := by
  simp_rw [potentialMajorant_mixed]
  exact integral_finsetSum _ fun _ _ => (hm.green.mixed _ _ _ _ _).integrable_abs_kernel

private theorem FiniteSymbol.integral_lerayMajorant (hm : FiniteSymbol m)
    (r b t : ℝ) (i : ℕ) (js : List Axis) :
    (∫ x, lerayMajorant (mixedHeatSymbol r b t i js m) x ∂dx) =
      (∫ x, |kernel (mixedHeatSymbol r b t i js m) x| ∂dx) +
      ∑ j, ∑ l, ∫ x, |kernel (mixedHeatSymbol r b t i (j :: l :: js) (greenSymbol m)) x| ∂dx := by
  have hi (j l : Axis) := (hm.green.mixed r b t i (j :: l :: js)).integrable_abs_kernel
  have hs (j) := integrable_finsetSum (Finset.univ : Finset Axis) fun l _ => hi j l
  simp_rw [lerayMajorant_mixed]
  rw [integral_add (hm.mixed _ _ _ _ _).integrable_abs_kernel
    (integrable_finsetSum _ fun j _ => hs j), integral_finsetSum _ (fun j _ => hs j)]
  congr 1
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ (fun l _ => hi j l)


end CriticalNS.Fourier

end Shard_ProjectionKernel

section Shard_AnnularEstimates

/-!
Projection and vector potential estimates for arbitrary smooth annular symbols.
The L¹ constant of the kernel depends only on the symbol, the strict decay rate,
and the derivative order, while the pointwise bound retains the frequency count,
coordinate sum, and exact powers.
-/

namespace CriticalNS.Fourier
open MeasureTheory
open scoped Real ContDiff

/-! Factor combining i-th order time derivatives, j-th order spatial derivatives, and heat decay concentration. -/
@[expose] def heatFactor (r b t c : ℝ) (i j : ℕ) : ℝ :=
  |b|^i * Real.exp (-(c * (b*t))) / r^j

variable {χ : Vec → ℂ} {m : (Axis → ℤ) → ℂ} {r b t A c M : ℝ}

theorem heatFactor_nonneg (hr : 0 ≤ r) (b t c : ℝ) (i j : ℕ) :
    0 ≤ heatFactor r b t c i j := by
  unfold heatFactor
  positivity

private theorem heatFactor_green_one (hr : 0 < r) (b t c : ℝ) (i j : ℕ) :
    r^2 * heatFactor r b t c i (j+1) = r * heatFactor r b t c i j := by
  unfold heatFactor
  rw [pow_succ]
  field_simp
  ring

private theorem heatFactor_green_two (hr : 0 < r) (b t c : ℝ) (i j : ℕ) :
    r^2 * heatFactor r b t c i (j+2) = heatFactor r b t c i j := by
  unfold heatFactor
  rw [pow_add]
  field_simp

private theorem AnnularSupport.kernel_L1 (h : AnnularSupport χ) (hχ : ContDiff ℝ ∞ χ)
    (hc : c < 1/4) (i : ℕ) (js : List Axis) :
    ∃ C > (0 : ℝ), ∀ {r b t A : ℝ} {m : (Axis → ℤ) → ℂ},
      FiniteSymbol m → 0 < r → 0 ≤ b*t → (∀ k, m k = A • χ (scaledFrequency r k)) →
      (∫ x, |kernel (mixedHeatSymbol r b t i js m) x| ∂dx)
        ≤ C * |A| * heatFactor r b t c i js.length := by
  obtain ⟨C, hC, hb⟩ := h.exists_mixed_L1 hχ hc i js
  refine ⟨C, hC, ?_⟩
  intro r b t A m hm hr ht hs
  refine (hb hm hr ht hs).trans_eq ?_
  unfold heatFactor
  ring

private theorem AnnularSupport.potential_L1 (h : AnnularSupport χ) (hχ : ContDiff ℝ ∞ χ)
    (hc : c < 1/4) (i : ℕ) (js : List Axis) :
    ∃ C > (0 : ℝ), ∀ {r b t A : ℝ} {m : (Axis → ℤ) → ℂ},
      FiniteSymbol m → 0 < r → 0 ≤ b*t → (∀ k, m k = A • χ (scaledFrequency r k)) →
      (∫ x, potentialMajorant (mixedHeatSymbol r b t i js m) x ∂dx)
        ≤ C * |A| * r * heatFactor r b t c i js.length := by
  choose C hC hb using fun j : Axis => h.green.kernel_L1 (smooth_greenProfile hχ h) hc i (j :: js)
  refine ⟨∑ j, C j, Finset.sum_pos (fun j _ => hC j) Finset.univ_nonempty, ?_⟩
  intro r b t A m hm hr ht hs
  rw [hm.integral_potentialMajorant]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => (hb j hm.green hr ht (greenSymbol_eq hr hs)).trans_eq ?_
  rw [List.length_cons, abs_mul, abs_of_nonneg (sq_nonneg r), ← mul_assoc,
    mul_assoc (C j * |A|), heatFactor_green_one hr, ← mul_assoc (C j * |A|)]

theorem AnnularSupport.leray_L1 (h : AnnularSupport χ) (hχ : ContDiff ℝ ∞ χ)
    (hc : c < 1/4) (i : ℕ) (js : List Axis) :
    ∃ C > (0 : ℝ), ∀ {r b t A : ℝ} {m : (Axis → ℤ) → ℂ},
      FiniteSymbol m → 0 < r → 0 ≤ b*t → (∀ k, m k = A • χ (scaledFrequency r k)) →
      (∫ x, lerayMajorant (mixedHeatSymbol r b t i js m) x ∂dx)
        ≤ C * |A| * heatFactor r b t c i js.length := by
  obtain ⟨C, hC, hb⟩ := h.kernel_L1 hχ hc i js
  choose K hK he using fun j l : Axis =>
    h.green.kernel_L1 (smooth_greenProfile hχ h) hc i (j :: l :: js)
  refine ⟨C + ∑ j, ∑ l, K j l, add_pos_of_pos_of_nonneg hC
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => (hK j l).le), ?_⟩
  intro r b t A m hm hr ht hs
  rw [hm.integral_lerayMajorant, add_mul, add_mul]
  refine add_le_add (hb hm hr ht hs) ?_
  simp_rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
    (he j l hm.green hr ht (greenSymbol_eq hr hs)).trans_eq ?_
  rw [List.length_cons, List.length_cons, abs_mul, abs_of_nonneg (sq_nonneg r),
    ← mul_assoc, mul_assoc (K j l * |A|), heatFactor_green_two hr]



private theorem FiniteSymbol.kernel_LInf (hm : FiniteSymbol m) (h : AnnularSupport χ)
    (hr : 0 < r) (ht : 0 ≤ b*t) (hs : ∀ k, m k = A • χ (scaledFrequency r k))
    (i : ℕ) (js : List Axis) (hb : ∀ ξ, ‖derivsProfile js (timeProfile i χ) ξ‖ ≤ M)
    (x : Torus) :
    |kernel (mixedHeatSymbol r b t i js m) x| ≤
      (3/(π*r))^3 * M * |A| * heatFactor r b t (1/4) i js.length := by
  refine (hm.abs_kernel_mixed h hr ht hs i js hb x).trans_eq ?_
  unfold heatFactor
  rw [show b*t/4 = 1/4 * (b*t) by ring]
  ring

private theorem FiniteSymbol.potential_LInf (hm : FiniteSymbol m) (h : AnnularSupport χ)
    (hr : 0 < r) (ht : 0 ≤ b*t) (hs : ∀ k, m k = A • χ (scaledFrequency r k))
    (i : ℕ) (js : List Axis) (hb : ∀ ξ, ‖χ ξ‖ ≤ M) (x : Torus) :
    potentialMajorant (mixedHeatSymbol r b t i js m) x ≤
      3 * (3/(π*r))^3 * (2 ^ (js.length + 2*i - 1 + (1 - (js.length + 2*i))) * M) *
      |A| * r * heatFactor r b t (1/4) i js.length := by
  let C := (3/(π*r))^3 * (2 ^ (js.length + 2*i - 1 + (1 - (js.length + 2*i))) * M)
  rw [potentialMajorant_mixed]
  calc
    _ ≤ ∑ _ : Axis, C * |A| * r * heatFactor r b t (1/4) i js.length := by
      refine Finset.sum_le_sum fun j _ =>
        (hm.green.kernel_LInf h.green hr ht (greenSymbol_eq hr hs)
          i (j :: js) (h.derivs_time_green_bound hb i (j :: js)) x).trans_eq ?_
      rw [List.length_cons, show js.length + 1 + 2*i - 2 + (2 - (js.length + 1 + 2*i)) =
        js.length + 2*i - 1 + (1 - (js.length + 2*i)) by omega, abs_mul, abs_of_nonneg (sq_nonneg r)]
      change C * (|A| * r^2) * _ = _
      rw [← mul_assoc, mul_assoc (C * |A|), heatFactor_green_one hr, ← mul_assoc (C * |A|)]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold C
      push_cast
      ring

private theorem FiniteSymbol.leray_LInf (hm : FiniteSymbol m) (h : AnnularSupport χ)
    (hr : 0 < r) (ht : 0 ≤ b*t) (hs : ∀ k, m k = A • χ (scaledFrequency r k))
    (i : ℕ) (js : List Axis) (hb : ∀ ξ, ‖χ ξ‖ ≤ M) (x : Torus) :
    lerayMajorant (mixedHeatSymbol r b t i js m) x ≤
      10 * (3/(π*r))^3 * (2 ^ (js.length + 2*i) * M) *
      |A| * heatFactor r b t (1/4) i js.length := by
  let C := (3/(π*r))^3 * (2 ^ (js.length + 2*i) * M)
  let B := C * |A| * heatFactor r b t (1/4) i js.length
  rw [lerayMajorant_mixed]
  calc
    _ ≤ B + ∑ _ : Axis, ∑ _ : Axis, B := by
      refine add_le_add (hm.kernel_LInf h hr ht hs i js (h.derivs_time_bound hb i js) x)
        (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
          (hm.green.kernel_LInf h.green hr ht (greenSymbol_eq hr hs)
            i (j :: l :: js) (h.derivs_time_green_bound hb i (j :: l :: js)) x).trans_eq ?_)
      rw [List.length_cons, List.length_cons,
        show js.length + 1 + 1 + 2*i - 2 + (2 - (js.length + 1 + 1 + 2*i)) =
          js.length + 2*i by omega, abs_mul, abs_of_nonneg (sq_nonneg r)]
      change C * (|A| * r^2) * _ = C * |A| * _
      rw [← mul_assoc, mul_assoc (C * |A|), heatFactor_green_two hr]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Axis, Fintype.card_fin, nsmul_eq_mul, B, C]
      push_cast
      ring


private theorem heatFactor_scale (d D b t c : ℝ) (i j : ℕ) :
    heatFactor (d/D) b t c i j = D^j * heatFactor d b t c i j := by
  unfold heatFactor
  rw [div_pow, div_div_eq_mul_div, mul_comm _ (D^j), mul_div_assoc]

private theorem heatFactor_succ (d b t c : ℝ) (i j : ℕ) :
    heatFactor d b t c i (j+1) = heatFactor d b t c i j / d := by
  unfold heatFactor
  rw [pow_succ]
  simp only [div_eq_mul_inv, mul_inv]
  ring

@[expose] def bandTime (d ν : ℝ) : ℝ := d^2/ν

theorem heatFactor_bandTime (d ν t c : ℝ) (hν : 0 ≤ ν) (i j : ℕ) :
    heatFactor d (ν/d^2) t c i j =
      (bandTime d ν)⁻¹ ^ i * Real.exp (-(c * (t / bandTime d ν))) / d^j := by
  unfold heatFactor bandTime
  rw [abs_of_nonneg (div_nonneg hν (sq_nonneg d)), div_eq_mul_inv t, inv_div, mul_comm t]

/-- A single uniform constant serves for finite-order coordinate and time derivatives without altering the scaling of individual terms. -/
theorem uniform_derivative_constants {P : ℕ → List Axis → ℝ → Prop}
    (hp : ∀ i js, Monotone (P i js)) (h : ∀ i js, ∃ C > (0:ℝ), P i js C) (n j : ℕ) :
    ∃ C > (0:ℝ), ∀ i ≤ n, ∀ js : List Axis, js.length = j → P i js C := by
  choose K _ hK using h
  let S := Fin (n+1) × {l : List Axis // l.length = j}
  let _ : Finite {l : List Axis // l.length = j} := inferInstanceAs (Finite (List.Vector Axis j))
  obtain ⟨B, hB⟩ := (Set.finite_range (fun s : S => K s.1 s.2.val)).bddAbove
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro i hi js hj
  have hle : K i js ≤ B := hB (Set.mem_range_self (f := fun s : S => K s.1 s.2.val)
    (⟨i, Nat.lt_succ_of_le hi⟩, ⟨js, hj⟩))
  exact hp i js (hle.trans (le_max_left _ _)) (hK i js)

end CriticalNS.Fourier

end Shard_AnnularEstimates

section Shard_PhysicalHeat

/-!
Heat evolution with physical period D. The base measure μ is the pushforward
of the original measure under rescaling of physical coordinates by D⁻¹, preserving
the density u and total mass. Unit-volume Fourier kernels acquire a factor of
D⁻³, and the vector potential acquires an additional factor of D. The physical
L¹ norm scales by D³, each spatial derivative by D⁻¹, and the time variable
retains physical units.
-/

namespace CriticalNS.Fourier
open MeasureTheory
open scoped Real

@[expose] def physicalL1 (D : ℝ) (u : Slice) : ℝ := D^3 * ∫ x, ‖u x‖ ∂dx

@[expose] def physicalMixed (D : ℝ) (i : ℕ) (js : List Axis) (U : ℝ → Slice) (t : ℝ) : Slice :=
  fun x => (D^js.length)⁻¹ • iteratedDeriv i (fun s => partialsSlice js (U s) x) t

@[expose] def heatBandSymbol (D d ν t : ℝ) : (Axis → ℤ) → ℂ :=
  heatSymbol (d/D) (ν/d^2*t) (bandSymbol (d/D))

@[expose] def mixedBandSymbol (D d ν t : ℝ) (i : ℕ) (js : List Axis) : (Axis → ℤ) → ℂ :=
  mixedHeatSymbol (d/D) (ν/d^2) t i js (bandSymbol (d/D))

@[expose] def physicalBand (D d ν : ℝ) (μ : Measure Torus) (u : Slice) (t : ℝ) : Slice :=
  (D^3)⁻¹ • vectorDensity (heatBandSymbol D d ν t) μ u

@[expose] def physicalProjected (D d ν : ℝ) (μ : Measure Torus) (u : Slice) (t : ℝ) : Slice :=
  (D^3)⁻¹ • leray (vectorDensity (heatBandSymbol D d ν t) μ u)

@[expose] def physicalPotential (D d ν : ℝ) (μ : Measure Torus) (u : Slice) (t : ℝ) : Slice :=
  (D/D^3) • vectorPotential (vectorDensity (heatBandSymbol D d ν t) μ u)

variable {μ : Measure Torus} {u : Slice} {D d ν t : ℝ}

theorem physicalMixed_zero (D : ℝ) (U : ℝ → Slice) (t : ℝ) :
    physicalMixed D 0 [] U t = U t := by
  funext x
  simp [physicalMixed]

theorem finite_heatBandSymbol (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) :
    FiniteSymbol (heatBandSymbol D d ν t) :=
  (finite_bandSymbol (div_pos hd hD)).heat _ _

theorem finite_mixedBandSymbol (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (i : ℕ) (js : List Axis) :
    FiniteSymbol (mixedBandSymbol D d ν t i js) :=
  (finite_bandSymbol (div_pos hd hD)).mixed _ _ _ _ _

private theorem mixedBandSymbol_zero (D d ν t : ℝ) (i : ℕ) (js : List Axis) :
    mixedBandSymbol D d ν t i js 0 = 0 :=
  mixedHeatSymbol_zero_at (bandSymbol_zero _) _ _ _ _ _

theorem heatBandSymbol_zero (D d ν t : ℝ) : heatBandSymbol D d ν t 0 = 0 := by
  rw [heatBandSymbol, heatSymbol, bandSymbol_zero, smul_zero]

theorem heatBandSymbol_initial (D d ν : ℝ) : heatBandSymbol D d ν 0 = bandSymbol (d/D) := by
  rw [heatBandSymbol, mul_zero, heatSymbol_zero]

theorem heatBandSymbol_eq (hd : 0 < d) (D ν t : ℝ) (k : Axis → ℤ) :
    heatBandSymbol D d ν t k =
      Real.exp (-(frequencySquare k * (ν*t/D^2))) • bandSymbol (d/D) k := by
  rw [heatBandSymbol, div_mul_eq_mul_div, heatSymbol_physical _ _ _ _ _ hd.ne']

theorem physicalL1_smul (D a : ℝ) (u : Slice) :
    physicalL1 D (a • u) = D^3 * |a| * ∫ x, ‖u x‖ ∂dx := by
  simp only [physicalL1, Pi.smul_apply, norm_smul, Real.norm_eq_abs, integral_const_mul, mul_assoc]

private theorem physicalPotential_initial (hd : 0 < d) (hD : 0 < D) (ν : ℝ) (hu : Integrable u dx) :
    physicalPotential D d ν dx u 0 = (D^3)⁻¹ • bandPotential D d u := by
  rw [physicalPotential, heatBandSymbol_initial, (finite_bandSymbol (div_pos hd hD)).vectorDensity_dx hu,
    bandPotential, smul_smul, div_eq_mul_inv D, mul_comm D]

theorem physicalPotential_curl (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u μ) :
    D⁻¹ • curlX (physicalPotential D d ν μ u t) = physicalProjected D d ν μ u t := by
  have h := (finite_heatBandSymbol hd hD ν t).smooth_vectorDensity hu
  rw [physicalPotential, curlX_smul (smooth_vectorPotential h), curlX_vectorPotential h,
    physicalProjected, smul_smul, div_eq_mul_inv, inv_mul_cancel_left₀ hD.ne']

theorem physicalPotential_coeff (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u μ)
    (k : Axis → ℤ) :
    sliceCoeff (physicalPotential D d ν μ u t) k =
      Real.exp (-(frequencySquare k * (ν*t/D^2))) •
        sliceCoeff (physicalPotential D d ν μ u 0) k := by
  have h := finite_heatBandSymbol hd hD ν t
  have h₀ := finite_bandSymbol (div_pos hd hD)
  rw [physicalPotential, physicalPotential, heatBandSymbol_initial, sliceCoeff_smul, sliceCoeff_smul,
    sliceCoeff_vectorPotential (h.smooth_vectorDensity hu),
    sliceCoeff_vectorPotential (h₀.smooth_vectorDensity hu), h.coeff_vectorDensity hu,
    h₀.coeff_vectorDensity hu, heatBandSymbol_eq hd, map_smul, map_smul]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  ring

private theorem physicalMixed_band (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u μ)
    (i : ℕ) (js : List Axis) :
    physicalMixed D i js (physicalBand D d ν μ u) t =
      ((D^js.length)⁻¹ * (D^3)⁻¹) • vectorDensity (mixedBandSymbol D d ν t i js) μ u := by
  funext x
  simp only [physicalMixed, physicalBand, heatBandSymbol]
  rw [(finite_bandSymbol (div_pos hd hD)).mixed_smul_density hu, ← mul_smul]
  rfl

private theorem physicalMixed_projected (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u μ)
    (i : ℕ) (js : List Axis) :
    physicalMixed D i js (physicalProjected D d ν μ u) t =
      ((D^js.length)⁻¹ * (D^3)⁻¹) • leray (vectorDensity (mixedBandSymbol D d ν t i js) μ u) := by
  funext x
  simp only [physicalMixed, physicalProjected, heatBandSymbol]
  rw [(finite_bandSymbol (div_pos hd hD)).mixed_smul_leray (bandSymbol_zero _) hu, ← mul_smul]
  rfl

theorem physicalMixed_potential (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u μ)
    (i : ℕ) (js : List Axis) :
    physicalMixed D i js (physicalPotential D d ν μ u) t =
      ((D^js.length)⁻¹ * (D/D^3)) • vectorPotential (vectorDensity (mixedBandSymbol D d ν t i js) μ u) := by
  funext x
  simp only [physicalMixed, physicalPotential, heatBandSymbol]
  rw [(finite_bandSymbol (div_pos hd hD)).mixed_smul_potential hu, ← mul_smul]
  rfl

theorem smooth_physicalPotential (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u μ) :
    SmoothSlice (physicalPotential D d ν μ u t) :=
  (smooth_vectorPotential ((finite_heatBandSymbol hd hD ν t).smooth_vectorDensity hu)).smul _

private theorem leray_physicalPotential (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u μ) :
    leray (physicalPotential D d ν μ u t) = physicalPotential D d ν μ u t := by
  have h := (finite_heatBandSymbol hd hD ν t).smooth_vectorDensity hu
  rw [physicalPotential, leray_smul (smooth_vectorPotential h), leray_vectorPotential h]

theorem smooth_physicalMixed_potential (hd : 0 < d) (hD : 0 < D) (ν t : ℝ)
    (hu : Integrable u μ) (i : ℕ) (js : List Axis) :
    SmoothSlice (physicalMixed D i js (physicalPotential D d ν μ u) t) := by
  rw [physicalMixed_potential hd hD ν t hu]
  exact (smooth_vectorPotential ((finite_mixedBandSymbol hd hD ν t i js).smooth_vectorDensity hu)).smul _

theorem vectorPotential_smul (hu : SmoothSlice u) (a : ℝ) :
    vectorPotential (a • u) = a • vectorPotential u := by
  refine smoothSlice_ext_of_coeff (smooth_vectorPotential (hu.smul a))
    ((smooth_vectorPotential hu).smul a) ?_
  intro k
  rw [sliceCoeff_vectorPotential (hu.smul a), sliceCoeff_smul, sliceCoeff_smul,
    sliceCoeff_vectorPotential hu, map_smul, smul_comm]

theorem physicalL1_boxVolume (hD : 0 < D) (u : Slice) :
    physicalL1 D u = ∫ x, ‖u x‖ ∂Chart.boxVolume D⁻¹ := by
  rw [physicalL1, Chart.integral_boxVolume (inv_pos.mpr hD), inv_pow, inv_inv]

theorem vectorDensity_boxVolume (hD : 0 < D) (m : (Axis → ℤ) → ℂ) (u : Slice) :
    vectorDensity m (Chart.boxVolume D⁻¹) u = D^3 • vectorDensity m dx u := by
  funext x
  rw [vectorDensity, Chart.boxVolume, inv_pow, inv_inv, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Pi.smul_apply]
  rfl

private theorem physicalBand_boxVolume (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u dx) :
    physicalBand D d ν (Chart.boxVolume D⁻¹) u t = vectorMultiplier (heatBandSymbol D d ν t) u := by
  rw [physicalBand, vectorDensity_boxVolume hD, inv_smul_smul₀ (pow_ne_zero _ hD.ne'),
    (finite_heatBandSymbol hd hD ν t).vectorDensity_dx hu]

private theorem physicalProjected_boxVolume (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u dx) :
    physicalProjected D d ν (Chart.boxVolume D⁻¹) u t =
      leray (vectorMultiplier (heatBandSymbol D d ν t) u) := by
  have h := finite_heatBandSymbol hd hD ν t
  rw [physicalProjected, vectorDensity_boxVolume hD, leray_smul (h.smooth_vectorDensity hu),
    inv_smul_smul₀ (pow_ne_zero _ hD.ne'), h.vectorDensity_dx hu]

private theorem physicalPotential_boxVolume (hd : 0 < d) (hD : 0 < D) (ν t : ℝ) (hu : Integrable u dx) :
    physicalPotential D d ν (Chart.boxVolume D⁻¹) u t =
      D • vectorPotential (vectorMultiplier (heatBandSymbol D d ν t) u) := by
  have h := finite_heatBandSymbol hd hD ν t
  rw [physicalPotential, vectorDensity_boxVolume hD, vectorPotential_smul (h.smooth_vectorDensity hu),
    smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ hD.ne'), h.vectorDensity_dx hu]

private theorem physicalPotential_initial_box (hd : 0 < d) (hD : 0 < D) (ν : ℝ) (hu : Integrable u dx) :
    physicalPotential D d ν (Chart.boxVolume D⁻¹) u 0 = bandPotential D d u := by
  rw [physicalPotential_boxVolume hd hD ν 0 hu, heatBandSymbol_initial, bandPotential]


theorem sliceCoeff_sum {ι : Type*} [Fintype ι] {V : ι → Slice} (hV : ∀ l, SmoothSlice (V l))
    (k : Axis → ℤ) : sliceCoeff (∑ l, V l) k = ∑ l, sliceCoeff (V l) k := by
  funext i
  have he (y : Torus) : (∑ l, V l y) i = ∑ l, V l y i := by
    exact map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (fun l => V l y) _
  simp only [sliceCoeff, he, Finset.sum_apply]
  exact mFourierCoeff_sum_real (f := fun l y => V l y i)
    (fun l => ((hV l i).memLp 1).integrable le_rfl) k

theorem vectorPotential_sum {ι : Type*} [Fintype ι] {V : ι → Slice} (hV : ∀ l, SmoothSlice (V l)) :
    vectorPotential (∑ l, V l) = ∑ l, vectorPotential (V l) := by
  have hs := smoothSlice_sum Finset.univ (w := V) (fun l _ => hV l)
  have hp (l) := smooth_vectorPotential (hV l)
  refine smoothSlice_ext_of_coeff (smooth_vectorPotential hs)
    (smoothSlice_sum _ (fun l _ => hp l)) ?_
  intro k
  rw [sliceCoeff_vectorPotential hs, sliceCoeff_sum hV, map_sum, Finset.smul_sum,
    sliceCoeff_sum hp]
  exact Finset.sum_congr rfl fun l _ => (sliceCoeff_vectorPotential (hV l) k).symm

private theorem vectorPotential_laplacian (hu : SmoothSlice u) :
    vectorPotential (laplacianSlice u) = laplacianSlice (vectorPotential u) := by
  rw [laplacianSlice, vectorPotential_sum (V := fun j => partialSlice j (partialSlice j u))
    (fun j => smooth_partialSlice (smooth_partialSlice hu j) j), laplacianSlice]
  exact Finset.sum_congr rfl fun j _ => by
    rw [vectorPotential_partialSlice (smooth_partialSlice hu j), vectorPotential_partialSlice hu]

theorem laplacianSlice_smul (hu : SmoothSlice u) (a : ℝ) :
    laplacianSlice (a • u) = a • laplacianSlice u := by
  rw [laplacianSlice, laplacianSlice, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [partialSlice_smul hu, partialSlice_smul (smooth_partialSlice hu j)]

private theorem FiniteSymbol.timeDensity_laplacian {m : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m)
    (hu : Integrable u μ) (r b t : ℝ) :
    vectorDensity (heatSymbol r (b*t) (timeSymbol r b 1 m)) μ u =
      (r^2*b) • laplacianSlice (vectorDensity (heatSymbol r (b*t) m) μ u) := by
  funext x
  have h := hm.hasDerivAt_vectorDensity hu r b t 0 x
  rw [timeSymbol_zero, zero_add] at h
  exact h.unique (hm.heat_equation_vectorDensity hu r b t x)

theorem physicalPotential_heat_equation (hd : 0 < d) (hD : 0 < D)
    (ν t : ℝ) (hu : Integrable u μ) (x : Torus) :
    HasDerivAt (fun s => physicalPotential D d ν μ u s x)
      ((ν/D^2) • laplacianSlice (physicalPotential D d ν μ u t) x) t := by
  have hm := finite_bandSymbol (div_pos hd hD)
  have ht := hm.hasDerivAt_heat_potential hu (d/D) (ν/d^2) t 0 x
  have hs := (hm.heat (d/D) (ν/d^2*t)).smooth_vectorDensity hu
  have he : (d/D)^2 * (ν/d^2) = ν/D^2 := by
    rw [div_pow, div_mul_div_comm, mul_comm (D^2), mul_div_mul_left _ _ (pow_ne_zero _ hd.ne')]
  rw [timeSymbol_zero, zero_add, hm.timeDensity_laplacian hu, he,
    vectorPotential_smul (smooth_laplacianSlice hs), vectorPotential_laplacian hs,
    Pi.smul_apply] at ht
  simp only [physicalPotential, heatBandSymbol, laplacianSlice_smul (smooth_vectorPotential hs),
    Pi.smul_apply]
  rw [smul_comm]
  exact ht.const_smul (D/D^3)

end CriticalNS.Fourier

end Shard_PhysicalHeat

section Shard_PhysicalEstimates

/-!
Band estimates for finite-measure sources from Section 2.2, with r = d / D and
τ = (ν/d²)t. All norms below are taken with respect to physical volume. Spatial
derivatives retain their specific coordinate axes, and time derivatives are
allowed to arbitrary order. The decay rate may be any c < 1/4 in L¹ and c = 1/4
in L∞.
-/

namespace CriticalNS.Fourier
open MeasureTheory
open scoped Real

variable {μ : Measure Torus} {u : Slice} {D d ν t c : ℝ}

theorem bandSymbol_sample (r : ℝ) (k : Axis → ℤ) :
    bandSymbol r k = (1:ℝ) • bandProfile (scaledFrequency r k) :=
  (bandSymbol_eq r k).trans (one_smul _ _).symm

private theorem exists_physicalPotential_L1 (hc : c < 1/4) (i : ℕ) (js : List Axis) :
    ∃ C > (0:ℝ), ∀ {D d ν t : ℝ}, 0 < d → 0 < D → 0 ≤ ν*t →
      ∀ {μ : Measure Torus} [SFinite μ] {u : Slice}, Integrable u μ →
        physicalL1 D (physicalMixed D i js (physicalPotential D d ν μ u) t) ≤
          C * d * heatFactor d (ν/d^2) t c i js.length * ∫ y, ‖u y‖ ∂μ := by
  obtain ⟨C, hC, hb⟩ := annularSupport_bandProfile.potential_L1 smooth_bandProfile hc i js
  refine ⟨C, hC, ?_⟩
  intro D d ν t hd hD ht μ _ u hu
  have hr := div_pos hd hD
  have hτ : 0 ≤ ν/d^2*t := by rw [div_mul_eq_mul_div]; exact div_nonneg ht (sq_nonneg _)
  have hK := hb (finite_bandSymbol hr) hr hτ (bandSymbol_sample _)
  have hw := (finite_mixedBandSymbol hd hD ν t i js).integral_potential hu
  rw [physicalMixed_potential hd hD ν t hu, physicalL1_smul]
  refine (mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right hK
    (integral_nonneg fun _ => norm_nonneg _))) (by positivity)).trans_eq ?_
  rw [abs_of_pos (by positivity : 0 < (D^js.length)⁻¹ * (D/D^3)), abs_one, heatFactor_scale]
  field_simp

private theorem physicalPotential_LInf (hd : 0 < d) (hD : 0 < D) (ht : 0 ≤ ν*t)
    (hu : Integrable u μ) (i : ℕ) (js : List Axis) (x : Torus) :
    ‖physicalMixed D i js (physicalPotential D d ν μ u) t x‖ ≤
      3 * (3/π)^3 * 2 ^ (js.length + 2*i - 1 + (1 - (js.length + 2*i))) *
        (d / d^3) * heatFactor d (ν/d^2) t (1/4) i js.length * ∫ y, ‖u y‖ ∂μ := by
  have hr := div_pos hd hD
  have hτ : 0 ≤ ν/d^2*t := by rw [div_mul_eq_mul_div]; exact div_nonneg ht (sq_nonneg _)
  have hK := (finite_bandSymbol hr).potential_LInf annularSupport_bandProfile hr hτ
    (bandSymbol_sample _) i js norm_bandProfile_le
  have hw := (finite_mixedBandSymbol hd hD ν t i js).norm_potential_of_kernel hu hK x
  rw [physicalMixed_potential hd hD ν t hu, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans_eq ?_
  rw [abs_of_pos (by positivity : 0 < (D^js.length)⁻¹ * (D/D^3)), abs_one, heatFactor_scale]
  field_simp

private theorem exists_physicalProjected_L1 (hc : c < 1/4) (i : ℕ) (js : List Axis) :
    ∃ C > (0:ℝ), ∀ {D d ν t : ℝ}, 0 < d → 0 < D → 0 ≤ ν*t →
      ∀ {μ : Measure Torus} [SFinite μ] {u : Slice}, Integrable u μ →
        physicalL1 D (physicalMixed D i js (physicalProjected D d ν μ u) t) ≤
          C * heatFactor d (ν/d^2) t c i js.length * ∫ y, ‖u y‖ ∂μ := by
  obtain ⟨C, hC, hb⟩ := annularSupport_bandProfile.leray_L1 smooth_bandProfile hc i js
  refine ⟨C, hC, ?_⟩
  intro D d ν t hd hD ht μ _ u hu
  have hr := div_pos hd hD
  have hτ : 0 ≤ ν/d^2*t := by rw [div_mul_eq_mul_div]; exact div_nonneg ht (sq_nonneg _)
  have hK := hb (finite_bandSymbol hr) hr hτ (bandSymbol_sample _)
  have hw := (finite_mixedBandSymbol hd hD ν t i js).integral_leray (mixedBandSymbol_zero _ _ _ _ _ _) hu
  rw [physicalMixed_projected hd hD ν t hu, physicalL1_smul]
  refine (mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right hK
    (integral_nonneg fun _ => norm_nonneg _))) (by positivity)).trans_eq ?_
  rw [abs_of_pos (by positivity : 0 < (D^js.length)⁻¹ * (D^3)⁻¹), abs_one, heatFactor_scale]
  field_simp

private theorem physicalProjected_LInf (hd : 0 < d) (hD : 0 < D) (ht : 0 ≤ ν*t)
    (hu : Integrable u μ) (i : ℕ) (js : List Axis) (x : Torus) :
    ‖physicalMixed D i js (physicalProjected D d ν μ u) t x‖ ≤
      10 * (3/π)^3 * 2 ^ (js.length + 2*i) / d^3 *
        heatFactor d (ν/d^2) t (1/4) i js.length * ∫ y, ‖u y‖ ∂μ := by
  have hr := div_pos hd hD
  have hτ : 0 ≤ ν/d^2*t := by rw [div_mul_eq_mul_div]; exact div_nonneg ht (sq_nonneg _)
  have hK := (finite_bandSymbol hr).leray_LInf annularSupport_bandProfile hr hτ
    (bandSymbol_sample _) i js norm_bandProfile_le
  have hw := (finite_mixedBandSymbol hd hD ν t i js).norm_leray_of_kernel
    (mixedBandSymbol_zero _ _ _ _ _ _) hu hK x
  rw [physicalMixed_projected hd hD ν t hu, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans_eq ?_
  rw [abs_of_pos (by positivity : 0 < (D^js.length)⁻¹ * (D^3)⁻¹), abs_one, heatFactor_scale]
  field_simp

private theorem exists_physicalBand_L1 (hc : c < 1/4) (i : ℕ) (js : List Axis) :
    ∃ C > (0:ℝ), ∀ {D d ν t : ℝ}, 0 < d → 0 < D → 0 ≤ ν*t →
      ∀ {μ : Measure Torus} [SFinite μ] {u : Slice}, Integrable u μ →
        physicalL1 D (physicalMixed D i js (physicalBand D d ν μ u) t) ≤
          C * heatFactor d (ν/d^2) t c i js.length * ∫ y, ‖u y‖ ∂μ := by
  obtain ⟨C, hC, hb⟩ := annularSupport_bandProfile.kernel_L1 smooth_bandProfile hc i js
  refine ⟨C, hC, ?_⟩
  intro D d ν t hd hD ht μ _ u hu
  have hr := div_pos hd hD
  have hτ : 0 ≤ ν/d^2*t := by rw [div_mul_eq_mul_div]; exact div_nonneg ht (sq_nonneg _)
  have hK := hb (finite_bandSymbol hr) hr hτ (bandSymbol_sample _)
  have hw := (finite_mixedBandSymbol hd hD ν t i js).integral_norm_density hu
  rw [physicalMixed_band hd hD ν t hu, physicalL1_smul]
  refine (mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right hK
    (integral_nonneg fun _ => norm_nonneg _))) (by positivity)).trans_eq ?_
  rw [abs_of_pos (by positivity : 0 < (D^js.length)⁻¹ * (D^3)⁻¹), abs_one, heatFactor_scale]
  field_simp

private theorem physicalBand_LInf (hd : 0 < d) (hD : 0 < D) (ht : 0 ≤ ν*t)
    (hu : Integrable u μ) (i : ℕ) (js : List Axis) (x : Torus) :
    ‖physicalMixed D i js (physicalBand D d ν μ u) t x‖ ≤
      (3/π)^3 * 2 ^ (js.length + 2*i) / d^3 *
        heatFactor d (ν/d^2) t (1/4) i js.length * ∫ y, ‖u y‖ ∂μ := by
  have hr := div_pos hd hD
  have hτ : 0 ≤ ν/d^2*t := by rw [div_mul_eq_mul_div]; exact div_nonneg ht (sq_nonneg _)
  have hK := (finite_bandSymbol hr).kernel_LInf annularSupport_bandProfile hr hτ
    (bandSymbol_sample _) i js (annularSupport_bandProfile.derivs_time_bound norm_bandProfile_le i js)
  have hw := norm_density_of_bound hu hK x
  rw [physicalMixed_band hd hD ν t hu, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans_eq ?_
  rw [abs_of_pos (by positivity : 0 < (D^js.length)⁻¹ * (D^3)⁻¹), abs_one, heatFactor_scale]
  field_simp



private theorem heatFactor_antitone (hd : 0 < d) {b : ℝ} (ht : 0 ≤ b*t) (i j : ℕ) :
    Antitone (fun c => heatFactor d b t c i j) := by
  intro c₁ c₂ hc
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right hc ht))) (pow_nonneg (abs_nonneg _) _)) (pow_nonneg hd.le _)

private theorem exists_uniform_potential_L1 (hc : c < 1/4) (n j : ℕ) :
    ∃ C > (0:ℝ), ∀ i ≤ n, ∀ js : List Axis, js.length = j →
      ∀ {D d ν t : ℝ}, 0 < d → 0 < D → 0 ≤ ν*t →
      ∀ {μ : Measure Torus} [SFinite μ] {u : Slice}, Integrable u μ →
        physicalL1 D (physicalMixed D i js (physicalPotential D d ν μ u) t) ≤
          C * d * heatFactor d (ν/d^2) t c i js.length * ∫ y, ‖u y‖ ∂μ := by
  refine uniform_derivative_constants ?_ (exists_physicalPotential_L1 hc) n j
  intro i js a a' ha h D d ν t hd hD ht μ _ u hu
  exact (h hd hD ht hu).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hd.le)
      (heatFactor_nonneg hd.le _ _ _ _ _)) (integral_nonneg fun _ => norm_nonneg _))

private theorem physicalPotential_LInf_uniform (hd : 0 < d) (hD : 0 < D) (ht : 0 ≤ ν*t)
    (hu : Integrable u μ) {i n : ℕ} (hi : i ≤ n) (js : List Axis) (x : Torus) :
    ‖physicalMixed D i js (physicalPotential D d ν μ u) t x‖ ≤
      3 * (3/π)^3 * 2 ^ max 1 (js.length + 2*n - 1) *
        (d / d^3) * heatFactor d (ν/d^2) t (1/4) i js.length * ∫ y, ‖u y‖ ∂μ := by
  refine (physicalPotential_LInf hd hD ht hu i js x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ?_)
        (by positivity)) (by positivity)) (heatFactor_nonneg hd.le _ _ _ _ _))
      (integral_nonneg fun _ => norm_nonneg _))
  omega

/-! Both endpoints of Section 2.2 share a single constant; taking n = 1 covers the two time derivative orders in the manuscript. -/
theorem physicalPotential_estimates (hc : c < 1/4) (n j : ℕ) :
    ∃ C > (0:ℝ), ∀ i ≤ n, ∀ js : List Axis, js.length = j →
      ∀ {D d ν t : ℝ}, 0 < d → 0 < D → 0 ≤ ν*t →
      ∀ {μ : Measure Torus} [SFinite μ] {u : Slice}, Integrable u μ →
        physicalL1 D (physicalMixed D i js (physicalPotential D d ν μ u) t) ≤
          C * d * heatFactor d (ν/d^2) t c i j * (∫ y, ‖u y‖ ∂μ) ∧
        ∀ x, ‖physicalMixed D i js (physicalPotential D d ν μ u) t x‖ ≤
          C * (d / d^3) * heatFactor d (ν/d^2) t c i j * ∫ y, ‖u y‖ ∂μ := by
  obtain ⟨B, hB, h₁⟩ := exists_uniform_potential_L1 hc n j
  let K := 3 * (3/π)^3 * 2 ^ max 1 (j + 2*n - 1)
  refine ⟨max B K, hB.trans_le (le_max_left _ _), ?_⟩
  intro i hi js hj D d ν t hd hD ht μ _ u hu
  have hτ : 0 ≤ ν/d^2*t := by rw [div_mul_eq_mul_div]; exact div_nonneg ht (sq_nonneg _)
  have hmass : 0 ≤ ∫ y, ‖u y‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  constructor
  · have h := h₁ i hi js hj hd hD ht hu
    rw [hj] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left B K) hd.le)
        (heatFactor_nonneg hd.le _ _ _ _ _)) hmass)
  · intro x
    have h := physicalPotential_LInf_uniform hd hD ht hu hi js x
    rw [hj] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right (le_max_right B K) (by positivity))
      (heatFactor_antitone hd hτ i j hc.le) (heatFactor_nonneg hd.le _ _ _ _ _)
      (mul_nonneg (hB.le.trans (le_max_left _ _)) (by positivity))) hmass)

end CriticalNS.Fourier

end Shard_PhysicalEstimates

section Shard_HeatStress

/-!
Row divergence of a matrix-valued measure as a heat-kernel source. Spatial
derivatives act columnwise on an arbitrary integrable density without symmetry
assumptions. Columnwise total mass is preserved alongside the conversion to
Frobenius total variation.
-/

namespace CriticalNS.Fourier
open MeasureTheory
open scoped Real RealInnerProductSpace

variable {D d ν t : ℝ} {μ : Measure Torus} {u : Slice} {R : TensorField}

@[expose] def tensorValue (R : TensorField) (x : Torus) : PiLp 2 (fun _ : Axis => Vec) :=
  WithLp.toLp 2 fun j => column R j x

@[expose] def tensorMass (μ : Measure Torus) (R : TensorField) : ℝ := ∫ x, ‖tensorValue R x‖ ∂μ

theorem tensorValue_norm_sq (R : TensorField) (x : Torus) :
    ‖tensorValue R x‖^2 = ∑ j, ∑ i, (R i j x)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

theorem integrable_column (hR : Integrable (tensorValue R) μ) (j : Axis) :
    Integrable (column R j) μ :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => Vec) j).integrable_comp hR

theorem integrable_tensorValue (h : ∀ j, Integrable (column R j) μ) :
    Integrable (tensorValue R) μ := by
  let L (j : Axis) := ContinuousLinearMap.single ℝ (fun _ : Axis => Vec) j
  have he : (fun x j => column R j x) = fun x => ∑ j, L j (column R j x) := by
    funext x i
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [L]
    · intro j _ hj
      simp [L, Pi.single_eq_of_ne hj.symm]
  have hi : Integrable (fun x j => column R j x) μ := by
    rw [he]
    exact integrable_finsetSum _ fun j _ => (L j).integrable_comp (h j)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => Vec)).symm.toContinuousLinearMap.integrable_comp hi

private theorem sum_norm_column_le (R : TensorField) (x : Torus) :
    (∑ j, ‖column R j x‖) ≤ Real.sqrt 3 * ‖tensorValue R x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), PiLp.norm_sq_eq_of_L2]
  simpa [tensorValue, Axis] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Axis => (1:ℝ)) (fun j => ‖column R j x‖)

theorem sum_integral_column_le (hR : Integrable (tensorValue R) μ) :
    (∑ j, ∫ y, ‖column R j y‖ ∂μ) ≤ Real.sqrt 3 * tensorMass μ R := by
  rw [tensorMass, ← integral_const_mul, ← integral_finsetSum _ (fun j _ => (integrable_column hR j).norm)]
  exact integral_mono (integrable_finsetSum _ (fun j _ => (integrable_column hR j).norm))
    (hR.norm.const_mul _) (sum_norm_column_le R)

theorem partialSlice_sum {ι : Type*} [Fintype ι] {V : ι → Slice} (hV : ∀ j, SmoothSlice (V j))
    (l : Axis) : partialSlice l (∑ j, V j) = ∑ j, partialSlice l (V j) := by
  ext x i
  have he (y : Torus) : (∑ j, V j) y i = ∑ j, V j y i := by
    rw [Finset.sum_apply]
    exact map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (fun j => V j y) _
  rw [partialSlice_apply]
  simp_rw [he, partialX_sum _ (g := fun j y => V j y i) (fun j _ => hV j i)]
  rw [Finset.sum_apply]
  exact (map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (fun j => partialSlice l (V j) x) _).symm

theorem partialsSlice_sum {ι : Type*} [Fintype ι] {V : ι → Slice} (hV : ∀ j, SmoothSlice (V j))
    (js : List Axis) : partialsSlice js (∑ j, V j) = ∑ j, partialsSlice js (V j) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [partialsSlice_cons, ih, partialSlice_sum (V := fun l => partialsSlice js (V l))
      (fun l => smooth_partialsSlice (hV l) js)]
    rfl

theorem partialsSlice_append (js ks : List Axis) (u : Slice) :
    partialsSlice (js ++ ks) u = partialsSlice js (partialsSlice ks u) := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [List.cons_append, partialsSlice_cons, ih, partialsSlice_cons]

@[expose] def physicalStressPotential (D d ν : ℝ) (μ : Measure Torus) (R : TensorField) (t : ℝ) : Slice :=
  ∑ j, D⁻¹ • partialSlice j (physicalPotential D d ν μ (column R j) t)

theorem physicalMixed_iterated (D : ℝ) (i : ℕ) (js : List Axis)
    (U : ℝ → Slice) (t : ℝ) (x : Torus) :
    physicalMixed D i js U t x = iteratedDeriv i (fun s => physicalMixed D 0 js U s x) t := by
  simp only [physicalMixed, iteratedDeriv_zero, iteratedDeriv_fun_const_smul_field]

theorem hasDerivAt_physicalMixed_potential (hd : 0 < d) (hD : 0 < D)
    (ν t : ℝ) (hu : Integrable u μ) (i : ℕ) (js : List Axis) (x : Torus) :
    HasDerivAt (fun s => physicalMixed D i js (physicalPotential D d ν μ u) s x)
      (physicalMixed D (i+1) js (physicalPotential D d ν μ u) t x) t := by
  simp_rw [physicalMixed_potential hd hD _ _ hu, Pi.smul_apply, mixedBandSymbol, mixedHeatSymbol,
    ← heatSymbol_derivs, ← timeSymbol_derivs]
  exact (((finite_bandSymbol (div_pos hd hD)).derivs js).hasDerivAt_heat_potential hu
    (d/D) (ν/d^2) t i x).const_smul ((D^js.length)⁻¹ * (D/D^3))

private theorem physicalStress_spatial (hd : 0 < d) (hD : 0 < D)
    (ν t : ℝ) (hR : Integrable (tensorValue R) μ) (js : List Axis) :
    physicalMixed D 0 js (physicalStressPotential D d ν μ R) t =
      ∑ j, physicalMixed D 0 (js ++ [j]) (physicalPotential D d ν μ (column R j)) t := by
  have hs (j : Axis) := smooth_physicalPotential hd hD ν t (integrable_column hR j)
  funext x
  simp only [physicalMixed, iteratedDeriv_zero, physicalStressPotential,
    partialsSlice_sum (V := fun j => D⁻¹ • partialSlice j (physicalPotential D d ν μ (column R j) t))
      (fun j => (smooth_partialSlice (hs j) j).smul _), Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partialsSlice_smul (smooth_partialSlice (hs j) j), Pi.smul_apply, smul_smul,
    List.length_append, List.length_singleton, pow_succ, mul_inv, partialsSlice_append]
  rfl

private theorem physicalMixed_stress (hd : 0 < d) (hD : 0 < D)
    (ν t : ℝ) (hR : Integrable (tensorValue R) μ) (i : ℕ) (js : List Axis) :
    physicalMixed D i js (physicalStressPotential D d ν μ R) t =
      ∑ j, physicalMixed D i (js ++ [j]) (physicalPotential D d ν μ (column R j)) t := by
  funext x
  let F (n : ℕ) (s : ℝ) := ∑ j,
    physicalMixed D n (js ++ [j]) (physicalPotential D d ν μ (column R j)) s x
  have hF (n : ℕ) (s : ℝ) : HasDerivAt (F n) (F (n+1) s) s :=
    HasDerivAt.fun_sum fun j _ => hasDerivAt_physicalMixed_potential hd hD ν s
      (integrable_column hR j) n (js ++ [j]) x
  rw [physicalMixed_iterated]
  simp_rw [physicalStress_spatial hd hD ν _ hR, Finset.sum_apply]
  simpa only [one_smul] using congrFun (iteratedDeriv_smul_family F hF 1 i) t

theorem vectorDensity_smul (m : (Axis → ℤ) → ℂ) (μ : Measure Torus) (u : Slice) (a : ℝ) :
    vectorDensity m μ (a • u) = a • vectorDensity m μ u := by
  funext x
  simp only [vectorDensity, Pi.smul_apply, smul_comm _ a, integral_smul]

theorem FiniteSymbol.vectorDensity_sum {m : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m)
    {ι : Type*} [Fintype ι] {V : ι → Slice} (hV : ∀ j, Integrable (V j) μ) :
    vectorDensity m μ (∑ j, V j) = ∑ j, vectorDensity m μ (V j) := by
  funext x
  simp only [vectorDensity, Finset.sum_apply, Finset.smul_sum]
  exact integral_finsetSum _ fun j _ => integrable_smul_convolution hm.smooth_kernel.continuous (hV j) x

private theorem physicalPotential_smul (hd : 0 < d) (hD : 0 < D)
    (ν t : ℝ) (hu : Integrable u μ) (a : ℝ) :
    physicalPotential D d ν μ (a • u) t = a • physicalPotential D d ν μ u t := by
  rw [physicalPotential, vectorDensity_smul, vectorPotential_smul
    ((finite_heatBandSymbol hd hD ν t).smooth_vectorDensity hu), physicalPotential, smul_comm]

private theorem physicalPotential_sum (hd : 0 < d) (hD : 0 < D)
    (ν t : ℝ) {ι : Type*} [Fintype ι] {V : ι → Slice} (hV : ∀ j, Integrable (V j) μ) :
    physicalPotential D d ν μ (∑ j, V j) t = ∑ j, physicalPotential D d ν μ (V j) t := by
  have h := finite_heatBandSymbol hd hD ν t
  simp only [physicalPotential, h.vectorDensity_sum hV, vectorPotential_sum
    (V := fun j => vectorDensity (heatBandSymbol D d ν t) μ (V j))
    (fun j => h.smooth_vectorDensity (hV j)), Finset.smul_sum]

private theorem physicalPotential_partialSlice_box (hd : 0 < d) (hD : 0 < D)
    (ν t : ℝ) (hu : SmoothSlice u) (j : Axis) :
    physicalPotential D d ν (Chart.boxVolume D⁻¹) (partialSlice j u) t =
      partialSlice j (physicalPotential D d ν (Chart.boxVolume D⁻¹) u t) := by
  have h := finite_heatBandSymbol hd hD ν t
  rw [physicalPotential_boxVolume hd hD ν t (smooth_partialSlice hu j).integrable,
    physicalPotential_boxVolume hd hD ν t hu.integrable, h.vector_partialSlice hu,
    vectorPotential_partialSlice (h.smooth_vector u),
    partialSlice_smul (smooth_vectorPotential (h.smooth_vector u))]

theorem smooth_integrable_finite {μ : Measure Torus} [IsFiniteMeasure μ] (hu : SmoothSlice u) :
    Integrable u μ := hu.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem physicalStressPotential_box (hd : 0 < d) (hD : 0 < D)
    (ν t : ℝ) (hR : SmoothTensor R) :
    physicalStressPotential D d ν (Chart.boxVolume D⁻¹) R t =
      physicalPotential D d ν (Chart.boxVolume D⁻¹) (D⁻¹ • tensorDiv R) t := by
  rw [physicalPotential_smul hd hD ν t (smooth_integrable_finite hR.div), tensorDiv,
    physicalPotential_sum hd hD ν t (V := fun j => partialSlice j (column R j))
      (fun j => smooth_integrable_finite (smooth_partialSlice (hR.column j) j)),
    Finset.smul_sum, physicalStressPotential]
  exact Finset.sum_congr rfl fun j _ => by
    rw [physicalPotential_partialSlice_box hd hD ν t (hR.column j)]


theorem physicalL1_sum_le (hD : 0 < D) {ι : Type*} [Fintype ι] {V : ι → Slice}
    (hV : ∀ j, Integrable (V j) dx) :
    physicalL1 D (∑ j, V j) ≤ ∑ j, physicalL1 D (V j) := by
  simp only [physicalL1, Finset.sum_apply]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun j _ => (hV j).norm)]
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun j _ => (hV j).norm)) ?_) (by positivity)
  exact ae_of_all _ fun _ => norm_sum_le _ _

private theorem physicalStress_LInf (hd : 0 < d) (hD : 0 < D) (ht : 0 ≤ ν*t)
    (hR : Integrable (tensorValue R) μ) (i : ℕ) (js : List Axis) (x : Torus) :
    ‖physicalMixed D i js (physicalStressPotential D d ν μ R) t x‖ ≤
      3 * (3/π)^3 * 2^(js.length + 2*i) / d^3 * heatFactor d (ν/d^2) t (1/4) i js.length *
        ∑ j, ∫ y, ‖column R j y‖ ∂μ := by
  rw [physicalMixed_stress hd hD ν t hR, Finset.sum_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
    (physicalPotential_LInf hd hD ht (integrable_column hR j) i (js ++ [j]) x).trans_eq ?_)
  rw [List.length_append, List.length_singleton, heatFactor_succ,
    show js.length + 1 + 2*i - 1 + (1 - (js.length + 1 + 2*i)) = js.length + 2*i by omega]
  field_simp

private theorem physicalStress_estimates_columns {c : ℝ} (hc : c < 1/4) (n j : ℕ) :
    ∃ C > (0:ℝ), ∀ i ≤ n, ∀ js : List Axis, js.length = j →
      ∀ {D d ν t : ℝ}, 0 < d → 0 < D → 0 ≤ ν*t →
      ∀ {μ : Measure Torus} [SFinite μ] {R : TensorField}, Integrable (tensorValue R) μ →
        physicalL1 D (physicalMixed D i js (physicalStressPotential D d ν μ R) t) ≤
          C * heatFactor d (ν/d^2) t c i j * (∑ l, ∫ y, ‖column R l y‖ ∂μ) ∧
        ∀ x, ‖physicalMixed D i js (physicalStressPotential D d ν μ R) t x‖ ≤
          C / d^3 * heatFactor d (ν/d^2) t c i j * ∑ l, ∫ y, ‖column R l y‖ ∂μ := by
  obtain ⟨C, hC, hb⟩ := physicalPotential_estimates hc n (j+1)
  refine ⟨C, hC, ?_⟩
  intro i hi js hj D d ν t hd hD ht μ _ R hR
  have h (l : Axis) := hb i hi (js ++ [l]) (by simp [hj]) hd hD ht (integrable_column hR l)
  have hs (l : Axis) :=
    (smooth_physicalMixed_potential hd hD ν t (integrable_column hR l) i (js ++ [l])).integrable
  rw [physicalMixed_stress hd hD ν t hR]
  constructor
  · rw [Finset.mul_sum]
    refine (physicalL1_sum_le hD hs).trans (Finset.sum_le_sum fun l _ =>
      (h l).1.trans_eq ?_)
    rw [heatFactor_succ]
    field_simp
  · intro x
    rw [Finset.sum_apply, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ =>
      ((h l).2 x).trans_eq ?_)
    rw [heatFactor_succ]
    field_simp

/-- For an arbitrary matrix density, the divergence incurs an exact factor of d⁻¹, leaving the volume and characteristic time scales unchanged. -/
theorem physicalStress_estimates {c : ℝ} (hc : c < 1/4) (n j : ℕ) :
    ∃ C > (0:ℝ), ∀ i ≤ n, ∀ js : List Axis, js.length = j →
      ∀ {D d ν t : ℝ}, 0 < d → 0 < D → 0 ≤ ν*t →
      ∀ {μ : Measure Torus} [SFinite μ] {R : TensorField}, Integrable (tensorValue R) μ →
        physicalL1 D (physicalMixed D i js (physicalStressPotential D d ν μ R) t) ≤
          C * heatFactor d (ν/d^2) t c i j * tensorMass μ R ∧
        ∀ x, ‖physicalMixed D i js (physicalStressPotential D d ν μ R) t x‖ ≤
          C / d^3 * heatFactor d (ν/d^2) t c i j * tensorMass μ R := by
  obtain ⟨C, hC, hb⟩ := physicalStress_estimates_columns hc n j
  refine ⟨C * Real.sqrt 3, by positivity, ?_⟩
  intro i hi js hj D d ν t hd hD ht μ _ R hR
  obtain ⟨h₁, hmax⟩ := hb i hi js hj hd hD ht hR
  have hf := heatFactor_nonneg hd.le (ν/d^2) t c i j
  constructor
  · exact h₁.trans ((mul_le_mul_of_nonneg_left (sum_integral_column_le hR)
      (mul_nonneg hC.le hf)).trans_eq (by ring))
  · intro x
    exact (hmax x).trans ((mul_le_mul_of_nonneg_left (sum_integral_column_le hR)
      (mul_nonneg (div_nonneg hC.le (by positivity)) hf)).trans_eq (by ring))

end CriticalNS.Fourier

end Shard_HeatStress
