module

public import CriticalNS.Transport.HeatDensity
public import CriticalNS.Transport.Hill
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
有限频带上的向量势和 Leray 投影与时空微分交换。所有时间微分在
实变量上成立，故可直接用于零时刻和有符号时间增量。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory
open scoped RealInnerProductSpace Matrix

variable {m : (Axis → ℤ) → ℂ} {μ : Measure Torus} {u : Slice}

theorem iteratedDeriv_smul_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

theorem heatSymbol_deriv (r τ : ℝ) (j : Axis) (m : (Axis → ℤ) → ℂ) :
    heatSymbol r τ (derivSymbol j m) = derivSymbol j (heatSymbol r τ m) :=
  heatSymbol_derivs r τ [j] m

theorem timeSymbol_deriv (r b : ℝ) (i : ℕ) (j : Axis) (m : (Axis → ℤ) → ℂ) :
    timeSymbol r b i (derivSymbol j m) = derivSymbol j (timeSymbol r b i m) :=
  timeSymbol_derivs r b i [j] m

theorem derivsSymbol_zero_at {k : Axis → ℤ} (hk : m k = 0) (js : List Axis) :
    derivsSymbol js m k = 0 := by
  induction js with
  | nil => exact hk
  | cons j _ ih => rw [derivsSymbol, derivSymbol, ih, mul_zero]

theorem heat_time_zero_at {k : Axis → ℤ} (hk : m k = 0) (r b t : ℝ) (i : ℕ) :
    heatSymbol r (b*t) (timeSymbol r b i m) k = 0 := by
  rw [heatSymbol, timeSymbol, hk, smul_zero, smul_zero]

theorem mixedHeatSymbol_zero_at {k : Axis → ℤ} (hk : m k = 0)
    (r b t : ℝ) (i : ℕ) (js : List Axis) :
    mixedHeatSymbol r b t i js m k = 0 :=
  derivsSymbol_zero_at (heat_time_zero_at hk r b t i) js

theorem FiniteSymbol.hasDerivAt_heat_potential (hm : FiniteSymbol m) (hu : Integrable u μ)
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

theorem FiniteSymbol.hasDerivAt_heat_leray (hm : FiniteSymbol m) (hz : m 0 = 0)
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

theorem FiniteSymbol.iterated_heat_potential (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b a : ℝ) (i : ℕ) (x : Torus) :
    iteratedDeriv i (fun s => a • vectorPotential (vectorDensity (heatSymbol r (b*s) m) μ u) x) =
      fun t => a • vectorPotential (vectorDensity (heatSymbol r (b*t) (timeSymbol r b i m)) μ u) x := by
  have h := iteratedDeriv_smul_family
    (fun n s => vectorPotential (vectorDensity (heatSymbol r (b*s) (timeSymbol r b n m)) μ u) x)
    (fun n t => hm.hasDerivAt_heat_potential hu r b t n x) a i
  rw [timeSymbol_zero] at h
  exact h

theorem FiniteSymbol.iterated_heat_leray (hm : FiniteSymbol m) (hz : m 0 = 0) (hu : Integrable u μ)
    (r b a : ℝ) (i : ℕ) (x : Torus) :
    iteratedDeriv i (fun s => a • leray (vectorDensity (heatSymbol r (b*s) m) μ u) x) =
      fun t => a • leray (vectorDensity (heatSymbol r (b*t) (timeSymbol r b i m)) μ u) x := by
  have h := iteratedDeriv_smul_family
    (fun n s => leray (vectorDensity (heatSymbol r (b*s) (timeSymbol r b n m)) μ u) x)
    (fun n t => hm.hasDerivAt_heat_leray hz hu r b t n x) a i
  rw [timeSymbol_zero] at h
  exact h

theorem FiniteSymbol.mixed_smul_potential (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b a : ℝ) (i : ℕ) (js : List Axis) (x : Torus) (t : ℝ) :
    iteratedDeriv i (fun s =>
      partialsSlice js (a • vectorPotential (vectorDensity (heatSymbol r (b*s) m) μ u)) x) t =
      a • vectorPotential (vectorDensity (mixedHeatSymbol r b t i js m) μ u) x := by
  simp_rw [partialsSlice_smul (smooth_vectorPotential ((hm.heat _ _).smooth_vectorDensity hu)),
    partialsSlice_potential ((hm.heat _ _).smooth_vectorDensity hu),
    (hm.heat _ _).partials_vectorDensity hu, Pi.smul_apply, ← heatSymbol_derivs,
    (hm.derivs _).iterated_heat_potential hu, timeSymbol_derivs, heatSymbol_derivs]
  rfl

theorem FiniteSymbol.mixed_smul_leray (hm : FiniteSymbol m) (hz : m 0 = 0)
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

theorem FiniteSymbol.mixed_smul_density (hm : FiniteSymbol m) (hu : Integrable u μ)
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

theorem derivsSymbol_green (js : List Axis) (m : (Axis → ℤ) → ℂ) :
    derivsSymbol js (greenSymbol m) = greenSymbol (derivsSymbol js m) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [derivsSymbol, ih, derivsSymbol]
    funext k
    rw [derivSymbol, greenSymbol, greenSymbol, derivSymbol, mul_div_assoc]

theorem mixedHeatSymbol_green (r b t : ℝ) (i : ℕ) (js : List Axis) (m : (Axis → ℤ) → ℂ) :
    mixedHeatSymbol r b t i js (greenSymbol m) = greenSymbol (mixedHeatSymbol r b t i js m) := by
  rw [mixedHeatSymbol, mixedHeatSymbol, timeSymbol_green, heatSymbol_green, derivsSymbol_green]

theorem FiniteSymbol.mixed_potential_apply (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b t : ℝ) (i : ℕ) (js : List Axis) (x : Torus) (j : Axis) :
    vectorPotential (vectorDensity (mixedHeatSymbol r b t i js m) μ u) x j =
      vectorDensity (mixedHeatSymbol r b t i ((j+1) :: js) (greenSymbol m)) μ u x (j+2) -
      vectorDensity (mixedHeatSymbol r b t i ((j+2) :: js) (greenSymbol m)) μ u x (j+1) := by
  rw [(hm.mixed _ _ _ _ _).potential_density_apply hu,
    (hm.green.mixed _ _ _ _ _).vectorDensity_apply hu,
    (hm.green.mixed _ _ _ _ _).vectorDensity_apply hu]
  rw [← mixedHeatSymbol_green]
  rfl

theorem FiniteSymbol.mixed_leray_apply (hm : FiniteSymbol m) (hz : m 0 = 0) (hu : Integrable u μ)
    (r b t : ℝ) (i : ℕ) (js : List Axis) (x : Torus) (j : Axis) :
    leray (vectorDensity (mixedHeatSymbol r b t i js m) μ u) x j =
      vectorDensity (mixedHeatSymbol r b t i js m) μ u x j +
      ∑ l, vectorDensity (mixedHeatSymbol r b t i (j :: l :: js) (greenSymbol m)) μ u x l := by
  have h := hm.mixed r b t i js
  rw [h.leray_density_apply (mixedHeatSymbol_zero_at hz _ _ _ _ _) hu, h.vectorDensity_apply hu]
  simp_rw [(hm.green.mixed _ _ _ _ _).vectorDensity_apply hu, ← mixedHeatSymbol_green]
  rfl

theorem norm_crossVec_sq (x y : Vec) :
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

theorem FiniteSymbol.norm_mixed_potential (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b t : ℝ) (i : ℕ) (js : List Axis) (x : Torus) :
    ‖vectorPotential (vectorDensity (mixedHeatSymbol r b t i js m) μ u) x‖ ≤
      ∑ j, ‖vectorDensity (mixedHeatSymbol r b t i (j :: js) (greenSymbol m)) μ u x‖ := by
  rw [(hm.mixed _ _ _ _ _).potential_density hu, ← mixedHeatSymbol_green]
  refine (norm_curlX_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  have he := (hm.green.mixed r b t i js).partials_vectorDensity hu [j]
  exact congrArg (fun v : Slice => ‖v x‖) he

theorem FiniteSymbol.norm_mixed_leray (hm : FiniteSymbol m) (hz : m 0 = 0) (hu : Integrable u μ)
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
