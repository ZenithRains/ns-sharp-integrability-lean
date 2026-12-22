/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team

Portions adapted from OpenAI, NavierStokesAndEuler,
Euler/LinearEvolutionDeterminant.lean at f9e8bc5b38b6e212696e8a30e3e91517af887bbd.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for Lean 4.36.0. The coefficient is pointwise, and the evolution
and change of variables lemmas are independent of the flow construction.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PDE.Analysis.ODE.Flow.HigherVariation
public import PDE.Analysis.ODE.Flow.IntegralEstimates
public import CriticalNS.Foundation.HeatSobolev
public import CriticalNS.Statement
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Damped Advection Families, Jet Estimates, and Positive Spectral Weights

Monograph chapter `CriticalNS.Transport.DampedJets` consolidating 12 topological layer sections.
-/

public section
noncomputable section

section Shard_AtlasHigherEquation

/-
Extracted from PDEAtlas, PDE/Analysis/ODE/Flow/HigherEstimates.lean at c11d50e04cce483dad4da0d43d70e4bbec6150da.
Adapted for this project. Kept lines 55 to 214 and selected the required flow modules.
-/



open Set Filter Metric ContinuousLinearMap MeasureTheory
open scoped NNReal Topology Interval


namespace PDE.Analysis.ODE

universe u

section Integral

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → E → F} {a b t r : ℝ}

omit [FiniteDimensional ℝ E] in
/-! For a smooth family of order `m`, the derivatives of order `j ≤ m` at a fixed point are
continuous in time. -/
private theorem continuousOn_iteratedFDeriv_slice {m j : ℕ} (hG : IsSmoothFamilyOn m G (Icc a b))
    (hj : j ≤ m) (x : E) : ContinuousOn (fun ρ ↦ iteratedFDeriv ℝ j (G ρ) x) (Icc a b) :=
  (hG.continuousOn_iteratedFDeriv hj).comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hρ ↦ ⟨hρ, mem_univ _⟩

omit [FiniteDimensional ℝ E] in
/-- A smooth family is continuous in time at a fixed point. -/
theorem continuousOn_slice {m : ℕ} (hG : IsSmoothFamilyOn m G (Icc a b)) (x : E) :
    ContinuousOn (fun ρ ↦ G ρ x) (Icc a b) :=
  hG.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hρ ↦ ⟨hρ, mem_univ _⟩

/-- **Differentiation under the integral sign** for a smooth family of order one. -/
private theorem hasFDerivAt_integral_of_isSmoothFamilyOn
    (hG : IsSmoothFamilyOn 1 G (Icc a b)) (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) (x : E) :
    HasFDerivAt (fun y ↦ ∫ ρ in t..r, G ρ y) (∫ ρ in t..r, fderiv ℝ (G ρ) x) x := by
  have hsub : uIcc t r ⊆ Icc a b := uIcc_subset_Icc ht hr
  have hD : IsSmoothFamilyOn 0 (fun ρ y ↦ fderiv ℝ (G ρ) y) (Icc a b) :=
    (isSmoothFamilyOn_succ_iff.mp hG).2.2
  have hDc := isSmoothFamilyOn_zero_iff.mp hD
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall x 1)).exists_bound_of_continuousOn
    (hDc.mono fun (p : ℝ × E) (hp : p ∈ Icc a b ×ˢ closedBall x 1) ↦ ⟨hp.1, mem_univ _⟩)
  have hmeas {f : ℝ → F} (hf : ContinuousOn f (Icc a b)) :
      AEStronglyMeasurable f (volume.restrict (Ι t r)) :=
    (hf.aestronglyMeasurable measurableSet_Icc).mono_set (uIoc_subset_uIcc.trans hsub)
  have hmeas' {f : ℝ → E →L[ℝ] F} (hf : ContinuousOn f (Icc a b)) :
      AEStronglyMeasurable f (volume.restrict (Ι t r)) :=
    (hf.aestronglyMeasurable measurableSet_Icc).mono_set (uIoc_subset_uIcc.trans hsub)
  have hDx : ContinuousOn (fun ρ ↦ fderiv ℝ (G ρ) x) (Icc a b) :=
    hDc.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hρ ↦ ⟨hρ, mem_univ _⟩
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (a := t) (b := r) (F := fun y ρ ↦ G ρ y) (F' := fun y ρ ↦ fderiv ℝ (G ρ) y)
    (x₀ := x) (bound := fun _ ↦ C) (ball_mem_nhds x one_pos)
    (Eventually.of_forall fun z ↦ hmeas (continuousOn_slice hG z))
    ((continuousOn_slice hG x).mono hsub).intervalIntegrable
    (hmeas' hDx)
    (Eventually.of_forall fun ρ hρ z hz ↦
      hC (ρ, z) ⟨hsub (uIoc_subset_uIcc hρ), ball_subset_closedBall hz⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun ρ hρ z _ ↦
      ((hG.contDiff (hsub (uIoc_subset_uIcc hρ))).differentiable one_ne_zero z).hasFDerivAt)

/-- **Iterated differentiation under the integral sign.** For a smooth family of order `m`, the
derivatives of order `j ≤ m` of `y ↦ ∫ₜʳ G ρ y dρ` are the integrals of the derivatives. -/
private theorem iteratedFDeriv_integral_of_isSmoothFamilyOn [CompleteSpace F] {m : ℕ}
    (hG : IsSmoothFamilyOn m G (Icc a b)) (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) {j : ℕ}
    (hj : j ≤ m) (x : E) :
    iteratedFDeriv ℝ j (fun y ↦ ∫ ρ in t..r, G ρ y) x =
      ∫ ρ in t..r, iteratedFDeriv ℝ j (G ρ) x := by
  induction j generalizing F m with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toLinearIsometry.intervalIntegral_comp_comm
      fun ρ ↦ G ρ x).symm
  | succ j ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hG1 : IsSmoothFamilyOn 1 G (Icc a b) := hG.mono (by omega)
    have hD : IsSmoothFamilyOn m (fun ρ y ↦ fderiv ℝ (G ρ) y) (Icc a b) :=
      (isSmoothFamilyOn_succ_iff.mp hG).2.2
    have hfd : (fun y ↦ fderiv ℝ (fun z ↦ ∫ ρ in t..r, G ρ z) y) =
        fun y ↦ ∫ ρ in t..r, fderiv ℝ (G ρ) y :=
      funext fun y ↦ (hasFDerivAt_integral_of_isSmoothFamilyOn hG1 ht hr y).fderiv
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfd,
      ih hD (by omega)]
    have h := ((continuousMultilinearCurryRightEquiv' ℝ j E F).symm.toLinearIsometry
      ).intervalIntegral_comp_comm (a := t) (b := r) (μ := volume)
      (fun ρ ↦ iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (G ρ) y) x)
    simp only [LinearIsometryEquiv.coe_toLinearIsometry] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]

end Integral

/-! ### The equations of the derivatives of the flow maps -/

section Flow

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {v : ℝ → E → E} {Dv : ℝ → E → E →L[ℝ] E} {a b t : ℝ} {K : ℝ≥0} {m : ℕ}

omit [FiniteDimensional ℝ E] in
/-! The derivatives of order at least two of the identity vanish. -/
private theorem iteratedFDeriv_id_eq_zero {j : ℕ} (hj : 2 ≤ j) (x : E) :
    iteratedFDeriv ℝ j (fun y : E ↦ y) x = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 + 1 := ⟨j - 2, by omega⟩
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  have hfd : (fun y : E ↦ fderiv ℝ (fun z : E ↦ z) y) = fun _ ↦ ContinuousLinearMap.id ℝ E :=
    funext fun y ↦ fderiv_fun_id
  rw [hfd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i), Pi.zero_apply, map_zero]

/-- A flow line is its initial point plus the integral of the field along it. -/
private theorem IsLipschitzFieldOn.flowOn_eq_add_integral (hv : IsLipschitzFieldOn v a b K)
    (ht : t ∈ Icc a b) {r : ℝ} (hr : r ∈ Icc a b) (y : E) :
    flowOn v a b r t y = y + ∫ ρ in t..r, v ρ (flowOn v a b ρ t y) := by
  have hsub : uIcc t r ⊆ Icc a b := uIcc_subset_Icc ht hr
  have hc : ContinuousOn (fun ρ ↦ v ρ (flowOn v a b ρ t y)) (Icc a b) :=
    hv.continuousOn.comp (continuousOn_id.prodMk (hv.continuousOn_flowOn_time ht y))
      fun ρ hρ ↦ ⟨hρ, mem_univ _⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ρ hρ ↦ hv.hasDerivAt_flowOn (hsub hρ) ht y) ((hc.mono hsub).intervalIntegrable),
    hv.flowOn_self ht]
  abel

/-- The field along the flow, `(ρ, y) ↦ v ρ (flowOn v a b ρ t y)`, is a smooth family. -/
private theorem IsC1FieldOn.isSmoothFamilyOn_comp_flowOn (hv : IsC1FieldOn v Dv a b K)
    (hsm : IsSmoothFamilyOn m v (Icc a b)) (ht : t ∈ Icc a b) :
    IsSmoothFamilyOn m (fun ρ y ↦ v ρ (flowOn v a b ρ t y)) (Icc a b) :=
  hsm.comp (hv.isSmoothFamilyOn_flowOn hsm ht)

/-- **The equation of the derivatives of the flow maps.** For `j ≤ m` the derivative of order `j`
of the flow map solves `∂ᵣ D^j X(r) = D^j (v r ∘ X(r))` within `[a, b]`. -/
private theorem IsC1FieldOn.hasDerivWithinAt_iteratedFDeriv_flowOn (hv : IsC1FieldOn v Dv a b K)
    (hsm : IsSmoothFamilyOn m v (Icc a b)) (ht : t ∈ Icc a b) {j : ℕ} (hj : j ≤ m) (x : E)
    {r : ℝ} (hr : r ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ iteratedFDeriv ℝ j (flowOn v a b s t) x)
      (iteratedFDeriv ℝ j (fun y ↦ v r (flowOn v a b r t y)) x) (Icc a b) r := by
  have hL := hv.isLipschitzFieldOn
  have hG := hv.isSmoothFamilyOn_comp_flowOn hsm ht
  have hX := hv.isSmoothFamilyOn_flowOn hsm ht
  have heq (s : ℝ) (hs : s ∈ Icc a b) :
      iteratedFDeriv ℝ j (flowOn v a b s t) x = iteratedFDeriv ℝ j (fun y : E ↦ y) x +
        ∫ ρ in t..s, iteratedFDeriv ℝ j (fun y ↦ v ρ (flowOn v a b ρ t y)) x := by
    have hfun : flowOn v a b s t =
        (fun y : E ↦ y) + fun y ↦ ∫ ρ in t..s, v ρ (flowOn v a b ρ t y) :=
      funext fun y ↦ hL.flowOn_eq_add_integral ht hs y
    have hI : ContDiff ℝ j (fun y ↦ ∫ ρ in t..s, v ρ (flowOn v a b ρ t y)) := by
      simpa only [hfun, Pi.add_apply, id_eq, add_sub_cancel_left] using ((hX.contDiff hs).of_le
        (show ((j : ℕ) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) by exact_mod_cast hj)).sub contDiff_id
    rw [hfun, iteratedFDeriv_add_apply (f := fun y : E ↦ y) contDiff_id.contDiffAt
      hI.contDiffAt,
      iteratedFDeriv_integral_of_isSmoothFamilyOn hG ht hs hj x]
  have hφ := continuousOn_iteratedFDeriv_slice hG hj x
  have : Fact (r ∈ Icc a b) := ⟨hr⟩
  have h := (intervalIntegral.integral_hasDerivWithinAt_right (s := Icc a b)
    (hφ.mono (uIcc_subset_Icc ht hr)).intervalIntegrable
    (hφ.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (hφ r hr)).const_add
    (iteratedFDeriv ℝ j (fun y : E ↦ y) x)
  exact h.congr (fun s hs ↦ heq s hs) (heq r hr)

end Flow

end PDE.Analysis.ODE

end Shard_AtlasHigherEquation

section Shard_DampedBernstein

/-!
# Local Weighted Bernstein Bounds for Band-Limited Functions

Derivative estimates at x use only a polynomially growing upper bound centered
at x. The low-pass scale r may be smaller than the slow-variation scale h of
the envelope, with constants given directly by weighted moments of the
corresponding Euclidean inverse transform.
-/

namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus

private theorem weighted_bernstein {r h A : ℝ} {p : ℕ} {f : Torus → ℝ}
    (hr : 0 < r) (hh : r ≤ h) (hf : SmoothScalar f)
    (hcut : scalarMultiplier (lowSymbol r) f = f) (hA : 0 ≤ A) (x : Torus)
    (hb : ∀ y, |f y| ≤ (1 + flatDist x y / h) ^ p * A) (l : List Axis) :
    r ^ l.length * |partials l f x| ≤ kernelMoment (derivsProfile l lowProfile) p * A := by
  let K := partials l (kernel (lowSymbol r))
  have hK : Continuous K := ((finite_lowSymbol hr).smooth_kernel.partials l).continuous
  have heq : partials l f x = ∫ y, K (x-y) * f y ∂dx := by
    conv_lhs => rw [← hcut]
    unfold K
    rw [(finite_lowSymbol hr).partialXs_scalar, (finite_lowSymbol hr).partialXs_kernel,
      ((finite_lowSymbol hr).derivs l).scalar_eq_integral
        (hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have hc : Continuous (fun y => |K (x-y)| * (1 + flatDist (x-y) 0 / r) ^ p) :=
    (hK.comp (continuous_const.sub continuous_id)).abs.mul
      ((continuous_const.add (((continuous_flatDist 0).comp
        (continuous_const.sub continuous_id)).div_const r)).pow p)
  have hi := (hc.integrable_of_hasCompactSupport (μ := dx) (.of_compactSpace _)).mul_const A
  rw [mul_comm, ← le_div_iff₀ (pow_pos hr _), mul_div_right_comm]
  calc
    |partials l f x| ≤ (∫ z, |K z| * (1 + flatDist z 0 / r) ^ p ∂dx) * A := by
      rw [heq, ← Real.norm_eq_abs, ← integral_reflect (fun z => |K z| *
        (1 + flatDist z 0 / r) ^ p) x, ← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hi ?_)
      filter_upwards with y
      have hd : flatDist (x-y) 0 = flatDist x y := by
        simpa only [sub_self] using flatDist_sub x y y
      rw [Real.norm_eq_abs, abs_mul, hd, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hb y).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ _) hA)) (abs_nonneg _)
      · exact add_nonneg zero_le_one (div_nonneg (flatDist_nonneg _ _) (hr.le.trans hh))
      · exact add_le_add_right (div_le_div_of_nonneg_left (flatDist_nonneg _ _) hr hh) _
    _ ≤ _ := mul_le_mul_of_nonneg_right (weighted_partialXs_low hr p l) hA

/-! When the h-normalized frequency radius is Q, low-pass reproduction uses length scale h/Q. -/
theorem reproduced_of_bound {h Q : ℝ} {f : Torus → ℝ}
    (hh : 0 < h) (hQ : 0 < Q) (hf : SmoothScalar f)
    (hband : ∀ k, Q < ‖scaledFrequency h k‖ → mFourierCoeff (fun x => (f x : ℂ)) k = 0) :
    scalarMultiplier (lowSymbol (h / Q)) f = f := by
  refine lowSymbol_reproduces (div_pos hh hQ) hf fun k hk => hband k ?_
  have heq : ‖scaledFrequency (h / Q) k‖ = ‖scaledFrequency h k‖ / Q := by
    rw [norm_scaledFrequency (div_pos hh hQ).le, norm_scaledFrequency hh.le]
    ring
  rw [heq, lt_div_iff₀ hQ, one_mul] at hk
  exact hk

theorem weighted_bernstein_band {h Q A : ℝ} {p : ℕ} {f : Torus → ℝ}
    (hh : 0 < h) (hQ : 1 ≤ Q) (hf : SmoothScalar f)
    (hband : ∀ k, Q < ‖scaledFrequency h k‖ → mFourierCoeff (fun x => (f x : ℂ)) k = 0)
    (hA : 0 ≤ A) (x : Torus) (hb : ∀ y, |f y| ≤ (1 + flatDist x y / h) ^ p * A)
    (l : List Axis) :
    h ^ l.length * |partials l f x| ≤
      Q ^ l.length * kernelMoment (derivsProfile l lowProfile) p * A := by
  have hQ' := zero_lt_one.trans_le hQ
  have h₁ := weighted_bernstein (div_pos hh hQ') (div_le_self hh.le hQ) hf
    (reproduced_of_bound hh hQ' hf hband) hA x hb l
  have h₂ := mul_le_mul_of_nonneg_left h₁ (pow_pos hQ' l.length).le
  rwa [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hQ'.ne', ← mul_assoc] at h₂

end CriticalNS.Fourier

end Shard_DampedBernstein

section Shard_DampedDyadic

/-!
# Retained Wavelengths and Geometric Summation for the Coarse Drift

The index i starts at 0 with wavelength L/2^i. The intermediate range includes
the left endpoint and excludes the right endpoint. Geometric sums hold on
arbitrary finite subsets (including the empty set), with constants independent
of the number of wavelengths.
-/

namespace CriticalNS.Damped

open Set

variable {L r r₀ r₁ : ℝ} {J : Finset ℕ}

@[expose] def wavelength (L : ℝ) (i : ℕ) : ℝ := L / 2 ^ i

theorem wavelength_pos (hL : 0 < L) (i : ℕ) : 0 < wavelength L i :=
  div_pos hL (by positivity)

theorem wavelength_succ (L : ℝ) (i : ℕ) : wavelength L (i + 1) = wavelength L i / 2 := by
  rw [wavelength, wavelength, pow_succ]
  field_simp

theorem wavelength_le (hL : 0 ≤ L) (i : ℕ) : wavelength L i ≤ L :=
  div_le_self hL (one_le_pow₀ (by norm_num))

theorem retained_finite (L : ℝ) (hr : 0 < r) : {i : ℕ | r ≤ wavelength L i}.Finite := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (L / r) (by norm_num : (1 : ℝ) < 2)
  refine (Set.finite_Iio n).subset (fun i hi => ?_)
  change r ≤ L / 2 ^ i at hi
  change i < n
  apply lt_of_not_ge
  intro hni
  have h : 2 ^ i ≤ L / r := (le_div_iff₀ hr).mpr (by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hi)
  exact hn.not_ge ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hni).trans h)

@[expose] def retained (L r : ℝ) : Finset ℕ :=
  if hr : 0 < r then (retained_finite L hr).toFinset else ∅

theorem mem_retained (hr : 0 < r) {i : ℕ} : i ∈ retained L r ↔ r ≤ wavelength L i := by
  simp [retained, hr]

@[expose] def middle (L r₀ r₁ : ℝ) : Finset ℕ :=
  (retained L r₀).filter (fun i => wavelength L i < r₁)

theorem mem_middle (hr : 0 < r₀) {i : ℕ} : i ∈ middle L r₀ r₁ ↔
    r₀ ≤ wavelength L i ∧ wavelength L i < r₁ := by
  rw [middle, Finset.mem_filter, mem_retained hr]

private theorem retained_empty (hL : 0 ≤ L) (hr : L < r) : retained L r = ∅ := by
  ext i
  simp only [mem_retained (hL.trans_lt hr), Finset.notMem_empty, iff_false]
  exact (lt_of_le_of_lt (wavelength_le hL i) hr).not_ge

theorem split_retained {E : Type*} [AddCommMonoid E] (L : ℝ)
    (h₀ : 0 < r₀) (h₁ : r₀ ≤ r₁) (f : ℕ → E) :
    ∑ i ∈ retained L r₀, f i =
      (∑ i ∈ middle L r₀ r₁, f i) + ∑ i ∈ retained L r₁, f i := by
  have hfilter : (retained L r₀).filter (fun i => ¬wavelength L i < r₁) = retained L r₁ := by
    ext i
    rw [Finset.mem_filter, mem_retained h₀, mem_retained (h₀.trans_le h₁), not_lt,
      and_iff_right_of_imp (fun h => h₁.trans h)]
  rw [middle, ← hfilter, Finset.sum_filter_add_sum_filter_not]

section Series

variable {f : ℕ → ℝ} {q B : ℝ}

private theorem cover_Ico (hJ : J.Nonempty) (hn : ∀ i, 0 ≤ f i) :
    ∑ i ∈ J, f i ≤ ∑ i ∈ Finset.Ico (J.min' hJ) (J.max' hJ + 1), f i := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hn i)
  exact fun i hi => Finset.mem_Ico.mpr ⟨J.min'_le i hi, Nat.lt_succ_of_le (J.le_max' i hi)⟩

/-! Positive powers of the inverse wavelength increase with the index. -/
theorem sum_geometric_rising (hq : 1 < q) (hn : ∀ i, 0 ≤ f i)
    (hstep : ∀ i, f (i+1) = q * f i) (hB : 0 ≤ B) (hb : ∀ i ∈ J, f i ≤ B) :
    ∑ i ∈ J, f i ≤ q / (q - 1) * B := by
  have hq₀ := zero_lt_one.trans hq
  have hq' := sub_pos.mpr hq
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · rw [Finset.sum_empty]; positivity
  let a := J.min' hJ
  let b := J.max' hJ + 1
  have hab : a ≤ b := (J.min'_le _ (J.max'_mem hJ)).trans (Nat.le_succ _)
  refine (cover_Ico hJ hn).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hq']
  calc
    _ = ∑ i ∈ Finset.Ico a b, (f (i+1) - f i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hstep]; ring
    _ = f b - f a := Finset.sum_Ico_sub f hab
    _ ≤ f b := sub_le_self _ (hn a)
    _ ≤ q * B := by
      unfold b
      rw [hstep]
      exact mul_le_mul_of_nonneg_left (hb _ (J.max'_mem _)) hq₀.le

/-- Positive powers of the wavelength decrease with the index. -/
theorem sum_geometric_falling (hq : 1 < q) (hn : ∀ i, 0 ≤ f i)
    (hstep : ∀ i, q * f (i+1) = f i) (hB : 0 ≤ B) (hb : ∀ i ∈ J, f i ≤ B) :
    ∑ i ∈ J, f i ≤ q / (q - 1) * B := by
  have hq₀ := zero_lt_one.trans hq
  have hq' := sub_pos.mpr hq
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · rw [Finset.sum_empty]; positivity
  let a := J.min' hJ
  let b := J.max' hJ + 1
  have hab : a ≤ b := (J.min'_le _ (J.max'_mem hJ)).trans (Nat.le_succ _)
  refine (cover_Ico hJ hn).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hq']
  calc
    _ = -q * ∑ i ∈ Finset.Ico a b, (f (i+1) - f i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by linarith [hstep i]
    _ = q * (f a - f b) := by rw [Finset.sum_Ico_sub f hab]; ring
    _ ≤ q * B := mul_le_mul_of_nonneg_left
      ((sub_le_self _ (hn b)).trans (hb a (J.min'_mem _))) hq₀.le

end Series

theorem sum_middle (hL : 0 < L) (h₀ : 0 < r₀) (h₁ : 0 ≤ r₁) :
    ∑ i ∈ middle L r₀ r₁, wavelength L i ≤ 2 * r₁ := by
  have h := sum_geometric_falling (by norm_num : (1 : ℝ) < 2)
    (fun i => (wavelength_pos hL i).le)
    (fun i => by rw [wavelength_succ]; ring) h₁
    (J := middle L r₀ r₁) (fun _ hi => ((mem_middle h₀).mp hi).2.le)
  norm_num at h
  exact h

theorem sum_wavelength_sq (hL : 0 < L)
    (hJ : ∀ i ∈ J, wavelength L i ≤ r) :
    ∑ i ∈ J, (wavelength L i) ^ 2 ≤ 4 / 3 * r ^ 2 := by
  have h := sum_geometric_falling (by norm_num : (1 : ℝ) < 4)
    (fun i => sq_nonneg (wavelength L i))
    (fun i => by rw [wavelength_succ]; ring) (sq_nonneg r)
    (J := J) (fun i hi => pow_le_pow_left₀ (wavelength_pos hL i).le (hJ i hi) 2)
  norm_num at h
  exact h

theorem sum_retained_inv (hL : 0 < L) (hr : 0 < r) :
    ∑ i ∈ retained L r, (wavelength L i)⁻¹ ≤ 2 * r⁻¹ := by
  have h := sum_geometric_rising (by norm_num : (1 : ℝ) < 2)
    (fun i => (inv_pos.mpr (wavelength_pos hL i)).le)
    (fun i => by rw [wavelength_succ, inv_div, div_eq_mul_inv]) (inv_pos.mpr hr).le
    (J := retained L r) (fun i hi => inv_anti₀ hr ((mem_retained hr).mp hi))
  norm_num at h
  exact h

theorem sum_retained_inv_sq (hL : 0 < L) (hr : 0 < r) :
    ∑ i ∈ retained L r, ((wavelength L i) ^ 2)⁻¹ ≤ 4 / 3 * (r ^ 2)⁻¹ := by
  have h := sum_geometric_rising (by norm_num : (1 : ℝ) < 4)
    (fun i => (inv_pos.mpr (pow_pos (wavelength_pos hL i) 2)).le)
    (fun i => by rw [wavelength_succ, div_pow, inv_div, div_eq_mul_inv]; norm_num)
    (inv_pos.mpr (pow_pos hr 2)).le (J := retained L r)
    (fun i hi => inv_anti₀ (pow_pos hr 2)
      (pow_le_pow_left₀ hr.le ((mem_retained hr).mp hi) 2))
  norm_num at h
  exact h

end CriticalNS.Damped

end Shard_DampedDyadic

section Shard_DampedMaximum

/-!
# Maximum Principle for Finitely Many Components

The squares of weighted partial derivatives are compared individually along each
trajectory. Subtracting an arbitrarily small positive slope before taking the
space-time maximum ensures that the one-sided derivative at the right endpoint
suffices, avoiding differentiability of the absolute value across zero crossings.
-/

namespace CriticalNS.Damped

open Set Filter
open scoped Topology

variable {ι : Type*} {s t : ℝ}

private theorem slope_at_max {f : ℝ → ℝ} {q r : ℝ}
    (hr : r ∈ Ioc s t) (hmax : IsMaxOn f (Icc s t) r)
    (hd : HasDerivWithinAt f q (Icc s t) r) : 0 ≤ q := by
  have hleft : Icc s t ∈ 𝓝[<] r :=
    mem_of_superset (Icc_mem_nhdsLT hr.1) (Icc_subset_Icc_right hr.2)
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (show r ∉ Iio r by simp)).mp
    (hd.mono_of_mem_nhdsWithin hleft)
  apply ge_of_tendsto hlim
  filter_upwards [hleft, self_mem_nhdsWithin] with p hp hpr
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax hp)) (sub_nonpos.mpr (le_of_lt hpr))

/-! It suffices to control the derivative on the components currently attaining the maximum, allowing ties. -/
private theorem finite_maximum {S : Finset ι} {Y : ι → ℝ → ℝ} {A : ℝ}
    (hst : s ≤ t) (hc : ∀ i ∈ S, ContinuousOn (Y i) (Icc s t))
    (h0 : ∀ i ∈ S, Y i s ≤ A)
    (hd : ∀ i ∈ S, ∀ r ∈ Ioc s t, (∀ j ∈ S, Y j r ≤ Y i r) →
      ∃ q ≤ 0, HasDerivWithinAt (Y i) q (Icc s t) r) :
    ∀ i ∈ S, Y i t ≤ A := by
  intro i hi
  rcases hst.eq_or_lt with rfl | hst
  · exact h0 i hi
  by_contra! h
  let ε := (Y i t - A) / (2 * (t - s))
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  have hε' : ε * (2 * (t - s)) = Y i t - A :=
    div_mul_cancel₀ _ (by linarith)
  let F (j : ι) (r : ℝ) := Y j r - ε * (r - s)
  have hlarge : A < F i t := by unfold F; linarith
  have hmax (j : ι) (hj : j ∈ S) : ∃ r ∈ Icc s t, IsMaxOn (F j) (Icc s t) r :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst.le)
      ((hc j hj).sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  choose! r hr hm using hmax
  obtain ⟨j, hj, hjmax⟩ := S.exists_max_image (fun j => F j (r j)) ⟨i, hi⟩
  have hsuper : A < F j (r j) :=
    hlarge.trans_le ((hm i hi (right_mem_Icc.mpr hst.le)).trans (hjmax i hi))
  have hrs : s < r j := by
    refine lt_of_le_of_ne (hr j hj).1 ?_
    intro e
    rw [← e] at hsuper
    exact (h0 j hj).not_gt (by simpa [F] using hsuper)
  obtain ⟨q, hq, hder⟩ := hd j hj (r j) ⟨hrs, (hr j hj).2⟩ fun l hl => by
    have hle : F l (r j) ≤ F j (r j) := (hm l hl (hr j hj)).trans (hjmax l hl)
    exact (sub_le_sub_iff_right _).mp hle
  have hF : HasDerivWithinAt (F j) (q - ε * 1) (Icc s t) (r j) :=
    hder.sub (((hasDerivWithinAt_id _ _).sub_const s).const_mul ε)
  have := slope_at_max ⟨hrs, (hr j hj).2⟩ (hm j hj) hF
  linarith


/-- Suppose every component satisfies the equation with the same damping
coefficient κ. If the remainder has absolute value at most μ times the current
maximum modulus, then the full decay rate κ − μ is preserved along the trajectory. -/
private theorem damped_maximum {S : Finset ι} {Y : ι → ℝ → ℝ} {A : ℝ}
    {κ μ P : ℝ → ℝ} (hst : s ≤ t) (hP0 : P s = 0)
    (hP : ∀ r ∈ Icc s t, HasDerivWithinAt P (κ r - μ r) (Icc s t) r)
    (h0 : ∀ i ∈ S, |Y i s| ≤ A)
    (hd : ∀ i ∈ S, ∀ r ∈ Icc s t, ∃ q,
      HasDerivWithinAt (Y i) (q - κ r * Y i r) (Icc s t) r ∧
      (∀ B, (∀ j ∈ S, |Y j r| ≤ B) → |q| ≤ μ r * B)) :
    ∀ i ∈ S, Real.exp (P t) * |Y i t| ≤ A := by
  let W (i : ι) (r : ℝ) := (Real.exp (P r) * Y i r) ^ 2
  have hc (i : ι) (hi : i ∈ S) : ContinuousOn (W i) (Icc s t) := by
    intro r hr
    obtain ⟨q, hq, _⟩ := hd i hi r hr
    exact (((hP r hr).exp.mul hq).pow 2).continuousWithinAt
  have h0' (i : ι) (hi : i ∈ S) : W i s ≤ A ^ 2 := by
    simpa [W, hP0, sq_le_sq] using (h0 i hi).trans (le_abs_self A)
  have hd' (i : ι) (hi : i ∈ S) (r : ℝ) (hr : r ∈ Ioc s t)
      (hmax : ∀ j ∈ S, W j r ≤ W i r) :
      ∃ q ≤ 0, HasDerivWithinAt (W i) q (Icc s t) r := by
    have hr' := Ioc_subset_Icc_self hr
    obtain ⟨q, hq, hbound⟩ := hd i hi r hr'
    refine ⟨_, ?_, (((hP r hr').exp.mul hq).pow 2)⟩
    have hmax' (j : ι) (hj : j ∈ S) : |Y j r| ≤ |Y i r| := by
      have hw := sq_le_sq.mp (hmax j hj)
      rwa [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        mul_le_mul_iff_right₀ (Real.exp_pos _)] at hw
    have hq' : Y i r * q ≤ μ r * (Y i r) ^ 2 := calc
      _ ≤ |Y i r * q| := le_abs_self _
      _ = |Y i r| * |q| := abs_mul _ _
      _ ≤ |Y i r| * (μ r * |Y i r|) :=
        mul_le_mul_of_nonneg_left (hbound _ hmax') (abs_nonneg _)
      _ = _ := by rw [mul_left_comm, ← sq, sq_abs]
    simp only [Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    convert mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2 * (Real.exp (P r)) ^ 2 by positivity)
      (sub_nonpos.mpr hq') using 1
    ring
  intro i hi
  have hs := sq_le_sq.mp (finite_maximum hst hc h0' hd' i hi)
  rwa [abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg ((abs_nonneg _).trans (h0 i hi))] at hs

/-- Continuous-coefficient case: the exponential requires only integration along the given trajectory, with no global spatial supremum. -/
private theorem damped_integral {S : Finset ι} {Y : ι → ℝ → ℝ} {A : ℝ}
    {κ μ : ℝ → ℝ} (hst : s ≤ t) (hc : ContinuousOn (κ - μ) (Icc s t))
    (h0 : ∀ i ∈ S, |Y i s| ≤ A)
    (hd : ∀ i ∈ S, ∀ r ∈ Icc s t, ∃ q,
      HasDerivWithinAt (Y i) (q - κ r * Y i r) (Icc s t) r ∧
      (∀ B, (∀ j ∈ S, |Y j r| ≤ B) → |q| ≤ μ r * B)) :
    ∀ i ∈ S, Real.exp (∫ r in s..t, κ r - μ r) * |Y i t| ≤ A := by
  refine damped_maximum (P := fun u => ∫ r in s..u, (κ - μ) r) hst
    (intervalIntegral.integral_same) ?_ h0 hd
  intro r hr
  have : Fact (r ∈ Icc s t) := ⟨hr⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hc.mono (uIcc_subset_Icc (left_mem_Icc.mpr hst) hr)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (hc r hr)

end CriticalNS.Damped

end Shard_DampedMaximum

section Shard_FlowVolume

/-! Volume preservation via the variational equation and vanishing trace alone, allowing arbitrary initial times and degenerate closed intervals. -/

namespace CriticalNS.Flow

open Set MeasureTheory
open scoped Matrix.Norms.Elementwise

private theorem matrix_det_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ℝ → Matrix ι ι ℝ} {A : Matrix ι ι ℝ} {S : Set ℝ} {t : ℝ}
    (hX : HasDerivWithinAt X (A * X t) S t) :
    HasDerivWithinAt (fun r => (X r).det) (A.trace * (X t).det) S t := by
  let D : ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ :=
    { Matrix.detRowAlternating.toMultilinearMap with cont := continuous_id.matrix_det }
  refine ((D.hasFDerivAt (X t)).comp_hasDerivWithinAt t hX).congr_deriv ?_
  refine (D.linearDeriv_apply (fun i j => X t i j) (fun i j => (A * X t) i j)).trans ?_
  rw [Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((X t).updateRow i ((A * X t) i)).det = A i i * (X t).det
  have hrow : (A * X t) i = ∑ j, A i j • X t j := by
    ext j
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hrow, Matrix.det_updateRow_sum]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem det_deriv {J : ℝ → E →L[ℝ] E} {A : E →L[ℝ] E} {S : Set ℝ} {t : ℝ}
    (hJ : HasDerivWithinAt J (A.comp (J t)) S t) :
    HasDerivWithinAt (fun r => (J r).det)
      (LinearMap.trace ℝ E A.toLinearMap * (J t).det) S t := by
  let b := Module.finBasis ℝ E
  let C : (E →L[ℝ] E) →L[ℝ] Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have hmul : C (A.comp (J t)) = C A * C (J t) :=
    LinearMap.toMatrix_comp b b b A.toLinearMap (J t).toLinearMap
  have hdet (T : E →L[ℝ] E) : (C T).det = T.det := LinearMap.det_toMatrix b T.toLinearMap
  have htr : (C A).trace = LinearMap.trace ℝ E A.toLinearMap :=
    (LinearMap.trace_eq_matrix_trace ℝ b A.toLinearMap).symm
  have h := (C.hasFDerivAt.comp_hasDerivWithinAt t hJ).congr_deriv hmul
  simpa only [Function.comp_apply, hdet, htr] using
    (matrix_det_deriv (X := fun r => C (J r)) (A := C A) h)

private theorem det_eq_of_trace_zero {J A : ℝ → E →L[ℝ] E} {S : Set ℝ} (hS : Convex ℝ S)
    (hJ : ∀ r ∈ S, HasDerivWithinAt J ((A r).comp (J r)) S r)
    (htr : ∀ r ∈ S, LinearMap.trace ℝ E (A r).toLinearMap = 0)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) : (J t).det = (J s).det := by
  have hzero (r : ℝ) (hr : r ∈ S) : HasDerivWithinAt (fun u => (J u).det) 0 S r := by
    simpa only [htr r hr, zero_mul] using det_deriv (hJ r hr)
  have h := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hzero
    (fun _ _ => by simp) hs ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h

variable [MeasurableSpace E] [BorelSpace E]

private theorem measurePreserving_of_unit_det (μ : Measure E) [μ.IsAddHaarMeasure]
    {F : E → E} {J : E → E →L[ℝ] E} (hbij : Function.Bijective F)
    (hD : ∀ x, HasFDerivAt F (J x) x) (hdet : ∀ x, |(J x).det| = 1) :
    MeasurePreserving F μ μ := by
  have hm : Measurable F := (continuous_iff_continuousAt.mpr fun x =>
    (hD x).continuousAt).measurable
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  have h := lintegral_abs_det_fderiv_eq_addHaar_image μ (hm hs)
    (fun x _ => (hD x).hasFDerivWithinAt) hbij.injective.injOn
  rw [Measure.map_apply hm hs]
  simpa only [hdet, ENNReal.ofReal_one, setLIntegral_one,
    image_preimage_eq s hbij.surjective] using h

/-! The ordering of the initial time s and target time t is arbitrary. -/
theorem measurePreserving_of_variation (μ : Measure E) [μ.IsAddHaarMeasure]
    {F : E → E} {J A : E → ℝ → E →L[ℝ] E} {S : Set ℝ} {s t : ℝ}
    (hS : Convex ℝ S) (hs : s ∈ S) (ht : t ∈ S) (hbij : Function.Bijective F)
    (hD : ∀ x, HasFDerivAt F (J x t) x)
    (hinit : ∀ x, J x s = ContinuousLinearMap.id ℝ E)
    (hJ : ∀ x r, r ∈ S → HasDerivWithinAt (J x) ((A x r).comp (J x r)) S r)
    (htr : ∀ x r, r ∈ S → LinearMap.trace ℝ E (A x r).toLinearMap = 0) :
    MeasurePreserving F μ μ := by
  refine measurePreserving_of_unit_det μ hbij hD fun x => ?_
  rw [det_eq_of_trace_zero hS (hJ x) (htr x) hs ht, hinit,
    show (ContinuousLinearMap.id ℝ E).det = 1 from LinearMap.det_id, abs_one]

end CriticalNS.Flow

end Shard_FlowVolume

section Shard_Hill

/-! Unit Hill vortex of Lemma 2.3; the cutoff radius provides a unified expression across the sphere. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

@[expose] def axis (i : Axis) : Vec := EuclideanSpace.single i 1

@[simp] theorem axis_apply (i j : Axis) : axis i j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [axis]
  · simp [axis, h, Ne.symm h]

@[simp] theorem axis_norm (i : Axis) : ‖axis i‖ = 1 := by
  simp [EuclideanSpace.norm_eq]

@[simp] theorem inner_axis (x : Vec) (i : Axis) : ⟪x, axis i⟫ = x i := by
  simp [axis, EuclideanSpace.inner_single_right]

@[simp] theorem axis_inner (x : Vec) (i : Axis) : ⟪axis i, x⟫ = x i := by
  rw [real_inner_comm, inner_axis]

theorem inner_sum (x y : Vec) : ⟪x, y⟫ = ∑ i, x i * y i := by
  simp only [PiLp.inner_apply, Real.inner_apply]

theorem coord_le (x : Vec) (i : Axis) : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i

@[expose] def R (x : Vec) := max 1 ‖x‖
@[expose] def cut (x : Vec) := max 0 (1 - ‖x‖ ^ 2)
@[expose] def k (x : Vec) := (15 / 4 : ℝ) * cut x
@[expose] def a (x : Vec) := 3 * cut x - 1 / (2 * R x ^ 3)
@[expose] def b (x : Vec) := 3 / (2 * R x ^ 5)
@[expose] def z (ξ x : Vec) : ℝ := ⟪x, ξ⟫
@[expose] def s (ξ x : Vec) := ‖x‖ ^ 2 - z ξ x ^ 2
@[expose] def input (ξ x : Vec) := k x • ξ
@[expose] def V (ξ x : Vec) := a x • ξ + (b x * z ξ x) • x
@[expose] def pot (ξ x : Vec) := (k x - a x) * z ξ x
@[expose] def q (ξ x : Vec) := ‖V ξ x‖ ^ 2 / 2 - k x + 3 / 2 * k x * s ξ x

/-! Tensor obtained after subtracting the scalar part; each row is divergence-free. -/
@[expose] def flux (ξ : Vec) (i j : Axis) (x : Vec) : ℝ :=
  V ξ x i * V ξ x j - input ξ x i * ξ j - q ξ x * axis i j

variable {ξ x : Vec}

theorem R_one (x : Vec) : 1 ≤ R x := le_max_left _ _
theorem R_pos (x : Vec) : 0 < R x := zero_lt_one.trans_le (R_one _)
theorem norm_le_R (x : Vec) : ‖x‖ ≤ R x := le_max_right _ _

theorem cut_inside (hx : ‖x‖ ≤ 1) : cut x = 1 - ‖x‖ ^ 2 :=
  max_eq_right (by nlinarith [norm_nonneg x])

theorem cut_outside (hx : 1 ≤ ‖x‖) : cut x = 0 := max_eq_left (by nlinarith)

theorem R_inside (hx : ‖x‖ ≤ 1) : R x = 1 := max_eq_left hx
theorem R_outside (hx : 1 ≤ ‖x‖) : R x = ‖x‖ := max_eq_right hx

theorem a_inside (hx : ‖x‖ ≤ 1) : a x = 5 / 2 - 3 * ‖x‖ ^ 2 := by
  rw [a, cut_inside hx, R_inside hx]
  ring

theorem b_inside (hx : ‖x‖ ≤ 1) : b x = 3 / 2 := by rw [b, R_inside hx]; norm_num

private theorem V_inside (ξ : Vec) (hx : ‖x‖ ≤ 1) :
    V ξ x = (5 / 2 - 3 * ‖x‖ ^ 2) • ξ + (3 / 2 * z ξ x) • x := by
  rw [V, a_inside hx, b_inside hx]

private theorem V_outside (ξ : Vec) (hx : 1 ≤ ‖x‖) :
    V ξ x = (-(1 / (2 * ‖x‖ ^ 3))) • ξ + (3 / (2 * ‖x‖ ^ 5) * z ξ x) • x := by
  rw [V, a, b, cut_outside hx, R_outside hx, mul_zero, zero_sub]

theorem z_bound (hξ : ‖ξ‖ = 1) (x : Vec) : |z ξ x| ≤ ‖x‖ := by
  simpa [hξ, z] using abs_real_inner_le_norm x ξ

theorem s_eq (hξ : ‖ξ‖ = 1) (x : Vec) : s ξ x = ‖x - z ξ x • ξ‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    hξ, mul_one, sq_abs, s, z]
  ring

theorem inner_V_ξ (hξ : ‖ξ‖ = 1) (x : Vec) :
    ⟪V ξ x, ξ⟫ = a x + b x * z ξ x ^ 2 := by
  rw [V, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hξ, z]
  ring

theorem inner_V_x (ξ x : Vec) : ⟪V ξ x, x⟫ = (a x + b x * ‖x‖ ^ 2) * z ξ x := by
  rw [V, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm x ξ, z]
  ring

/-- Projection onto the same direction has a uniform positive lower bound, preventing cancellation under averaging against a nonnegative kernel. -/
theorem core_direction (hξ : ‖ξ‖ = 1) (hx : ‖x‖ ≤ 1 / 2) :
    7 / 4 ≤ ⟪V ξ x, ξ⟫ := by
  have hx' : ‖x‖ ≤ 1 := by linarith
  rw [inner_V_ξ hξ, a_inside hx', b_inside hx']
  nlinarith [norm_nonneg x, sq_nonneg (z ξ x)]

private theorem core_norm (hξ : ‖ξ‖ = 1) (hx : ‖x‖ ≤ 1 / 2) :
    7 / 4 ≤ ‖V ξ x‖ :=
  (core_direction hξ hx).trans ((le_abs_self _).trans (z_bound hξ (V ξ x)))

theorem R_continuous : Continuous R := continuous_const.max continuous_norm
theorem cut_continuous : Continuous cut :=
  continuous_const.max (continuous_const.sub (continuous_norm.pow 2))
theorem k_continuous : Continuous k := continuous_const.mul cut_continuous
private theorem a_continuous : Continuous a :=
  (continuous_const.mul cut_continuous).sub
    (continuous_const.div (continuous_const.mul (R_continuous.pow 3))
      (fun x => by have := R_pos x; positivity))
theorem b_continuous : Continuous b :=
  continuous_const.div (continuous_const.mul (R_continuous.pow 5))
    (fun x => by have := R_pos x; positivity)
theorem z_continuous (ξ : Vec) : Continuous (z ξ) := continuous_id.inner continuous_const
theorem s_continuous (ξ : Vec) : Continuous (s ξ) :=
  (continuous_norm.pow 2).sub ((z_continuous ξ).pow 2)
theorem input_continuous (ξ : Vec) : Continuous (input ξ) := k_continuous.smul continuous_const
theorem V_continuous (ξ : Vec) : Continuous (V ξ) :=
  (a_continuous.smul continuous_const).add
    ((b_continuous.mul (z_continuous ξ)).smul continuous_id)
theorem pot_continuous (ξ : Vec) : Continuous (pot ξ) :=
  (k_continuous.sub a_continuous).mul (z_continuous ξ)
theorem q_continuous (ξ : Vec) : Continuous (q ξ) :=
  ((((V_continuous ξ).norm.pow 2).div_const _).sub k_continuous).add
    ((continuous_const.mul k_continuous).mul (s_continuous ξ))

theorem flux_continuous (ξ : Vec) (i j : Axis) : Continuous (flux ξ i j) := by
  have hv (l : Axis) : Continuous (fun x => V ξ x l) :=
    (EuclideanSpace.proj l).continuous.comp (V_continuous ξ)
  have hi : Continuous (fun x => input ξ x i) :=
    (EuclideanSpace.proj i).continuous.comp (input_continuous ξ)
  exact (((hv i).mul (hv j)).sub (hi.mul continuous_const)).sub
    ((q_continuous ξ).mul continuous_const)

private theorem V_sq (hξ : ‖ξ‖ = 1) (x : Vec) :
    ‖V ξ x‖ ^ 2 = a x ^ 2 + (2 * a x * b x + b x ^ 2 * ‖x‖ ^ 2) * z ξ x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv => lhs; rhs; rw [V]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_V_ξ hξ, inner_V_x]
  ring

private theorem q_inside (hξ : ‖ξ‖ = 1) (hx : ‖x‖ ≤ 1) :
    q ξ x = (15 * s ξ x - 9 * s ξ x ^ 2 + 9 * z ξ x ^ 4 - 5) / 8 := by
  rw [q, V_sq hξ, a_inside hx, b_inside hx, k, cut_inside hx, s]
  ring

private theorem q_outside (hξ : ‖ξ‖ = 1) (hx : 1 ≤ ‖x‖) :
    q ξ x = (‖x‖ ^ 2 + 3 * z ξ x ^ 2) / (8 * ‖x‖ ^ 8) := by
  have h : 0 < ‖x‖ := zero_lt_one.trans_le hx
  rw [q, V_sq hξ, a, b, k, cut_outside hx, R_outside hx]
  field_simp
  ring

private theorem q_trace (hξ : ‖ξ‖ = 1) (hx : ‖x‖ = 1) :
    q ξ x = 1 / 2 - 3 * s ξ x / 8 := by
  rw [q_outside hξ hx.ge, s, hx]
  ring

private theorem input_support (ξ : Vec) : tsupport (input ξ) ⊆ Metric.closedBall (0 : Vec) 1 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  exact hx (by simp [input, k, cut_outside h.le])

theorem input_compact (ξ : Vec) : HasCompactSupport (input ξ) :=
  (isCompact_closedBall (0 : Vec) 1).of_isClosed_subset (isClosed_tsupport _) (input_support ξ)

theorem k_nonneg (x : Vec) : 0 ≤ k x := mul_nonneg (by norm_num) (le_max_left _ _)

theorem norm_input (hξ : ‖ξ‖ = 1) (x : Vec) : ‖input ξ x‖ = k x := by
  rw [input, norm_smul, hξ, mul_one, Real.norm_of_nonneg (k_nonneg x)]


end CriticalNS.Hill

end Shard_Hill

section Shard_PositiveSpectrum

/-! Taking the squared modulus of the Fourier transform of the low-pass cutoff yields a nonnegative Schwartz function of spectral radius 4. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate Convolution SchwartzMap

@[expose] def bump : 𝓢(Vec, ℂ) := compactSupport_lowProfile.toSchwartzMap smooth_lowProfile

@[expose] def seed (x : Vec) : ℝ := ‖𝓕 lowProfile x‖^2

@[expose] def seedSpectrum : 𝓢(Vec, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) bump bump

theorem seed_nonneg (x : Vec) : 0 ≤ seed x := sq_nonneg _

private theorem conj_low (x : Vec) : conj (𝓕 lowProfile x) = 𝓕 lowProfile x := by
  have he : 𝓕⁻ lowProfile = 𝓕 lowProfile := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    congr 1
    funext z
    rw [lowProfile, lowProfile, cutoff_eq, cutoff_eq, norm_neg]
  refine Eq.trans (b := 𝓕⁻ lowProfile x) ?_ (congrFun he x)
  rw [Real.fourier_eq', ← integral_conj, Real.fourierInv_eq']
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [smul_eq_mul, lowProfile, ← Complex.exp_conj, map_ofNat]

private theorem seed_as_fourier : (fun x => (seed x : ℂ)) = (𝓕 seedSpectrum : 𝓢(Vec, ℂ)) := by
  rw [seedSpectrum, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply]
  funext x
  change (↑(‖𝓕 lowProfile x‖ ^ 2) : ℂ) = 𝓕 lowProfile x * 𝓕 lowProfile x
  rw [Complex.ofReal_pow, ← Complex.conj_mul', conj_low]

theorem seed_continuous : Continuous seed :=
  (show Continuous (𝓕 lowProfile) from (𝓕 bump).continuous).norm.pow 2

theorem seed_zero : 0 < seed 0 := by
  have hpos : 0 < ∫ z, cutoff z :=
    smooth_cutoff.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero compactSupport_cutoff
      cutoff_nonneg (x := 0) (by rw [(cutoff_eq_one_iff _).mpr (by simp)]; norm_num)
  have he : 𝓕 lowProfile 0 = ↑(∫ z, cutoff z) := by
    simp [Real.fourier_eq', lowProfile, integral_complex_ofReal]
  rw [seed, he, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  exact pow_pos hpos _

theorem integrable_seed_moment (p : ℕ) : Integrable (fun x => seed x * (1+‖x‖)^p) := by
  have hi := integrable_weighted_schwartz (𝓕 seedSpectrum) 1 p
  simp_rw [← seed_as_fourier, Complex.norm_real, Real.norm_of_nonneg (seed_nonneg _), one_mul] at hi
  exact hi

theorem integrable_seed : Integrable seed := by simpa using integrable_seed_moment 0

private theorem seedSpectrum_zero {z : Vec} (hz : 4 ≤ ‖z‖) : seedSpectrum z = 0 := by
  rw [seedSpectrum, SchwartzMap.convolution_apply]
  change (∫ u, lowProfile u * lowProfile (z-u)) = 0
  have he (u : Vec) : lowProfile u * lowProfile (z-u) = 0 := by
    rcases le_total 2 ‖u‖ with hu | hu
    · simp [lowProfile, (cutoff_eq_zero_iff u).mpr hu]
    · have hb : 2 ≤ ‖z-u‖ := by linarith [norm_sub_norm_le z u]
      simp [lowProfile, (cutoff_eq_zero_iff _).mpr hb]
  simp_rw [he, integral_zero]

theorem seed_band {ξ : Vec} (h : 4 ≤ ‖ξ‖) : 𝓕 (fun y => (seed y : ℂ)) ξ = 0 := by
  rw [seed_as_fourier]
  have he := Real.fourierInv_eq_fourier_neg ((𝓕 seedSpectrum : 𝓢(Vec, ℂ))) (-ξ)
  rw [neg_neg, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq] at he
  rw [← he]
  exact seedSpectrum_zero (by rwa [norm_neg])

end CriticalNS.Scheme

end Shard_PositiveSpectrum

section Shard_DampedFamily

/-!
# Spatially Smooth Families Continuous in Time

Time integration is treated as a linear equation depending on spatial
parameters, and the inverse variation is likewise governed by a linear equation.
Both steps rely only on smooth dependence for linear equations, avoiding global
Lipschitz exponents in quantitative estimates.
-/

namespace CriticalNS.Damped

open Set MeasureTheory ContinuousLinearMap PDE.Analysis PDE.Analysis.ODE
open scoped NNReal

variable {a b s t : ℝ} {n : ℕ}

section Primitive

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G H : ℝ → E → F}

/-! Only continuity in time is required; either endpoint may serve as basepoint or target. -/
theorem primitive_deriv {g : ℝ → F} [CompleteSpace F] (hg : ContinuousOn g (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => ∫ z in s..r, g z) (g t) (Icc a b) t := by
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hg.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)

theorem smooth_primitive [FiniteDimensional ℝ F] (hG : IsSmoothFamilyOn n G (Icc a b))
    (hs : s ∈ Icc a b) :
    IsSmoothFamilyOn n (fun t x => ∫ r in s..t, G r x) (Icc a b) := by
  let A (_ : ℝ) (_ : E) := (0 : F →L[ℝ] F)
  have hA : IsSmoothFamilyOn n A (Icc a b) := isSmoothFamilyOn_const contDiff_const
  have hK : ∀ r ∈ Icc a b, ∀ x, ‖A r x‖ ≤ ((0 : ℝ≥0) : ℝ) := by simp [A]
  refine (isSmoothFamilyOn_linearFlowOn hA hG hK hs (contDiff_const (c := (0 : F)))).congr
    (fun t ht => ?_)
  funext x
  symm
  refine (isLipschitzFieldOn_linear hA.continuousOn hG.continuousOn hK x
    ).eq_flowOn_of_hasDerivWithinAt subset_rfl hs
      (γ := fun t => ∫ r in s..t, G r x) intervalIntegral.integral_same ?_ t ht
  intro r hr
  simpa only [A, zero_apply, zero_add] using
    primitive_deriv (continuousOn_slice hG x) hs hr

/-- Commutation of spatial and time differentiation: it suffices that the given right-hand side be spatially differentiable with jointly continuous first derivative. -/
theorem time_deriv_fderiv [CompleteSpace F] (hG : IsSmoothFamilyOn 1 G (Icc a b))
    (hH : ∀ r ∈ Icc a b, Differentiable ℝ (H r))
    (heq : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => H z x) (G r x) (Icc a b) r)
    (ht : t ∈ Icc a b) (x : E) :
    HasDerivWithinAt (fun r => fderiv ℝ (H r) x) (fderiv ℝ (G t) x) (Icc a b) t := by
  have hrep (r : ℝ) (hr : r ∈ Icc a b) :
      H r = fun y => H t y + ∫ z in t..r, G z y := by
    funext y
    let Z (u : ℝ) := H u y - ∫ z in t..u, G z y
    have hd (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt Z 0 (Icc a b) u := by
      rw [← sub_self (G u y)]
      exact (heq y u hu).sub (primitive_deriv (continuousOn_slice hG y) ht hu)
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := 0) hd (fun _ _ => by simp) ht hr
    have hz : Z r = Z t := by
      simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h
    simpa only [Z, intervalIntegral.integral_same, sub_zero, sub_eq_iff_eq_add] using hz
  have hF (r : ℝ) (hr : r ∈ Icc a b) :
      fderiv ℝ (H r) x = fderiv ℝ (H t) x + ∫ z in t..r, fderiv ℝ (G z) x := by
    conv_lhs => rw [hrep r hr]
    exact ((hH t ht x).hasFDerivAt.add (hasFDerivAt_integral_of_isSmoothFamilyOn
      hG ht hr x)).fderiv
  have hD := (isSmoothFamilyOn_succ_iff.mp hG).2.2
  exact ((primitive_deriv (continuousOn_slice hD x) ht ht).const_add
    (fderiv ℝ (H t) x)).congr_of_mem hF ht

end Primitive

section Flow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {v : ℝ → E → E} {Dv : ℝ → E → E →L[ℝ] E} {K : ℝ≥0}

/-- With fixed initial time, the inverse variation depending on the terminal time is smooth in the parameter space. -/
private theorem smooth_inverse_variation (hv : IsC1FieldOn v Dv a b K)
    (hsm : IsSmoothFamilyOn (n + 1) v (Icc a b)) (hs : s ∈ Icc a b) :
    IsSmoothFamilyOn n
      (fun t x => variationOn v Dv a b s t (flowOn v a b t s x)) (Icc a b) := by
  let A (r : ℝ) (x : E) :=
    -(compL ℝ E E E).flip (Dv r (flowOn v a b r s x))
  let B (_ : ℝ) (_ : E) := (0 : E →L[ℝ] E)
  have hDv : IsSmoothFamilyOn n Dv (Icc a b) :=
    (isSmoothFamilyOn_succ_iff.mp hsm).2.2.congr fun r hr =>
      funext fun y => (hv.hasFDerivAt r hr y).fderiv
  have hX := hv.isSmoothFamilyOn_flowOn (hsm.mono (Nat.le_succ _)) hs
  have hA : IsSmoothFamilyOn n A (Icc a b) := by
    exact IsSmoothFamilyOn.clm_comp (Q := E →L[ℝ] E) (R := (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E)
      (-(compL ℝ E E E).flip) (hDv.comp hX)
  have hB : IsSmoothFamilyOn n B (Icc a b) := isSmoothFamilyOn_const contDiff_const
  have hK : ∀ r ∈ Icc a b, ∀ x, ‖A r x‖ ≤ K := by
    intro r hr x
    unfold A
    rw [norm_neg]
    exact (norm_compL_flip_le (F := E) _).trans (hv.norm_le r hr _)
  refine (isSmoothFamilyOn_linearFlowOn hA hB hK hs
    (contDiff_const (c := ContinuousLinearMap.id ℝ E))).congr (fun t ht => ?_)
  funext x
  symm
  refine (isLipschitzFieldOn_linear hA.continuousOn hB.continuousOn hK x
    ).eq_flowOn_of_hasDerivWithinAt subset_rfl hs
      (γ := fun r => variationOn v Dv a b s r (flowOn v a b r s x))
      (hv.variationOn_self hs _) ?_ t ht
  intro r hr
  change HasDerivWithinAt _ (_ + (0 : E →L[ℝ] E)) _ _
  rw [add_zero]
  exact hv.hasDerivWithinAt_variationOn_inverse hr hs x

/-- With fixed terminal time, the backward characteristic map likewise forms a spatially smooth family up to order n. -/
theorem smooth_flow_initial (hv : IsC1FieldOn v Dv a b K)
    (hsm : IsSmoothFamilyOn n v (Icc a b)) (hs : s ∈ Icc a b) :
    IsSmoothFamilyOn n (fun t x => flowOn v a b s t x) (Icc a b) := by
  induction n with
  | zero =>
    rw [isSmoothFamilyOn_zero_iff]
    exact hv.isLipschitzFieldOn.continuousOn_flowOn.comp
      (continuousOn_const.prodMk (continuousOn_fst.prodMk continuousOn_snd))
      (fun q hq => ⟨hs, hq.1, mem_univ _⟩)
  | succ n ih =>
    have hX := ih (hsm.mono (Nat.le_succ n))
    rw [isSmoothFamilyOn_succ_iff]
    refine ⟨fun r hr x => (hv.hasFDerivAt_flowOn hs hr x).differentiableAt,
      hX.continuousOn, ((smooth_inverse_variation hv hsm hs).comp hX).congr (fun r hr => ?_)⟩
    funext x
    rw [hv.isLipschitzFieldOn.flowOn_flowOn_self hs hr, (hv.hasFDerivAt_flowOn hs hr x).fderiv]

/-- Commutation formula for the material derivative and spatial differentiation,
exchanging only the given time derivative with first-order spatial
differentiation without differentiating the drift in time. -/
theorem material_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {G H : ℝ → E → F}
    (hv : IsC1FieldOn v Dv a b K) (hsm : IsSmoothFamilyOn 1 v (Icc a b))
    (hs : s ∈ Icc a b) (hG : IsSmoothFamilyOn 1 G (Icc a b))
    (hH : ∀ r ∈ Icc a b, Differentiable ℝ (H r))
    (heq : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt
      (fun z => H z (flowOn v a b z s x)) (G r (flowOn v a b r s x)) (Icc a b) r)
    (x : E) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => fderiv ℝ (H r) (flowOn v a b r s x))
      (fderiv ℝ (G t) (flowOn v a b t s x) -
        (fderiv ℝ (H t) (flowOn v a b t s x)).comp (Dv t (flowOn v a b t s x)))
      (Icc a b) t := by
  let X (r : ℝ) := flowOn v a b r s
  let W (r : ℝ) := variationOn v Dv a b s r (X r x)
  have hX := hv.isSmoothFamilyOn_flowOn hsm hs
  have hder := time_deriv_fderiv (H := fun r => H r ∘ X r) (hG.comp hX)
    (fun r hr => (hH r hr).comp (fun y => (hv.hasFDerivAt_flowOn hr hs y).differentiableAt))
    heq ht x
  have hcomp (r : ℝ) (hr : r ∈ Icc a b) (g : E → F) (hg : Differentiable ℝ g) :
      (fderiv ℝ (g ∘ X r) x).comp (W r) = fderiv ℝ g (X r x) := by
    rw [fderiv_comp x (hg _) (hv.hasFDerivAt_flowOn hr hs x).differentiableAt,
      (hv.hasFDerivAt_flowOn hr hs x).fderiv, ContinuousLinearMap.comp_assoc,
      hv.variationOn_comp_variationOn_flowOn hr hs, ContinuousLinearMap.comp_id]
  have h := hder.clm_comp (hv.hasDerivWithinAt_variationOn_inverse ht hs x)
  change HasDerivWithinAt (fun r => (fderiv ℝ (H r ∘ X r) x).comp (W r))
    ((fderiv ℝ (G t ∘ X t) x).comp (W t) +
      (fderiv ℝ (H t ∘ X t) x).comp (-(W t).comp (Dv t (X t x)))) _ _ at h
  rw [hcomp t ht _ ((hG.contDiff ht).differentiable (by simp)),
    ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.comp_assoc,
    hcomp t ht _ (hH t ht), ← sub_eq_add_neg] at h
  exact h.congr_of_mem (fun r hr => (hcomp r hr _ (hH r hr)).symm) ht

end Flow

end CriticalNS.Damped

end Shard_DampedFamily

section Shard_DampedJets

/-!
# Spatial Commutation Remainder for Damped Transport

Each spatial derivative is weighted by the same length w. Ordered derivative
lists record the differentiation order, distributing the product rule step by
step and bounding all terms at the same point via two local upper bounds,
without spatial maxima or regularized absolute values.
-/

namespace CriticalNS.Damped

open Hill
open scoped ContDiff

variable {w : ℝ} {f g : Vec → ℝ} {v : Vec → Vec}

/-! Single-step scaled partial derivative. -/
@[expose] def step (w : ℝ) (i : Axis) (f : Vec → ℝ) (x : Vec) : ℝ :=
  w * fderiv ℝ f x (axis i)

/-- Derivatives applied from right to left, weighted by the corresponding power of w at each order. -/
@[expose] def jet (w : ℝ) : List Axis → (Vec → ℝ) → Vec → ℝ
  | [] => id
  | i :: l => fun f => step w i (jet w l f)

@[simp] theorem jet_nil (w : ℝ) (f : Vec → ℝ) : jet w [] f = f := rfl

theorem jet_cons (w : ℝ) (i : Axis) (l : List Axis) (f : Vec → ℝ) :
    jet w (i :: l) f = step w i (jet w l f) := rfl

theorem jet_append (w : ℝ) (l m : List Axis) (f : Vec → ℝ) :
    jet w (l ++ m) f = jet w l (jet w m f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append, jet_cons, jet_cons, ih]

theorem smooth_step (hf : ContDiff ℝ ∞ f) (w : ℝ) (i : Axis) :
    ContDiff ℝ ∞ (step w i f) :=
  contDiff_const.mul ((hf.fderiv_right (by simp)).clm_apply contDiff_const)

theorem smooth_jet (hf : ContDiff ℝ ∞ f) (w : ℝ) (l : List Axis) :
    ContDiff ℝ ∞ (jet w l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact smooth_step ih w i

theorem smooth_coord (hv : ContDiff ℝ ∞ v) (j : Axis) :
    ContDiff ℝ ∞ (fun x => v x j) :=
  (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).contDiff.comp hv

theorem jet_const_mul (hf : ContDiff ℝ ∞ f) (w : ℝ) (l : List Axis) (c : ℝ) :
    jet w l (fun x => c * f x) = fun x => c * jet w l f x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [jet_cons, jet_cons, ih]
    funext x
    rw [step, step, fderiv_const_mul ((smooth_jet hf w l).differentiable (by simp) x)]
    exact mul_left_comm _ _ _

theorem jet_scale (hf : ContDiff ℝ ∞ f) (w z : ℝ) (l : List Axis) :
    jet (w * z) l f = fun x => w ^ l.length * jet z l f x := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [jet_cons, jet_cons, ih]
    funext x
    rw [step, step, fderiv_const_mul ((smooth_jet hf z l).differentiable (by simp) x),
      smul_apply, smul_eq_mul, List.length_cons, pow_succ]
    ring

theorem jet_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : ℝ) (l : List Axis) :
    jet w l (f + g) = jet w l f + jet w l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [jet_cons, jet_cons, jet_cons, ih]
    funext x
    rw [Pi.add_apply, step, step, step,
      fderiv_add ((smooth_jet hf w l).differentiable (by simp) x)
        ((smooth_jet hg w l).differentiable (by simp) x),
      add_apply, mul_add]

theorem jet_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : ℝ) (l : List Axis) :
    jet w l (f - g) = jet w l f - jet w l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [jet_cons, jet_cons, jet_cons, ih]
    funext x
    rw [Pi.sub_apply, step, step, step,
      fderiv_sub ((smooth_jet hf w l).differentiable (by simp) x)
        ((smooth_jet hg w l).differentiable (by simp) x),
      sub_apply, mul_sub]

theorem jet_sum {ι : Type*} {S : Finset ι} {u : ι → Vec → ℝ}
    (hu : ∀ i ∈ S, ContDiff ℝ ∞ (u i)) (w : ℝ) (l : List Axis) :
    jet w l (∑ i ∈ S, u i) = ∑ i ∈ S, jet w l (u i) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [jet_cons, ih]
    funext x
    simp only [jet_cons, step, fderiv_sum (fun i hi =>
      (smooth_jet (hu i hi) w l).differentiable (by simp) x),
      sum_apply, Finset.mul_sum, Finset.sum_apply]

theorem step_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : ℝ) (i : Axis) :
    step w i (f * g) = (step w i f) * g + f * (step w i g) := by
  funext x
  simp only [step, Pi.add_apply, Pi.mul_apply, fderiv_mul (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x), add_apply,
    smul_apply, smul_eq_mul]
  ring

/-- Binomial sum: the index j carries coefficient C(n, j), recursively preserving the input constant at each order. -/
@[expose] def binomial (P : ℕ → ℝ) : ℕ → ℝ
  | 0 => P 0
  | n + 1 => binomial (fun j => P (j + 1)) n + binomial P n

private theorem binomial_le {P Q : ℕ → ℝ} (n : ℕ) (h : ∀ j ≤ n, P j ≤ Q j) :
    binomial P n ≤ binomial Q n := by
  induction n generalizing P Q with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [binomial, binomial]
    exact add_le_add (ih fun j hj => h _ (Nat.succ_le_succ hj))
      (ih fun j hj => h _ (by omega))

private theorem binomial_const (C : ℝ) (n : ℕ) : binomial (fun _ => C) n = 2 ^ n * C := by
  induction n with
  | zero => simp [binomial]
  | succ n ih => rw [binomial, ih, pow_succ]; ring

/-- Product estimate using a uniform bound across all orders for the second factor. -/
private theorem jet_mul_le {P : ℕ → ℝ} {Q : ℝ} {x : Vec}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (l : List Axis)
    (hp : ∀ m : List Axis, m.length ≤ l.length → |jet w m f x| ≤ P m.length)
    (hq : ∀ m : List Axis, m.length ≤ l.length → |jet w m g x| ≤ Q) :
    |jet w l (f * g) x| ≤ binomial P l.length * Q := by
  induction l using List.reverseRecOn generalizing f g P with
  | nil =>
    rw [jet_nil, Pi.mul_apply, abs_mul, List.length_nil, binomial]
    exact mul_le_mul (hp [] le_rfl) (hq [] le_rfl) (abs_nonneg _)
      ((abs_nonneg _).trans (hp [] le_rfl))
  | append_singleton l i ih =>
    simp only [List.length_append, List.length_singleton] at hp hq ⊢
    rw [jet_append, jet_cons, jet_nil, step_mul hf hg,
      jet_add (f := step w i f * g) (g := f * step w i g)
        ((smooth_step hf w i).mul hg) (hf.mul (smooth_step hg w i)),
      Pi.add_apply]
    have h₁ := ih (P := fun j => P (j + 1)) (smooth_step hf w i) hg (fun m hm => by
      simpa only [jet_append, jet_cons, jet_nil, List.length_append, List.length_singleton] using hp (m ++ [i]) (by simp [hm]))
        (fun m hm => hq _ (by omega))
    have h₂ := ih (P := P) hf (smooth_step hg w i) (fun m hm => hp _ (by omega)) (fun m hm => by
      simpa only [jet_append, jet_cons, jet_nil, List.length_append, List.length_singleton] using hq (m ++ [i]) (by simp [hm]))
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [binomial, add_mul]

/-- The two sequences correspond to the damping and the drift, both indexed
starting from first-order derivatives. The first index counts already-commuted
derivatives, and the second counts subsequently applied derivatives. -/
@[expose] def loss (S V : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, m => loss S V n (m + 1) + binomial S m + 3 * binomial V m

private theorem loss_le {S V S' V' : ℕ → ℝ} (n m : ℕ)
    (hS : ∀ j < n + m, S j ≤ S' j) (hV : ∀ j < n + m, V j ≤ V' j) :
    loss S V n m ≤ loss S' V' n m := by
  induction n generalizing m with
  | zero => exact le_rfl
  | succ n ih =>
    rw [loss, loss]
    exact add_le_add (add_le_add (ih _ (fun j hj => hS j (by omega))
      (fun j hj => hV j (by omega))) (binomial_le _ fun j hj => hS j (by omega)))
      (mul_le_mul_of_nonneg_left (binomial_le _ fun j hj => hV j (by omega)) (by norm_num))

private theorem loss_const (S V : ℝ) (n m : ℕ) :
    loss (fun _ => S) (fun _ => V) n m = 2 ^ m * (2 ^ n - 1) * (S + 3 * V) := by
  induction n generalizing m with
  | zero => simp [loss]
  | succ n ih =>
    rw [loss, ih, binomial_const, binomial_const, pow_succ, pow_succ]
    ring

/-- Commutation remainder between scaled spatial derivatives and the drift-damping operator; the drift term shifts the weight to the next derivative order of the solution. -/
@[expose] def remainder (w : ℝ) (v : Vec → Vec) (κ f : Vec → ℝ) :
    List Axis → Vec → ℝ
  | [] => 0
  | i :: l =>
    step w i (remainder w v κ f l) - step w i κ * jet w l f -
      ∑ j : Axis, step 1 i (fun x => v x j) * jet w (j :: l) f

variable {κ : Vec → ℝ}

theorem smooth_sum {ι : Type*} {S : Finset ι} {u : ι → Vec → ℝ}
    (hu : ∀ i ∈ S, ContDiff ℝ ∞ (u i)) : ContDiff ℝ ∞ (∑ i ∈ S, u i) := by
  have h : (∑ i ∈ S, u i) = fun x => ∑ i ∈ S, u i x := by
    funext x
    exact Finset.sum_apply x S u
  rw [h]
  exact ContDiff.sum hu

theorem smooth_remainder (hv : ContDiff ℝ ∞ v) (hκ : ContDiff ℝ ∞ κ)
    (hf : ContDiff ℝ ∞ f) (w : ℝ) (l : List Axis) :
    ContDiff ℝ ∞ (remainder w v κ f l) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih =>
    rw [remainder]
    refine ContDiff.sub (ContDiff.sub (smooth_step ih w i)
      ((smooth_step hκ w i).mul (smooth_jet hf w l))) ?_
    exact smooth_sum fun j _ =>
      (smooth_step (smooth_coord hv j) 1 i).mul (smooth_jet hf w (j :: l))

private theorem jet_zero (w : ℝ) (l : List Axis) : jet w l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [jet_cons, ih]
    funext x
    simp [step]

/-- Pointwise commutation bound: S and V need only control the first- and
higher-order derivatives of the damping and drift at that point. The index m is
used for induction and is taken empty in applications. -/
theorem jet_remainder_le {x : Vec} {S V : ℕ → ℝ} {B : ℝ}
    (hv : ContDiff ℝ ∞ v) (hκ : ContDiff ℝ ∞ κ) (hf : ContDiff ℝ ∞ f)
    (l m : List Axis)
    (hs : ∀ i (p : List Axis), p.length < l.length + m.length →
      |jet w p (step w i κ) x| ≤ S p.length)
    (hu : ∀ i j (p : List Axis), p.length < l.length + m.length →
      |jet w p (step 1 i (fun y => v y j)) x| ≤ V p.length)
    (hB : ∀ p : List Axis, p.length ≤ l.length + m.length → |jet w p f x| ≤ B) :
    |jet w m (remainder w v κ f l) x| ≤ loss S V l.length m.length * B := by
  induction l generalizing m with
  | nil => simp [remainder, jet_zero, loss]
  | cons i l ih =>
    rw [remainder, List.length_cons, loss]
    simp only [List.length_cons] at hs hu hB
    let L (j : Axis) := step 1 i (fun y => v y j) * jet w (j :: l) f
    have hL (j : Axis) (_ : j ∈ Finset.univ) : ContDiff ℝ ∞ (L j) :=
      (smooth_step (smooth_coord hv j) 1 i).mul (smooth_jet hf w (j :: l))
    have hR := smooth_step (smooth_remainder hv hκ hf w l) w i
    have hK : ContDiff ℝ ∞ (step w i κ * jet w l f) :=
      (smooth_step hκ w i).mul (smooth_jet hf w l)
    rw [jet_sub (f := step w i (remainder w v κ f l) - step w i κ * jet w l f)
        (hR.sub hK) (smooth_sum hL), jet_sub hR hK, jet_sum hL,
      Pi.sub_apply, Pi.sub_apply, Finset.sum_apply, add_mul, add_mul]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
    · have h := ih (m ++ [i])
        (fun a p hp => hs a p (by simp only [List.length_append, List.length_singleton] at hp; omega))
        (fun a b p hp => hu a b p (by simp only [List.length_append, List.length_singleton] at hp; omega))
        (fun p hp => hB p (by simp only [List.length_append, List.length_singleton] at hp; omega))
      simpa only [List.length_append, List.length_singleton, jet_append, jet_cons, jet_nil] using h
    · refine jet_mul_le (smooth_step hκ w i) (smooth_jet hf w l) m
        (fun p hp => hs i p (by omega)) (fun p hp => ?_)
      rw [← jet_append]
      exact hB _ (by rw [List.length_append]; omega)
    · have hj (j : Axis) (_ : j ∈ Finset.univ) :
          |jet w m (L j) x| ≤ binomial V m.length * B := by
        refine jet_mul_le (smooth_step (smooth_coord hv j) 1 i) (smooth_jet hf w (j :: l)) m
          (fun p hp => hu i j p (by omega)) (fun p hp => ?_)
        rw [← jet_append]
        exact hB _ (by rw [List.length_append, List.length_cons]; omega)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hj).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, Nat.cast_ofNat,
        mul_assoc]


/-- Reindexing directly exposes the increment in coefficients from order n to order n + 1. -/
private theorem loss_succ (S V : ℕ → ℝ) (n m : ℕ) :
    loss S V (n + 1) m =
      loss S V n m + binomial S (n + m) + 3 * binomial V (n + m) := by
  induction n generalizing m with
  | zero => simp [loss]
  | succ n ih =>
    rw [loss, ih, show loss S V (n + 1) m =
      loss S V n (m + 1) + binomial S m + 3 * binomial V m from rfl,
      show n.succ + m = n + (m + 1) by omega]
    ring

theorem loss_mono {S V : ℕ → ℝ} (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j)
    (m : ℕ) : Monotone (fun n => loss S V n m) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have hnn {P : ℕ → ℝ} (hp : ∀ j, 0 ≤ P j) (p : ℕ) : 0 ≤ binomial P p := by
    simpa only [binomial_const, mul_zero] using
      binomial_le (P := fun _ => 0) (Q := P) p (fun j _ => hp j)
  rw [loss_succ]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (hnn hS _))
    (mul_nonneg (by norm_num) (hnn hV _))

theorem loss_scale (S V : ℕ → ℝ) (c : ℝ) (n m : ℕ) :
    loss (fun j => S j * c) (fun j => V j * c) n m = loss S V n m * c := by
  have hb (P : ℕ → ℝ) (p : ℕ) :
      binomial (fun j => P j * c) p = binomial P p * c := by
    induction p generalizing P with
    | zero => rfl
    | succ p ih =>
      rw [binomial, binomial, ih (fun j => P (j + 1)), ih P, add_mul]
  induction n generalizing m with
  | zero => simp [loss]
  | succ n ih =>
    rw [loss, loss, ih, hb, hb]
    ring

end CriticalNS.Damped

end Shard_DampedJets

section Shard_PositiveWeight

/-! Slow-variation bound for the three-dimensional product weight; setting n = 6 yields the exponent 36 in the positive-weight lemma. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter
open scoped Real ContDiff

@[expose] def decayWeight (u : Vec) (n : ℕ) : ℝ :=
  ∏ j : Axis, 1 / (1 + (u j)^2)^n
theorem decayWeight_shift (u v : Vec) (n : ℕ) :
    decayWeight (u-v) n ≤ (1+‖v‖)^(6*n) * decayWeight u n := by
  have hcoord : ∀ j : Axis,
      1 / (1 + ((u - v) j) ^ 2) ^ n ≤ (1 + ‖v‖) ^ (2 * n) * (1 / (1 + (u j) ^ 2) ^ n) := by
    intro j
    have ha_eq : u j = (u - v) j + v j := by simp
    set a := (u - v) j
    set b := v j
    have hb_norm : |b| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) v j
    have h2a : 2 * |a| ≤ 1 + a ^ 2 := by
      have hsq : 0 ≤ (1 - |a|) ^ 2 := sq_nonneg (1 - |a|)
      have habs : |a| ^ 2 = a ^ 2 := sq_abs a
      linarith
    have hab : a * b ≤ |a| * |b| := by
      rw [← abs_mul]
      exact le_abs_self (a * b)
    have hstep1 : 1 + (a + b) ^ 2 ≤ (1 + |b|) ^ 2 * (1 + a ^ 2) := by
      have h2ab : 2 * (a * b) ≤ 2 * |a| * |b| := by linarith
      have hmul : (2 * |a|) * |b| ≤ (1 + a ^ 2) * |b| :=
        mul_le_mul_of_nonneg_right h2a (abs_nonneg b)
      have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
      have ha2b2 : 0 ≤ a ^ 2 * b ^ 2 := by positivity
      have hb0 : 0 ≤ |b| * (1 + a ^ 2) := by positivity
      nlinarith
    have hstep2 : (1 + |b|) ^ 2 ≤ (1 + ‖v‖) ^ 2 := by
      gcongr
    have hbase : 1 + (u j) ^ 2 ≤ (1 + ‖v‖) ^ 2 * (1 + a ^ 2) := by
      rw [ha_eq]
      calc
        1 + (a + b) ^ 2 ≤ (1 + |b|) ^ 2 * (1 + a ^ 2) := hstep1
        _ ≤ (1 + ‖v‖) ^ 2 * (1 + a ^ 2) := by gcongr
    have hpow : (1 + (u j) ^ 2) ^ n ≤ ((1 + ‖v‖) ^ 2 * (1 + a ^ 2)) ^ n :=
      pow_le_pow_left₀ (by positivity) hbase n
    have hpow' : (1 + (u j) ^ 2) ^ n ≤ (1 + ‖v‖) ^ (2 * n) * (1 + a ^ 2) ^ n := by
      calc
        (1 + (u j) ^ 2) ^ n ≤ ((1 + ‖v‖) ^ 2 * (1 + a ^ 2)) ^ n := hpow
        _ = ((1 + ‖v‖) ^ 2) ^ n * (1 + a ^ 2) ^ n := mul_pow _ _ _
        _ = (1 + ‖v‖) ^ (2 * n) * (1 + a ^ 2) ^ n := by rw [← pow_mul]
    have hpos_a : 0 < (1 + a ^ 2) ^ n := by positivity
    have hpos_u : 0 < (1 + (u j) ^ 2) ^ n := by positivity
    rw [mul_one_div, div_le_iff₀ hpos_a, div_mul_eq_mul_div, le_div_iff₀ hpos_u]
    linarith
  calc
    decayWeight (u - v) n
      = ∏ j : Axis, 1 / (1 + ((u - v) j) ^ 2) ^ n := rfl
    _ ≤ ∏ j : Axis, (1 + ‖v‖) ^ (2 * n) * (1 / (1 + (u j) ^ 2) ^ n) := by
      gcongr with j
      exact hcoord j
    _ = (∏ _j : Axis, (1 + ‖v‖) ^ (2 * n)) * ∏ j : Axis, 1 / (1 + (u j) ^ 2) ^ n :=
      Finset.prod_mul_distrib
    _ = (1 + ‖v‖) ^ (6 * n) * decayWeight u n := by
      rw [decayWeight, Finset.prod_const, Finset.card_univ, show Fintype.card Axis = 3 from Fintype.card_fin 3, ← pow_mul]
      ring_nf

theorem decayWeight_lower (u : Vec) (n : ℕ) :
    1 / (1 + ‖u‖)^(6*n) ≤ decayWeight u n := by
  have hshift := decayWeight_shift u u n
  have hzero : decayWeight (u - u) n = 1 := by
    simp [decayWeight]
  rw [hzero] at hshift
  have hpos : 0 < (1 + ‖u‖) ^ (6 * n) := by positivity
  rw [div_le_iff₀ hpos]
  linarith


private theorem decayWeight_upper (u : Vec) (n : ℕ) :
    decayWeight u n ≤ 1 / (1 + ‖u‖^2)^n := by
  unfold decayWeight
  rw [Fin.prod_univ_three, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hprod : 1 + ((u 0)^2 + (u 1)^2 + (u 2)^2) ≤
      (1 + (u 0)^2) * (1 + (u 1)^2) * (1 + (u 2)^2) := by
    have h0 : 0 ≤ (u 0)^2 := sq_nonneg _
    have h1 : 0 ≤ (u 1)^2 := sq_nonneg _
    have h2 : 0 ≤ (u 2)^2 := sq_nonneg _
    have h01 : 0 ≤ (u 0)^2 * (u 1)^2 := by positivity
    have h02 : 0 ≤ (u 0)^2 * (u 2)^2 := by positivity
    have h12 : 0 ≤ (u 1)^2 * (u 2)^2 := by positivity
    have h012 : 0 ≤ (u 0)^2 * (u 1)^2 * (u 2)^2 := by positivity
    linarith
  have hrew : (1 / (1 + (u 0)^2)^n) * (1 / (1 + (u 1)^2)^n) * (1 / (1 + (u 2)^2)^n) =
      1 / ((1 + (u 0)^2) * (1 + (u 1)^2) * (1 + (u 2)^2))^n := by
    rw [mul_pow, mul_pow]
    ring
  rw [hrew]
  gcongr

private theorem decayWeight_norm_bound (u : Vec) (n : ℕ) :
    decayWeight u n ≤ (2:ℝ)^n / (1 + ‖u‖)^(2*n) := by
  refine (decayWeight_upper u n).trans ?_
  have hsq : (1 + ‖u‖)^2 ≤ 2 * (1 + ‖u‖^2) := by
    have : 0 ≤ (1 - ‖u‖)^2 := sq_nonneg _
    linarith
  have hpow : (1 + ‖u‖)^(2 * n) ≤ (2 : ℝ)^n * (1 + ‖u‖^2)^n := by
    calc (1 + ‖u‖)^(2 * n) = ((1 + ‖u‖)^2)^n := pow_mul _ _ _
      _ ≤ (2 * (1 + ‖u‖^2))^n := by gcongr
      _ = (2 : ℝ)^n * (1 + ‖u‖^2)^n := mul_pow _ _ _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem decayWeight_pos (u : Vec) (n : ℕ) : 0 < decayWeight u n :=
  lt_of_lt_of_le (by positivity) (decayWeight_lower u n)

theorem decayWeight_smooth (n : ℕ) : ContDiff ℝ ∞ (fun u : Vec => decayWeight u n) := by
  have h (i : Axis) : ContDiff ℝ ∞ (fun u : Vec => 1 / (1 + (u i)^2)^n) :=
    contDiff_const.div ((contDiff_const.add
      ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).contDiff.pow 2)).pow n) (fun _ => by positivity)
  simp only [decayWeight, Fin.prod_univ_three]
  exact ((h 0).mul (h 1)).mul (h 2)


end CriticalNS.Scheme

end Shard_PositiveWeight

section Shard_DampedBounds

/-!
# Preserving Local Damping Order by Order

Here M is the envelope at the current point, and S j, V j control the (j + 1)-st
derivatives of M and the drift, respectively. Rescaling the weight from d to θd
introduces an extra factor of θ in the damping remainder. Terms are compared
first via the exact coefficient at each order, and then a single set of
constants covers all iteration steps, frequency bands, time intervals, and k ≤ 6.
-/

namespace CriticalNS.Damped

open Set
open scoped ContDiff

/-! All ordered spatial derivatives from order 0 through k. -/
@[expose] def words (k : ℕ) : Finset (List Axis) :=
  (Finset.range (k + 1)).biUnion fun n => Finset.univ.image (@List.ofFn Axis n)

@[simp] theorem mem_words {k : ℕ} {l : List Axis} : l ∈ words k ↔ l.length ≤ k := by
  simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
    true_and, Nat.lt_succ_iff]
  constructor
  · rintro ⟨n, hn, f, rfl⟩
    simpa using hn
  · intro h
    exact ⟨l.length, h, l.get, List.ofFn_get l⟩

/-- Each coefficient corresponds to a positive derivative order; the first derivative of the drift carries no factor of d. -/
structure MajorizedAt (d : ℝ) (k : ℕ) (S V : ℕ → ℝ) (v : Vec → Vec) (M : Vec → ℝ)
    (x : Vec) : Prop where
  nonneg : 0 ≤ M x
  envelope : ∀ i (p : List Axis), p.length < k →
    |jet d p (step d i M) x| ≤ S p.length * M x
  drift : ∀ i j (p : List Axis), p.length < k →
    |jet d p (step 1 i (fun y => v y j)) x| ≤ V p.length * M x

/-- Explicit record of order-by-order constants and powers of θ. -/
@[expose] def cost (c θ : ℝ) (S V : ℕ → ℝ) (k : ℕ) : ℝ :=
  loss (fun j => c * θ ^ (j + 1) * S j) (fun j => θ ^ j * V j) k 0

variable {d c θ : ℝ} {k : ℕ} {S V : ℕ → ℝ} {v : Vec → Vec} {M f : Vec → ℝ} {x : Vec}

theorem cost_mono (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j) :
    Monotone (cost c θ S V) :=
  loss_mono (fun j => mul_nonneg (by positivity) (hS j))
    (fun j => mul_nonneg (by positivity) (hV j)) 0

private theorem MajorizedAt.remainder_le (h : MajorizedAt d k S V v M x)
    (hv : ContDiff ℝ ∞ v) (hM : ContDiff ℝ ∞ M) (hf : ContDiff ℝ ∞ f)
    (hc : 0 ≤ c) (hθ : 0 ≤ θ) {B : ℝ}
    (hB : ∀ p : List Axis, p.length ≤ k → |jet (θ * d) p f x| ≤ B)
    {l : List Axis} (hl : l.length ≤ k) :
    |remainder (θ * d) v (fun y => c * M y) f l x| ≤ cost c θ S V l.length * M x * B := by
  let A (j : ℕ) := c * θ ^ (j + 1) * S j
  let D (j : ℕ) := θ ^ j * V j
  change _ ≤ loss A D l.length 0 * M x * B
  rw [← loss_scale]
  have hk : ContDiff ℝ ∞ (fun y => c * M y) := contDiff_const.mul hM
  refine jet_remainder_le hv hk hf l [] ?_ ?_ (fun p hp => hB p (by simpa using hp.trans hl))
  · intro i p hp
    have heq : step (θ * d) i (fun y => c * M y) = fun y => c * θ * step d i M y := by
      funext y
      rw [step, step, fderiv_const_mul (hM.differentiable (by simp) y) c,
        smul_apply, smul_eq_mul]
      ring
    rw [heq, jet_const_mul (smooth_step hM d i), jet_scale (smooth_step hM d i), abs_mul,
      abs_of_nonneg (mul_nonneg hc hθ), abs_mul, abs_of_nonneg (pow_nonneg hθ _)]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.envelope i p (lt_of_lt_of_le hp hl)) (pow_nonneg hθ _))
        (mul_nonneg hc hθ)).trans
    exact le_of_eq (by unfold A; rw [pow_succ]; ring)
  · intro i j p hp
    rw [jet_scale (smooth_step (smooth_coord hv j) 1 i), abs_mul,
      abs_of_nonneg (pow_nonneg hθ _)]
    apply (mul_le_mul_of_nonneg_left (h.drift i j p (lt_of_lt_of_le hp hl))
      (pow_nonneg hθ _)).trans
    exact le_of_eq (mul_assoc _ _ _).symm

/-- Cost estimate when only uniform upper bounds across orders are available, separating the two sources. -/
private theorem cost_le {A D : ℝ} (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hS : ∀ j < k, S j ≤ A) (hV : ∀ j < k, V j ≤ D) :
    cost c θ S V k ≤ (2 ^ k - 1) * (c * θ * A + 3 * D) := by
  unfold cost
  have h₁ (j : ℕ) (hj : j < k + 0) : c * θ ^ (j + 1) * S j ≤ c * θ * A := by
    refine (mul_le_mul_of_nonneg_left (hS _ hj) (show 0 ≤ c * θ ^ (j + 1) by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc) hA)
    rw [pow_succ]
    exact mul_le_of_le_one_left hθ (pow_le_one₀ hθ hθ1)
  have h₂ (j : ℕ) (hj : j < k + 0) : θ ^ j * V j ≤ D := by
    exact (mul_le_mul_of_nonneg_left (hV j hj) (pow_nonneg hθ _)).trans
      (mul_le_of_le_one_left hD (pow_le_one₀ hθ hθ1))
  refine (loss_le (S' := fun _ => c * θ * A) (V' := fun _ => D) _ _ h₁ h₂).trans ?_
  rw [loss_const, pow_zero, one_mul]

/-- A uniform choice for k ≤ 6: taking θ = c⁻¹ requires only c ≥ 1 and
c ≥ 126 (A + 3D), which reduces to c ≥ 504 A when damping and drift share the
same constant. -/
theorem half_reserve {A D : ℝ} (hk : k ≤ 6) (hc : 1 ≤ c)
    (hsize : 126 * (A + 3 * D) ≤ c) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hS : ∀ j < k, S j ≤ A) (hV : ∀ j < k, V j ≤ D) :
    c / 2 ≤ c - cost c c⁻¹ S V k := by
  have hc' : 0 < c := by linarith
  have h := cost_le hc'.le (inv_pos.mpr hc').le (inv_le_one_of_one_le₀ hc) hA hD hS hV
  rw [mul_inv_cancel₀ hc'.ne', one_mul] at h
  have hp : (2 : ℝ) ^ k ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hk
  have hu := mul_le_mul_of_nonneg_right (sub_le_sub_left hp 1)
    (show 0 ≤ A + 3 * D by positivity)
  linarith

section Along

variable {s t : ℝ} {u : ℝ → Vec → Vec} {m Y : ℝ → Vec → ℝ} {X : ℝ → Vec}

/-- Scaled partial-derivative equation along trajectories; the right-hand side remainder is explicit with no hidden error terms. -/
@[expose] def JetEquation (u : ℝ → Vec → Vec) (κ Y : ℝ → Vec → ℝ) (X : ℝ → Vec)
    (w : ℝ) (l : List Axis) (I : Set ℝ) : Prop :=
  ∀ r ∈ I, HasDerivWithinAt (fun z => jet w l (Y z) (X z))
    (remainder w (u r) (κ r) (Y r) l (X r) - κ r (X r) * jet w l (Y r) (X r)) I r

/-- Single-trajectory estimate retaining the full local residual decay.
Constants are computed order by order, and choosing k as the target derivative
length simultaneously eliminates higher-order initial terms. -/
theorem characteristic_estimate {A : ℝ} (hst : s ≤ t)
    (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j)
    (hu : ∀ r ∈ Icc s t, ContDiff ℝ ∞ (u r))
    (hm : ∀ r ∈ Icc s t, ContDiff ℝ ∞ (m r))
    (hY : ∀ r ∈ Icc s t, ContDiff ℝ ∞ (Y r))
    (hmX : ContinuousOn (fun r => m r (X r)) (Icc s t))
    (hmaj : ∀ r ∈ Icc s t, MajorizedAt d k S V (u r) (m r) (X r))
    (heq : ∀ l : List Axis, l.length ≤ k →
      JetEquation u (fun r y => c * m r y) Y X (θ * d) l (Icc s t))
    (hA : ∀ l : List Axis, l.length ≤ k → |jet (θ * d) l (Y s) (X s)| ≤ A)
    {l : List Axis} (hl : l.length ≤ k) :
    Real.exp ((c - cost c θ S V k) * ∫ r in s..t, m r (X r)) *
      |jet (θ * d) l (Y t) (X t)| ≤ A := by
  let N (r : ℝ) := m r (X r)
  let a (r : ℝ) := c * N r
  let b (r : ℝ) := cost c θ S V k * N r
  let Z (p : List Axis) (r : ℝ) := jet (θ * d) p (Y r) (X r)
  have hi : (c - cost c θ S V k) * (∫ r in s..t, m r (X r)) =
      ∫ r in s..t, a r - b r := by
    rw [← intervalIntegral.integral_const_mul]
    simp only [a, b, N, sub_mul]
  rw [hi]
  refine damped_integral (S := words k) (Y := Z) (κ := a) (μ := b) hst
    ((continuousOn_const.mul hmX).sub (continuousOn_const.mul hmX))
    (fun p hp => hA p (mem_words.mp hp)) ?_ l (mem_words.mpr hl)
  intro p hp r hr
  refine ⟨_, heq p (mem_words.mp hp) r hr, ?_⟩
  intro B hB
  have hB' : 0 ≤ B := (abs_nonneg _).trans (hB [] (by simp))
  have h := hmaj r hr
  apply (h.remainder_le (hu r hr) (hm r hr) (hY r hr) hc hθ
    (fun j hj => hB j (mem_words.mpr hj)) (mem_words.mp hp)).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (cost_mono hc hθ hS hV (mem_words.mp hp)) h.nonneg) hB'

end Along

end CriticalNS.Damped

end Shard_DampedBounds

section Shard_WeightBounds

/-! Smoothing a slowly varying weight by an integrable nonnegative kernel while retaining distinct weighted moments in upper and lower bounds. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate Convolution SchwartzMap

theorem convolution_weight_comparison {p : ℕ} {w g : Vec → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hg : ∀ y, 0 ≤ g y)
    (hs : ∀ x y, w (x-y) ≤ (1+‖y‖)^p * w x)
    (hi : Integrable (fun y => g y * (1+‖y‖)^p))
    (hm : Measurable w) (hmg : Measurable g) (x : Vec) :
    Integrable (fun y => g y / (1+‖y‖)^p) ∧
    Integrable (fun y => g y * w (x-y)) ∧
    (∫ y, g y / (1+‖y‖)^p) * w x ≤ (∫ y, g y * w (x-y)) ∧
    (∫ y, g y * w (x-y)) ≤ (∫ y, g y * (1+‖y‖)^p) * w x := by
  have hpos : ∀ y : Vec, 0 < (1 + ‖y‖) ^ p := fun y => by positivity
  have hge1 : ∀ y : Vec, (1 : ℝ) ≤ (1 + ‖y‖) ^ p := fun y =>
    one_le_pow₀ (by linarith [norm_nonneg y])
  have h_upper_pt : ∀ y : Vec, g y * w (x - y) ≤ (g y * (1 + ‖y‖) ^ p) * w x := by
    intro y
    calc g y * w (x - y)
        ≤ g y * ((1 + ‖y‖) ^ p * w x) := mul_le_mul_of_nonneg_left (hs x y) (hg y)
      _ = (g y * (1 + ‖y‖) ^ p) * w x := by ring
  have h_meas_conv : Measurable (fun y => g y * w (x - y)) :=
    hmg.mul (hm.comp (measurable_const.sub measurable_id))
  have h_int_upper : Integrable (fun y => (g y * (1 + ‖y‖) ^ p) * w x) :=
    hi.mul_const (w x)
  have h_int_conv : Integrable (fun y => g y * w (x - y)) := by
    refine Integrable.mono' h_int_upper h_meas_conv.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hg y) (hw (x - y)))]
    exact h_upper_pt y
  have h_int_div : Integrable (fun y => g y / (1 + ‖y‖) ^ p) := by
    have h_meas_div : Measurable (fun y => g y / (1 + ‖y‖) ^ p) :=
      hmg.div ((measurable_const.add measurable_id.norm).pow_const p)
    refine Integrable.mono' hi h_meas_div.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    have hnn : 0 ≤ g y / (1 + ‖y‖) ^ p := div_nonneg (hg y) (le_of_lt (hpos y))
    rw [Real.norm_of_nonneg hnn]
    calc g y / (1 + ‖y‖) ^ p
        ≤ g y / 1 := div_le_div_of_nonneg_left (hg y) zero_lt_one (hge1 y)
      _ = g y * 1 := by ring
      _ ≤ g y * (1 + ‖y‖) ^ p := mul_le_mul_of_nonneg_left (hge1 y) (hg y)
  have h_lower_pt : ∀ y : Vec, (g y / (1 + ‖y‖) ^ p) * w x ≤ g y * w (x - y) := by
    intro y
    have h1 := hs (x - y) (-y)
    have hsub : (x - y) - (-y) = x := by abel
    rw [hsub, norm_neg] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (hpos y)]
    calc g y * w x
        ≤ g y * ((1 + ‖y‖) ^ p * w (x - y)) := mul_le_mul_of_nonneg_left h1 (hg y)
      _ = g y * w (x - y) * (1 + ‖y‖) ^ p := by ring
  refine ⟨h_int_div, h_int_conv, ?_, ?_⟩
  · rw [← integral_mul_const]
    exact integral_mono (h_int_div.mul_const (w x)) h_int_conv h_lower_pt
  · rw [← integral_mul_const]
    exact integral_mono h_int_conv h_int_upper h_upper_pt

theorem decayWeight_integrable {n : ℕ} (hn : 3 < 2*n) :
    Integrable (fun z => decayWeight z n) := by
  have hd : (Module.finrank ℝ Vec : ℝ) < ((2*n : ℕ) : ℝ) := by
    exact_mod_cast (show Module.finrank ℝ Vec < 2*n by simpa [Vec, Axis] using hn)
  have hi : Integrable (fun x : Vec => (1 + ‖x‖) ^ (-((2*n : ℕ) : ℝ))) :=
    integrable_one_add_norm hd
  refine (hi.const_mul (2^n)).mono' (decayWeight_smooth n).continuous.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (decayWeight_pos z _).le, Real.rpow_neg (by positivity),
    Real.rpow_natCast, ← div_eq_mul_inv]
  exact decayWeight_norm_bound _ _

end CriticalNS.Scheme

end Shard_WeightBounds
