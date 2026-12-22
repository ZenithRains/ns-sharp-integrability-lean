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

open Set Filter ContinuousLinearMap MeasureTheory CriticalNS.Fourier
open scoped NNReal Topology RealInnerProductSpace ContDiff Real FourierTransform ComplexConjugate Convolution SchwartzMap

/-! ## Atlas Higher Equation -/

section

open Metric
open scoped Interval

namespace PDE.Analysis.ODE

universe u

section Integral

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → E → F} {a b t r : ℝ}

/-- A smooth family is continuous in time at a fixed point. -/
theorem continuousOn_slice {m : ℕ} (hG : IsSmoothFamilyOn m G (Icc a b)) (x : E) :
    ContinuousOn (fun ρ ↦ G ρ x) (Icc a b) :=
  hG.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hρ ↦ ⟨hρ, mem_univ _⟩

variable [FiniteDimensional ℝ E]

/-- **Differentiation under the integral sign** for a smooth family of order one. -/
private theorem hasFDerivAt_integral_of_isSmoothFamilyOn
    (hG : IsSmoothFamilyOn 1 G (Icc a b)) (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) (x : E) :
    HasFDerivAt (fun y ↦ ∫ ρ in t..r, G ρ y) (∫ ρ in t..r, fderiv ℝ (G ρ) x) x := by
  have hsub : uIcc t r ⊆ Icc a b := uIcc_subset_Icc ht hr
  have hD : IsSmoothFamilyOn 0 (fun ρ y ↦ fderiv ℝ (G ρ) y) (Icc a b) := (isSmoothFamilyOn_succ_iff.mp hG).2.2
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall x 1)).exists_bound_of_continuousOn
    ((isSmoothFamilyOn_zero_iff.mp hD).mono fun _ hp ↦ ⟨hp.1, mem_univ _⟩)
  have hmeas {H : Type u} [NormedAddCommGroup H] {f : ℝ → H} (hf : ContinuousOn f (Icc a b)) :
      AEStronglyMeasurable f (volume.restrict (Ι t r)) :=
    (hf.aestronglyMeasurable measurableSet_Icc).mono_set (uIoc_subset_uIcc.trans hsub)
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (a := t) (b := r) (F := fun y ρ ↦ G ρ y) (F' := fun y ρ ↦ fderiv ℝ (G ρ) y)
    (x₀ := x) (bound := fun _ ↦ C) (ball_mem_nhds x one_pos)
    (Eventually.of_forall fun z ↦ hmeas (continuousOn_slice hG z))
    ((continuousOn_slice hG x).mono hsub).intervalIntegrable (hmeas (continuousOn_slice hD x))
    (Eventually.of_forall fun ρ hρ z hz ↦ hC (ρ, z) ⟨hsub (uIoc_subset_uIcc hρ), ball_subset_closedBall hz⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun ρ hρ z _ ↦ ((hG.contDiff (hsub (uIoc_subset_uIcc hρ))).differentiable one_ne_zero z).hasFDerivAt)

end Integral
end PDE.Analysis.ODE

end

namespace CriticalNS.Fourier

/-!
## Local Weighted Bernstein Bounds for Band-Limited Functions

Derivative estimates at x use only a polynomially growing upper bound centered
at x. The low-pass scale r may be smaller than the slow-variation scale h of
the envelope, with constants given directly by weighted moments of the
corresponding Euclidean inverse transform.
-/

open UnitAddTorus

/-! When the h-normalized frequency radius is Q, low-pass reproduction uses length scale h/Q. -/
theorem reproduced_of_bound {h Q : ℝ} {f : Torus → ℝ}
    (hh : 0 < h) (hQ : 0 < Q) (hf : SmoothScalar f)
    (hband : ∀ k, Q < ‖scaledFrequency h k‖ → mFourierCoeff (fun x => (f x : ℂ)) k = 0) :
    scalarMultiplier (lowSymbol (h / Q)) f = f := by
  refine lowSymbol_reproduces (div_pos hh hQ) hf fun k hk => hband k ?_
  rw [norm_scaledFrequency (div_pos hh hQ).le] at hk; rw [norm_scaledFrequency hh.le]
  rwa [show 2 * π * (h / Q) * ‖Rotations.frequency k‖ = (2 * π * h * ‖Rotations.frequency k‖) / Q by ring,
    one_lt_div hQ] at hk

theorem weighted_bernstein_band {h Q A : ℝ} {p : ℕ} {f : Torus → ℝ}
    (hh : 0 < h) (hQ : 1 ≤ Q) (hf : SmoothScalar f)
    (hband : ∀ k, Q < ‖scaledFrequency h k‖ → mFourierCoeff (fun x => (f x : ℂ)) k = 0)
    (hA : 0 ≤ A) (x : Torus) (hb : ∀ y, |f y| ≤ (1 + flatDist x y / h) ^ p * A)
    (l : List Axis) :
    h ^ l.length * |partials l f x| ≤
      Q ^ l.length * kernelMoment (derivsProfile l lowProfile) p * A := by
  have hQ' : 0 < Q := zero_lt_one.trans_le hQ
  set r := h / Q; have hr : 0 < r := div_pos hh hQ'; have hrh : r ≤ h := div_le_self hh.le hQ
  let K := partials l (kernel (lowSymbol r))
  have heq : partials l f x = ∫ y, K (x - y) * f y ∂dx := by
    conv_lhs => rw [← reproduced_of_bound hh hQ' hf hband]
    unfold K
    rw [(finite_lowSymbol hr).partialXs_scalar, (finite_lowSymbol hr).partialXs_kernel,
      ((finite_lowSymbol hr).derivs l).scalar_eq_integral
        (hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have hi : Integrable (fun y => |K (x - y)| * (1 + flatDist (x - y) 0 / r) ^ p * A) dx :=
    (((((finite_lowSymbol hr).smooth_kernel.partials l).continuous.comp (continuous_const.sub continuous_id)).abs.mul
      ((continuous_const.add (((continuous_flatDist 0).comp (continuous_const.sub continuous_id)).div_const r)).pow p)).integrable_of_hasCompactSupport
      (.of_compactSpace _)).mul_const A
  have hwr : r ^ l.length * |partials l f x| ≤ kernelMoment (derivsProfile l lowProfile) p * A := by
    rw [mul_comm, ← le_div_iff₀ (pow_pos hr _), mul_div_right_comm]
    refine (?_ : |partials l f x| ≤ (∫ z, |K z| * (1 + flatDist z 0 / r) ^ p ∂dx) * A).trans
      (mul_le_mul_of_nonneg_right (weighted_partialXs_low hr p l) hA)
    rw [heq, ← Real.norm_eq_abs, ← integral_reflect (fun z => |K z| * (1 + flatDist z 0 / r) ^ p) x,
      ← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      hi (.of_forall fun y => by
        have hd : flatDist (x - y) 0 = flatDist x y := by simpa only [sub_self] using flatDist_sub x y y
        dsimp only; rw [Real.norm_eq_abs, abs_mul, hd, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hb y).trans (by have := flatDist_nonneg x y; gcongr)) (abs_nonneg _)))
  have h₂ := mul_le_mul_of_nonneg_left hwr (pow_pos hQ' l.length).le
  rwa [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hQ'.ne', ← mul_assoc] at h₂

end CriticalNS.Fourier

namespace CriticalNS.Damped

/-!
## Retained Wavelengths and Geometric Summation for the Coarse Drift

The index i starts at 0 with wavelength L/2^i. The intermediate range includes
the left endpoint and excludes the right endpoint. Geometric sums hold on
arbitrary finite subsets (including the empty set), with constants independent
of the number of wavelengths.
-/

section

variable {L r r₀ r₁ : ℝ} {J : Finset ℕ}

/-- A function with zero derivative everywhere on a convex set is constant on that set. -/
theorem eq_of_hasDerivWithinAt_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {S : Set ℝ} (hS : Convex ℝ S)
    (hf : ∀ r ∈ S, HasDerivWithinAt f 0 S r) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) : f t = f s := by
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using
    hS.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hf (fun _ _ => by simp) hs ht

@[expose] def wavelength (L : ℝ) (i : ℕ) : ℝ := L / 2 ^ i
theorem wavelength_pos (hL : 0 < L) (i : ℕ) : 0 < wavelength L i := div_pos hL (by positivity)
theorem wavelength_succ (L : ℝ) (i : ℕ) : wavelength L (i + 1) = wavelength L i / 2 := by
  rw [wavelength, wavelength, pow_succ]; field_simp
theorem wavelength_le (hL : 0 ≤ L) (i : ℕ) : wavelength L i ≤ L :=
  div_le_self hL (one_le_pow₀ (by norm_num))

theorem retained_finite (L : ℝ) (hr : 0 < r) : {i : ℕ | r ≤ wavelength L i}.Finite := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (L / r) (by norm_num : (1 : ℝ) < 2)
  refine (Set.finite_Iio n).subset fun i hi => Set.mem_Iio.mpr <| lt_of_not_ge fun hni => hn.not_ge ?_
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hni).trans <|
    (le_div_iff₀ hr).mpr (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hi)

@[expose] def retained (L r : ℝ) : Finset ℕ :=
  if hr : 0 < r then (retained_finite L hr).toFinset else ∅
theorem mem_retained (hr : 0 < r) {i : ℕ} : i ∈ retained L r ↔ r ≤ wavelength L i := by simp [retained, hr]

@[expose] def middle (L r₀ r₁ : ℝ) : Finset ℕ := (retained L r₀).filter fun i => wavelength L i < r₁
theorem mem_middle (hr : 0 < r₀) {i : ℕ} : i ∈ middle L r₀ r₁ ↔ r₀ ≤ wavelength L i ∧ wavelength L i < r₁ := by
  rw [middle, Finset.mem_filter, mem_retained hr]

theorem split_retained {E : Type*} [AddCommMonoid E] (L : ℝ) (h₀ : 0 < r₀) (h₁ : r₀ ≤ r₁) (f : ℕ → E) :
    ∑ i ∈ retained L r₀, f i = (∑ i ∈ middle L r₀ r₁, f i) + ∑ i ∈ retained L r₁, f i := by
  rw [middle, ← show (retained L r₀).filter (fun i => ¬wavelength L i < r₁) = retained L r₁ by
    ext i; rw [Finset.mem_filter, mem_retained h₀, mem_retained (h₀.trans_le h₁), not_lt,
      and_iff_right_of_imp h₁.trans], Finset.sum_filter_add_sum_filter_not]

section Series

variable {f : ℕ → ℝ} {q B : ℝ}

private theorem sum_geometric_core (hq : 1 < q) (hn : ∀ i, 0 ≤ f i) (hB : 0 ≤ B)
    (hIco : ∀ hJ : J.Nonempty, (q - 1) * ∑ i ∈ Finset.Ico (J.min' hJ) (J.max' hJ + 1), f i ≤ q * B) :
    ∑ i ∈ J, f i ≤ q / (q - 1) * B := by
  have hq' : 0 < q - 1 := sub_pos.mpr hq
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · rw [Finset.sum_empty]; positivity
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Ico (J.min' hJ) (J.max' hJ + 1))
    (fun i hi => Finset.mem_Ico.mpr ⟨J.min'_le i hi, Nat.lt_succ_of_le (J.le_max' i hi)⟩)
    (fun i _ _ => hn i)).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hq']; exact hIco hJ

/-! Positive powers of the inverse wavelength increase with the index. -/
theorem sum_geometric_rising (hq : 1 < q) (hn : ∀ i, 0 ≤ f i)
    (hstep : ∀ i, f (i + 1) = q * f i) (hB : 0 ≤ B) (hb : ∀ i ∈ J, f i ≤ B) :
    ∑ i ∈ J, f i ≤ q / (q - 1) * B :=
  sum_geometric_core hq hn hB fun hJ => calc
    (q - 1) * ∑ i ∈ Finset.Ico (J.min' hJ) (J.max' hJ + 1), f i
      = ∑ i ∈ Finset.Ico (J.min' hJ) (J.max' hJ + 1), (f (i + 1) - f i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [hstep]; ring
    _ = f (J.max' hJ + 1) - f (J.min' hJ) := Finset.sum_Ico_sub f ((J.min'_le _ (J.max'_mem hJ)).trans (Nat.le_succ _))
    _ ≤ q * B := (sub_le_self _ (hn _)).trans (by rw [hstep]; exact mul_le_mul_of_nonneg_left (hb _ (J.max'_mem _)) (by linarith))

/-- Positive powers of the wavelength decrease with the index. -/
theorem sum_geometric_falling (hq : 1 < q) (hn : ∀ i, 0 ≤ f i)
    (hstep : ∀ i, q * f (i + 1) = f i) (hB : 0 ≤ B) (hb : ∀ i ∈ J, f i ≤ B) :
    ∑ i ∈ J, f i ≤ q / (q - 1) * B :=
  sum_geometric_core hq hn hB fun hJ => calc
    (q - 1) * ∑ i ∈ Finset.Ico (J.min' hJ) (J.max' hJ + 1), f i
      = -q * ∑ i ∈ Finset.Ico (J.min' hJ) (J.max' hJ + 1), (f (i + 1) - f i) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by linarith [hstep i]
    _ = q * (f (J.min' hJ) - f (J.max' hJ + 1)) := by
          rw [Finset.sum_Ico_sub f ((J.min'_le _ (J.max'_mem hJ)).trans (Nat.le_succ _))]; ring
    _ ≤ q * B := mul_le_mul_of_nonneg_left ((sub_le_self _ (hn _)).trans (hb _ (J.min'_mem _))) (by linarith)

end Series

/-- General geometric sum for positive powers of dyadic wavelengths bounded above by `r`. -/
theorem sum_wavelength_pow_le {n : ℕ} (hn : 0 < n) (hL : 0 < L) (hr : 0 ≤ r)
    (hJ : ∀ i ∈ J, wavelength L i ≤ r) :
    ∑ i ∈ J, wavelength L i ^ n ≤ (2 ^ n / (2 ^ n - 1)) * r ^ n :=
  sum_geometric_falling (one_lt_pow₀ (by norm_num) hn.ne')
    (fun i => pow_nonneg (wavelength_pos hL i).le n)
    (fun i => by rw [wavelength_succ, div_pow, mul_div_cancel₀ _ (by positivity)])
    (pow_nonneg hr n) (fun i hi => pow_le_pow_left₀ (wavelength_pos hL i).le (hJ i hi) n)

/-- General geometric sum for inverse powers of dyadic wavelengths in `retained L r`. -/
theorem sum_retained_inv_pow_le {n : ℕ} (hn : 0 < n) (hL : 0 < L) (hr : 0 < r) :
    ∑ i ∈ retained L r, (wavelength L i ^ n)⁻¹ ≤ (2 ^ n / (2 ^ n - 1)) * (r ^ n)⁻¹ :=
  sum_geometric_rising (one_lt_pow₀ (by norm_num) hn.ne')
    (fun i => by have := wavelength_pos hL i; positivity)
    (fun i => by rw [wavelength_succ, div_pow, inv_div, div_eq_mul_inv]) (by positivity)
    (fun i hi => inv_anti₀ (pow_pos hr n) (pow_le_pow_left₀ hr.le ((mem_retained hr).mp hi) n))

theorem sum_middle (hL : 0 < L) (h₀ : 0 < r₀) (h₁ : 0 ≤ r₁) :
    ∑ i ∈ middle L r₀ r₁, wavelength L i ≤ 2 * r₁ := by
  have h := sum_wavelength_pow_le (n := 1) Nat.one_pos hL h₁ (J := middle L r₀ r₁)
    fun _ hi => ((mem_middle h₀).mp hi).2.le
  norm_num at h; exact h

theorem sum_wavelength_sq (hL : 0 < L) (hJ : ∀ i ∈ J, wavelength L i ≤ r) :
    ∑ i ∈ J, (wavelength L i) ^ 2 ≤ 4 / 3 * r ^ 2 := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp; positivity
  have h := sum_wavelength_pow_le (n := 2) (by decide) hL ((wavelength_pos hL i).le.trans (hJ i hi)) hJ
  norm_num at h; exact h

theorem sum_retained_inv (hL : 0 < L) (hr : 0 < r) :
    ∑ i ∈ retained L r, (wavelength L i)⁻¹ ≤ 2 * r⁻¹ := by
  have h := sum_retained_inv_pow_le (n := 1) Nat.one_pos hL hr; norm_num at h; exact h

theorem sum_retained_inv_sq (hL : 0 < L) (hr : 0 < r) :
    ∑ i ∈ retained L r, ((wavelength L i) ^ 2)⁻¹ ≤ 4 / 3 * (r ^ 2)⁻¹ := by
  have h := sum_retained_inv_pow_le (n := 2) (by decide) hL hr; norm_num at h; exact h

end

/-!
## Maximum Principle for Finitely Many Components

The squares of weighted partial derivatives are compared individually along each
trajectory. Subtracting an arbitrarily small positive slope before taking the
space-time maximum ensures that the one-sided derivative at the right endpoint
suffices, avoiding differentiability of the absolute value across zero crossings.
-/

section

variable {ι : Type*} {s t : ℝ}

/-- Continuous-coefficient case: the exponential requires only integration along the given trajectory, with no global spatial supremum. -/
private theorem damped_integral {S : Finset ι} {Y : ι → ℝ → ℝ} {A : ℝ}
    {κ μ : ℝ → ℝ} (hst : s ≤ t) (hc : ContinuousOn (κ - μ) (Icc s t))
    (h0 : ∀ i ∈ S, |Y i s| ≤ A)
    (hd : ∀ i ∈ S, ∀ r ∈ Icc s t, ∃ q,
      HasDerivWithinAt (Y i) (q - κ r * Y i r) (Icc s t) r ∧
      (∀ B, (∀ j ∈ S, |Y j r| ≤ B) → |q| ≤ μ r * B)) :
    ∀ i ∈ S, Real.exp (∫ r in s..t, κ r - μ r) * |Y i t| ≤ A := by
  let P (u : ℝ) := ∫ r in s..u, (κ - μ) r
  have hP (r : ℝ) (hr : r ∈ Icc s t) : HasDerivWithinAt P (κ r - μ r) (Icc s t) r := by
    have : Fact (r ∈ Icc s t) := ⟨hr⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      (hc.mono (uIcc_subset_Icc (left_mem_Icc.mpr hst) hr)).intervalIntegrable
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (hc r hr)
  let W (i : ι) (r : ℝ) := (Real.exp (P r) * Y i r) ^ 2
  have hW0 (i : ι) (hi : i ∈ S) : W i s ≤ A ^ 2 := by
    simpa [W, P, sq_le_sq] using (h0 i hi).trans (le_abs_self A)
  have hbound (i : ι) (hi : i ∈ S) : W i t ≤ A ^ 2 := by
    rcases hst.eq_or_lt with rfl | hlt
    · exact hW0 i hi
    by_contra! h
    set ε := (W i t - A ^ 2) / (2 * (t - s))
    have hε : 0 < ε := div_pos (by linarith) (by linarith)
    have hε' : ε * (2 * (t - s)) = W i t - A ^ 2 := div_mul_cancel₀ _ (by linarith)
    let F (j : ι) (r : ℝ) := W j r - ε * (r - s)
    have hmax (j : ι) (hj : j ∈ S) : ∃ r ∈ Icc s t, IsMaxOn (F j) (Icc s t) r :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlt.le)
        ((show ContinuousOn (W j) (Icc s t) from fun r hr =>
          let ⟨_, hq, _⟩ := hd j hj r hr; (((hP r hr).exp.mul hq).pow 2).continuousWithinAt).sub
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
    choose! r hr hm using hmax
    obtain ⟨j, hj, hjmax⟩ := S.exists_max_image (fun j => F j (r j)) ⟨i, hi⟩
    have hsuper : A ^ 2 < F j (r j) :=
      (show A ^ 2 < F i t by simp only [F]; linarith).trans_le
        ((hm i hi (right_mem_Icc.mpr hlt.le)).trans (hjmax i hi))
    have hrs : s < r j := lt_of_le_of_ne (hr j hj).1 fun e => (hW0 j hj).not_gt (by simpa [F, ← e] using hsuper)
    obtain ⟨q, hq, hbd⟩ := hd j hj (r j) (hr j hj)
    have hqle : Y j (r j) * q ≤ μ (r j) * (Y j (r j)) ^ 2 := calc
      Y j (r j) * q ≤ |Y j (r j)| * |q| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ |Y j (r j)| * (μ (r j) * |Y j (r j)|) := mul_le_mul_of_nonneg_left (hbd _ fun l hl => by
          have hw := sq_le_sq.mp ((sub_le_sub_iff_right _).mp ((hm l hl (hr j hj)).trans (hjmax l hl)))
          rwa [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_le_mul_iff_right₀ (Real.exp_pos _)] at hw) (abs_nonneg _)
      _ = μ (r j) * (Y j (r j)) ^ 2 := by rw [mul_left_comm, ← sq, sq_abs]
    have hWder := ((hP (r j) (hr j hj)).exp.mul hq).pow 2
    have hF := hWder.sub (((hasDerivWithinAt_id _ _).sub_const s).const_mul ε)
    have hleft : Icc s t ∈ 𝓝[<] (r j) := mem_of_superset (Icc_mem_nhdsLT hrs) (Icc_subset_Icc_right (hr j hj).2)
    have hslope := ge_of_tendsto
      ((hasDerivWithinAt_iff_tendsto_slope' (show r j ∉ Iio (r j) by simp)).mp (hF.mono_of_mem_nhdsWithin hleft))
      (by filter_upwards [hleft, self_mem_nhdsWithin] with p hp hpr
          rw [slope_def_field]
          exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm j hj hp)) (sub_nonpos.mpr hpr.le))
    have hnonpos : (2 : ℝ) * (Real.exp (P (r j)) * Y j (r j)) ^ 1 *
        (Real.exp (P (r j)) * (κ (r j) - μ (r j)) * Y j (r j) + Real.exp (P (r j)) * (q - κ (r j) * Y j (r j))) ≤ 0 := by
      convert mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * (Real.exp (P (r j))) ^ 2 by positivity)
        (sub_nonpos.mpr hqle) using 1; ring
    simp only [Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub] at hslope
    linarith
  intro i hi
  have hs := sq_le_sq.mp (hbound i hi)
  rwa [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg ((abs_nonneg _).trans (h0 i hi))] at hs

end

end CriticalNS.Damped

namespace CriticalNS.Flow

/-!
## Flow Volume

Volume preservation via the variational equation and vanishing trace alone, allowing arbitrary initial times and degenerate closed intervals.
-/

open scoped Matrix.Norms.Elementwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! The ordering of the initial time s and target time t is arbitrary. -/
theorem measurePreserving_of_variation (μ : Measure E) [μ.IsAddHaarMeasure]
    {F : E → E} {J A : E → ℝ → E →L[ℝ] E} {S : Set ℝ} {s t : ℝ}
    (hS : Convex ℝ S) (hs : s ∈ S) (ht : t ∈ S) (hbij : Function.Bijective F)
    (hD : ∀ x, HasFDerivAt F (J x t) x) (hinit : ∀ x, J x s = ContinuousLinearMap.id ℝ E)
    (hJ : ∀ x r, r ∈ S → HasDerivWithinAt (J x) ((A x r).comp (J x r)) S r)
    (htr : ∀ x r, r ∈ S → LinearMap.trace ℝ E (A x r).toLinearMap = 0) :
    MeasurePreserving F μ μ := by
  let b := Module.finBasis ℝ E
  let C : (E →L[ℝ] E) →L[ℝ] Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  let D : ContinuousMultilinearMap ℝ (fun _ : Fin (Module.finrank ℝ E) => Fin (Module.finrank ℝ E) → ℝ) ℝ :=
    { Matrix.detRowAlternating.toMultilinearMap with cont := continuous_id.matrix_det }
  have hdet (x : E) : |(J x t).det| = 1 := by
    have hzero (r : ℝ) (hr : r ∈ S) : HasDerivWithinAt (fun u => (J x u).det) 0 S r := by
      have hX := (C.hasFDerivAt.comp_hasDerivWithinAt r (hJ x r hr)).congr_deriv
        (LinearMap.toMatrix_comp b b b (A x r).toLinearMap (J x r).toLinearMap)
      have hmd : HasDerivWithinAt (fun u => (C (J x u)).det) ((C (A x r)).trace * (C (J x r)).det) S r := by
        refine ((D.hasFDerivAt (C (J x r))).comp_hasDerivWithinAt r hX).congr_deriv <|
          (D.linearDeriv_apply (fun i j => C (J x r) i j) (fun i j => (C (A x r) * C (J x r)) i j)).trans ?_
        rw [Matrix.trace, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hrow : (C (A x r) * C (J x r)) i = ∑ j, C (A x r) i j • C (J x r) j := by ext j; simp [Matrix.mul_apply]
        change ((C (J x r)).updateRow i ((C (A x r) * C (J x r)) i)).det = C (A x r) i i * (C (J x r)).det
        rw [hrow, Matrix.det_updateRow_sum]; rfl
      have hd (T : E →L[ℝ] E) : (C T).det = T.det := LinearMap.det_toMatrix b T.toLinearMap
      have ht' : (C (A x r)).trace = LinearMap.trace ℝ E (A x r).toLinearMap :=
        (LinearMap.trace_eq_matrix_trace ℝ b (A x r).toLinearMap).symm
      simpa only [Function.comp_apply, hd, ht', htr x r hr, zero_mul] using hmd
    rw [Damped.eq_of_hasDerivWithinAt_zero hS hzero hs ht, hinit,
      show (ContinuousLinearMap.id ℝ E).det = 1 from LinearMap.det_id, abs_one]
  have hm : Measurable F := (continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt).measurable
  refine ⟨hm, Measure.ext fun U hU => ?_⟩
  rw [Measure.map_apply hm hU]
  simpa only [hdet, ENNReal.ofReal_one, setLIntegral_one, image_preimage_eq U hbij.surjective] using
    lintegral_abs_det_fderiv_eq_addHaar_image μ (hm hU) (fun x _ => (hD x).hasFDerivWithinAt) hbij.injective.injOn

end CriticalNS.Flow

namespace CriticalNS.Hill

/-!
## Hill

Unit Hill vortex of Lemma 2.3; the cutoff radius provides a unified expression across the sphere.
-/

open scoped ENNReal

@[expose] def axis (i : Axis) : Vec := EuclideanSpace.single i 1
@[simp] theorem axis_apply (i j : Axis) : axis i j = if i = j then 1 else 0 := by by_cases h : i = j <;> simp [axis, h, Ne.symm]
@[simp] theorem axis_norm (i : Axis) : ‖axis i‖ = 1 := by simp [EuclideanSpace.norm_eq]
@[simp] theorem inner_axis (x : Vec) (i : Axis) : ⟪x, axis i⟫ = x i := by simp [axis, EuclideanSpace.inner_single_right]
@[simp] theorem axis_inner (x : Vec) (i : Axis) : ⟪axis i, x⟫ = x i := by rw [real_inner_comm, inner_axis]
theorem inner_sum (x y : Vec) : ⟪x, y⟫ = ∑ i, x i * y i := by simp only [PiLp.inner_apply, Real.inner_apply]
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
@[expose] def flux (ξ : Vec) (i j : Axis) (x : Vec) : ℝ := V ξ x i * V ξ x j - input ξ x i * ξ j - q ξ x * axis i j

variable {ξ x : Vec}

theorem R_one (x : Vec) : 1 ≤ R x := le_max_left _ _
theorem R_pos (x : Vec) : 0 < R x := zero_lt_one.trans_le (R_one _)
theorem norm_le_R (x : Vec) : ‖x‖ ≤ R x := le_max_right _ _
theorem cut_inside (hx : ‖x‖ ≤ 1) : cut x = 1 - ‖x‖ ^ 2 := max_eq_right (by nlinarith [norm_nonneg x])
theorem cut_outside (hx : 1 ≤ ‖x‖) : cut x = 0 := max_eq_left (by nlinarith)
theorem R_inside (hx : ‖x‖ ≤ 1) : R x = 1 := max_eq_left hx
theorem R_outside (hx : 1 ≤ ‖x‖) : R x = ‖x‖ := max_eq_right hx
theorem a_inside (hx : ‖x‖ ≤ 1) : a x = 5 / 2 - 3 * ‖x‖ ^ 2 := by rw [a, cut_inside hx, R_inside hx]; ring
theorem b_inside (hx : ‖x‖ ≤ 1) : b x = 3 / 2 := by rw [b, R_inside hx]; norm_num
theorem z_bound (hξ : ‖ξ‖ = 1) (x : Vec) : |z ξ x| ≤ ‖x‖ := by simpa [hξ, z] using abs_real_inner_le_norm x ξ
theorem s_eq (hξ : ‖ξ‖ = 1) (x : Vec) : s ξ x = ‖x - z ξ x • ξ‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hξ, mul_one, sq_abs, s, z]; ring
theorem inner_V_ξ (hξ : ‖ξ‖ = 1) (x : Vec) : ⟪V ξ x, ξ⟫ = a x + b x * z ξ x ^ 2 := by
  rw [V, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hξ, z]; ring
theorem inner_V_x (ξ x : Vec) : ⟪V ξ x, x⟫ = (a x + b x * ‖x‖ ^ 2) * z ξ x := by
  rw [V, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm x ξ, z]; ring

/-- Projection onto the same direction has a uniform positive lower bound, preventing cancellation under averaging against a nonnegative kernel. -/
theorem core_direction (hξ : ‖ξ‖ = 1) (hx : ‖x‖ ≤ 1 / 2) : 7 / 4 ≤ ⟪V ξ x, ξ⟫ := by
  rw [inner_V_ξ hξ, a_inside (by linarith), b_inside (by linarith)]; nlinarith [norm_nonneg x, sq_nonneg (z ξ x)]

theorem R_continuous : Continuous R := continuous_const.max continuous_norm
theorem cut_continuous : Continuous cut := continuous_const.max (continuous_const.sub (continuous_norm.pow 2))
theorem k_continuous : Continuous k := continuous_const.mul cut_continuous
private theorem a_continuous : Continuous a :=
  (continuous_const.mul cut_continuous).sub
    (continuous_const.div (continuous_const.mul (R_continuous.pow 3)) fun x => by have := R_pos x; positivity)
theorem b_continuous : Continuous b :=
  continuous_const.div (continuous_const.mul (R_continuous.pow 5)) fun x => by have := R_pos x; positivity
theorem z_continuous (ξ : Vec) : Continuous (z ξ) := continuous_id.inner continuous_const
theorem s_continuous (ξ : Vec) : Continuous (s ξ) := (continuous_norm.pow 2).sub ((z_continuous ξ).pow 2)
theorem input_continuous (ξ : Vec) : Continuous (input ξ) := k_continuous.smul continuous_const
theorem V_continuous (ξ : Vec) : Continuous (V ξ) :=
  (a_continuous.smul continuous_const).add ((b_continuous.mul (z_continuous ξ)).smul continuous_id)
theorem pot_continuous (ξ : Vec) : Continuous (pot ξ) := (k_continuous.sub a_continuous).mul (z_continuous ξ)
theorem q_continuous (ξ : Vec) : Continuous (q ξ) :=
  ((((V_continuous ξ).norm.pow 2).div_const _).sub k_continuous).add ((continuous_const.mul k_continuous).mul (s_continuous ξ))
theorem flux_continuous (ξ : Vec) (i j : Axis) : Continuous (flux ξ i j) :=
  ((((EuclideanSpace.proj i).continuous.comp (V_continuous ξ)).mul
    ((EuclideanSpace.proj j).continuous.comp (V_continuous ξ))).sub
    (((EuclideanSpace.proj i).continuous.comp (input_continuous ξ)).mul continuous_const)).sub
    ((q_continuous ξ).mul continuous_const)

theorem input_compact (ξ : Vec) : HasCompactSupport (input ξ) :=
  (isCompact_closedBall (0 : Vec) 1).of_isClosed_subset (isClosed_tsupport _) <|
    closure_minimal (fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]; by_contra! h; exact hx (by simp [input, k, cut_outside h.le]))
      Metric.isClosed_closedBall
theorem k_nonneg (x : Vec) : 0 ≤ k x := mul_nonneg (by norm_num) (le_max_left _ _)
theorem norm_input (hξ : ‖ξ‖ = 1) (x : Vec) : ‖input ξ x‖ = k x := by
  rw [input, norm_smul, hξ, mul_one, Real.norm_of_nonneg (k_nonneg x)]

end CriticalNS.Hill

namespace CriticalNS.Scheme

/-!
## Positive Spectrum

Taking the squared modulus of the Fourier transform of the low-pass cutoff yields a nonnegative Schwartz function of spectral radius 4.
-/

def bump : 𝓢(Vec, ℂ) := compactSupport_lowProfile.toSchwartzMap smooth_lowProfile
@[expose] def seed (x : Vec) : ℝ := ‖𝓕 lowProfile x‖ ^ 2
def seedSpectrum : 𝓢(Vec, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) bump bump
theorem seed_nonneg (x : Vec) : 0 ≤ seed x := sq_nonneg _
theorem seed_continuous : Continuous seed := (show Continuous (𝓕 lowProfile) from (𝓕 bump).continuous).norm.pow 2

private theorem seed_as_fourier : (fun x => (seed x : ℂ)) = (𝓕 seedSpectrum : 𝓢(Vec, ℂ)) := by
  rw [seedSpectrum, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply]
  funext x
  have hconj : conj (𝓕 lowProfile x) = 𝓕 lowProfile x := by
    have he : 𝓕⁻ lowProfile = 𝓕 lowProfile := by
      rw [Real.fourierInv_eq_fourier_comp_neg]; congr 1; funext z
      rw [lowProfile, lowProfile, cutoff_eq, cutoff_eq, norm_neg]
    refine Eq.trans (b := 𝓕⁻ lowProfile x) ?_ (congrFun he x)
    rw [Real.fourier_eq', ← integral_conj, Real.fourierInv_eq']
    exact integral_congr_ae (ae_of_all _ fun y => by simp [smul_eq_mul, lowProfile, ← Complex.exp_conj, map_ofNat])
  change (↑(‖𝓕 lowProfile x‖ ^ 2) : ℂ) = 𝓕 lowProfile x * 𝓕 lowProfile x
  rw [Complex.ofReal_pow, ← Complex.conj_mul', hconj]

theorem seed_zero : 0 < seed 0 := by
  have hpos : 0 < ∫ z, cutoff z :=
    smooth_cutoff.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero compactSupport_cutoff
      cutoff_nonneg (x := 0) (by rw [(cutoff_eq_one_iff _).mpr (by simp)]; norm_num)
  rw [seed, show 𝓕 lowProfile 0 = ↑(∫ z, cutoff z) by simp [Real.fourier_eq', lowProfile, integral_complex_ofReal],
    Complex.norm_real, Real.norm_of_nonneg hpos.le]
  exact pow_pos hpos _

theorem integrable_seed_moment (p : ℕ) : Integrable (fun x => seed x * (1 + ‖x‖) ^ p) := by
  simpa only [← seed_as_fourier, Complex.norm_real, Real.norm_of_nonneg (seed_nonneg _), one_mul] using
    integrable_weighted_schwartz (𝓕 seedSpectrum) 1 p

theorem integrable_seed : Integrable seed := by simpa using integrable_seed_moment 0

theorem seed_band {ξ : Vec} (h : 4 ≤ ‖ξ‖) : 𝓕 (fun y => (seed y : ℂ)) ξ = 0 := by
  rw [seed_as_fourier]
  have he := Real.fourierInv_eq_fourier_neg ((𝓕 seedSpectrum : 𝓢(Vec, ℂ))) (-ξ)
  rw [neg_neg, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq] at he
  rw [← he, seedSpectrum, SchwartzMap.convolution_apply]
  change (∫ u, lowProfile u * lowProfile (-ξ - u)) = 0
  have hz (u : Vec) : lowProfile u * lowProfile (-ξ - u) = 0 := by
    rcases le_total 2 ‖u‖ with hu | hu
    · simp [lowProfile, (cutoff_eq_zero_iff u).mpr hu]
    · simp [lowProfile, (cutoff_eq_zero_iff _).mpr (by linarith [norm_sub_norm_le (-ξ) u, norm_neg ξ] : 2 ≤ ‖-ξ - u‖)]
  simp_rw [hz, integral_zero]

end CriticalNS.Scheme

namespace CriticalNS.Damped

/-!
## Spatially Smooth Families Continuous in Time

Time integration is treated as a linear equation depending on spatial
parameters, and the inverse variation is likewise governed by a linear equation.
Both steps rely only on smooth dependence for linear equations, avoiding global
Lipschitz exponents in quantitative estimates.
-/

section

open PDE.Analysis PDE.Analysis.ODE

variable {a b s t : ℝ} {n : ℕ}

section Primitive

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {G H : ℝ → E → F}

/-- Spatial smoothness of any family solving a linear parameter-dependent ODE on `[a, b]`. -/
theorem smooth_of_linear_ode [FiniteDimensional ℝ F] {A : ℝ → E → F →L[ℝ] F} {B Y : ℝ → E → F}
    {Y₀ : E → F} {K : ℝ≥0} (hA : IsSmoothFamilyOn n A (Icc a b))
    (hB : IsSmoothFamilyOn n B (Icc a b)) (hK : ∀ r ∈ Icc a b, ∀ x, ‖A r x‖ ≤ K)
    (hs : s ∈ Icc a b) (h0 : ContDiff ℝ n Y₀) (hY0 : ∀ x, Y s x = Y₀ x)
    (hderiv : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt (fun u => Y u x) (A r x (Y r x) + B r x) (Icc a b) r) :
    IsSmoothFamilyOn n Y (Icc a b) :=
  (isSmoothFamilyOn_linearFlowOn hA hB hK hs h0).congr fun t ht => funext fun x =>
    ((isLipschitzFieldOn_linear hA.continuousOn hB.continuousOn hK x).eq_flowOn_of_hasDerivWithinAt
      subset_rfl hs (hY0 x) (hderiv x) t ht).symm

/-! Only continuity in time is required; either endpoint may serve as basepoint or target. -/
theorem primitive_deriv {g : ℝ → F} [CompleteSpace F] (hg : ContinuousOn g (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => ∫ z in s..r, g z) (g t) (Icc a b) t := by
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (hg.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)

theorem smooth_primitive [FiniteDimensional ℝ F] (hG : IsSmoothFamilyOn n G (Icc a b)) (hs : s ∈ Icc a b) :
    IsSmoothFamilyOn n (fun t x => ∫ r in s..t, G r x) (Icc a b) :=
  smooth_of_linear_ode (A := fun _ _ => (0 : F →L[ℝ] F)) (B := G) (K := 0)
    (isSmoothFamilyOn_const contDiff_const) hG (by simp) hs (contDiff_const (c := (0 : F)))
    (fun _ => intervalIntegral.integral_same) fun x r hr => by
      simpa only [zero_apply, zero_add] using primitive_deriv (continuousOn_slice hG x) hs hr

/-- Commutation of spatial and time differentiation: it suffices that the given right-hand side be spatially differentiable with jointly continuous first derivative. -/
theorem time_deriv_fderiv [CompleteSpace F] (hG : IsSmoothFamilyOn 1 G (Icc a b))
    (hH : ∀ r ∈ Icc a b, Differentiable ℝ (H r))
    (heq : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => H z x) (G r x) (Icc a b) r)
    (ht : t ∈ Icc a b) (x : E) :
    HasDerivWithinAt (fun r => fderiv ℝ (H r) x) (fderiv ℝ (G t) x) (Icc a b) t := by
  have hF (r : ℝ) (hr : r ∈ Icc a b) : fderiv ℝ (H r) x = fderiv ℝ (H t) x + ∫ z in t..r, fderiv ℝ (G z) x := by
    have hrep : H r = fun y => H t y + ∫ z in t..r, G z y := funext fun y => by
      simpa only [intervalIntegral.integral_same, sub_zero, sub_eq_iff_eq_add] using
        eq_of_hasDerivWithinAt_zero (convex_Icc a b) (f := fun u => H u y - ∫ z in t..u, G z y)
          (fun u hu => by rw [← sub_self (G u y)]; exact (heq y u hu).sub (primitive_deriv (continuousOn_slice hG y) ht hu))
          ht hr
    rw [hrep]; exact ((hH t ht x).hasFDerivAt.add (hasFDerivAt_integral_of_isSmoothFamilyOn hG ht hr x)).fderiv
  exact ((primitive_deriv (continuousOn_slice (isSmoothFamilyOn_succ_iff.mp hG).2.2 x) ht ht).const_add
    (fderiv ℝ (H t) x)).congr_of_mem hF ht

end Primitive

section Flow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {v : ℝ → E → E} {Dv : ℝ → E → E →L[ℝ] E} {K : ℝ≥0}

/-- With fixed terminal time, the backward characteristic map likewise forms a spatially smooth family up to order n. -/
theorem smooth_flow_initial (hv : IsC1FieldOn v Dv a b K)
    (hsm : IsSmoothFamilyOn n v (Icc a b)) (hs : s ∈ Icc a b) :
    IsSmoothFamilyOn n (fun t x => flowOn v a b s t x) (Icc a b) := by
  induction n with
  | zero =>
    rw [isSmoothFamilyOn_zero_iff]
    exact hv.isLipschitzFieldOn.continuousOn_flowOn.comp
      (continuousOn_const.prodMk (continuousOn_fst.prodMk continuousOn_snd)) fun _ hq => ⟨hs, hq.1, mem_univ _⟩
  | succ n ih =>
    have hX := ih (hsm.mono (Nat.le_succ n))
    have hDv : IsSmoothFamilyOn n Dv (Icc a b) :=
      (isSmoothFamilyOn_succ_iff.mp hsm).2.2.congr fun r hr => funext fun y => (hv.hasFDerivAt r hr y).fderiv
    have hinv : IsSmoothFamilyOn n (fun t x => variationOn v Dv a b s t (flowOn v a b t s x)) (Icc a b) :=
      smooth_of_linear_ode (A := fun r x => -(compL ℝ E E E).flip (Dv r (flowOn v a b r s x)))
        (B := fun _ _ => (0 : E →L[ℝ] E)) (K := K)
        (IsSmoothFamilyOn.clm_comp (Q := E →L[ℝ] E) (R := (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E)
          (-(compL ℝ E E E).flip) (hDv.comp (hv.isSmoothFamilyOn_flowOn (hsm.mono (Nat.le_succ _)) hs)))
        (isSmoothFamilyOn_const contDiff_const)
        (fun r hr x => by rw [norm_neg]; exact (norm_compL_flip_le (F := E) _).trans (hv.norm_le r hr _))
        hs (contDiff_const (c := ContinuousLinearMap.id ℝ E))
        (fun x => by rw [hv.isLipschitzFieldOn.flowOn_self hs, hv.variationOn_self hs])
        (fun x r hr => by
          change HasDerivWithinAt _ (_ + (0 : E →L[ℝ] E)) _ _
          rw [add_zero]; exact hv.hasDerivWithinAt_variationOn_inverse hr hs x)
    rw [isSmoothFamilyOn_succ_iff]
    exact ⟨fun r hr x => (hv.hasFDerivAt_flowOn hs hr x).differentiableAt, hX.continuousOn,
      (hinv.comp hX).congr fun r hr => funext fun x => by
        rw [hv.isLipschitzFieldOn.flowOn_flowOn_self hs hr, (hv.hasFDerivAt_flowOn hs hr x).fderiv]⟩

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
  have hcomp (r : ℝ) (hr : r ∈ Icc a b) (g : E → F) (hg : Differentiable ℝ g) :
      (fderiv ℝ (g ∘ X r) x).comp (variationOn v Dv a b s r (X r x)) = fderiv ℝ g (X r x) := by
    rw [fderiv_comp x (hg _) (hv.hasFDerivAt_flowOn hr hs x).differentiableAt,
      (hv.hasFDerivAt_flowOn hr hs x).fderiv, ContinuousLinearMap.comp_assoc,
      hv.variationOn_comp_variationOn_flowOn hr hs, ContinuousLinearMap.comp_id]
  have h := (time_deriv_fderiv (H := fun r => H r ∘ X r) (hG.comp (hv.isSmoothFamilyOn_flowOn hsm hs))
    (fun r hr => (hH r hr).comp fun y => (hv.hasFDerivAt_flowOn hr hs y).differentiableAt) heq ht x).clm_comp
    (hv.hasDerivWithinAt_variationOn_inverse ht hs x)
  change HasDerivWithinAt (fun r => (fderiv ℝ (H r ∘ X r) x).comp (variationOn v Dv a b s r (X r x)))
    ((fderiv ℝ (G t ∘ X t) x).comp (variationOn v Dv a b s t (X t x)) +
      (fderiv ℝ (H t ∘ X t) x).comp (-(variationOn v Dv a b s t (X t x)).comp (Dv t (X t x)))) _ _ at h
  rw [hcomp t ht _ ((hG.contDiff ht).differentiable (by simp)), ContinuousLinearMap.comp_neg,
    ← ContinuousLinearMap.comp_assoc, hcomp t ht _ (hH t ht), ← sub_eq_add_neg] at h
  exact h.congr_of_mem (fun r hr => (hcomp r hr _ (hH r hr)).symm) ht

end Flow

end

/-!
## Spatial Commutation Remainder for Damped Transport

Each spatial derivative is weighted by the same length w. Ordered derivative
lists record the differentiation order, distributing the product rule step by
step and bounding all terms at the same point via two local upper bounds,
without spatial maxima or regularized absolute values.
-/

section

open Hill

variable {w : ℝ} {f g : Vec → ℝ} {v : Vec → Vec}

/-! Single-step scaled partial derivative. -/
@[expose] def step (w : ℝ) (i : Axis) (f : Vec → ℝ) (x : Vec) : ℝ := w * fderiv ℝ f x (axis i)

/-- Derivatives applied from right to left, weighted by the corresponding power of w at each order. -/
@[expose] def jet (w : ℝ) : List Axis → (Vec → ℝ) → Vec → ℝ
  | [] => id
  | i :: l => fun f => step w i (jet w l f)

@[simp] theorem jet_nil (w : ℝ) (f : Vec → ℝ) : jet w [] f = f := rfl
theorem jet_cons (w : ℝ) (i : Axis) (l : List Axis) (f : Vec → ℝ) : jet w (i :: l) f = step w i (jet w l f) := rfl
theorem jet_append (w : ℝ) (l m : List Axis) (f : Vec → ℝ) : jet w (l ++ m) f = jet w l (jet w m f) := by
  induction l with | nil => rfl | cons i l ih => rw [List.cons_append, jet_cons, jet_cons, ih]
theorem step_scale (w z : ℝ) (i : Axis) (f : Vec → ℝ) : step (w * z) i f = fun x => w * step z i f x :=
  funext fun _ => mul_assoc _ _ _
theorem smooth_step (hf : ContDiff ℝ ∞ f) (w : ℝ) (i : Axis) : ContDiff ℝ ∞ (step w i f) :=
  contDiff_const.mul ((hf.fderiv_right (by simp)).clm_apply contDiff_const)
theorem smooth_jet (hf : ContDiff ℝ ∞ f) (w : ℝ) (l : List Axis) : ContDiff ℝ ∞ (jet w l f) := by
  induction l with | nil => exact hf | cons i l ih => exact smooth_step ih w i
theorem smooth_coord (hv : ContDiff ℝ ∞ v) (j : Axis) : ContDiff ℝ ∞ (fun x => v x j) :=
  (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).contDiff.comp hv

theorem jet_const_mul (hf : ContDiff ℝ ∞ f) (w : ℝ) (l : List Axis) (c : ℝ) :
    jet w l (fun x => c * f x) = fun x => c * jet w l f x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [jet_cons, jet_cons, ih]; funext x
    rw [step, step, fderiv_const_mul ((smooth_jet hf w l).differentiable (by simp) x)]; exact mul_left_comm _ _ _

theorem jet_scale (hf : ContDiff ℝ ∞ f) (w z : ℝ) (l : List Axis) :
    jet (w * z) l f = fun x => w ^ l.length * jet z l f x := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [jet_cons, jet_cons, ih]; funext x
    rw [step, step, fderiv_const_mul ((smooth_jet hf z l).differentiable (by simp) x),
      smul_apply, smul_eq_mul, List.length_cons, pow_succ]; ring

theorem jet_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : ℝ) (l : List Axis) :
    jet w l (f + g) = jet w l f + jet w l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [jet_cons, jet_cons, jet_cons, ih]; funext x
    rw [Pi.add_apply, step, step, step, fderiv_add ((smooth_jet hf w l).differentiable (by simp) x)
      ((smooth_jet hg w l).differentiable (by simp) x), add_apply, mul_add]

theorem jet_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : ℝ) (l : List Axis) :
    jet w l (f - g) = jet w l f - jet w l g := by
  have heq : f - g = f + fun x => (-1 : ℝ) * g x := funext fun _ => by simp [sub_eq_add_neg]
  rw [heq, jet_add hf (contDiff_const.mul hg), jet_const_mul hg]; funext _; simp [sub_eq_add_neg]

theorem jet_sum {ι : Type*} {S : Finset ι} {u : ι → Vec → ℝ}
    (hu : ∀ i ∈ S, ContDiff ℝ ∞ (u i)) (w : ℝ) (l : List Axis) :
    jet w l (∑ i ∈ S, u i) = ∑ i ∈ S, jet w l (u i) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [jet_cons, ih]; funext x
    simp only [jet_cons, step, fderiv_sum fun i hi => (smooth_jet (hu i hi) w l).differentiable (by simp) x,
      sum_apply, Finset.mul_sum, Finset.sum_apply]

theorem step_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : ℝ) (i : Axis) :
    step w i (f * g) = (step w i f) * g + f * (step w i g) := funext fun x => by
  simp only [step, Pi.add_apply, Pi.mul_apply, fderiv_mul (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x), add_apply, smul_apply, smul_eq_mul]; ring

/-- Binomial sum: the index j carries coefficient C(n, j), recursively preserving the input constant at each order. -/
@[expose] def binomial (P : ℕ → ℝ) : ℕ → ℝ
  | 0 => P 0
  | n + 1 => binomial (fun j => P (j + 1)) n + binomial P n

private theorem binomial_le {P Q : ℕ → ℝ} (n : ℕ) (h : ∀ j ≤ n, P j ≤ Q j) : binomial P n ≤ binomial Q n := by
  induction n generalizing P Q with
  | zero => exact h 0 le_rfl
  | succ n ih => exact add_le_add (ih fun j hj => h _ (Nat.succ_le_succ hj)) (ih fun j hj => h _ (by omega))

private theorem binomial_const (C : ℝ) (n : ℕ) : binomial (fun _ => C) n = 2 ^ n * C := by
  induction n with | zero => simp [binomial] | succ n ih => rw [binomial, ih, pow_succ]; ring

/-- Product estimate using a uniform bound across all orders for the second factor. -/
private theorem jet_mul_le {P : ℕ → ℝ} {Q : ℝ} {x : Vec}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (l : List Axis)
    (hp : ∀ m : List Axis, m.length ≤ l.length → |jet w m f x| ≤ P m.length)
    (hq : ∀ m : List Axis, m.length ≤ l.length → |jet w m g x| ≤ Q) :
    |jet w l (f * g) x| ≤ binomial P l.length * Q := by
  induction l using List.reverseRecOn generalizing f g P with
  | nil =>
    rw [jet_nil, Pi.mul_apply, abs_mul, List.length_nil, binomial]
    exact mul_le_mul (hp [] le_rfl) (hq [] le_rfl) (abs_nonneg _) ((abs_nonneg _).trans (hp [] le_rfl))
  | append_singleton l i ih =>
    simp only [List.length_append, List.length_singleton] at hp hq ⊢
    rw [jet_append, jet_cons, jet_nil, step_mul hf hg,
      jet_add (f := step w i f * g) (g := f * step w i g) ((smooth_step hf w i).mul hg) (hf.mul (smooth_step hg w i)),
      Pi.add_apply, binomial, add_mul]
    exact (abs_add_le _ _).trans (add_le_add
      (ih (P := fun j => P (j + 1)) (smooth_step hf w i) hg
        (fun m hm => by simpa only [jet_append, jet_cons, jet_nil, List.length_append, List.length_singleton] using hp (m ++ [i]) (by simp [hm]))
        (fun m hm => hq _ (by omega)))
      (ih (P := P) hf (smooth_step hg w i) (fun m hm => hp _ (by omega))
        (fun m hm => by simpa only [jet_append, jet_cons, jet_nil, List.length_append, List.length_singleton] using hq (m ++ [i]) (by simp [hm]))))

/-- The two sequences correspond to the damping and the drift, both indexed
starting from first-order derivatives. The first index counts already-commuted
derivatives, and the second counts subsequently applied derivatives. -/
@[expose] def loss (S V : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, m => loss S V n (m + 1) + binomial S m + 3 * binomial V m

private theorem loss_le {S V S' V' : ℕ → ℝ} (n m : ℕ)
    (hS : ∀ j < n + m, S j ≤ S' j) (hV : ∀ j < n + m, V j ≤ V' j) : loss S V n m ≤ loss S' V' n m := by
  induction n generalizing m with
  | zero => exact le_rfl
  | succ n ih =>
    have := ih (m + 1) (fun j hj => hS j (by omega)) (fun j hj => hV j (by omega))
    have := binomial_le m fun j hj => hS j (by omega)
    have := binomial_le m fun j hj => hV j (by omega)
    rw [loss, loss]; gcongr

private theorem loss_const (S V : ℝ) (n m : ℕ) :
    loss (fun _ => S) (fun _ => V) n m = 2 ^ m * (2 ^ n - 1) * (S + 3 * V) := by
  induction n generalizing m with
  | zero => simp [loss]
  | succ n ih => rw [loss, ih, binomial_const, binomial_const, pow_succ, pow_succ]; ring

/-- Commutation remainder between scaled spatial derivatives and the drift-damping operator; the drift term shifts the weight to the next derivative order of the solution. -/
@[expose] def remainder (w : ℝ) (v : Vec → Vec) (κ f : Vec → ℝ) : List Axis → Vec → ℝ
  | [] => 0
  | i :: l => step w i (remainder w v κ f l) - step w i κ * jet w l f -
      ∑ j : Axis, step 1 i (fun x => v x j) * jet w (j :: l) f

variable {κ : Vec → ℝ}

theorem smooth_sum {ι : Type*} {S : Finset ι} {u : ι → Vec → ℝ}
    (hu : ∀ i ∈ S, ContDiff ℝ ∞ (u i)) : ContDiff ℝ ∞ (∑ i ∈ S, u i) := by
  rw [show (∑ i ∈ S, u i) = fun x => ∑ i ∈ S, u i x from funext fun x => Finset.sum_apply x S u]
  exact ContDiff.sum hu

theorem smooth_remainder (hv : ContDiff ℝ ∞ v) (hκ : ContDiff ℝ ∞ κ)
    (hf : ContDiff ℝ ∞ f) (w : ℝ) (l : List Axis) : ContDiff ℝ ∞ (remainder w v κ f l) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih =>
    exact ((smooth_step ih w i).sub ((smooth_step hκ w i).mul (smooth_jet hf w l))).sub <|
      smooth_sum fun j _ => (smooth_step (smooth_coord hv j) 1 i).mul (smooth_jet hf w (j :: l))

/-- Pointwise commutation bound: S and V need only control the first- and
higher-order derivatives of the damping and drift at that point. The index m is
used for induction and is taken empty in applications. -/
theorem jet_remainder_le {x : Vec} {S V : ℕ → ℝ} {B : ℝ}
    (hv : ContDiff ℝ ∞ v) (hκ : ContDiff ℝ ∞ κ) (hf : ContDiff ℝ ∞ f) (l m : List Axis)
    (hs : ∀ i (p : List Axis), p.length < l.length + m.length → |jet w p (step w i κ) x| ≤ S p.length)
    (hu : ∀ i j (p : List Axis), p.length < l.length + m.length → |jet w p (step 1 i (fun y => v y j)) x| ≤ V p.length)
    (hB : ∀ p : List Axis, p.length ≤ l.length + m.length → |jet w p f x| ≤ B) :
    |jet w m (remainder w v κ f l) x| ≤ loss S V l.length m.length * B := by
  induction l generalizing m with
  | nil =>
    have h0 : jet w m 0 = 0 := by simpa only [zero_mul, Pi.zero_def] using jet_const_mul (f := 0) contDiff_const w m 0
    simp [remainder, h0, loss]
  | cons i l ih =>
    rw [remainder, List.length_cons, loss]; simp only [List.length_cons] at hs hu hB
    let L (j : Axis) := step 1 i (fun y => v y j) * jet w (j :: l) f
    have hL (j : Axis) (_ : j ∈ Finset.univ) : ContDiff ℝ ∞ (L j) :=
      (smooth_step (smooth_coord hv j) 1 i).mul (smooth_jet hf w (j :: l))
    have hR := smooth_step (smooth_remainder hv hκ hf w l) w i
    have hK : ContDiff ℝ ∞ (step w i κ * jet w l f) := (smooth_step hκ w i).mul (smooth_jet hf w l)
    rw [jet_sub (f := step w i (remainder w v κ f l) - step w i κ * jet w l f) (hR.sub hK) (smooth_sum hL),
      jet_sub hR hK, jet_sum hL, Pi.sub_apply, Pi.sub_apply, Finset.sum_apply, add_mul, add_mul]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
    · simpa only [List.length_append, List.length_singleton, jet_append, jet_cons, jet_nil] using
        ih (m ++ [i]) (fun a p hp => hs a p (by simp at hp; omega))
          (fun a b p hp => hu a b p (by simp at hp; omega)) (fun p hp => hB p (by simp at hp; omega))
    · exact jet_mul_le (smooth_step hκ w i) (smooth_jet hf w l) m (fun p hp => hs i p (by omega))
        (fun p hp => by rw [← jet_append]; exact hB _ (by rw [List.length_append]; omega))
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
        jet_mul_le (smooth_step (smooth_coord hv j) 1 i) (smooth_jet hf w (j :: l)) m
          (fun p hp => hu i j p (by omega))
          (fun p hp => by rw [← jet_append]; exact hB _ (by simp; omega))).trans ?_)
      simp [Finset.sum_const, mul_assoc]

theorem loss_mono {S V : ℕ → ℝ} (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j) (m : ℕ) :
    Monotone (fun n => loss S V n m) := by
  have hsucc (n m : ℕ) : loss S V (n + 1) m = loss S V n m + binomial S (n + m) + 3 * binomial V (n + m) := by
    induction n generalizing m with
    | zero => simp [loss]
    | succ n ih =>
      rw [loss, ih, show loss S V (n + 1) m = loss S V n (m + 1) + binomial S m + 3 * binomial V m from rfl,
        show n.succ + m = n + (m + 1) by omega]; ring
  have hnn {P : ℕ → ℝ} (hp : ∀ j, 0 ≤ P j) (p : ℕ) : 0 ≤ binomial P p := by
    simpa only [binomial_const, mul_zero] using binomial_le (P := fun _ => 0) p fun j _ => hp j
  exact monotone_nat_of_le_succ fun n => by rw [hsucc]; linarith [hnn hS (n + m), hnn hV (n + m)]

theorem loss_scale (S V : ℕ → ℝ) (c : ℝ) (n m : ℕ) :
    loss (fun j => S j * c) (fun j => V j * c) n m = loss S V n m * c := by
  have hb (P : ℕ → ℝ) (p : ℕ) : binomial (fun j => P j * c) p = binomial P p * c := by
    induction p generalizing P with
    | zero => rfl
    | succ p ih => rw [binomial, binomial, ih (fun j => P (j + 1)), ih P, add_mul]
  induction n generalizing m with
  | zero => simp [loss]
  | succ n ih => rw [loss, loss, ih, hb, hb]; ring

end

end CriticalNS.Damped

namespace CriticalNS.Scheme

/-!
## Positive Weight

Slow-variation bound for the three-dimensional product weight; setting n = 6 yields the exponent 36 in the positive-weight lemma.
-/

@[expose] def decayWeight (u : Vec) (n : ℕ) : ℝ := ∏ j : Axis, 1 / (1 + (u j) ^ 2) ^ n

theorem decayWeight_shift (u v : Vec) (n : ℕ) :
    decayWeight (u - v) n ≤ (1 + ‖v‖) ^ (6 * n) * decayWeight u n := by
  have hcoord (j : Axis) : 1 / (1 + ((u - v) j) ^ 2) ^ n ≤ (1 + ‖v‖) ^ (2 * n) * (1 / (1 + (u j) ^ 2) ^ n) := by
    set a := (u - v) j; set b := v j
    have hb : |b| ≤ ‖v‖ := PiLp.norm_apply_le v j
    have hbase : 1 + (u j) ^ 2 ≤ (1 + ‖v‖) ^ 2 * (1 + a ^ 2) := by
      have h1 : 1 + (a + b) ^ 2 ≤ (1 + |b|) ^ 2 * (1 + a ^ 2) := by
        have h2a : 2 * |a| ≤ 1 + a ^ 2 := by nlinarith [sq_nonneg (1 - |a|), sq_abs a]
        have hab : a * b ≤ |a| * |b| := (le_abs_self _).trans_eq (abs_mul a b)
        nlinarith [sq_abs b, mul_le_mul_of_nonneg_right h2a (abs_nonneg b),
          show 0 ≤ a ^ 2 * b ^ 2 by positivity, show 0 ≤ |b| * (1 + a ^ 2) by positivity]
      rw [show u j = a + b by simp [a, b]]; exact h1.trans (by gcongr)
    have hpow : (1 + (u j) ^ 2) ^ n ≤ (1 + ‖v‖) ^ (2 * n) * (1 + a ^ 2) ^ n := by
      calc (1 + (u j) ^ 2) ^ n ≤ ((1 + ‖v‖) ^ 2 * (1 + a ^ 2)) ^ n := by gcongr
        _ = (1 + ‖v‖) ^ (2 * n) * (1 + a ^ 2) ^ n := by rw [mul_pow, ← pow_mul]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; linarith
  calc decayWeight (u - v) n = ∏ j : Axis, 1 / (1 + ((u - v) j) ^ 2) ^ n := rfl
    _ ≤ ∏ j : Axis, (1 + ‖v‖) ^ (2 * n) * (1 / (1 + (u j) ^ 2) ^ n) := by gcongr with j; exact hcoord j
    _ = (1 + ‖v‖) ^ (6 * n) * decayWeight u n := by
      rw [decayWeight, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        show Fintype.card Axis = 3 from Fintype.card_fin 3, ← pow_mul]; ring_nf

theorem decayWeight_lower (u : Vec) (n : ℕ) : 1 / (1 + ‖u‖) ^ (6 * n) ≤ decayWeight u n := by
  have h := decayWeight_shift u u n
  rw [show decayWeight (u - u) n = 1 by simp [decayWeight]] at h
  rw [div_le_iff₀ (by positivity)]; linarith

theorem decayWeight_pos (u : Vec) (n : ℕ) : 0 < decayWeight u n :=
  lt_of_lt_of_le (by positivity) (decayWeight_lower u n)

theorem decayWeight_smooth (n : ℕ) : ContDiff ℝ ∞ (fun u : Vec => decayWeight u n) := by
  have h (i : Axis) : ContDiff ℝ ∞ (fun u : Vec => 1 / (1 + (u i) ^ 2) ^ n) :=
    contDiff_const.div ((contDiff_const.add ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).contDiff.pow 2)).pow n)
      fun _ => by positivity
  simp only [decayWeight, Fin.prod_univ_three]; exact ((h 0).mul (h 1)).mul (h 2)

end CriticalNS.Scheme

namespace CriticalNS.Damped

/-!
## Preserving Local Damping Order by Order

Here M is the envelope at the current point, and S j, V j control the (j + 1)-st
derivatives of M and the drift, respectively. Rescaling the weight from d to θd
introduces an extra factor of θ in the damping remainder. Terms are compared
first via the exact coefficient at each order, and then a single set of
constants covers all iteration steps, frequency bands, time intervals, and k ≤ 6.
-/

/-! All ordered spatial derivatives from order 0 through k. -/
@[expose] def words (k : ℕ) : Finset (List Axis) :=
  (Finset.range (k + 1)).biUnion fun n => Finset.univ.image (@List.ofFn Axis n)

@[simp] theorem mem_words {k : ℕ} {l : List Axis} : l ∈ words k ↔ l.length ≤ k := by
  simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
    true_and, Nat.lt_succ_iff]
  exact ⟨by rintro ⟨n, hn, f, rfl⟩; simpa using hn, fun h => ⟨l.length, h, l.get, List.ofFn_get l⟩⟩

/-- Each coefficient corresponds to a positive derivative order; the first derivative of the drift carries no factor of d. -/
structure MajorizedAt (d : ℝ) (k : ℕ) (S V : ℕ → ℝ) (v : Vec → Vec) (M : Vec → ℝ) (x : Vec) : Prop where
  nonneg : 0 ≤ M x
  envelope : ∀ i (p : List Axis), p.length < k → |jet d p (step d i M) x| ≤ S p.length * M x
  drift : ∀ i j (p : List Axis), p.length < k → |jet d p (step 1 i (fun y => v y j)) x| ≤ V p.length * M x

/-- Explicit record of order-by-order constants and powers of θ. -/
@[expose] def cost (c θ : ℝ) (S V : ℕ → ℝ) (k : ℕ) : ℝ :=
  loss (fun j => c * θ ^ (j + 1) * S j) (fun j => θ ^ j * V j) k 0

variable {d c θ : ℝ} {k : ℕ} {S V : ℕ → ℝ} {v : Vec → Vec} {M f : Vec → ℝ} {x : Vec}

theorem cost_mono (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j) :
    Monotone (cost c θ S V) :=
  loss_mono (fun j => mul_nonneg (by positivity) (hS j)) (fun j => mul_nonneg (by positivity) (hV j)) 0

/-- A uniform choice for k ≤ 6: taking θ = c⁻¹ requires only c ≥ 1 and
c ≥ 126 (A + 3D), which reduces to c ≥ 504 A when damping and drift share the
same constant. -/
theorem half_reserve {A D : ℝ} (hk : k ≤ 6) (hc : 1 ≤ c)
    (hsize : 126 * (A + 3 * D) ≤ c) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hS : ∀ j < k, S j ≤ A) (hV : ∀ j < k, V j ≤ D) :
    c / 2 ≤ c - cost c c⁻¹ S V k := by
  have hc' : 0 < c := by linarith
  have hθ : 0 ≤ c⁻¹ := by positivity
  have hθ1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  have hcost : cost c c⁻¹ S V k ≤ (2 ^ k - 1) * (A + 3 * D) :=
    (loss_le (S' := fun _ => A) (V' := fun _ => D) k 0
      (fun j hj => by
        rw [show c * (c⁻¹) ^ (j + 1) * S j = (c⁻¹) ^ j * S j by rw [pow_succ']; field_simp]
        exact (mul_le_mul_of_nonneg_left (hS j (by omega)) (by positivity)).trans (mul_le_of_le_one_left hA (pow_le_one₀ hθ hθ1)))
      (fun j hj => (mul_le_mul_of_nonneg_left (hV j (by omega)) (by positivity)).trans
        (mul_le_of_le_one_left hD (pow_le_one₀ hθ hθ1)))).trans_eq (by rw [loss_const, pow_zero, one_mul])
  have hp : (2 : ℝ) ^ k ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hk
  have hu : ((2 : ℝ) ^ k - 1) * (A + 3 * D) ≤ (2 ^ 6 - 1) * (A + 3 * D) := by gcongr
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
    (hu : ∀ r ∈ Icc s t, ContDiff ℝ ∞ (u r)) (hm : ∀ r ∈ Icc s t, ContDiff ℝ ∞ (m r))
    (hY : ∀ r ∈ Icc s t, ContDiff ℝ ∞ (Y r)) (hmX : ContinuousOn (fun r => m r (X r)) (Icc s t))
    (hmaj : ∀ r ∈ Icc s t, MajorizedAt d k S V (u r) (m r) (X r))
    (heq : ∀ l : List Axis, l.length ≤ k → JetEquation u (fun r y => c * m r y) Y X (θ * d) l (Icc s t))
    (hA : ∀ l : List Axis, l.length ≤ k → |jet (θ * d) l (Y s) (X s)| ≤ A)
    {l : List Axis} (hl : l.length ≤ k) :
    Real.exp ((c - cost c θ S V k) * ∫ r in s..t, m r (X r)) * |jet (θ * d) l (Y t) (X t)| ≤ A := by
  rw [show (c - cost c θ S V k) * (∫ r in s..t, m r (X r)) = ∫ r in s..t, c * m r (X r) - cost c θ S V k * m r (X r) by
    rw [← intervalIntegral.integral_const_mul]; simp only [sub_mul]]
  refine damped_integral (S := words k) (Y := fun p r => jet (θ * d) p (Y r) (X r))
    (κ := fun r => c * m r (X r)) (μ := fun r => cost c θ S V k * m r (X r)) hst
    ((continuousOn_const.mul hmX).sub (continuousOn_const.mul hmX))
    (fun p hp => hA p (mem_words.mp hp)) (fun p hp r hr => ⟨_, heq p (mem_words.mp hp) r hr, fun B hB => ?_⟩)
    l (mem_words.mpr hl)
  have hrem : |remainder (θ * d) (u r) (fun y => c * m r y) (Y r) p (X r)| ≤ cost c θ S V p.length * m r (X r) * B := by
    rw [cost, ← loss_scale]
    refine jet_remainder_le (hu r hr) (contDiff_const.mul (hm r hr)) (hY r hr) p [] (fun i q hq => ?_)
      (fun i j q hq => ?_) (fun q hq => hB q (mem_words.mpr (by simpa using hq.trans (mem_words.mp hp))))
    · have hs' : step (θ * d) i (fun y => c * m r y) = fun y => (c * θ) * step d i (m r) y := funext fun y => by
        rw [step, step, fderiv_const_mul ((hm r hr).differentiable (by simp) y) c, smul_apply, smul_eq_mul]; ring
      rw [hs', jet_const_mul (smooth_step (hm r hr) d i), jet_scale (smooth_step (hm r hr) d i),
        abs_mul, abs_of_nonneg (mul_nonneg hc hθ), abs_mul, abs_of_nonneg (pow_nonneg hθ _)]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((hmaj r hr).envelope i q (lt_of_lt_of_le hq (mem_words.mp hp))) (pow_nonneg hθ _)) (mul_nonneg hc hθ)).trans_eq
        (by rw [pow_succ]; ring)
    · rw [jet_scale (smooth_step (smooth_coord (hu r hr) j) 1 i), abs_mul, abs_of_nonneg (pow_nonneg hθ _)]
      exact (mul_le_mul_of_nonneg_left ((hmaj r hr).drift i j q (lt_of_lt_of_le hq (mem_words.mp hp)))
        (pow_nonneg hθ _)).trans_eq (mul_assoc _ _ _).symm
  have hB' : 0 ≤ B := (abs_nonneg _).trans (hB [] (by simp))
  have := cost_mono hc hθ hS hV (mem_words.mp hp); have := (hmaj r hr).nonneg
  exact hrem.trans (by gcongr)

end Along

end CriticalNS.Damped

namespace CriticalNS.Scheme

/-!
## Weight Bounds

Smoothing a slowly varying weight by an integrable nonnegative kernel while retaining distinct weighted moments in upper and lower bounds.
-/

theorem convolution_weight_comparison {p : ℕ} {w g : Vec → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hg : ∀ y, 0 ≤ g y) (hs : ∀ x y, w (x - y) ≤ (1 + ‖y‖) ^ p * w x)
    (hi : Integrable (fun y => g y * (1 + ‖y‖) ^ p)) (hm : Measurable w) (hmg : Measurable g) (x : Vec) :
    Integrable (fun y => g y / (1 + ‖y‖) ^ p) ∧ Integrable (fun y => g y * w (x - y)) ∧
    (∫ y, g y / (1 + ‖y‖) ^ p) * w x ≤ (∫ y, g y * w (x - y)) ∧
    (∫ y, g y * w (x - y)) ≤ (∫ y, g y * (1 + ‖y‖) ^ p) * w x := by
  have hge1 (y : Vec) : (1 : ℝ) ≤ (1 + ‖y‖) ^ p := one_le_pow₀ (by linarith [norm_nonneg y])
  have hup (y : Vec) : g y * w (x - y) ≤ g y * (1 + ‖y‖) ^ p * w x :=
    (mul_le_mul_of_nonneg_left (hs x y) (hg y)).trans_eq (by ring)
  have hlo (y : Vec) : g y / (1 + ‖y‖) ^ p * w x ≤ g y * w (x - y) := by
    have h1 : w x ≤ (1 + ‖y‖) ^ p * w (x - y) := by simpa [sub_neg_eq_add, sub_add_cancel, norm_neg] using hs (x - y) (-y)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left h1 (hg y)).trans_eq (by ring)
  have hconv : Integrable (fun y => g y * w (x - y)) :=
    (hi.mul_const (w x)).mono' (hmg.mul (hm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (mul_nonneg (hg y) (hw _))]; exact hup y)
  have hdiv : Integrable (fun y => g y / (1 + ‖y‖) ^ p) :=
    hi.mono' (hmg.div ((measurable_const.add measurable_id.norm).pow_const p)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (div_nonneg (hg y) (by positivity))]
        exact ((div_le_div_of_nonneg_left (hg y) zero_lt_one (hge1 y)).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left (hge1 y) (hg y)))
  exact ⟨hdiv, hconv, by rw [← integral_mul_const]; exact integral_mono (hdiv.mul_const _) hconv hlo,
    by rw [← integral_mul_const]; exact integral_mono hconv (hi.mul_const _) hup⟩

theorem decayWeight_integrable {n : ℕ} (hn : 3 < 2 * n) : Integrable (fun z => decayWeight z n) := by
  have hd : (Module.finrank ℝ Vec : ℝ) < ((2 * n : ℕ) : ℝ) := by
    exact_mod_cast (show Module.finrank ℝ Vec < 2 * n by simpa [Vec, Axis] using hn)
  refine ((integrable_one_add_norm hd).const_mul (2 ^ n)).mono'
    (decayWeight_smooth n).continuous.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (decayWeight_pos u _).le, Real.rpow_neg (by positivity),
    Real.rpow_natCast, ← div_eq_mul_inv]
  have hupper : decayWeight u n ≤ 1 / (1 + ‖u‖ ^ 2) ^ n := by
    rw [decayWeight, Fin.prod_univ_three, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      show (1 / (1 + u 0 ^ 2) ^ n) * (1 / (1 + u 1 ^ 2) ^ n) * (1 / (1 + u 2 ^ 2) ^ n) =
        1 / ((1 + u 0 ^ 2) * (1 + u 1 ^ 2) * (1 + u 2 ^ 2)) ^ n by rw [mul_pow, mul_pow]; ring]
    gcongr
    have : 0 ≤ u 0 ^ 2 * u 1 ^ 2 + u 0 ^ 2 * u 2 ^ 2 + u 1 ^ 2 * u 2 ^ 2 + u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 := by positivity
    linarith
  refine hupper.trans ?_
  have hpow : (1 + ‖u‖) ^ (2 * n) ≤ (2 : ℝ) ^ n * (1 + ‖u‖ ^ 2) ^ n := calc
    (1 + ‖u‖) ^ (2 * n) = ((1 + ‖u‖) ^ 2) ^ n := pow_mul _ _ _
    _ ≤ (2 * (1 + ‖u‖ ^ 2)) ^ n := by gcongr; nlinarith [sq_nonneg (1 - ‖u‖)]
    _ = (2 : ℝ) ^ n * (1 + ‖u‖ ^ 2) ^ n := mul_pow _ _ _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

end CriticalNS.Scheme
