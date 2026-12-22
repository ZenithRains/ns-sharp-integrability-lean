module

public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Statement
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Torus Fourier Analysis, Spectral Decay, Poisson Equation, and Leray Projection

Monograph chapter `CriticalNS.Foundation.TorusFourier` consolidating 6 topological layer sections.
-/

public section
noncomputable section

section Shard_LineIntegral

/-! Integral identity for continuous functions piecewise differentiable along translation paths, allowing a path-dependent finite exceptional set. -/

namespace CriticalNS

open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem integral_deriv_off_finite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f g : ℝ → E} {a b : ℝ} {S : Set ℝ}
    (hS : S.Finite) (hf : Continuous f) (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b)
    (hd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt f (g t) t) :
    (∫ t in a..b, g t) = f b - f a := by
  induction S, hS using Set.Finite.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf.continuousOn
      (fun t ht => hd t ht (notMem_empty t)) hg
  | @insert c S _ _ ih =>
    by_cases hc : c ∈ Ioo a b
    · have h1 : IntervalIntegrable g volume a c := hg.mono_set (by
        rw [uIcc_of_le hc.1.le, uIcc_of_le hab]
        exact Icc_subset_Icc le_rfl hc.2.le)
      have h2 : IntervalIntegrable g volume c b := hg.mono_set (by
        rw [uIcc_of_le hc.2.le, uIcc_of_le hab]
        exact Icc_subset_Icc hc.1.le le_rfl)
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
        ih hc.1.le h1 (fun t ht hn => hd t ⟨ht.1, ht.2.trans hc.2⟩
          (by simp [ht.2.ne, hn])),
        ih hc.2.le h2 (fun t ht hn => hd t ⟨hc.1.trans ht.1, ht.2⟩
          (by simp [ht.1.ne', hn]))]
      abel
    · apply ih hab hg
      intro t ht hn
      exact hd t ht (by simp [show t ≠ c from fun h => hc (h ▸ ht), hn])

section
variable {G : Type*} [MeasurableSpace G] [AddGroup G] [MeasurableAdd₂ G]
variable {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
variable {f g : G → ℝ} {p : ℝ → G}

/-! Integration over `[0, 1]` and translation invariance yield zero integral without global smoothness or a uniform partition. -/
theorem integral_translation_deriv_zero (hp : Measurable p)
    (hf : Integrable f μ) (hg : Integrable g μ) (hmg : Measurable g)
    (hc : ∀ x, Continuous (fun t => f (x + p t)))
    (hd : ∀ x, ∃ S : Set ℝ, S.Finite ∧
      ∀ t ∉ S, HasDerivAt (fun r => f (x + p r)) (g (x + p t)) t) :
    (∫ x, g x ∂μ) = 0 := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let F : ℝ × G → ℝ := fun z => g (z.2 + p z.1)
  have hmeas : Measurable F := hmg.comp (measurable_snd.add (hp.comp measurable_fst))
  have hi : Integrable F (ν.prod μ) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ fun t => (measurePreserving_add_right μ (p t)).integrable_comp_of_integrable hg
    · have he (t : ℝ) : (∫ x, ‖F (t, x)‖ ∂μ) = ∫ x, ‖g x‖ ∂μ :=
        integral_add_right_eq_self (μ := μ) (fun x => ‖g x‖) (p t)
      simp_rw [he]
      exact integrable_const _
  have h1 : (∫ z, F z ∂ν.prod μ) = ∫ x, g x ∂μ := by
    rw [integral_prod _ hi]
    have he (t : ℝ) : (∫ x, F (t, x) ∂μ) = ∫ x, g x ∂μ :=
      integral_add_right_eq_self g (p t)
    simp_rw [he]
    simp [ν, integral_const, measureReal_def]
  rw [← h1, integral_prod_symm _ hi]
  have h2 : (fun x => ∫ t, F (t, x) ∂ν) =ᵐ[μ] (fun x => f (x + p 1) - f (x + p 0)) := by
    filter_upwards [hi.prod_left_ae] with x hx
    obtain ⟨S, hS, hs⟩ := hd x
    rw [show (∫ t, F (t, x) ∂ν) = ∫ t in (0 : ℝ)..1, F (t, x) by
      rw [intervalIntegral.integral_of_le zero_le_one]]
    exact integral_deriv_off_finite hS (hc x) zero_le_one
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hx)
      (fun t _ ht => hs t ht)
  have hf' (t : ℝ) : Integrable (fun x => f (x + p t)) μ :=
    (measurePreserving_add_right μ (p t)).integrable_comp_of_integrable hf
  rw [integral_congr_ae h2, integral_sub (hf' 1) (hf' 0),
    integral_add_right_eq_self, integral_add_right_eq_self, sub_self]

end

end CriticalNS

end Shard_LineIntegral

section Shard_TorusFourier

/-!
Fourier coefficients on the unit 3-torus indexed by integer triples `Axis → ℤ`, with `2π` factors
in differentiation. Treating real and imaginary parts via real-linear functionals preserves the
real-valued test-function formulation of weak derivatives.
-/

namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Set
open scoped Real ContDiff

theorem mFourier_translation (k : Axis → ℤ) (x y : Torus) :
    mFourier k (x + y) = mFourier k x * mFourier k y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

theorem mFourier_project (k : Axis → ℤ) (y : Axis → ℝ) :
    mFourier k (project y) =
      Complex.exp (∑ j, 2 * (π : ℂ) * Complex.I * k j * y j) := by
  simp only [mFourier, ContinuousMap.coe_mk, project, fourier_coe_apply,
    Complex.ofReal_one, div_one, Complex.exp_sum]

private theorem mFourier_project_single (k : Axis → ℤ) (j : Axis) (t : ℝ) :
    mFourier k (project (Pi.single j t)) =
      Complex.exp (2 * (π : ℂ) * Complex.I * k j * t) := by
  rw [mFourier_project, Finset.sum_eq_single_of_mem j (Finset.mem_univ j),
    Pi.single_eq_same]
  intro i _ hi
  simp [Pi.single_eq_of_ne hi]

private theorem hasDerivAt_mFourier (k : Axis → ℤ) (j : Axis) (x : Torus) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mFourier k (x + project (Pi.single j s)))
      (2 * (π : ℂ) * Complex.I * k j * mFourier k (x + project (Pi.single j t))) t := by
  simp_rw [mFourier_translation, mFourier_project_single]
  have h := (((hasDerivAt_id' t).ofReal_comp.const_mul
    (2 * (π : ℂ) * Complex.I * k j)).cexp).const_mul (mFourier k x)
  convert h using 1
  simp only [Complex.ofReal_one, mul_one]
  ring

theorem smooth_mFourier (k : Axis → ℤ) (L : ℂ →L[ℝ] ℝ) :
    SmoothScalar (fun x => L (mFourier k x)) := by
  unfold SmoothScalar
  simp_rw [mFourier_project]
  refine L.contDiff.comp (ContDiff.cexp (ContDiff.sum ?_))
  intro j _
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ => ℝ) j))

private theorem partialX_mFourier (k : Axis → ℤ) (j : Axis) (L : ℂ →L[ℝ] ℝ) (x : Torus) :
    partialX j (fun y => L (mFourier k y)) x =
      L (2 * (π : ℂ) * Complex.I * k j * mFourier k x) := by
  have h := (L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_mFourier k j x 0)).deriv
  have hzero : project 0 = 0 := by ext i; rfl
  simpa only [partialX, Function.comp_def, Pi.single_zero, hzero, add_zero] using h

theorem hasDerivAt_shift {f : Torus → ℝ} (hf : SmoothScalar f)
    (j : Axis) (x : Torus) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + project (Pi.single j s)))
      (partialX j f (x + project (Pi.single j t))) t := by
  have hd : Differentiable ℝ (fun s : ℝ => f (x + project (Pi.single j s))) := by
    obtain ⟨y, rfl⟩ := project_surjective x
    have hline : Differentiable ℝ (fun s : ℝ => y + s • (Pi.single j 1 : Axis → ℝ)) := by
      fun_prop
    simpa only [Function.comp_def, single_direction, project_add] using
      (ContDiff.differentiable hf (by simp)).comp hline
  have h := deriv_comp_const_add (fun s : ℝ => f (x + project (Pi.single j s))) t 0
  simp only [Pi.single_add, project_add, ← add_assoc, add_zero] at h
  rw [partialX, h]
  exact (hd t).hasDerivAt

theorem integral_partialX_zero {f : Torus → ℝ} (hf : SmoothScalar f) (j : Axis) :
    (∫ x, partialX j f x ∂dx) = 0 := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  have hp : Continuous (fun t : ℝ => project (Pi.single j t)) := by
    simpa only [Function.comp_def, single_direction] using
      project_continuous.comp (show Continuous (fun t : ℝ => t • (Pi.single j 1 : Axis → ℝ))
        from continuous_id.smul continuous_const)
  exact integral_translation_deriv_zero hp.measurable ((hf.memLp 1).integrable le_rfl)
    (((hf.partialX j).memLp 1).integrable le_rfl) (hf.partialX j).continuous.measurable
    (fun x => hf.continuous.comp (continuous_const.add hp))
    (fun x => ⟨∅, finite_empty, fun t _ => hasDerivAt_shift hf j x t⟩)

theorem partialX_mul {f g : Torus → ℝ} (hf : SmoothScalar f) (hg : SmoothScalar g)
    (j : Axis) (x : Torus) :
    partialX j (fun y => f y * g y) x = partialX j f x * g x + f x * partialX j g x := by
  have hzero : project 0 = 0 := by ext i; rfl
  have h := ((hasDerivAt_shift hf j x 0).mul (hasDerivAt_shift hg j x 0)).deriv
  simpa only [Pi.single_zero, hzero, add_zero] using! h

theorem integral_partialX_mul {f g : Torus → ℝ} (hf : SmoothScalar f) (hg : SmoothScalar g)
    (j : Axis) :
    (∫ x, partialX j f x * g x ∂dx) = -(∫ x, f x * partialX j g x ∂dx) := by
  have hfg : SmoothScalar (fun x => f x * g x) := ContDiff.mul hf hg
  have h₁ : SmoothScalar (fun x => partialX j f x * g x) := ContDiff.mul (hf.partialX j) hg
  have h₂ : SmoothScalar (fun x => f x * partialX j g x) := ContDiff.mul hf (hg.partialX j)
  have h := integral_partialX_zero hfg j
  simp_rw [partialX_mul hf hg] at h
  rw [integral_add ((h₁.memLp 1).integrable le_rfl) ((h₂.memLp 1).integrable le_rfl)] at h
  exact eq_neg_of_add_eq_zero_left h

theorem mFourierCoeff_eq_integral_dx (f : Torus → ℂ) (k : Axis → ℤ) :
    mFourierCoeff f k = ∫ x, f x * mFourier (-k) x ∂dx := by
  change (∫ x, mFourier (-k) x * f x ∂dx) = _
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem integrable_mul_mFourier {f : Torus → ℝ} (hf : Integrable f dx) (k : Axis → ℤ) :
    Integrable (fun x => (f x : ℂ) * mFourier k x) dx := by
  exact (Complex.ofRealCLM.integrable_comp hf).mul_bdd
    (mFourier k).continuous.aestronglyMeasurable
    (ae_of_all _ fun x => (mFourier k).norm_coe_le_norm x)

/-! Integration by parts on Fourier coefficients using only real scalar test functions, applying directly to componentwise weak derivatives. -/
private theorem integral_mul_mFourier_of_ibp {f g : Torus → ℝ} (hf : Integrable f dx)
    (hg : Integrable g dx) (j : Axis)
    (hd : ∀ ψ : Torus → ℝ, SmoothScalar ψ →
      (∫ x, g x * ψ x ∂dx) = -(∫ x, f x * partialX j ψ x ∂dx)) (k : Axis → ℤ) :
    (∫ x, (g x : ℂ) * mFourier (-k) x ∂dx) =
      (2 * (π : ℂ) * Complex.I * k j) * ∫ x, (f x : ℂ) * mFourier (-k) x ∂dx := by
  let c := 2 * (π : ℂ) * Complex.I * k j
  have h (L : ℂ →L[ℝ] ℝ) :
      L (∫ x, (g x : ℂ) * mFourier (-k) x ∂dx) =
        L (c * ∫ x, (f x : ℂ) * mFourier (-k) x ∂dx) := by
    rw [← L.integral_comp_comm (integrable_mul_mFourier hg (-k)), ← integral_const_mul,
      ← L.integral_comp_comm ((integrable_mul_mFourier hf (-k)).const_mul c)]
    have hψ := hd _ (smooth_mFourier (-k) L)
    simp_rw [partialX_mFourier, Pi.neg_apply, Int.cast_neg, mul_neg, neg_mul, map_neg,
      mul_neg, integral_neg, neg_neg] at hψ
    simp_rw [mul_left_comm c, ← Complex.real_smul, map_smul, smul_eq_mul]
    exact hψ
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)

private theorem integral_partialX_mul_mFourier {f : Torus → ℝ} (hf : SmoothScalar f)
    (k : Axis → ℤ) (j : Axis) :
    (∫ x, (partialX j f x : ℂ) * mFourier (-k) x ∂dx) =
      (2 * (π : ℂ) * Complex.I * k j) * ∫ x, (f x : ℂ) * mFourier (-k) x ∂dx :=
  integral_mul_mFourier_of_ibp ((hf.memLp 1).integrable le_rfl)
    (((hf.partialX j).memLp 1).integrable le_rfl) j
    (fun _ hψ => integral_partialX_mul hf hψ j) k

theorem mFourierCoeff_partialX {f : Torus → ℝ} (hf : SmoothScalar f)
    (k : Axis → ℤ) (j : Axis) :
    mFourierCoeff (fun x => (partialX j f x : ℂ)) k =
      (2 * (π : ℂ) * Complex.I * k j) * mFourierCoeff (fun x => (f x : ℂ)) k := by
  rw [mFourierCoeff_eq_integral_dx, mFourierCoeff_eq_integral_dx]
  exact integral_partialX_mul_mFourier hf k j

theorem mFourierCoeff_weakPartial {f g : Slice} (hf : Integrable f dx)
    (hg : Integrable g dx) {j : Axis} (hd : WeakPartial j f g) (k : Axis → ℤ) (i : Axis) :
    mFourierCoeff (fun x => (g x i : ℂ)) k =
      (2 * (π : ℂ) * Complex.I * k j) * mFourierCoeff (fun x => (f x i : ℂ)) k := by
  rw [mFourierCoeff_eq_integral_dx, mFourierCoeff_eq_integral_dx]
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  exact integral_mul_mFourier_of_ibp (L.integrable_comp hf) (L.integrable_comp hg) j (hd i) k

theorem mFourierCoeff_sum_real {ι : Type*} [Fintype ι] {f : ι → Torus → ℝ}
    (hf : ∀ i, Integrable (f i) dx) (k : Axis → ℤ) :
    mFourierCoeff (fun x => ((∑ i, f i x : ℝ) : ℂ)) k =
      ∑ i, mFourierCoeff (fun x => (f i x : ℂ)) k := by
  simp_rw [mFourierCoeff_eq_integral_dx, Complex.ofReal_sum, Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => integrable_mul_mFourier (hf i) (-k)

theorem mFourierCoeff_laplacianX {f : Torus → ℝ} (hf : SmoothScalar f) (k : Axis → ℤ) :
    mFourierCoeff (fun x => (laplacianX f x : ℂ)) k =
      -((∑ j, (2 * π * (k j : ℝ)) ^ 2 : ℝ) : ℂ) *
        mFourierCoeff (fun x => (f x : ℂ)) k := by
  unfold laplacianX
  rw [mFourierCoeff_sum_real (f := fun j => partialX j (partialX j f))
    (fun j => (((hf.partialX j).partialX j).memLp 1).integrable le_rfl),
    Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mFourierCoeff_partialX (hf.partialX j), mFourierCoeff_partialX hf, ← mul_assoc, ← sq,
    mul_pow, mul_pow, Complex.I_sq]
  push_cast
  ring

theorem mFourierCoeff_divergence {u : Slice}
    (hu : ∀ j, SmoothScalar (fun x => u x j)) (k : Axis → ℤ) :
    mFourierCoeff (fun x => ((∑ j, partialX j (fun y => u y j) x : ℝ) : ℂ)) k =
      (2 * (π : ℂ) * Complex.I) * ∑ j, (k j : ℂ) *
        mFourierCoeff (fun x => (u x j : ℂ)) k := by
  rw [mFourierCoeff_sum_real (f := fun j => partialX j (fun y => u y j))
    (fun j => (((hu j).partialX j).memLp 1).integrable le_rfl), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mFourierCoeff_partialX (hu j), mul_assoc]

/-- When all Fourier coefficients vanish, the zero series is trivially summable, giving pointwise vanishing by inversion. -/
private theorem eq_zero_of_mFourierCoeff_eq_zero {f : Torus → ℂ} (hf : Continuous f)
    (hz : ∀ k : Axis → ℤ, mFourierCoeff f k = 0) : ∀ x, f x = 0 := by
  let F : C(Torus, ℂ) := ⟨f, hf⟩
  have h : mFourierCoeff F = 0 := funext hz
  have hs : Summable (mFourierCoeff F) := by rw [h]; exact summable_zero
  intro x
  have ht := (hasSum_mFourier_series_apply_of_summable hs x).tsum_eq.symm
  simpa only [h, Pi.zero_apply, zero_smul, tsum_zero] using! ht

private theorem divergence_free_iff {u : Slice} (hu : ∀ j, SmoothScalar (fun x => u x j)) :
    (∀ x, ∑ j, partialX j (fun y => u y j) x = 0) ↔
      ∀ k : Axis → ℤ, ∑ j, (k j : ℂ) * mFourierCoeff (fun x => (u x j : ℂ)) k = 0 := by
  have hc : 2 * (π : ℂ) * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · intro hd k
    have h := (mFourierCoeff_divergence hu k).symm
    simp_rw [hd] at h
    exact (mul_eq_zero.mp (by simpa [mFourierCoeff_eq_integral_dx] using h)).resolve_left hc
  · intro hz x
    have hd : Continuous (fun x => ((∑ j, partialX j (fun y => u y j) x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_finsetSum _ fun j _ => ((hu j).partialX j).continuous)
    apply Complex.ofReal_eq_zero.mp
    apply eq_zero_of_mFourierCoeff_eq_zero hd _ x
    intro k
    rw [mFourierCoeff_divergence hu, hz k, mul_zero]

private theorem solenoidalTest_iff {I : Set ℝ} {φ : Velocity} (hφ : Test I φ) :
    SolenoidalTest φ ↔
      ∀ t (k : Axis → ℤ), ∑ j, (k j : ℂ) * mFourierCoeff (fun x => (φ t x j : ℂ)) k = 0 := by
  apply forall_congr'
  intro t
  apply divergence_free_iff
  exact fun j => (hφ.component j).smooth.comp (contDiff_const.prodMk contDiff_id)

theorem hasDerivAt_vec {F : ℝ → Vec} {v : Vec} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => F s i) (v i) t) : HasDerivAt F v t := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.toContinuousLinearMap
  have hp : HasDerivAt (fun s => (F s).ofLp) v.ofLp t := hasDerivAt_pi.mpr h
  exact L.hasFDerivAt.comp_hasDerivAt t hp

end CriticalNS.Fourier

end Shard_TorusFourier

section Shard_FourierDecay

/-!
Fourier inversion on the unit 3-torus using the supremum norm on `Axis → ℤ`. Counting lattice
points on concentric cubic shells and applying Parseval's identity controls `p`-th frequency
weights using only pure partial derivatives of order `p + 2`.
-/

namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus
open scoped Real

/-! Closed frequency cube `[-n, n]³` in `Axis → ℤ`. -/
@[expose] def frequencyCube (n : ℕ) : Finset (Axis → ℤ) :=
  Fintype.piFinset fun _ : Axis => Finset.Icc (-(n : ℤ)) n

theorem mem_frequencyCube {n : ℕ} {k : Axis → ℤ} :
    k ∈ frequencyCube n ↔ ‖k‖ ≤ (n : ℝ) := by
  rw [frequencyCube, Fintype.mem_piFinset, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)]
  simp only [Finset.mem_Icc, ← abs_le, Int.norm_eq_abs, ← Int.cast_abs]
  exact forall_congr' fun _ => by norm_cast

theorem frequencyCube_mono : Monotone frequencyCube := by
  intro n m h k hk
  exact mem_frequencyCube.mpr ((mem_frequencyCube.mp hk).trans (Nat.cast_le.mpr h))

theorem card_frequencyCube (n : ℕ) : (frequencyCube n).card = (2 * n + 1) ^ 3 := by
  simp only [frequencyCube, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
    Finset.card_univ, Axis, Fintype.card_fin]
  congr 1
  omega

private theorem norm_eq_of_mem_shell {n : ℕ} {k : Axis → ℤ}
    (hk : k ∈ frequencyCube (n + 1) \ frequencyCube n) : ‖k‖ = (n : ℝ) + 1 := by
  obtain ⟨hu, hl⟩ := Finset.mem_sdiff.mp hk
  refine le_antisymm (by simpa using mem_frequencyCube.mp hu) ?_
  simp only [frequencyCube, Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le, not_forall,
    not_le] at hl
  obtain ⟨j, hj⟩ := hl
  refine le_trans ?_ (norm_le_pi_norm k j)
  rw [Int.norm_eq_abs, ← Int.cast_abs]
  exact_mod_cast Int.add_one_le_of_lt hj

theorem frequencyCube_exhausts (s : Finset (Axis → ℤ)) : ∃ n, s ⊆ frequencyCube n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (∑ k ∈ s, ‖k‖)
  exact ⟨n, fun k hk => mem_frequencyCube.mpr
    ((Finset.single_le_sum (fun i _ => norm_nonneg i) hk).trans hn.le)⟩

private theorem shell_inv_pow_four_le (n : ℕ) :
    (∑ k ∈ frequencyCube (n + 1) \ frequencyCube n, 1 / (1 + ‖k‖) ^ 4) ≤
      24 / ((n : ℝ) + 1) - 24 / ((n : ℝ) + 2) := by
  have h : frequencyCube n ⊆ frequencyCube (n + 1) := frequencyCube_mono (Nat.le_succ n)
  have hs : ∀ k ∈ frequencyCube (n + 1) \ frequencyCube n,
      1 / (1 + ‖k‖) ^ 4 = 1 / ((n : ℝ) + 2) ^ 4 := by
    intro k hk
    rw [norm_eq_of_mem_shell hk]
    ring
  rw [Finset.sum_congr rfl hs, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset h,
    Nat.cast_sub (Finset.card_le_card h), card_frequencyCube, card_frequencyCube]
  push_cast
  calc
    _ = (24 * ((n : ℝ) + 1) ^ 2 + 2) / ((n : ℝ) + 2) ^ 4 := by ring
    _ ≤ (24 * ((n : ℝ) + 2) ^ 2) / ((n : ℝ) + 2) ^ 4 := by
      exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    _ = 24 / ((n : ℝ) + 2) ^ 2 := by field_simp
    _ ≤ 24 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      rw [sq]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = _ := by field_simp; ring

private theorem sum_cube_inv_pow_four_le (n : ℕ) :
    (∑ k ∈ frequencyCube n, 1 / (1 + ‖k‖) ^ 4) ≤ 25 - 24 / ((n : ℝ) + 1) := by
  induction n with
  | zero =>
    have hz : frequencyCube 0 = {0} := by ext k; simp [mem_frequencyCube]
    norm_num [hz]
  | succ n ih =>
    rw [← Finset.sum_sdiff (frequencyCube_mono (Nat.le_succ n))]
    push_cast
    refine (add_le_add (shell_inv_pow_four_le n) ih).trans ?_
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    linarith

theorem sum_inv_pow_four_le (s : Finset (Axis → ℤ)) :
    (∑ k ∈ s, 1 / (1 + ‖k‖) ^ 4) ≤ 25 := by
  obtain ⟨n, h⟩ := frequencyCube_exhausts s
  exact (Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)).trans
    ((sum_cube_inv_pow_four_le n).trans (sub_le_self _ (by positivity)))

theorem summable_inv_pow_four : Summable (fun k : Axis → ℤ => 1 / (1 + ‖k‖) ^ 4) :=
  summable_of_sum_le (fun _ => by positivity) sum_inv_pow_four_le

theorem hasSum_sq_mFourierCoeff_real {f : Torus → ℝ} (hf : MemLp f 2 dx) :
    HasSum (fun k => ‖mFourierCoeff (fun x => (f x : ℂ)) k‖ ^ 2) (∫ x, f x ^ 2 ∂dx) := by
  have h : MemLp (fun x => (f x : ℂ)) 2 dx := hf.continuousLinearMap_comp Complex.ofRealCLM
  let F := h.toLp (fun x => (f x : ℂ))
  have he : F =ᵐ[dx] fun x => (f x : ℂ) := h.coeFn_toLp
  have hi : (∫ x, ‖F x‖ ^ 2 ∂dx) = ∫ x, f x ^ 2 ∂dx := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hc (k : Axis → ℤ) : mFourierCoeff F k = mFourierCoeff (fun x => (f x : ℂ)) k := by
    rw [mFourierCoeff_eq_integral_dx, mFourierCoeff_eq_integral_dx]
    exact integral_congr_ae (he.mul Filter.EventuallyEq.rfl)
  rw [← hi]
  simp_rw [← hc]
  exact hasSum_sq_mFourierCoeff (d := Axis) F

private theorem sum_sq_mFourierCoeff_real_le {f : Torus → ℝ} (hf : MemLp f 2 dx)
    (s : Finset (Axis → ℤ)) :
    (∑ k ∈ s, ‖mFourierCoeff (fun x => (f x : ℂ)) k‖ ^ 2) ≤ ∫ x, f x ^ 2 ∂dx := by
  have h := hasSum_sq_mFourierCoeff_real hf
  exact (h.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq

private theorem smooth_iterate_partialX {f : Torus → ℝ} (hf : SmoothScalar f) (j : Axis) (n : ℕ) :
    SmoothScalar ((partialX j)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.partialX j

private theorem mFourierCoeff_iterate_partialX {f : Torus → ℝ} (hf : SmoothScalar f)
    (k : Axis → ℤ) (j : Axis) (n : ℕ) :
    mFourierCoeff (fun x => ((partialX j)^[n] f x : ℂ)) k =
      (2 * (π : ℂ) * Complex.I * k j) ^ n * mFourierCoeff (fun x => (f x : ℂ)) k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', mFourierCoeff_partialX (smooth_iterate_partialX hf j n),
      ih, pow_succ', ← mul_assoc]

private theorem exists_axis_norm_ge {k : Axis → ℤ} (hk : k ≠ 0) :
    ∃ j : Axis, 1 + ‖k‖ ≤ ‖2 * (π : ℂ) * Complex.I * k j‖ := by
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun i => ‖k i‖) Finset.univ_nonempty
  have he : ‖k‖ = ‖k j‖ := le_antisymm
    ((pi_norm_le_iff_of_nonempty k).mpr (fun i => hj i (Finset.mem_univ _))) (norm_le_pi_norm k j)
  have hne : k j ≠ 0 := by
    intro h
    exact hk (norm_eq_zero.mp (by rw [he, h, norm_zero]))
  have hj₁ : 1 ≤ ‖k j‖ := by
    rw [Int.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  refine ⟨j, ?_⟩
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
    Complex.norm_intCast, ← Int.norm_eq_abs, he]
  nlinarith [Real.two_le_pi]

/-- Weighted `L²` frequency estimate requiring only the three pure `n`-th partial derivatives in `L²`. -/
private theorem sum_weighted_sq_le_of_coeff {f : Torus → ℝ} {g : Axis → Torus → ℝ}
    (hf : MemLp f 2 dx) (hg : ∀ j, MemLp (g j) 2 dx) (n : ℕ)
    (hd : ∀ j (k : Axis → ℤ), mFourierCoeff (fun x => (g j x : ℂ)) k =
      (2 * (π : ℂ) * Complex.I * k j) ^ n * mFourierCoeff (fun x => (f x : ℂ)) k)
    (s : Finset (Axis → ℤ)) :
    (∑ k ∈ s, ((1 + ‖k‖) ^ n * ‖mFourierCoeff (fun x => (f x : ℂ)) k‖) ^ 2) ≤
      (∫ x, f x ^ 2 ∂dx) + ∑ j, ∫ x, g j x ^ 2 ∂dx := by
  calc
    _ ≤ ∑ k ∈ s, (‖mFourierCoeff (fun x => (f x : ℂ)) k‖ ^ 2 +
        ∑ j, ‖mFourierCoeff (fun x => (g j x : ℂ)) k‖ ^ 2) := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : k = 0
      · simp only [hk, norm_zero, add_zero, one_pow, one_mul]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      obtain ⟨j, hj⟩ := exists_axis_norm_ge hk
      apply le_add_of_nonneg_of_le (sq_nonneg _)
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ j))
      rw [hd, norm_mul, norm_pow]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj n) (norm_nonneg _)) _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := s) (t := Finset.univ)]
      exact add_le_add (sum_sq_mFourierCoeff_real_le hf s)
        (Finset.sum_le_sum fun j _ => sum_sq_mFourierCoeff_real_le (hg j) s)

/-- Two-order frequency loss from Cauchy–Schwarz against `(1 + ‖k‖)⁻⁴`, kept over finite sets `s` for tail bounds. -/
private theorem sum_weighted_le_sqrt_mul_sqrt (c : (Axis → ℤ) → ℝ)
    (p : ℕ) (s : Finset (Axis → ℤ)) :
    (∑ k ∈ s, (1 + ‖k‖) ^ p * c k) ≤
      √(∑ k ∈ s, 1 / (1 + ‖k‖) ^ 4) *
      √(∑ k ∈ s, ((1 + ‖k‖) ^ (p + 2) * c k) ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun k => 1 / (1 + ‖k‖) ^ 2)
    (fun k => (1 + ‖k‖) ^ (p + 2) * c k)
  have h₁ (k : Axis → ℤ) :
      1 / (1 + ‖k‖) ^ 2 * ((1 + ‖k‖) ^ (p + 2) * c k) = (1 + ‖k‖) ^ p * c k := by
    rw [pow_add]
    field_simp
  have h₂ (k : Axis → ℤ) : (1 / (1 + ‖k‖) ^ 2) ^ 2 = 1 / (1 + ‖k‖) ^ 4 := by
    rw [div_pow, one_pow, ← pow_mul]
  simpa only [h₁, h₂] using h

private theorem sum_weighted_mFourierCoeff_le {f : Torus → ℝ} (hf : SmoothScalar f)
    (p : ℕ) (s : Finset (Axis → ℤ)) :
    (∑ k ∈ s, (1 + ‖k‖) ^ p * ‖mFourierCoeff (fun x => (f x : ℂ)) k‖) ≤
      5 * √((∫ x, f x ^ 2 ∂dx) + ∑ j, ∫ x, ((partialX j)^[p + 2] f x) ^ 2 ∂dx) := by
  have hs := sum_weighted_sq_le_of_coeff (hf.memLp 2)
    (fun j => (smooth_iterate_partialX hf j (p + 2)).memLp 2) (p + 2)
    (fun j k => mFourierCoeff_iterate_partialX hf k j (p + 2)) s
  apply (sum_weighted_le_sqrt_mul_sqrt _ p s).trans
  have h₅ : √25 = (5 : ℝ) := by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact mul_le_mul ((Real.sqrt_le_sqrt (sum_inv_pow_four_le s)).trans_eq h₅)
    (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _) (by norm_num)

private theorem summable_weighted_mFourierCoeff {f : Torus → ℝ} (hf : SmoothScalar f) (p : ℕ) :
    Summable (fun k => (1 + ‖k‖) ^ p * ‖mFourierCoeff (fun x => (f x : ℂ)) k‖) :=
  summable_of_sum_le (fun _ => by positivity) (sum_weighted_mFourierCoeff_le hf p)

private theorem tsum_weighted_mFourierCoeff_le {f : Torus → ℝ} (hf : SmoothScalar f) (p : ℕ) :
    (∑' k, (1 + ‖k‖) ^ p * ‖mFourierCoeff (fun x => (f x : ℂ)) k‖) ≤
      5 * √((∫ x, f x ^ 2 ∂dx) + ∑ j, ∫ x, ((partialX j)^[p + 2] f x) ^ 2 ∂dx) :=
  (summable_weighted_mFourierCoeff hf p).tsum_le_of_sum_le (sum_weighted_mFourierCoeff_le hf p)

theorem summable_mFourierCoeff {f : Torus → ℝ} (hf : SmoothScalar f) :
    Summable (mFourierCoeff (fun x => (f x : ℂ))) := by
  apply Summable.of_norm
  simpa only [pow_zero, one_mul] using summable_weighted_mFourierCoeff hf 0

private theorem hasSum_mFourier_uniform {f : Torus → ℝ} (hf : SmoothScalar f) :
    HasSum (fun k => mFourierCoeff (fun x => (f x : ℂ)) k • mFourier k)
      (⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp hf.continuous⟩ : C(Torus, ℂ)) :=
  hasSum_mFourier_series_of_summable (summable_mFourierCoeff hf)

theorem hasSum_mFourier_apply {f : Torus → ℝ} (hf : SmoothScalar f) (x : Torus) :
    HasSum (fun k => mFourierCoeff (fun y => (f y : ℂ)) k * mFourier k x) (f x : ℂ) :=
  hasSum_mFourier_series_apply_of_summable
    (f := ⟨fun y => (f y : ℂ), Complex.continuous_ofReal.comp hf.continuous⟩)
    (summable_mFourierCoeff hf) x

private theorem hasSum_mFourier_iterate_partialX {f : Torus → ℝ} (hf : SmoothScalar f)
    (j : Axis) (n : ℕ) (x : Torus) :
    HasSum (fun k : Axis → ℤ => (2 * (π : ℂ) * Complex.I * k j) ^ n *
      mFourierCoeff (fun y => (f y : ℂ)) k * mFourier k x) ((partialX j)^[n] f x : ℂ) := by
  simpa only [mFourierCoeff_iterate_partialX hf] using
    hasSum_mFourier_apply (smooth_iterate_partialX hf j n) x

end CriticalNS.Fourier

end Shard_FourierDecay

section Shard_TorusAxis

/-! One-dimensional coordinate slices on the torus, translation identities, and directional derivatives. -/

namespace CriticalNS.Damped

open CriticalNS.Fourier Set MeasureTheory
open scoped ContDiff

variable {f : Torus → ℝ} {i j : Axis}

@[expose] def axisSet (j : Axis) (x : Torus) (t : ℝ) : Torus :=
  Function.update x j (t : UnitAddCircle)

private theorem axisSet_project (j : Axis) (x : Axis → ℝ) (t : ℝ) :
    axisSet j (project x) t = project (Function.update x j t) := by
  funext i
  by_cases h : i = j
  · subst i; simp [axisSet, project]
  · simp [axisSet, project, Function.update_of_ne h]

theorem smooth_axisSet (hf : SmoothScalar f) (j : Axis) (t : ℝ) :
    SmoothScalar (fun x => f (axisSet j x t)) := by
  have hs : ContDiff ℝ ∞ (fun x : Axis → ℝ => Function.update x j t) := by
    apply contDiff_pi.mpr
    intro i
    by_cases h : i = j
    · subst i; simp only [Function.update_self]; exact contDiff_const
    · simp only [Function.update_of_ne h]; exact contDiff_apply ℝ _ _
  unfold SmoothScalar at hf ⊢
  simp_rw [axisSet_project]
  exact hf.comp hs

private theorem axisSet_eq (j : Axis) (x : Torus) (t : ℝ) :
    axisSet j x t = axisSet j x 0 + project (Pi.single j t) := by
  funext i
  by_cases h : i = j
  · subst i; simp [axisSet, project]
  · simp [axisSet, project, Function.update_of_ne h, Pi.single_eq_of_ne h]

theorem hasDerivAt_axisSet (hf : SmoothScalar f) (j : Axis) (x : Torus) (t : ℝ) :
    HasDerivAt (fun s => f (axisSet j x s)) (partialX j f (axisSet j x t)) t := by
  simpa only [← axisSet_eq] using hasDerivAt_shift hf j (axisSet j x 0) t

theorem axisSet_shift (hij : i ≠ j) (x : Torus) (t r : ℝ) :
    axisSet j (x + project (Pi.single i r)) t =
      axisSet j x t + project (Pi.single i r) := by
  funext k
  by_cases h : k = j
  · subst k; simp [axisSet, project, Pi.single_eq_of_ne hij.symm]
  · simp [axisSet, Function.update_of_ne h]

theorem axisSet_comm (hij : i ≠ j) (x : Torus) (s t : ℝ) :
    axisSet i (axisSet j x s) t = axisSet j (axisSet i x t) s :=
  Function.update_comm hij.symm _ _ _

theorem axisSet_idem (i : Axis) (x : Torus) (s t : ℝ) :
    axisSet i (axisSet i x s) t = axisSet i x t :=
  Function.update_idem _ _ _

end CriticalNS.Damped

end Shard_TorusAxis

section Shard_FourierSynthesis

/-!
Fourier synthesis on the torus. Absolute summability recovers the prescribed coefficients, summable
moments of all orders ensure smoothness of the periodic lift, and conjugate symmetry guarantees real values.
-/

namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus
open scoped Real ContDiff ComplexConjugate

/-! Summability of all polynomial frequency moments in the supremum norm; order `0` is absolute summability. -/
@[expose] def SummableMoments (a : (Axis → ℤ) → ℂ) : Prop :=
  ∀ p : ℕ, Summable (fun k => (1 + ‖k‖) ^ p * ‖a k‖)

@[expose] def synthesis (a : (Axis → ℤ) → ℂ) (x : Torus) : ℂ :=
  ∑' k, a k * mFourier k x

@[expose] def realSynthesis (a : (Axis → ℤ) → ℂ) (x : Torus) : ℝ :=
  (synthesis a x).re

variable {a : (Axis → ℤ) → ℂ}

theorem SummableMoments.summable (ha : SummableMoments a) : Summable a := by
  apply Summable.of_norm
  simpa only [pow_zero, one_mul] using ha 0

private theorem summableMoments_mFourierCoeff {f : Torus → ℝ} (hf : SmoothScalar f) :
    SummableMoments (mFourierCoeff (fun x => (f x : ℂ))) :=
  summable_weighted_mFourierCoeff hf

theorem norm_mFourier_apply (k : Axis → ℤ) (x : Torus) : ‖mFourier k x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, norm_prod, Circle.norm_coe,
    Finset.prod_const_one]

theorem mFourierCoeff_mFourier (k l : Axis → ℤ) :
    mFourierCoeff (mFourier k) l = if l = k then 1 else 0 := by
  rw [← mFourierCoeff_toLp, ← mFourierBasis_repr, HilbertBasis.repr_apply_apply,
    coe_mFourierBasis]
  exact orthonormal_iff_ite.mp orthonormal_mFourier l k

theorem summable_synthesis (ha : Summable a) (x : Torus) :
    Summable (fun k => a k * mFourier k x) := by
  apply Summable.of_norm
  simpa only [norm_mul, norm_mFourier_apply, mul_one] using ha.norm

theorem continuous_synthesis (ha : Summable a) : Continuous (synthesis a) := by
  exact continuous_tsum (fun k => continuous_const.mul (mFourier k).continuous)
    ha.norm (fun k x => by simp only [norm_mul, norm_mFourier_apply, mul_one, le_rfl])

private theorem mFourierCoeff_synthesis (ha : Summable a) (l : Axis → ℤ) :
    mFourierCoeff (synthesis a) l = a l := by
  let F : (Axis → ℤ) → Torus → ℂ := fun k x => a k * mFourier k x * mFourier (-l) x
  have hi (k) : Integrable (F k) dx := by
    have h : Continuous (F k) :=
      (continuous_const.mul (mFourier k).continuous).mul (mFourier (-l)).continuous
    exact h.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hs : Summable (fun k => ∫ x, ‖F k x‖ ∂dx) := by
    simpa only [F, norm_mul, norm_mFourier_apply, mul_one, integral_const, volume_one,
      one_smul] using ha.norm
  rw [mFourierCoeff_eq_integral_dx]
  simp_rw [synthesis, ← tsum_mul_right]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  have h (k) : (∫ x, F k x ∂dx) = if l = k then a k else 0 := by
    simp only [F, mul_assoc, integral_const_mul, ← mFourierCoeff_eq_integral_dx,
      mFourierCoeff_mFourier, mul_ite, mul_one, mul_zero]
  simp_rw [h]
  exact tsum_ite_eq' l a

theorem mFourierCoeff_real_neg (f : Torus → ℝ) (k : Axis → ℤ) :
    mFourierCoeff (fun x => (f x : ℂ)) (-k) = conj (mFourierCoeff (fun x => (f x : ℂ)) k) := by
  rw [mFourierCoeff_eq_integral_dx, mFourierCoeff_eq_integral_dx, ← integral_conj]
  simp only [neg_neg, mFourier_neg, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]

theorem ofReal_realSynthesis (hc : ∀ k, a (-k) = conj (a k)) (x : Torus) :
    (realSynthesis a x : ℂ) = synthesis a x := by
  apply Complex.conj_eq_iff_re.mp
  rw [synthesis, Complex.conj_tsum]
  simpa only [Equiv.neg_apply, hc, mFourier_neg, map_mul] using
    (Equiv.neg (Axis → ℤ)).tsum_eq (fun k => a k * mFourier k x)

theorem mFourierCoeff_realSynthesis (ha : Summable a) (hc : ∀ k, a (-k) = conj (a k))
    (k : Axis → ℤ) :
    mFourierCoeff (fun x => (realSynthesis a x : ℂ)) k = a k := by
  simp_rw [ofReal_realSynthesis hc]
  exact mFourierCoeff_synthesis ha k

/-- Linear phase functional for the complex exponential on the periodic lift. -/
@[expose] def phase (k : Axis → ℤ) : (Axis → ℝ) →L[ℝ] ℂ :=
  ∑ j, (2 * (π : ℂ) * Complex.I * k j) • (Complex.ofRealCLM.comp
    (ContinuousLinearMap.proj (φ := fun _ : Axis => ℝ) j))

private theorem phase_apply (k : Axis → ℤ) (y : Axis → ℝ) :
    phase k y = ∑ j, 2 * (π : ℂ) * Complex.I * k j * y j := by
  simp only [phase, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]

private theorem norm_phase_le (k : Axis → ℤ) : ‖phase k‖ ≤ 6 * π * ‖k‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  rw [phase_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Axis, 2 * π * ‖k‖ * ‖y‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
        Complex.norm_intCast, ← Int.norm_eq_abs, Real.norm_of_nonneg Real.pi_pos.le]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_pi_norm k j) (by positivity))
        (norm_le_pi_norm y j) (norm_nonneg _) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Axis, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

theorem contDiff_mFourier_project (k : Axis → ℤ) :
    ContDiff ℝ ∞ (fun y => mFourier k (project y)) := by
  simp_rw [mFourier_project, ← phase_apply]
  exact (phase k).contDiff.cexp

private theorem fderiv_mFourier_project (k : Axis → ℤ) :
    fderiv ℝ (fun y => mFourier k (project y)) =
      fun y => mFourier k (project y) • phase k := by
  simp_rw [mFourier_project, ← phase_apply]
  exact funext fun y => ((phase k).hasFDerivAt.cexp (x := y)).fderiv

private theorem norm_iteratedFDeriv_mFourier (k : Axis → ℤ) (p : ℕ) (y : Axis → ℝ) :
    ‖iteratedFDeriv ℝ p (fun z => mFourier k (project z)) y‖ ≤ (6 * π * ‖k‖) ^ p := by
  induction p with
  | zero => rw [norm_iteratedFDeriv_zero, norm_mFourier_apply, pow_zero]
  | succ p ih =>
    have h : ‖(ContinuousLinearMap.id ℝ ℂ).smulRight (phase k)‖ ≤ ‖phase k‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro z
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul,
        mul_comm]
    have hd : ContDiff ℝ p (fun z => mFourier k (project z)) :=
      (contDiff_mFourier_project k).of_le (by simp)
    rw [← norm_iteratedFDeriv_fderiv, fderiv_mFourier_project,
      iteratedFDeriv_smul_const_apply hd.contDiffAt, pow_succ']
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_mul (h.trans (norm_phase_le k)) ih (norm_nonneg _) (by positivity))

private theorem norm_iteratedFDeriv_term (k : Axis → ℤ) (p : ℕ) (z : ℂ) (y : Axis → ℝ) :
    ‖iteratedFDeriv ℝ p (fun w => z * mFourier k (project w)) y‖ ≤
      (6 * π) ^ p * ((1 + ‖k‖) ^ p * ‖z‖) := by
  have hd : ContDiff ℝ p (fun w => mFourier k (project w)) :=
    (contDiff_mFourier_project k).of_le (by simp)
  change ‖iteratedFDeriv ℝ p (fun w => z • mFourier k (project w)) y‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' hd.contDiffAt, norm_smul, mul_comm]
  refine (mul_le_mul_of_nonneg_right (norm_iteratedFDeriv_mFourier k p y) (norm_nonneg z)).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left
      zero_le_one) p) (norm_nonneg z)) (by positivity)

private theorem contDiff_synthesis (ha : SummableMoments a) :
    ContDiff ℝ ∞ (fun y => synthesis a (project y)) := by
  exact contDiff_tsum (N := ⊤) (f := fun k y => a k * mFourier k (project y))
    (v := fun p k => (6 * π) ^ p * ((1 + ‖k‖) ^ p * ‖a k‖))
    (fun k => contDiff_const.mul (contDiff_mFourier_project k))
    (fun p _ => (ha p).mul_left _) (fun p k y _ => norm_iteratedFDeriv_term k p (a k) y)

theorem smooth_realSynthesis (ha : SummableMoments a) : SmoothScalar (realSynthesis a) :=
  Complex.reCLM.contDiff.comp (contDiff_synthesis ha)

/-- Position-independent bound on the `p`-th iterated Fréchet derivative of the periodic synthesis. -/
private theorem norm_iteratedFDeriv_synthesis_le (ha : SummableMoments a) (p : ℕ) (y : Axis → ℝ) :
    ‖iteratedFDeriv ℝ p (fun w => synthesis a (project w)) y‖ ≤
      (6 * π) ^ p * ∑' k, (1 + ‖k‖) ^ p * ‖a k‖ := by
  let F := fun (k : Axis → ℤ) w => a k * mFourier k (project w)
  let v := fun (m : ℕ) (k : Axis → ℤ) => (6 * π) ^ m * ((1 + ‖k‖) ^ m * ‖a k‖)
  have hs (m : ℕ) : Summable (v m) := (ha m).mul_left _
  have hb (m : ℕ) (k : Axis → ℤ) (w : Axis → ℝ) :
      ‖iteratedFDeriv ℝ m (F k) w‖ ≤ v m k := norm_iteratedFDeriv_term k m (a k) w
  have hd (k : Axis → ℤ) : ContDiff ℝ ∞ (F k) :=
    contDiff_const.mul (contDiff_mFourier_project k)
  change ‖iteratedFDeriv ℝ p (fun w => ∑' k, F k w) y‖ ≤ _
  rw [iteratedFDeriv_tsum_apply (N := ⊤) hd (fun m _ => hs m)
    (fun m k w _ => hb m k w) le_top, ← tsum_mul_left]
  have ht := (hs p).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hb p k y)
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum (fun k => hb p k y) (hs p))

private theorem synthesis_mFourierCoeff {f : Torus → ℝ} (hf : SmoothScalar f) (x : Torus) :
    synthesis (mFourierCoeff (fun y => (f y : ℂ))) x = f x :=
  (hasSum_mFourier_apply hf x).tsum_eq

theorem realSynthesis_mFourierCoeff {f : Torus → ℝ} (hf : SmoothScalar f) :
    realSynthesis (mFourierCoeff (fun y => (f y : ℂ))) = f := by
  ext x
  rw [realSynthesis, synthesis_mFourierCoeff hf, Complex.ofReal_re]

private theorem smoothScalar_iff_summableMoments {f : Torus → ℝ} (hf : Continuous f) :
    SmoothScalar f ↔ SummableMoments (mFourierCoeff (fun x => (f x : ℂ))) := by
  refine ⟨summableMoments_mFourierCoeff, fun ha => ?_⟩
  let F : C(Torus, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp hf⟩
  have he : realSynthesis (mFourierCoeff (fun x => (f x : ℂ))) = f := by
    ext x
    exact congrArg Complex.re (hasSum_mFourier_series_apply_of_summable
      (f := F) ha.summable x).tsum_eq
  exact he ▸ smooth_realSynthesis ha

theorem partialX_realSynthesis (ha : SummableMoments a) (hc : ∀ k, a (-k) = conj (a k))
    (j : Axis) :
    partialX j (realSynthesis a) =
      realSynthesis (fun k => 2 * (π : ℂ) * Complex.I * k j * a k) := by
  rw [← realSynthesis_mFourierCoeff ((smooth_realSynthesis ha).partialX j)]
  congr 1
  funext k
  rw [mFourierCoeff_partialX (smooth_realSynthesis ha), mFourierCoeff_realSynthesis ha.summable hc]

private theorem laplacianX_realSynthesis (ha : SummableMoments a) (hc : ∀ k, a (-k) = conj (a k)) :
    laplacianX (realSynthesis a) =
      realSynthesis (fun k => -((∑ j, (2 * π * (k j : ℝ)) ^ 2 : ℝ) : ℂ) * a k) := by
  have hs : SmoothScalar (laplacianX (realSynthesis a)) :=
    ContDiff.sum fun j _ => ((smooth_realSynthesis ha).partialX j).partialX j
  rw [← realSynthesis_mFourierCoeff hs]
  congr 1
  funext k
  rw [mFourierCoeff_laplacianX (smooth_realSynthesis ha),
    mFourierCoeff_realSynthesis ha.summable hc]

theorem SummableMoments.of_le {b : (Axis → ℤ) → ℂ} (ha : SummableMoments a)
    {C : ℝ} {q : ℕ} (hb : ∀ k, ‖b k‖ ≤ C * (1 + ‖k‖) ^ q * ‖a k‖) :
    SummableMoments b := by
  intro p
  refine ((ha (p + q)).mul_left C).of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
  refine (mul_le_mul_of_nonneg_left (hb k) (by positivity : 0 ≤ (1 + ‖k‖) ^ p)).trans_eq ?_
  rw [pow_add]
  ring

/-- Polynomially bounded multipliers preserve `SummableMoments`. -/
private theorem SummableMoments.mul_of_norm_le {m : (Axis → ℤ) → ℂ} (ha : SummableMoments a)
    {C : ℝ} {q : ℕ} (hm : ∀ k, ‖m k‖ ≤ C * (1 + ‖k‖) ^ q) :
    SummableMoments (fun k => m k * a k) := by
  apply ha.of_le (C := C) (q := q)
  intro k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _)

theorem SummableMoments.sub {b : (Axis → ℤ) → ℂ} (ha : SummableMoments a)
    (hb : SummableMoments b) : SummableMoments (fun k => a k - b k) := by
  intro p
  refine ((ha p).add (hb p)).of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)

theorem SummableMoments.sum {ι : Type*} {b : ι → (Axis → ℤ) → ℂ}
    (s : Finset ι) (hb : ∀ i ∈ s, SummableMoments (b i)) :
    SummableMoments (fun k => ∑ i ∈ s, b i k) := by
  intro p
  refine (summable_sum (fun i hi => hb i hi p)).of_nonneg_of_le
    (fun _ => by positivity) (fun k => ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

end CriticalNS.Fourier

end Shard_FourierSynthesis

section Shard_Projection

/-!
Poisson equation and zero-mean Leray projection on the three-dimensional unit torus `𝕋³`.
The inverse Laplacian is constructed from the negative eigenvalues of `Δ`, annihilating
the zero frequency mode; the Leray projector subtracts both the irrotational gradient
and the spatial mean.
-/

namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus
open scoped Real ContDiff ComplexConjugate RealInnerProductSpace

@[expose] def frequencySquare (k : Axis → ℤ) : ℝ := ∑ j, (2 * π * (k j : ℝ)) ^ 2

theorem frequencySquare_neg (k : Axis → ℤ) : frequencySquare (-k) = frequencySquare k := by
  simp only [frequencySquare, Pi.neg_apply, Int.cast_neg, mul_neg, neg_sq]

theorem frequencySquare_zero : frequencySquare 0 = 0 := by
  simp [frequencySquare]

theorem frequencySquare_nonneg (k : Axis → ℤ) : 0 ≤ frequencySquare k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frequencySquare_eq (k : Axis → ℤ) :
    frequencySquare k = (2 * π) ^ 2 * ∑ j, (k j : ℝ) ^ 2 := by
  simp only [frequencySquare, mul_pow, Finset.mul_sum]

theorem frequencySquare_lower (k : Axis → ℤ) : (2 * π * ‖k‖) ^ 2 ≤ frequencySquare k := by
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun i => ‖k i‖) Finset.univ_nonempty
  have he : ‖k‖ = ‖k j‖ := le_antisymm
    ((pi_norm_le_iff_of_nonempty k).mpr fun i => hj i (Finset.mem_univ _)) (norm_le_pi_norm k j)
  rw [frequencySquare_eq, mul_pow, he, Int.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => sq_nonneg (k i : ℝ))
    (Finset.mem_univ j)) (sq_nonneg _)

theorem one_le_frequency_norm {k : Axis → ℤ} (hk : k ≠ 0) : 1 ≤ ‖k‖ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
  refine le_trans ?_ (norm_le_pi_norm k j)
  rw [Int.norm_eq_abs, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (show k j ≠ 0 from hj)

theorem frequencySquare_gap {k : Axis → ℤ} (hk : k ≠ 0) : (2 * π) ^ 2 ≤ frequencySquare k := by
  apply le_trans _ (frequencySquare_lower k)
  exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity)
    (one_le_frequency_norm hk)) _

theorem frequencySquare_pos {k : Axis → ℤ} (hk : k ≠ 0) : 0 < frequencySquare k :=
  lt_of_lt_of_le (by positivity) (frequencySquare_gap hk)

/-- Fourier symbol `-(4π²|k|²)⁻¹` of `Δ⁻¹`, vanishing at zero frequency via `0⁻¹ = 0`. -/
@[expose] def poissonSymbol (k : Axis → ℤ) : ℂ := (-(frequencySquare k : ℂ))⁻¹

theorem poissonSymbol_zero : poissonSymbol 0 = 0 := by
  simp [poissonSymbol, frequencySquare_zero]

theorem poissonSymbol_conj (k : Axis → ℤ) : poissonSymbol (-k) = conj (poissonSymbol k) := by
  simp only [poissonSymbol, frequencySquare_neg, map_inv₀, map_neg, Complex.conj_ofReal]

theorem norm_poissonSymbol (k : Axis → ℤ) : ‖poissonSymbol k‖ = (frequencySquare k)⁻¹ := by
  rw [poissonSymbol, norm_inv, norm_neg, Complex.norm_of_nonneg (frequencySquare_nonneg k)]

theorem norm_poissonSymbol_le (k : Axis → ℤ) : ‖poissonSymbol k‖ ≤ ((2 * π) ^ 2)⁻¹ := by
  by_cases hk : k = 0
  · rw [hk, poissonSymbol_zero, norm_zero]
    positivity
  rw [norm_poissonSymbol]
  exact (inv_le_inv₀ (frequencySquare_pos hk) (by positivity)).mpr (frequencySquare_gap hk)

theorem weighted_poissonSymbol_le (k : Axis → ℤ) :
    (1 + ‖k‖) ^ 2 * ‖poissonSymbol k‖ ≤ (π ^ 2)⁻¹ := by
  by_cases hk : k = 0
  · rw [hk, poissonSymbol_zero, norm_zero, norm_zero, mul_zero]
    positivity
  rw [norm_poissonSymbol, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (frequencySquare_pos hk) (by positivity), one_mul, ← mul_pow]
  apply le_trans _ (frequencySquare_lower k)
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [one_le_frequency_norm hk, Real.pi_pos]

@[expose] def solvePoisson (f : Torus → ℝ) : Torus → ℝ :=
  realSynthesis (fun k => poissonSymbol k * mFourierCoeff (fun x => (f x : ℂ)) k)

variable {f g : Torus → ℝ}

private theorem summableMoments_poisson (hf : SmoothScalar f) :
    SummableMoments (fun k => poissonSymbol k * mFourierCoeff (fun x => (f x : ℂ)) k) := by
  refine (summableMoments_mFourierCoeff hf).mul_of_norm_le
    (C := ((2 * π) ^ 2)⁻¹) (q := 0) (fun k => ?_)
  simpa only [pow_zero, mul_one] using norm_poissonSymbol_le k

theorem smooth_solvePoisson (hf : SmoothScalar f) : SmoothScalar (solvePoisson f) :=
  smooth_realSynthesis (summableMoments_poisson hf)

theorem mFourierCoeff_solvePoisson (hf : SmoothScalar f) (k : Axis → ℤ) :
    mFourierCoeff (fun x => (solvePoisson f x : ℂ)) k =
      poissonSymbol k * mFourierCoeff (fun x => (f x : ℂ)) k := by
  refine mFourierCoeff_realSynthesis (summableMoments_poisson hf).summable (fun l => ?_) k
  rw [poissonSymbol_conj, mFourierCoeff_real_neg, map_mul]

private theorem tsum_weighted_solvePoisson_le (hf : SmoothScalar f) (p : ℕ) :
    (∑' k, (1 + ‖k‖) ^ (p + 2) * ‖mFourierCoeff (fun x => (solvePoisson f x : ℂ)) k‖) ≤
      (π ^ 2)⁻¹ * ∑' k, (1 + ‖k‖) ^ p * ‖mFourierCoeff (fun x => (f x : ℂ)) k‖ := by
  rw [← tsum_mul_left]
  refine (summable_weighted_mFourierCoeff (smooth_solvePoisson hf) (p + 2)).tsum_le_tsum
    (fun k => ?_) ((summable_weighted_mFourierCoeff hf p).mul_left _)
  rw [mFourierCoeff_solvePoisson hf, norm_mul, pow_add]
  calc
    _ = ((1 + ‖k‖) ^ 2 * ‖poissonSymbol k‖) *
        ((1 + ‖k‖) ^ p * ‖mFourierCoeff (fun x => (f x : ℂ)) k‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (weighted_poissonSymbol_le k) (by positivity)

theorem mFourierCoeff_zero_frequency (f : Torus → ℝ) :
    mFourierCoeff (fun x => (f x : ℂ)) 0 = (∫ x, f x ∂dx : ℝ) := by
  rw [mFourierCoeff_eq_integral_dx]
  simp only [neg_zero, mFourier_zero, ContinuousMap.one_apply, mul_one, integral_complex_ofReal]

theorem mFourierCoeff_real_const (c : ℝ) (k : Axis → ℤ) :
    mFourierCoeff (fun _ : Torus => (c : ℂ)) k = if k = 0 then (c : ℂ) else 0 := by
  have h := mFourierCoeff_mFourier 0 k
  rw [mFourierCoeff_eq_integral_dx] at h ⊢
  simp only [mFourier_zero, ContinuousMap.one_apply, one_mul] at h
  rw [integral_const_mul, h, mul_ite, mul_one, mul_zero]

theorem mFourierCoeff_real_sub (hf : SmoothScalar f) (hg : SmoothScalar g) (k : Axis → ℤ) :
    mFourierCoeff (fun x => ((f x - g x : ℝ) : ℂ)) k =
      mFourierCoeff (fun x => (f x : ℂ)) k - mFourierCoeff (fun x => (g x : ℂ)) k := by
  simp_rw [mFourierCoeff_eq_integral_dx, Complex.ofReal_sub, sub_mul]
  exact integral_sub (integrable_mul_mFourier ((hf.memLp 1).integrable le_rfl) _)
    (integrable_mul_mFourier ((hg.memLp 1).integrable le_rfl) _)

theorem smooth_ext_of_mFourierCoeff (hf : SmoothScalar f) (hg : SmoothScalar g)
    (he : ∀ k : Axis → ℤ, mFourierCoeff (fun x => (f x : ℂ)) k =
      mFourierCoeff (fun x => (g x : ℂ)) k) : f = g := by
  have h := congrArg realSynthesis (funext he)
  rw [realSynthesis_mFourierCoeff hf, realSynthesis_mFourierCoeff hg] at h
  exact h

theorem integral_solvePoisson (hf : SmoothScalar f) : (∫ x, solvePoisson f x ∂dx) = 0 := by
  apply Complex.ofReal_eq_zero.mp
  rw [← mFourierCoeff_zero_frequency, mFourierCoeff_solvePoisson hf, poissonSymbol_zero, zero_mul]

theorem smooth_laplacianX (hf : SmoothScalar f) : SmoothScalar (laplacianX f) :=
  ContDiff.sum fun j _ => (hf.partialX j).partialX j

theorem laplacianX_solvePoisson (hf : SmoothScalar f) :
    laplacianX (solvePoisson f) = fun x => f x - ∫ y, f y ∂dx := by
  have hc : SmoothScalar (fun _ => ∫ y, f y ∂dx) := contDiff_const
  refine smooth_ext_of_mFourierCoeff (smooth_laplacianX (smooth_solvePoisson hf))
    (ContDiff.sub hf hc) ?_
  intro k
  rw [mFourierCoeff_laplacianX (smooth_solvePoisson hf),
    mFourierCoeff_solvePoisson hf, mFourierCoeff_real_sub hf hc, mFourierCoeff_real_const]
  by_cases hk : k = 0
  · rw [ite_eq_left hk, hk, poissonSymbol_zero, zero_mul, mul_zero, mFourierCoeff_zero_frequency,
      sub_self]
  have hne : -(frequencySquare k : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (frequencySquare_pos hk).ne')
  rw [ite_eq_right hk, sub_zero, ← frequencySquare, poissonSymbol, ← mul_assoc,
    mul_inv_cancel₀ hne, one_mul]

theorem solvePoisson_laplacianX (hf : SmoothScalar f) :
    solvePoisson (laplacianX f) = fun x => f x - ∫ y, f y ∂dx := by
  rw [← laplacianX_solvePoisson hf]
  apply smooth_ext_of_mFourierCoeff (smooth_solvePoisson (smooth_laplacianX hf))
    (smooth_laplacianX (smooth_solvePoisson hf))
  intro k
  rw [mFourierCoeff_solvePoisson (smooth_laplacianX hf), mFourierCoeff_laplacianX hf,
    mFourierCoeff_laplacianX (smooth_solvePoisson hf), mFourierCoeff_solvePoisson hf, mul_left_comm]

theorem solvePoisson_zero : solvePoisson 0 = 0 := by
  ext x
  simp [solvePoisson, realSynthesis, synthesis, mFourierCoeff_eq_integral_dx]

theorem solvePoisson_unique (hf : SmoothScalar f) (hg : SmoothScalar g)
    (hm : (∫ x, g x ∂dx) = 0) (hd : laplacianX g = fun x => f x - ∫ y, f y ∂dx) :
    g = solvePoisson f := by
  have h := solvePoisson_laplacianX hg
  rw [hd, ← laplacianX_solvePoisson hf, solvePoisson_laplacianX (smooth_solvePoisson hf),
    integral_solvePoisson hf, hm] at h
  simpa only [sub_zero] using h.symm

theorem partialX_sub (hf : SmoothScalar f) (hg : SmoothScalar g) (j : Axis) :
    partialX j (fun x => f x - g x) = fun x => partialX j f x - partialX j g x := by
  funext x
  have h := ((hasDerivAt_shift hf j x 0).sub (hasDerivAt_shift hg j x 0)).deriv
  have hzero : project 0 = 0 := by ext i; rfl
  simpa only [Pi.single_zero, hzero, add_zero] using! h

theorem partialX_sub_const (f : Torus → ℝ) (c : ℝ) (j : Axis) :
    partialX j (fun x => f x - c) = partialX j f := by
  funext x
  simp only [partialX, deriv_sub_const]

theorem solvePoisson_partialX (hf : SmoothScalar f) (j : Axis) :
    solvePoisson (partialX j f) = partialX j (solvePoisson f) := by
  apply smooth_ext_of_mFourierCoeff (smooth_solvePoisson (hf.partialX j))
    ((smooth_solvePoisson hf).partialX j)
  intro k
  rw [mFourierCoeff_solvePoisson (hf.partialX j), mFourierCoeff_partialX hf,
    mFourierCoeff_partialX (smooth_solvePoisson hf), mFourierCoeff_solvePoisson hf, mul_left_comm]

/-- Mixed second-order partial derivatives of smooth periodic scalars commute via Fourier multipliers. -/
theorem partialX_comm (hf : SmoothScalar f) (i j : Axis) :
    partialX i (partialX j f) = partialX j (partialX i f) := by
  apply smooth_ext_of_mFourierCoeff ((hf.partialX j).partialX i) ((hf.partialX i).partialX j)
  intro k
  rw [mFourierCoeff_partialX (hf.partialX j), mFourierCoeff_partialX (hf.partialX i),
    mFourierCoeff_partialX hf, mFourierCoeff_partialX hf, mul_left_comm]

@[expose] def SmoothSlice (u : Slice) : Prop := ∀ i, SmoothScalar (fun x => u x i)

@[expose] def gradientX (f : Torus → ℝ) : Slice := fun x => WithLp.toLp 2 (fun i => partialX i f x)

@[expose] def divergenceX (u : Slice) (x : Torus) : ℝ := ∑ i, partialX i (fun y => u y i) x

/-- Zero-mean Leray projector `ℙ u = u - ∫ u - ∇Δ⁻¹(div u)`, annihilating constant fields
and agreeing with `u - ∇Δ⁻¹(div u)` on zero-mean inputs. -/
@[expose] def leray (u : Slice) : Slice :=
  fun x => u x - (∫ y, u y ∂dx) - gradientX (solvePoisson (divergenceX u)) x

variable {u v : Slice}

private theorem leray_eq_sub_gradientX_sub_mean (u : Slice) (x : Torus) :
    leray u x = u x - gradientX (solvePoisson (divergenceX u)) x - ∫ y, u y ∂dx :=
  sub_right_comm _ _ _

private theorem leray_eq_sub_gradientX (hm : (∫ y, u y ∂dx) = 0) (x : Torus) :
    leray u x = u x - gradientX (solvePoisson (divergenceX u)) x := by
  rw [leray_eq_sub_gradientX_sub_mean, hm, sub_zero]

theorem SmoothSlice.contDiff (hu : SmoothSlice u) :
    ContDiff ℝ ∞ (fun y => u (project y)) :=
  (contDiff_piLp 2).mpr hu

theorem SmoothSlice.continuous (hu : SmoothSlice u) : Continuous u :=
  project_quotient.continuous_iff.mpr hu.contDiff.continuous

theorem SmoothSlice.integrable (hu : SmoothSlice u) : Integrable u dx :=
  hu.continuous.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem smooth_gradientX (hf : SmoothScalar f) : SmoothSlice (gradientX f) :=
  fun i => hf.partialX i

theorem smooth_divergenceX (hu : SmoothSlice u) : SmoothScalar (divergenceX u) :=
  ContDiff.sum fun i _ => (hu i).partialX i

private theorem gradientX_sub_const (f : Torus → ℝ) (c : ℝ) :
    gradientX (fun x => f x - c) = gradientX f := by
  ext x i
  exact congrFun (partialX_sub_const f c i) x

theorem gradientX_zero : gradientX 0 = 0 := by
  ext x i
  simp [gradientX, partialX]

theorem divergenceX_gradientX (f : Torus → ℝ) :
    divergenceX (gradientX f) = laplacianX f := rfl

private theorem integral_gradientX (hf : SmoothScalar f) : (∫ x, gradientX f x ∂dx) = 0 := by
  ext i
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (∫ x, gradientX f x ∂dx) = 0
  rw [← L.integral_comp_comm (smooth_gradientX hf).integrable]
  exact integral_partialX_zero hf i

theorem integral_divergenceX (hu : SmoothSlice u) : (∫ x, divergenceX u x ∂dx) = 0 := by
  unfold divergenceX
  rw [integral_finsetSum _ (fun i _ => (((hu i).partialX i).memLp 1).integrable le_rfl)]
  exact Finset.sum_eq_zero fun i _ => integral_partialX_zero (hu i) i

theorem smooth_leray (hu : SmoothSlice u) : SmoothSlice (leray u) := by
  intro i
  exact ((ContDiff.sub (hu i) contDiff_const).sub
    ((smooth_solvePoisson (smooth_divergenceX hu)).partialX i))

theorem integral_leray (hu : SmoothSlice u) : (∫ x, leray u x ∂dx) = 0 := by
  have hp := smooth_solvePoisson (smooth_divergenceX hu)
  have h : Integrable (fun x => u x - ∫ y, u y ∂dx) dx := hu.integrable.sub (integrable_const _)
  unfold leray
  rw [integral_sub h (smooth_gradientX hp).integrable,
    integral_sub hu.integrable (integrable_const _), integral_gradientX hp,
    integral_const, volume_one, one_smul, sub_self, sub_zero]

theorem divergenceX_leray (hu : SmoothSlice u) : divergenceX (leray u) = 0 := by
  let w := solvePoisson (divergenceX u)
  have hw : SmoothScalar w := smooth_solvePoisson (smooth_divergenceX hu)
  have hd (i : Axis) : partialX i (fun y => leray u y i) =
      fun x => partialX i (fun y => u y i) x - partialX i (partialX i w) x := by
    have hi : SmoothScalar (fun y => u y i - (∫ z, u z ∂dx) i) :=
      ContDiff.sub (hu i) contDiff_const
    change partialX i (fun y => u y i - (∫ z, u z ∂dx) i - partialX i w y) = _
    rw [partialX_sub hi (hw.partialX i), partialX_sub_const]
  have he : laplacianX w = divergenceX u := by
    dsimp only [w]
    rw [laplacianX_solvePoisson (smooth_divergenceX hu), integral_divergenceX hu]
    simp only [sub_zero]
  funext x
  simp only [divergenceX, hd, Finset.sum_sub_distrib, Pi.zero_apply]
  exact sub_eq_zero.mpr (congrFun he x).symm

theorem leray_eq_self (hm : (∫ x, u x ∂dx) = 0) (hd : divergenceX u = 0) : leray u = u := by
  funext x
  simp only [leray, hm, hd, solvePoisson_zero, gradientX_zero, Pi.zero_apply, sub_zero]

theorem leray_idempotent (hu : SmoothSlice u) : leray (leray u) = leray u :=
  leray_eq_self (integral_leray hu) (divergenceX_leray hu)

theorem leray_gradientX (hf : SmoothScalar f) : leray (gradientX f) = 0 := by
  funext x
  rw [leray, integral_gradientX hf, divergenceX_gradientX, solvePoisson_laplacianX hf,
    gradientX_sub_const, sub_zero, sub_self]
  rfl

private theorem poissonSymbol_gradient_divergence (k : Axis → ℤ) (i : Axis) (z : ℂ) :
    2 * (π : ℂ) * Complex.I * k i * (poissonSymbol k * (2 * (π : ℂ) * Complex.I * z)) =
      k i * z / (∑ j, (k j : ℂ) ^ 2) := by
  let c := 2 * (π : ℂ) * Complex.I
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have he : -(frequencySquare k : ℂ) = c ^ 2 * ∑ j, (k j : ℂ) ^ 2 := by
    rw [frequencySquare_eq]
    unfold c
    push_cast
    rw [mul_pow (2 * (π : ℂ)) Complex.I, Complex.I_sq]
    ring
  rw [poissonSymbol, he, mul_inv_rev, div_eq_mul_inv]
  change c * k i * (_ * (c * z)) = _
  calc
    _ = (c ^ 2 * (c ^ 2)⁻¹) * (k i * z * (∑ j, (k j : ℂ) ^ 2)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hc), one_mul]

/-- Exact Fourier multiplier formula for the zero-mean Leray projection on each frequency mode. -/
theorem mFourierCoeff_leray (hu : SmoothSlice u) (i : Axis) (k : Axis → ℤ) :
    mFourierCoeff (fun x => (leray u x i : ℂ)) k =
      if k = 0 then 0 else
        mFourierCoeff (fun x => (u x i : ℂ)) k -
          k i * (∑ j, (k j : ℂ) * mFourierCoeff (fun x => (u x j : ℂ)) k) /
            (∑ j, (k j : ℂ) ^ 2) := by
  by_cases hk : k = 0
  · rw [ite_eq_left hk, hk, mFourierCoeff_zero_frequency]
    let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
    change ((∫ x, L (leray u x) ∂dx : ℝ) : ℂ) = 0
    rw [L.integral_comp_comm (smooth_leray hu).integrable, integral_leray hu, map_zero,
      Complex.ofReal_zero]
  have hc : SmoothScalar (fun _ => (∫ y, u y ∂dx) i) := contDiff_const
  have hi : SmoothScalar (fun x => u x i - (∫ y, u y ∂dx) i) := ContDiff.sub (hu i) hc
  have hd := smooth_divergenceX hu
  have hp := smooth_solvePoisson hd
  change mFourierCoeff (fun x => ((u x i - (∫ y, u y ∂dx) i -
    partialX i (solvePoisson (divergenceX u)) x : ℝ) : ℂ)) k = _
  rw [ite_eq_right hk, mFourierCoeff_real_sub hi (hp.partialX i),
    mFourierCoeff_real_sub (hu i) hc, mFourierCoeff_real_const, ite_eq_right hk, sub_zero,
    mFourierCoeff_partialX hp, mFourierCoeff_solvePoisson hd]
  unfold divergenceX
  rw [mFourierCoeff_divergence hu, poissonSymbol_gradient_divergence]

theorem integral_inner_gradientX (hf : SmoothScalar f) (hu : SmoothSlice u) :
    (∫ x, ⟪gradientX f x, u x⟫ ∂dx) = -(∫ x, f x * divergenceX u x ∂dx) := by
  have h₁ (i : Axis) : SmoothScalar (fun x => partialX i f x * u x i) :=
    ContDiff.mul (hf.partialX i) (hu i)
  have h₂ (i : Axis) : SmoothScalar (fun x => f x * partialX i (fun y => u y i) x) :=
    ContDiff.mul hf ((hu i).partialX i)
  simp only [PiLp.inner_apply, Real.inner_apply, gradientX,
    divergenceX, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => ((h₁ i).memLp 1).integrable le_rfl),
    integral_finsetSum _ (fun i _ => ((h₂ i).memLp 1).integrable le_rfl), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => integral_partialX_mul hf (hu i) i

theorem integrable_inner_slice (hu : SmoothSlice u) (hv : SmoothSlice v) :
    Integrable (fun x => ⟪u x, v x⟫) dx :=
  (hu.continuous.inner hv.continuous).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem integral_inner_leray_eq (hu : SmoothSlice u) (hv : SmoothSlice v)
    (hm : (∫ x, v x ∂dx) = 0) (hd : divergenceX v = 0) :
    (∫ x, ⟪leray u x, v x⟫ ∂dx) = ∫ x, ⟪u x, v x⟫ ∂dx := by
  have hp := smooth_solvePoisson (smooth_divergenceX hu)
  have hc : SmoothSlice (fun _ => ∫ y, u y ∂dx) := fun _ => contDiff_const
  have h : Integrable (fun x => ⟪u x, v x⟫ - ⟪∫ y, u y ∂dx, v x⟫) dx :=
    (integrable_inner_slice hu hv).sub (integrable_inner_slice hc hv)
  simp only [leray, inner_sub_left]
  rw [integral_sub h (integrable_inner_slice (smooth_gradientX hp) hv),
    integral_sub (integrable_inner_slice hu hv) (integrable_inner_slice hc hv),
    integral_inner hv.integrable, hm, inner_zero_right, integral_inner_gradientX hp hv, hd]
  simp

theorem integral_inner_leray_self_adjoint (hu : SmoothSlice u) (hv : SmoothSlice v) :
    (∫ x, ⟪leray u x, v x⟫ ∂dx) = ∫ x, ⟪u x, leray v x⟫ ∂dx := by
  rw [← integral_inner_leray_eq hu (smooth_leray hv) (integral_leray hv) (divergenceX_leray hv)]
  simp_rw [real_inner_comm _ (leray u _)]
  exact (integral_inner_leray_eq hv (smooth_leray hu) (integral_leray hu)
    (divergenceX_leray hu)).symm

theorem integrable_norm_sq_slice (hu : SmoothSlice u) :
    Integrable (fun x => ‖u x‖ ^ 2) dx := by
  simpa only [real_inner_self_eq_norm_sq] using integrable_inner_slice hu hu

private theorem leray_pythagoras (hu : SmoothSlice u) :
    (∫ x, ‖leray u x‖ ^ 2 ∂dx) + (∫ x, ‖u x - leray u x‖ ^ 2 ∂dx) =
      ∫ x, ‖u x‖ ^ 2 ∂dx := by
  have hp := smooth_leray hu
  have he := integral_inner_leray_eq hu hp (integral_leray hu) (divergenceX_leray hu)
  simp only [real_inner_self_eq_norm_sq] at he
  have h : Integrable (fun x => ‖u x‖ ^ 2 - 2 * ⟪u x, leray u x⟫) dx :=
    (integrable_norm_sq_slice hu).sub ((integrable_inner_slice hu hp).const_mul 2)
  simp_rw [norm_sub_sq_real]
  rw [integral_add h (integrable_norm_sq_slice hp),
    integral_sub (integrable_norm_sq_slice hu) ((integrable_inner_slice hu hp).const_mul 2),
    integral_const_mul, ← he]
  ring

theorem integral_norm_sq_leray_le (hu : SmoothSlice u) :
    (∫ x, ‖leray u x‖ ^ 2 ∂dx) ≤ ∫ x, ‖u x‖ ^ 2 ∂dx := by
  rw [← leray_pythagoras hu]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

/-- Integration by parts of the Leray projection against a partial derivative yields a Hessian pairing. -/
private theorem integral_leray_mul_partialX (hu : SmoothSlice u) (hf : SmoothScalar f)
    (i j : Axis) :
    (∫ x, leray u x j * partialX i f x ∂dx) =
      (∫ x, u x j * partialX i f x ∂dx) +
        ∫ x, solvePoisson (divergenceX u) x * partialX j (partialX i f) x ∂dx := by
  let c := (∫ y, u y ∂dx) j
  let w := solvePoisson (divergenceX u)
  have hw : SmoothScalar w := smooth_solvePoisson (smooth_divergenceX hu)
  have h₁ : SmoothScalar (fun x => u x j * partialX i f x) :=
    ContDiff.mul (hu j) (hf.partialX i)
  have h₂ : SmoothScalar (fun x => c * partialX i f x) :=
    ContDiff.mul contDiff_const (hf.partialX i)
  have h₃ : SmoothScalar (fun x => partialX j w x * partialX i f x) :=
    ContDiff.mul (hw.partialX j) (hf.partialX i)
  have h : Integrable (fun x => u x j * partialX i f x - c * partialX i f x) dx :=
    ((h₁.memLp 1).integrable le_rfl).sub ((h₂.memLp 1).integrable le_rfl)
  change (∫ x, (u x j - c - partialX j w x) * partialX i f x ∂dx) = _
  simp_rw [sub_mul]
  rw [integral_sub h ((h₃.memLp 1).integrable le_rfl),
    integral_sub ((h₁.memLp 1).integrable le_rfl) ((h₂.memLp 1).integrable le_rfl),
    integral_const_mul, integral_partialX_zero hf i, mul_zero, sub_zero,
    integral_partialX_mul hw (hf.partialX i), sub_neg_eq_add]

theorem curlPair_leray_iff (hu : SmoothSlice u) (hf : SmoothScalar f) (i j : Axis) :
    (∫ x, leray u x j * partialX i f x ∂dx) = (∫ x, leray u x i * partialX j f x ∂dx) ↔
      (∫ x, u x j * partialX i f x ∂dx) = (∫ x, u x i * partialX j f x ∂dx) := by
  rw [integral_leray_mul_partialX hu hf, integral_leray_mul_partialX hu hf,
    partialX_comm hf j i, add_left_inj]

/-- The zero-mean Leray projector preserves distributional vorticity support on smooth slices. -/
theorem curlSupport_leray (hu : SmoothSlice u) : curlSupport (leray u) = curlSupport u := by
  ext x
  simp only [curlSupport, Set.mem_ofPred_eq]
  apply not_congr
  refine exists_congr fun U => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall_congr' fun ψ => forall_congr' fun hψ => forall_congr' fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun j => curlPair_leray_iff hu hψ i j

theorem mFourierCoeff_real_const_mul (f : Torus → ℝ) (c : ℝ) (k : Axis → ℤ) :
    mFourierCoeff (fun x => ((c * f x : ℝ) : ℂ)) k =
      c * mFourierCoeff (fun x => (f x : ℂ)) k := by
  simp only [mFourierCoeff_eq_integral_dx, Complex.ofReal_mul, mul_assoc, integral_const_mul]

theorem partialX_const_mul (hf : SmoothScalar f) (c : ℝ) (j : Axis) :
    partialX j (fun x => c * f x) = fun x => c * partialX j f x := by
  funext x
  have h := ((hasDerivAt_shift hf j x 0).const_mul c).deriv
  have hzero : project 0 = 0 := by ext i; rfl
  simpa only [Pi.single_zero, hzero, add_zero] using! h

theorem solvePoisson_sub (hf : SmoothScalar f) (hg : SmoothScalar g) :
    solvePoisson (fun x => f x - g x) = fun x => solvePoisson f x - solvePoisson g x := by
  have hs : SmoothScalar (fun x => f x - g x) := ContDiff.sub hf hg
  refine smooth_ext_of_mFourierCoeff (smooth_solvePoisson hs)
    (ContDiff.sub (smooth_solvePoisson hf) (smooth_solvePoisson hg)) ?_
  intro k
  rw [mFourierCoeff_solvePoisson hs, mFourierCoeff_real_sub hf hg,
    mFourierCoeff_real_sub (smooth_solvePoisson hf) (smooth_solvePoisson hg),
    mFourierCoeff_solvePoisson hf, mFourierCoeff_solvePoisson hg, mul_sub]

theorem solvePoisson_const_mul (hf : SmoothScalar f) (c : ℝ) :
    solvePoisson (fun x => c * f x) = fun x => c * solvePoisson f x := by
  have hs : SmoothScalar (fun x => c * f x) := ContDiff.mul contDiff_const hf
  refine smooth_ext_of_mFourierCoeff (smooth_solvePoisson hs)
    (ContDiff.mul contDiff_const (smooth_solvePoisson hf)) ?_
  intro k
  rw [mFourierCoeff_solvePoisson hs, mFourierCoeff_real_const_mul,
    mFourierCoeff_real_const_mul, mFourierCoeff_solvePoisson hf, mul_left_comm]

theorem gradientX_sub (hf : SmoothScalar f) (hg : SmoothScalar g) :
    gradientX (fun x => f x - g x) = gradientX f - gradientX g := by
  ext x i
  exact congrFun (partialX_sub hf hg i) x

theorem gradientX_const_mul (hf : SmoothScalar f) (c : ℝ) :
    gradientX (fun x => c * f x) = c • gradientX f := by
  ext x i
  exact congrFun (partialX_const_mul hf c i) x

theorem SmoothSlice.sub (hu : SmoothSlice u) (hv : SmoothSlice v) : SmoothSlice (u - v) :=
  fun i => ContDiff.sub (hu i) (hv i)

theorem SmoothSlice.add (hu : SmoothSlice u) (hv : SmoothSlice v) : SmoothSlice (u + v) :=
  fun i => ContDiff.add (hu i) (hv i)

theorem SmoothSlice.smul (hu : SmoothSlice u) (c : ℝ) : SmoothSlice (c • u) :=
  fun i => ContDiff.mul contDiff_const (hu i)

theorem divergenceX_sub (hu : SmoothSlice u) (hv : SmoothSlice v) :
    divergenceX (u - v) = fun x => divergenceX u x - divergenceX v x := by
  funext x
  simp only [divergenceX, Pi.sub_apply, PiLp.sub_apply, partialX_sub (hu _) (hv _),
    Finset.sum_sub_distrib]

theorem divergenceX_smul (hu : SmoothSlice u) (c : ℝ) :
    divergenceX (c • u) = fun x => c * divergenceX u x := by
  funext x
  simp only [divergenceX, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
    partialX_const_mul (hu _), Finset.mul_sum]

theorem leray_sub (hu : SmoothSlice u) (hv : SmoothSlice v) :
    leray (u - v) = leray u - leray v := by
  funext x
  simp only [leray, Pi.sub_apply, integral_sub hu.integrable hv.integrable,
    divergenceX_sub hu hv, solvePoisson_sub (smooth_divergenceX hu) (smooth_divergenceX hv),
    gradientX_sub (smooth_solvePoisson (smooth_divergenceX hu))
      (smooth_solvePoisson (smooth_divergenceX hv))]
  abel

theorem leray_add (hu : SmoothSlice u) (hv : SmoothSlice v) :
    leray (u + v) = leray u + leray v := by
  have h := leray_sub (hu.add hv) hv
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

theorem leray_smul (hu : SmoothSlice u) (c : ℝ) : leray (c • u) = c • leray u := by
  funext x
  simp only [leray, Pi.smul_apply, integral_smul, divergenceX_smul hu,
    solvePoisson_const_mul (smooth_divergenceX hu),
    gradientX_const_mul (smooth_solvePoisson (smooth_divergenceX hu)), smul_sub]

theorem leray_const (c : Vec) : leray (fun _ => c) = 0 := by
  have h : divergenceX (fun _ => c) = 0 := by
    ext x
    simp [divergenceX, partialX]
  funext x
  simp only [leray, integral_const, volume_one, one_smul, sub_self, h, solvePoisson_zero,
    gradientX_zero, Pi.zero_apply]

end CriticalNS.Fourier

end Shard_Projection
