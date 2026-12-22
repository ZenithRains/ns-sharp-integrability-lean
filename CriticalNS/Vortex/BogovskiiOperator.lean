/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors

Adapted from google-deepmind/formal-papers at
6fbdced1be1cb1154052f19f5ca64052e32dc819,
PaperLib/Analysis/EllipticBoundarySystems/BogovskiiKernel.lean.
Changes: removed the unrelated Sobolev and scalar auxiliary sections.
Replaced the parameter-integral proofs by direct Mathlib arguments,
including a compact graph construction for continuous weights.
The trace functional uses the two declarations credited below.
-/

module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Scales.Regimes
public import CriticalNS.Transport.HillAveraging
public import CriticalNS.Transport.HillVortex
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Antisymmetric Compact-Interval Bogovskii Operator, Scaling, and First Derivatives

Monograph chapter `CriticalNS.Vortex.BogovskiiOperator` consolidating 12 topological layer sections.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Real Topology

namespace CriticalNS.Bogovskii

/-! ## Bogovskii Kernel -/

open TopologicalSpace
open scoped ENNReal Interval NNReal

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Adapted from TauCetiProject/TauCeti, commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0,
TauCeti/Topology/Algebra/Module/Trace.lean lines 33 to 50. Only the namespace changed.
-/
section Trace

variable (𝕜 V : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]

/-! The trace of a continuous endomorphism of a finite-dimensional Hausdorff topological vector
space, as a continuous linear functional. Continuity is automatic: `V →L[𝕜] V` is a
finite-dimensional Hausdorff topological vector space over the complete field `𝕜`, and every
linear map out of such a space is continuous. -/
@[expose] noncomputable def traceCLM : (V →L[𝕜] V) →L[𝕜] 𝕜 :=
  LinearMap.toContinuousLinearMap ((LinearMap.trace 𝕜 V).comp (ContinuousLinearMap.coeLM 𝕜))

variable {𝕜 V}

/-- `traceCLM` evaluates to the trace of the underlying linear map. -/
@[simp]
theorem traceCLM_apply (T : V →L[𝕜] V) :
    traceCLM 𝕜 V T = LinearMap.trace 𝕜 V (T : V →ₗ[𝕜] V) :=
  rfl

end Trace

lemma continuous_partial_fderiv {E P G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H : E × P → G} (hH : ContDiff ℝ ∞ H) (x : E) :
    Continuous (fun p : P ↦ fderiv ℝ (fun y ↦ H (y, p)) x) := by
  rw [show (fun p : P ↦ fderiv ℝ (fun y ↦ H (y, p)) x) =
      fun p : P ↦ (fderiv ℝ H (x, p)).comp (ContinuousLinearMap.inl ℝ E P) from funext fun p =>
    ((hH.differentiable (by simp) (x, p)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const p x))).fderiv]
  exact ((ContinuousLinearMap.compL ℝ E (E × P) G).flip
    (ContinuousLinearMap.inl ℝ E P)).continuous.comp
    ((hH.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id))

/-- Differentiating a compactly supported parameter integral under a continuous linear map. -/
theorem fderiv_compact_integral_map {P F G : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
    [SecondCountableTopology P] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {μ : Measure P} [IsFiniteMeasureOnCompacts μ]
    {H : Vec × P → F} {C : Set P} (hC : IsCompact C) (hH : ContDiff ℝ ∞ H)
    (L : (Vec →L[ℝ] F) →L[ℝ] G) (x : Vec) :
    L (fderiv ℝ (fun y => ∫ p in C, H (y, p) ∂μ) x) =
      ∫ p in C, L (fderiv ℝ (fun y => H (y, p)) x) ∂μ := by
  rw [(hasFDerivAt_integral_of_contDiffOn (x₀ := x) (μ := μ) (f := fun y p => H (y, p))
    univ_mem hC hC.measure_lt_top.ne Subset.rfl (hH.of_le (by simp)).contDiffOn).fderiv]
  exact (L.integral_comp_comm ((continuous_partial_fderiv hH x).continuousOn.integrableOn_compact hC)).symm

/-- Differentiating a unit-interval parameter integral under a continuous linear map. -/
theorem fderiv_unit_interval_map {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {H : Vec × ℝ → F} (hH : ContDiff ℝ ∞ H) (L : (Vec →L[ℝ] F) →L[ℝ] G) (x : Vec) :
    L (fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, H (y, t)) x) =
      ∫ t in (0 : ℝ)..1, L (fderiv ℝ (fun y => H (y, t)) x) := by
  rw [(intervalIntegral.hasFDerivAt_integral_of_contDiffOn (x₀ := x) (μ := volume)
    (a := 0) (b := 1) (f := fun y t => H (y, t)) univ_mem (hH.of_le (by simp)).contDiffOn).fderiv]
  exact (L.intervalIntegral_comp_comm ((continuous_partial_fderiv hH x).intervalIntegrable _ _)).symm

/-- Joint integrability on `(a, b] × P` for a continuous function with uniform compact support. -/
theorem integrable_Ioc_prod_of_compact {P F : Type*}
    [TopologicalSpace P] [T2Space P] [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup F]
    {μ : Measure P} [IsFiniteMeasureOnCompacts μ] [SFinite μ]
    {G : ℝ → P → F} {a b : ℝ} {C : Set P} (hG : Continuous G.uncurry) (hC : IsCompact C)
    (hs : ∀ t ∈ Ioc a b, Function.support (G t) ⊆ C) :
    Integrable G.uncurry ((volume.restrict (Ioc a b)).prod μ) := by
  rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
  exact IntegrableOn.of_inter_support (measurableSet_Ioc.prod .univ)
    ((hG.continuousOn.integrableOn_compact (isCompact_Icc.prod hC)).mono_set
      fun _ hq => ⟨Ioc_subset_Icc_self hq.1.1, hs _ hq.1.1 hq.2⟩)

/-- The union of all closed line segments joining points of `K₁` to points of `K₂`. -/
@[expose] def segJoin {d : ℕ} (K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
    (1 - p.2) • p.1.1 + p.2 • p.1.2) '' ((K₁ ×ˢ K₂) ×ˢ Icc (0 : ℝ) 1)

lemma isCompact_segJoin {d : ℕ} {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h₁ : IsCompact K₁) (h₂ : IsCompact K₂) : IsCompact (segJoin K₁ K₂) :=
  ((h₁.prod h₂).prod isCompact_Icc).image (by fun_prop)

end CriticalNS.Bogovskii

namespace CriticalNS.Pulse

/-!
## Compensation Core

Links the compensating amplitudes on the finite time grid to the lower bound on the peak of the physical increment.
-/

open Scale Energy

@[expose] def orbitCount := Fintype.card Rotations.Gamma
theorem orbitCount_eq : orbitCount = 24 := Rotations.card_gamma
theorem orbitCount_pos : 0 < orbitCount := by rw [orbitCount_eq]; decide

@[expose] def CV : ℝ := 20 * π / 7
@[expose] def coreFactor := coefficient orbitCount CV / 4
theorem CV_pos : 0 < CV := by unfold CV; positivity
theorem coreFactor_pos : 0 < coreFactor := div_pos (coefficient_pos orbitCount_pos CV_pos) (by norm_num)

theorem comparison_small {b l C : ℝ} (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ 1)
    (hc : 0 ≤ C) (hbig : 4 * C ≤ b) : C * (l / b) ^ 3 ≤ 1 / 4 := by
  have hb' : 0 < b := by linarith
  have h3 : (l / b) ^ 3 ≤ l / b :=
    pow_le_of_le_one (by positivity) ((div_le_one hb').mpr (hl'.trans hb)) (by decide)
  refine (mul_le_mul_of_nonneg_left h3 hc).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hb']
  linarith [mul_le_of_le_one_right hc hl']

theorem core_parameters [Scale.Exponents] (pace : Pace) {d g : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (C : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      4 ≤ pace.B N n ∧ pace.L d g N n ≤ 1 ∧ 4 * C ≤ pace.B N n ∧
        2 * loss C / coreFactor ≤ pace.B N n := by
  have h : ∀ᶠ b : ℝ in atTop, 4 ≤ b ∧ d ≤ b ∧ 4 * C ≤ b ∧ 2 * loss C / coreFactor ≤ b :=
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and (eventually_ge_atTop _)))
  filter_upwards [pace.eventually_B h] with N hN n
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hN n
  exact ⟨h₁, (div_le_one (pace.B_pos _ _)).mpr ((pace.δ_le_start hd hg _ _).trans h₂), h₃, h₄⟩

end CriticalNS.Pulse

namespace CriticalNS.Bogovskii

/-!
## Bogovskii Use

Section 5: support of the nonsingular kernel, three-dimensional normalization, and correction for nonzero mean.
-/

section

variable {d : ℕ} {R A : ℝ} {φ : Vec → ℝ}

theorem segJoin_subset_convex {K L U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : Convex ℝ U) (hK : K ⊆ U) (hL : L ⊆ U) :
    segJoin K L ⊆ U := by
  rintro _ ⟨⟨⟨x, y⟩, t⟩, ⟨⟨hx, hy⟩, ht⟩, rfl⟩
  exact hU (hK hx) (hL hy) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-! L¹ mass and compact-ball support helpers in physical Euclidean coordinates. -/

@[expose] def mass {F : Type*} [NormedAddCommGroup F] (g : Vec → F) : ℝ := ∫ x, ‖g x‖
theorem mass_nonneg {F : Type*} [NormedAddCommGroup F] (g : Vec → F) : 0 ≤ mass g :=
  integral_nonneg fun _ => norm_nonneg _

theorem mass_add_le {F : Type*} [NormedAddCommGroup F] {g h : Vec → F}
    (hg : Integrable g) (hh : Integrable h) : mass (g + h) ≤ mass g + mass h := by
  unfold mass; rw [← integral_add hg.norm hh.norm]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hg.norm.add hh.norm) (ae_of_all _ fun _ => norm_add_le _ _)

theorem mass_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (g : Vec → F) :
    mass (c • g) = ‖c‖ * mass g := by
  simp only [mass, Pi.smul_apply, norm_smul, integral_const_mul]

theorem hasCompactSupport_of_tsupport_subset_closedBall {F : Type*} [Zero F] {g : Vec → F}
    (hs : tsupport g ⊆ closedBall 0 A) : HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) ((subset_tsupport _).trans hs)

theorem integrable_supported {F : Type*} [NormedAddCommGroup F] {g : Vec → F}
    (hg : Continuous g) (hs : tsupport g ⊆ closedBall 0 A) : Integrable g :=
  hg.integrable_of_hasCompactSupport (hasCompactSupport_of_tsupport_subset_closedBall hs)

theorem integrable_segJoin {E F : Type*} [Zero E] [NormedAddCommGroup F] {ρ : Vec → ℝ} {f : Vec → E}
    {g : Vec → F} {B : ℝ} (hg : Continuous g) (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 B) (hsub : Function.support g ⊆ segJoin (tsupport ρ) (tsupport f)) :
    Integrable g :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_segJoin (hasCompactSupport_of_tsupport_subset_closedBall hsρ)
      (hasCompactSupport_of_tsupport_subset_closedBall hsf)) hsub)

/-! Three-dimensional L¹-preserving dilation, shared by `density` and its logarithmic radial rate. -/

@[expose] def dilate3 (R : ℝ) (φ : Vec → ℝ) (x : Vec) : ℝ := (R ^ 3)⁻¹ * φ (R⁻¹ • x)

theorem dilate3_smooth (R : ℝ) (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (dilate3 R φ) :=
  contDiff_const.mul (hφ.comp (contDiff_id.const_smul R⁻¹))

theorem dilate3_tsupport (hR : 0 < R) (hA : tsupport φ ⊆ closedBall 0 A) :
    tsupport (dilate3 R φ) ⊆ closedBall 0 (R * A) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  have hmem := hA (subset_tsupport _ (show φ (R⁻¹ • x) ≠ 0 from fun h => hx (by simp [dilate3, h])))
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹),
    inv_mul_le_iff₀ hR] at hmem
  exact mem_closedBall_zero_iff.mpr hmem

private theorem integral_dilate3 (hR : 0 < R) (g : Vec → ℝ) :
    (∫ x, (R ^ 3)⁻¹ * g (R⁻¹ • x)) = ∫ y, g y := by
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume g hR.le]
  simp only [Vec, Axis, finrank_euclideanSpace_fin, smul_eq_mul]; field_simp

theorem mass_dilate3 (hR : 0 < R) (φ : Vec → ℝ) : mass (dilate3 R φ) = mass φ := by
  unfold mass; simp_rw [dilate3, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (R ^ 3)⁻¹)]
  exact integral_dilate3 hR fun y => ‖φ y‖

theorem norm_iteratedFDeriv_dilate3 (hR : 0 < R) (hφ : ContDiff ℝ ∞ φ) (n : ℕ) (x : Vec) :
    ‖iteratedFDeriv ℝ n (dilate3 R φ) x‖ =
      ((R ^ 3)⁻¹ * (R ^ n)⁻¹) * ‖iteratedFDeriv ℝ n φ (R⁻¹ • x)‖ := by
  have hd : ContDiff ℝ n φ := hφ.of_le (by simp)
  have hg : ContDiff ℝ n (fun y => φ (R⁻¹ • y)) := hd.comp (contDiff_id.const_smul _)
  change ‖iteratedFDeriv ℝ n ((R ^ 3)⁻¹ • (fun y => φ (R⁻¹ • y))) x‖ = _
  rw [iteratedFDeriv_const_smul_apply hg.contDiffAt, iteratedFDeriv_comp_const_smul _ hd,
    norm_smul, norm_smul, inv_pow,
    Real.norm_of_nonneg (by positivity : 0 ≤ (R ^ 3)⁻¹),
    Real.norm_of_nonneg (by positivity : 0 ≤ (R ^ n)⁻¹), mul_assoc]

theorem mass_iteratedFDeriv_dilate3 (hR : 0 < R) (hφ : ContDiff ℝ ∞ φ) (n : ℕ) :
    mass (iteratedFDeriv ℝ n (dilate3 R φ)) = (R ^ n)⁻¹ * mass (iteratedFDeriv ℝ n φ) := by
  unfold mass; simp_rw [norm_iteratedFDeriv_dilate3 hR hφ n, mul_assoc, mul_left_comm (R ^ 3)⁻¹]
  rw [integral_const_mul, integral_dilate3 hR (fun y => ‖iteratedFDeriv ℝ n φ y‖)]

/-! The kernel has radius R/16, with closed support strictly contained in B(0, R/8). -/
@[expose] def density (hR : 0 < R) : Vec → ℝ := (Hill.bump (show 0 < R / 16 by positivity)).normed volume
theorem density_smooth (hR : 0 < R) : ContDiff ℝ ∞ (density hR) := (Hill.bump _).contDiff_normed (n := ⊤)
theorem density_nonneg (hR : 0 < R) (x : Vec) : 0 ≤ density hR x := (Hill.bump _).nonneg_normed x
theorem density_unit (hR : 0 < R) : (∫ x, density hR x) = 1 := (Hill.bump _).integral_normed
theorem density_compact (hR : 0 < R) : HasCompactSupport (density hR) := (Hill.bump _).hasCompactSupport_normed
theorem density_radial (hR : 0 < R) (g : Vec ≃ₗᵢ[ℝ] Vec) (x : Vec) : density hR (g x) = density hR x :=
  Hill.bump_normed_isometry _ g x

theorem density_rescale (hR : 0 < R) (x : Vec) :
    density hR x = (R ^ 3)⁻¹ * density zero_lt_one (R⁻¹ • x) := by
  rw [density, density, Hill.normed_dilation, Hill.normed_dilation, smul_smul, ← mul_assoc]
  congr 1; · field_simp
  · congr 2; field_simp

end

/-!
## Bogovskii Shear

Parameterized weighted segment chain-homotopy operator of Section 5, integrated over displacement z
and segment parameter t with endpoints x + tz and x + (t − 1)z. Both the scalar divergence-inverse
(`B u z = u • K z`, `w = 1`) and the vector curl-adjoint (`B u z = crossVec u z`, `w = t`) are
instances of `segFiber` / `segSlab` / `segWeighted`.
-/

section SegmentTemplate

variable {E F : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ρ : Vec → ℝ} {f : Vec → E} {B : E → Vec → F} {w : ℝ → ℝ} {A R t : ℝ}

@[expose] def segFiber (ρ : Vec → ℝ) (f : Vec → E) (B : E → Vec → F) (t : ℝ) (x z : Vec) : F :=
  ρ (x + t • z) • B (f (x + (t - 1) • z)) z
@[expose] def segSlab (ρ : Vec → ℝ) (f : Vec → E) (B : E → Vec → F) (t : ℝ) (x : Vec) : F :=
  ∫ z, segFiber ρ f B t x z
@[expose] def segWeighted (w : ℝ → ℝ) (ρ : Vec → ℝ) (f : Vec → E) (B : E → Vec → F) (x : Vec) : F :=
  ∫ t in (0 : ℝ)..1, w t • segSlab ρ f B t x

theorem ends_sub (x z : Vec) (t : ℝ) : x + t • z - (x + (t - 1) • z) = z := by module
theorem affine_ends (x z : Vec) (t : ℝ) : (1 - t) • (x + t • z) + t • (x + (t - 1) • z) = x := by module

theorem segFiber_ne_zero (hB0 : ∀ z, B 0 z = 0) {x z : Vec} (h : segFiber ρ f B t x z ≠ 0) :
    x + t • z ∈ tsupport ρ ∧ x + (t - 1) • z ∈ tsupport f :=
  ⟨subset_tsupport _ fun he => h (by simp [segFiber, he]),
   subset_tsupport _ fun he => h (by simp [segFiber, he, hB0])⟩

theorem segDisplacement_le (hB0 : ∀ z, B 0 z = 0) (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 R) {x z : Vec} (h : segFiber ρ f B t x z ≠ 0) :
    ‖z‖ ≤ A + R := by
  obtain ⟨h₁, h₂⟩ := segFiber_ne_zero hB0 h
  rw [← ends_sub x z t]
  exact (norm_sub_le _ _).trans (add_le_add (mem_closedBall_zero_iff.mp (hsρ h₁))
    (mem_closedBall_zero_iff.mp (hsf h₂)))

theorem segFiber_eq_zero (hB0 : ∀ z, B 0 z = 0) (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 R) (t : ℝ) (x z : Vec)
    (hz : z ∉ closedBall (0 : Vec) (A + R)) : segFiber ρ f B t x z = 0 :=
  by_contra fun h => hz (mem_closedBall_zero_iff.mpr (segDisplacement_le hB0 hsρ hsf h))

theorem segSlab_eq_setIntegral (hB0 : ∀ z, B 0 z = 0) (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 R) (t : ℝ) (x : Vec) :
    segSlab ρ f B t x = ∫ z in closedBall (0 : Vec) (A + R), segFiber ρ f B t x z :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero (segFiber_eq_zero hB0 hsρ hsf t x)).symm

theorem support_segSlab (hB0 : ∀ z, B 0 z = 0) (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.support (segSlab ρ f B t) ⊆ segJoin (tsupport ρ) (tsupport f) := fun x hx =>
  by_contra fun h => hx (by simp [segSlab, fun z => by_contra fun hn =>
    h ⟨((x + t • z, x + (t - 1) • z), t), ⟨segFiber_ne_zero hB0 hn, ht⟩, affine_ends x z t⟩])

theorem support_segWeighted (hB0 : ∀ z, B 0 z = 0) :
    Function.support (segWeighted w ρ f B) ⊆ segJoin (tsupport ρ) (tsupport f) := fun x hx =>
  by_contra fun h => hx <| by
    rw [segWeighted, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_eq_zero_of_forall_eq_zero fun q hq => ?_
    rw [show segSlab ρ f B q x = 0 from by_contra fun hn =>
      h (support_segSlab hB0 (Ioc_subset_Icc_self hq) hn), smul_zero]

theorem integrable_segFiber (hB0 : ∀ z, B 0 z = 0) (hρ : Continuous ρ) (hf : Continuous f)
    (hB : Continuous B.uncurry) (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 R) (t : ℝ) (x : Vec) : Integrable (segFiber ρ f B t x) :=
  ((hρ.comp (by fun_prop)).smul (hB.comp ((hf.comp (by fun_prop)).prodMk continuous_id)))
    |>.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall 0 (A + R)) (segFiber_eq_zero hB0 hsρ hsf t x))

theorem contDiff_segSlab [NormedSpace ℝ E] (hB0 : ∀ z, B 0 z = 0)
    (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f) (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 R) (hB : ContDiff ℝ ∞ B.uncurry) :
    ContDiff ℝ ∞ (fun q : Vec × ℝ => segSlab ρ f B q.2 q.1) := by
  have hC := isCompact_closedBall (0 : Vec) (A + R)
  rw [show (fun q : Vec × ℝ => segSlab ρ f B q.2 q.1) =
      fun q => ∫ z in closedBall (0 : Vec) (A + R), segFiber ρ f B q.2 q.1 z from
    funext fun q => segSlab_eq_setIntegral hB0 hsρ hsf q.2 q.1]
  exact ContDiff.parametric_integral (μ := volume) hC Subset.rfl hC.measure_lt_top.ne
    ((hρ.comp (by fun_prop)).smul (hB.comp ((hf.comp (by fun_prop)).prodMk contDiff_snd)))

theorem contDiff_segWeighted [NormedSpace ℝ E] (hB0 : ∀ z, B 0 z = 0)
    (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f) (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 R) (hB : ContDiff ℝ ∞ B.uncurry) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (segWeighted w ρ f B) :=
  ((hw.comp contDiff_snd).smul (contDiff_segSlab hB0 hρ hf hsρ hsf hB)).parametric_intervalIntegral

end SegmentTemplate

section ScalarShear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ρ f : Vec → ℝ} {K : Vec → F} {w : ℝ → ℝ} {A B t : ℝ}

@[expose] def fiber (ρ f : Vec → ℝ) (K : Vec → F) (t : ℝ) (x z : Vec) : F :=
  (ρ (x + t • z) * f (x + (t - 1) • z)) • K z
@[expose] def slab (ρ f : Vec → ℝ) (K : Vec → F) (t : ℝ) (x : Vec) : F := ∫ z, fiber ρ f K t x z
/-! Setting K = id and w = 1 gives the divergence inverse, while w = t componentwise yields the transpose of the curl preimage. -/
@[expose] def weighted (w : ℝ → ℝ) (ρ f : Vec → ℝ) (K : Vec → F) (x : Vec) : F :=
  ∫ t in (0 : ℝ)..1, w t • slab ρ f K t x

private theorem fiber_eq_segFiber (ρ f : Vec → ℝ) (K : Vec → F) :
    fiber ρ f K = segFiber ρ f (fun u z => u • K z) := by funext t x z; simp [fiber, segFiber, mul_smul]
private theorem slab_eq_segSlab (ρ f : Vec → ℝ) (K : Vec → F) :
    slab ρ f K = segSlab ρ f (fun u z => u • K z) := by funext t x; simp [slab, segSlab, fiber_eq_segFiber]
private theorem weighted_eq_segWeighted (w : ℝ → ℝ) (ρ f : Vec → ℝ) (K : Vec → F) :
    weighted w ρ f K = segWeighted w ρ f (fun u z => u • K z) := by funext x; simp [weighted, segWeighted, slab_eq_segSlab]

theorem fiber_ne_zero {x z : Vec} (h : fiber ρ f K t x z ≠ 0) :
    x + t • z ∈ tsupport ρ ∧ x + (t - 1) • z ∈ tsupport f :=
  segFiber_ne_zero (B := fun u z => u • K z) (fun _ => zero_smul _ _) (by rwa [← fiber_eq_segFiber])

theorem displacement_le (hρ : tsupport ρ ⊆ closedBall 0 A)
    (hf : tsupport f ⊆ closedBall 0 B) {x z : Vec} (h : fiber ρ f K t x z ≠ 0) : ‖z‖ ≤ A + B :=
  segDisplacement_le (B := fun u z => u • K z) (fun _ => zero_smul _ _) hρ hf (by rwa [← fiber_eq_segFiber])

theorem fiber_eq_zero (hρ : tsupport ρ ⊆ closedBall 0 A) (hf : tsupport f ⊆ closedBall 0 B)
    (K : Vec → F) (t : ℝ) (x z : Vec) (hz : z ∉ closedBall (0 : Vec) (A + B)) :
    fiber ρ f K t x z = 0 := by
  rw [fiber_eq_segFiber]; exact segFiber_eq_zero (B := fun u z => u • K z) (fun _ => zero_smul _ _) hρ hf t x z hz

theorem slab_eq_setIntegral (hρ : tsupport ρ ⊆ closedBall 0 A) (hf : tsupport f ⊆ closedBall 0 B)
    (K : Vec → F) (t : ℝ) (x : Vec) :
    slab ρ f K t x = ∫ z in closedBall (0 : Vec) (A + B), fiber ρ f K t x z := by
  simp only [slab_eq_segSlab, fiber_eq_segFiber]
  exact segSlab_eq_setIntegral (B := fun u z => u • K z) (fun _ => zero_smul _ _) hρ hf t x

theorem support_weighted (w : ℝ → ℝ) (ρ f : Vec → ℝ) (K : Vec → F) :
    Function.support (weighted w ρ f K) ⊆ segJoin (tsupport ρ) (tsupport f) := by
  rw [weighted_eq_segWeighted]
  exact support_segWeighted (B := fun u z => u • K z) (fun _ => zero_smul _ _)

theorem tsupport_weighted (w : ℝ → ℝ) (hρ : HasCompactSupport ρ)
    (hf : HasCompactSupport f) (K : Vec → F) :
    tsupport (weighted w ρ f K) ⊆ segJoin (tsupport ρ) (tsupport f) :=
  closure_minimal (support_weighted w ρ f K) (isCompact_segJoin hρ hf).isClosed

theorem contDiff_slab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (fun q : Vec × ℝ => slab ρ f K q.2 q.1) := by
  simp only [slab_eq_segSlab]
  exact contDiff_segSlab (B := fun u z => u • K z) (fun _ => zero_smul _ _) hρ hf hsρ hsf
    (contDiff_fst.smul (hK.comp contDiff_snd))

theorem contDiff_weighted (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (weighted w ρ f K) := by
  rw [weighted_eq_segWeighted]
  exact contDiff_segWeighted (B := fun u z => u • K z) (fun _ => zero_smul _ _) hρ hf hsρ hsf
    (contDiff_fst.smul (hK.comp contDiff_snd)) hw

end ScalarShear

/-!
## Bogovskii Mass

Segment coordinates are given by two Lebesgue-measure-preserving
translations. The L¹ and pointwise bounds of the operator retain the supremum
and integral of the kernel over the displacement ball, respectively.
-/

section

variable {E F : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ρ : Vec → ℝ} {f : Vec → E} {B : E → Vec → F} {w : ℝ → ℝ} {A R t : ℝ}

@[expose] def endPoints (t : ℝ) : Vec × Vec ≃ᵐ Vec × Vec where
  toFun p := (p.1 + t • p.2, p.1 + (t - 1) • p.2)
  invFun p := ((1 - t) • p.1 + t • p.2, p.1 - p.2)
  left_inv p := Prod.ext (affine_ends _ _ _) (ends_sub _ _ _)
  right_inv p := by ext1 <;> dsimp <;> module
  measurable_toFun := by
    change Measurable (fun p : Vec × Vec => (p.1 + t • p.2, p.1 + (t - 1) • p.2)); fun_prop
  measurable_invFun := by
    change Measurable (fun p : Vec × Vec => ((1 - t) • p.1 + t • p.2, p.1 - p.2)); fun_prop

theorem measurePreserving_endPoints (t : ℝ) :
    MeasurePreserving (endPoints t) (volume.prod volume) (volume.prod volume) := by
  rw [show (endPoints t : Vec × Vec → Vec × Vec) =
      (fun p : Vec × Vec => (p.1 + p.2, p.2)) ∘
      (fun p : Vec × Vec => (p.1, p.2 + (t - 1) • p.1)) ∘ Prod.swap from funext fun p =>
    Prod.ext (by change p.1 + t • p.2 = p.2 + (p.1 + (t - 1) • p.2); module) rfl]
  exact (measurePreserving_add_prod _ _).comp
    ((MeasurePreserving.skew_product (MeasurePreserving.id _) (by fun_prop)
      (Eventually.of_forall fun _ => map_add_right_eq_self _ _)).comp Measure.measurePreserving_swap)

theorem integral_ends (t : ℝ) (g : Vec × Vec → F) (hg : Integrable g (volume.prod volume)) :
    (∫ x, ∫ z, g (x + t • z, x + (t - 1) • z)) = ∫ u, ∫ y, g (u, y) := by
  have h := measurePreserving_endPoints t
  rw [← integral_prod g hg, ← h.integral_comp' g]
  exact (integral_prod _ (h.integrable_comp_of_integrable hg)).symm

theorem integral_norm_time {G : ℝ → Vec → F} {a b : ℝ} {C : Set Vec}
    (hab : a ≤ b) (hG : Continuous G.uncurry) (hC : IsCompact C)
    (hs : ∀ t ∈ Ioc a b, Function.support (G t) ⊆ C) :
    (∫ x, ‖∫ t in a..b, G t x‖) ≤ ∫ t in a..b, ∫ x, ‖G t x‖ := by
  have hi := integrable_Ioc_prod_of_compact (μ := volume) hG hC hs
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    hi.norm.integral_prod_right (ae_of_all _ fun _ => norm_integral_le_integral_norm _)).trans
    (integral_integral_swap (f := fun t x => ‖G t x‖) hi.norm).symm.le

theorem integral_norm_segSlab (hB0 : ∀ z, B 0 z = 0) (hρ : Integrable ρ) (hf : Integrable f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 R)
    {M : ℝ} (hM : 0 ≤ M) (hBM : ∀ u z, ‖z‖ ≤ A + R → ‖B u z‖ ≤ ‖u‖ * M) (t : ℝ) :
    mass (segSlab ρ f B t) ≤ (mass ρ * mass f) * M := by
  let g := fun p : Vec × Vec => (‖ρ p.1‖ * ‖f p.2‖) * M
  have hg : Integrable g (volume.prod volume) := (hρ.norm.mul_prod hf.norm).mul_const M
  have he : (∫ u, ∫ y, g (u, y)) = (mass ρ * mass f) * M := by
    rw [← integral_prod g hg]; unfold g mass
    rw [integral_mul_const, integral_prod_mul (fun u => ‖ρ u‖) (fun y => ‖f y‖)]
  rw [mass, ← he, ← integral_ends t g hg]
  have hp := (measurePreserving_endPoints t).integrable_comp_of_integrable hg
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hp.integral_prod_left ?_
  filter_upwards [hp.prod_right_ae] with x hx
  refine norm_integral_le_of_norm_le hx (ae_of_all _ fun z => ?_)
  change ‖segFiber ρ f B t x z‖ ≤ (‖ρ (x + t • z)‖ * ‖f (x + (t - 1) • z)‖) * M
  by_cases hz : segFiber ρ f B t x z = 0
  · rw [hz, norm_zero]; positivity
  · rw [segFiber, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hBM _ z (segDisplacement_le hB0 hsρ hsf hz)) (norm_nonneg _)

theorem norm_segSlab (hB0 : ∀ z, B 0 z = 0) (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 R) {U V : ℝ} (hρ : ∀ x, ‖ρ x‖ ≤ U) (hf : ∀ x, ‖f x‖ ≤ V)
    {φ : Vec → ℝ} (hφ : Continuous φ) (hφ0 : ∀ z, 0 ≤ φ z)
    (hBφ : ∀ u z, ‖B u z‖ ≤ ‖u‖ * φ z) (t : ℝ) (x : Vec) :
    ‖segSlab ρ f B t x‖ ≤ (U * V) * ∫ z in closedBall (0 : Vec) (A + R), φ z := by
  rw [segSlab_eq_setIntegral hB0 hsρ hsf, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((hφ.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).const_mul _)
    (ae_of_all _ fun z => ?_)
  have hU := (norm_nonneg _).trans (hρ 0); have hφz := hφ0 z
  calc ‖segFiber ρ f B t x z‖ = ‖ρ (x + t • z)‖ * ‖B (f (x + (t - 1) • z)) z‖ := norm_smul _ _
    _ ≤ U * (‖f (x + (t - 1) • z)‖ * φ z) := mul_le_mul (hρ _) (hBφ _ _) (norm_nonneg _) hU
    _ ≤ U * (V * φ z) := by gcongr; exact hf _
    _ = (U * V) * φ z := by ring

theorem integral_norm_segWeighted [NormedSpace ℝ E] (hB0 : ∀ z, B 0 z = 0)
    (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f) (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 R) (hB : ContDiff ℝ ∞ B.uncurry) (hw : Continuous w)
    {M : ℝ} (hM : 0 ≤ M) (hBM : ∀ u z, ‖z‖ ≤ A + R → ‖B u z‖ ≤ ‖u‖ * M) :
    mass (segWeighted w ρ f B) ≤ (∫ t in (0 : ℝ)..1, ‖w t‖) * ((mass ρ * mass f) * M) := by
  have hc : Continuous (Function.uncurry fun (t : ℝ) (x : Vec) => w t • segSlab ρ f B t x) :=
    (hw.comp continuous_fst).smul
      ((contDiff_segSlab hB0 hρ hf hsρ hsf hB).continuous.comp continuous_swap)
  refine (integral_norm_time zero_le_one hc
    (isCompact_segJoin (hasCompactSupport_of_tsupport_subset_closedBall hsρ)
      (hasCompactSupport_of_tsupport_subset_closedBall hsf))
    fun t ht x hx => support_segSlab hB0 (Ioc_subset_Icc_self ht)
      fun he => hx (by simp only [he, smul_zero])).trans ?_
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => norm_nonneg _)
    ((hw.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_const _) (ae_of_all _ fun t => ?_)
  simp only [norm_smul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_norm_segSlab hB0 (integrable_supported hρ.continuous hsρ)
      (integrable_supported hf.continuous hsf) hsρ hsf hM hBM t) (norm_nonneg _)

theorem norm_segWeighted (hB0 : ∀ z, B 0 z = 0) (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 R) {U V : ℝ} (hρ : ∀ x, ‖ρ x‖ ≤ U) (hf : ∀ x, ‖f x‖ ≤ V)
    {φ : Vec → ℝ} (hφ : Continuous φ) (hφ0 : ∀ z, 0 ≤ φ z)
    (hBφ : ∀ u z, ‖B u z‖ ≤ ‖u‖ * φ z) (hw : Continuous w) (x : Vec) :
    ‖segWeighted w ρ f B x‖ ≤
      (∫ t in (0 : ℝ)..1, ‖w t‖) * ((U * V) * ∫ z in closedBall (0 : Vec) (A + R), φ z) := by
  rw [segWeighted, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((hw.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_const _) (ae_of_all _ fun t => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_segSlab hB0 hsρ hsf hρ hf hφ hφ0 hBφ t x) (norm_nonneg _)

private theorem integral_norm_slab {f : Vec → ℝ} {K : Vec → F}
    (hρ : Integrable ρ) (hf : Integrable f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 R)
    {M : ℝ} (hM : 0 ≤ M) (hK : ∀ z, ‖z‖ ≤ A + R → ‖K z‖ ≤ M) (t : ℝ) :
    (∫ x, ‖slab ρ f K t x‖) ≤ ((∫ u, ‖ρ u‖) * ∫ y, ‖f y‖) * M := by
  rw [slab_eq_segSlab]
  exact integral_norm_segSlab (B := fun u z => u • K z) (fun _ => zero_smul _ _) hρ hf hsρ hsf hM
    (fun u z hz => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hK z hz) (norm_nonneg _)) t

theorem integral_norm_weighted_id {f : Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 R)
    (hAR : 0 ≤ A + R) (hw : Continuous w) :
    (∫ x, ‖weighted w ρ f id x‖) ≤ (∫ t in (0 : ℝ)..1, ‖w t‖) *
      (((∫ u, ‖ρ u‖) * ∫ y, ‖f y‖) * (A + R)) := by
  rw [weighted_eq_segWeighted]
  exact integral_norm_segWeighted (B := fun (u : ℝ) (z : Vec) => u • z) (fun _ => zero_smul _ _)
    hρ hf hsρ hsf (by change ContDiff ℝ ∞ (fun p : ℝ × Vec => p.1 • p.2); fun_prop) hw hAR
    (fun u z hz => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left hz (norm_nonneg _))

theorem integral_weight_one : (∫ _ in (0 : ℝ)..1, ‖(1 : ℝ)‖) = 1 := by simp

theorem integral_weight_id : (∫ t in (0 : ℝ)..1, ‖id t‖) = 1 / 2 := by
  rw [show (∫ t in (0 : ℝ)..1, ‖id t‖) = ∫ t in (0 : ℝ)..1, t from
    intervalIntegral.integral_congr (by rw [uIcc_of_le zero_le_one]; exact fun _ ht => Real.norm_of_nonneg ht.1),
    integral_id]; norm_num

end

/-!
## Bogovskii Scale

Exact moments of the displacement ball and endpoint estimates for the three-dimensionally normalized density.
-/

section

variable {R A B U V : ℝ} {ρ f : Vec → ℝ} {w : ℝ → ℝ}

/-! First moment of the three-dimensional displacement ball. -/
theorem integral_displacement (hR : 0 ≤ R) :
    (∫ z in closedBall (0 : Vec) R, ‖z‖) = π * R ^ 4 := by
  let g := (Iic R).indicator (fun r => r)
  have he : (closedBall (0 : Vec) R).indicator (fun x => ‖x‖) = fun x => g ‖x‖ := by
    funext x; simp only [g, indicator, mem_closedBall, dist_zero_right, mem_Iic]
  have h : (∫ r in Ioi (0 : ℝ), r ^ 2 * g r) = ∫ r in (0 : ℝ)..R, r ^ 3 := by
    rw [intervalIntegral.integral_of_le hR, ← Ioi_inter_Iic,
      ← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    by_cases hr : r ∈ Iic R
    · simp only [g, indicator_of_mem hr]; ring
    · simp only [g, indicator_of_notMem hr, mul_zero]
  rw [← integral_indicator measurableSet_closedBall, he, Hill.radial_integral g, h, integral_pow]
  norm_num; ring

theorem norm_weighted_id (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 B) (hAB : 0 ≤ A + B)
    (hρ : ∀ x, ‖ρ x‖ ≤ U) (hf : ∀ x, ‖f x‖ ≤ V) (hw : Continuous w) (x : Vec) :
    ‖weighted w ρ f id x‖ ≤ (∫ t in (0 : ℝ)..1, ‖w t‖) * ((U * V) * (π * (A + B) ^ 4)) := by
  rw [weighted_eq_segWeighted, ← integral_displacement hAB]
  exact norm_segWeighted (B := fun (u : ℝ) (z : Vec) => u • z)
    (fun _ => zero_smul _ _) hsρ hsf hρ hf continuous_norm
    (fun _ => norm_nonneg _) (fun u z => (norm_smul u z).le) hw x

theorem density_tsupport (hR : 0 < R) : tsupport (density hR) = closedBall 0 (R / 16) := by
  rw [density, tsupport, Hill.Kernel.support_normed_eq, closure_ball _ (ne_of_gt (Hill.bump _).rOut_pos)]; rfl

theorem integral_norm_density (hR : 0 < R) : (∫ x, ‖density hR x‖) = 1 := by
  simp_rw [Real.norm_of_nonneg (density_nonneg hR _)]; exact density_unit hR

end

/-!
## Bogovskii Derivative

For fixed t, x-derivatives fall solely on the two endpoint functions, avoiding differentiation of any singular kernel.
-/

section

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ρ f : Vec → ℝ} {K : Vec → F} {w : ℝ → ℝ} {A B : ℝ}

@[expose] def dir (v : Vec) (g : Vec → F) (x : Vec) := fderiv ℝ g x v

theorem contDiff_dir (v : Vec) {g : Vec → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (dir v g) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

theorem tsupport_dir (v : Vec) (g : Vec → F) :
    tsupport (dir v g) ⊆ tsupport g := tsupport_fderiv_apply_subset ℝ v

theorem integrable_fiber (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (t : ℝ) (x : Vec) : Integrable (fiber ρ f K t x) := by
  rw [fiber_eq_segFiber]
  exact integrable_segFiber (B := fun u z => u • K z) (fun _ => zero_smul _ _)
    hρ.continuous hf.continuous (continuous_fst.smul (hK.continuous.comp continuous_snd))
    hsρ hsf t x

variable [CompleteSpace F] [CompleteSpace G]

private theorem fderiv_slab_map (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (L : (Vec →L[ℝ] F) →L[ℝ] G) (t : ℝ) (x : Vec) :
    L (fderiv ℝ (slab ρ f K t) x) =
      ∫ z in closedBall 0 (A + B), L (fderiv ℝ (fun y => fiber ρ f K t y z) x) := by
  rw [show slab ρ f K t = _ from funext (slab_eq_setIntegral hsρ hsf K t)]
  exact fderiv_compact_integral_map (H := fun q : Vec × Vec => fiber ρ f K t q.1 q.2)
    (isCompact_closedBall _ _) (by unfold fiber; fun_prop) L x

private theorem fderiv_weighted_map (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) (L : (Vec →L[ℝ] F) →L[ℝ] G) (x : Vec) :
    L (fderiv ℝ (weighted w ρ f K) x) = ∫ t in (0 : ℝ)..1, w t • L (fderiv ℝ (slab ρ f K t) x) := by
  have hs := contDiff_slab hρ hf hsρ hsf hK
  change L (fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, w t • slab ρ f K t y) x) = _
  rw [fderiv_unit_interval_map (H := fun q : Vec × ℝ => w q.2 • slab ρ f K q.2 q.1)
    ((hw.comp contDiff_snd).smul hs) L x]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have ht : ContDiff ℝ ∞ (slab ρ f K t) := hs.comp (contDiff_id.prodMk contDiff_const)
  change L (fderiv ℝ (w t • slab ρ f K t) x) = _
  rw [((ht.differentiable (by simp) x).hasFDerivAt.const_smul (w t)).fderiv, map_smul]

omit [CompleteSpace F] in
private theorem dir_fiber (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f) (K : Vec → F)
    (v : Vec) (t : ℝ) (x z : Vec) :
    dir v (fun y => fiber ρ f K t y z) x = fiber ρ (dir v f) K t x z + fiber (dir v ρ) f K t x z := by
  have h₁ : DifferentiableAt ℝ (fun y => ρ (y + t • z)) x := (hρ.differentiable (by simp) _).comp x (by fun_prop)
  have h₂ : DifferentiableAt ℝ (fun y => f (y + (t - 1) • z)) x := (hf.differentiable (by simp) _).comp x (by fun_prop)
  unfold dir fiber
  rw [fderiv_smul_const (h₁.fun_mul h₂), fderiv_fun_mul h₁ h₂, fderiv_comp_add_right, fderiv_comp_add_right,
    ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    add_smul, mul_comm (f _)]

theorem dir_slab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (v : Vec) (t : ℝ) (x : Vec) :
    dir v (slab ρ f K t) x = slab ρ (dir v f) K t x + slab (dir v ρ) f K t x := by
  change (ContinuousLinearMap.apply ℝ F v) (fderiv ℝ (slab ρ f K t) x) = _
  rw [fderiv_slab_map hρ hf hsρ hsf hK, slab_eq_setIntegral hsρ ((tsupport_dir v f).trans hsf),
    slab_eq_setIntegral ((tsupport_dir v ρ).trans hsρ) hsf]
  simp_rw [show ∀ z, (ContinuousLinearMap.apply ℝ F v) (fderiv ℝ (fun y => fiber ρ f K t y z) x) =
    fiber ρ (dir v f) K t x z + fiber (dir v ρ) f K t x z from dir_fiber hρ hf K v t x]
  exact integral_add
    (integrable_fiber hρ (contDiff_dir v hf) hsρ ((tsupport_dir v f).trans hsf) hK t x).integrableOn
    (integrable_fiber (contDiff_dir v hρ) hf ((tsupport_dir v ρ).trans hsρ) hsf hK t x).integrableOn

omit [CompleteSpace F] in
theorem continuous_slab_time (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (x : Vec) : Continuous (fun t => slab ρ f K t x) :=
  (contDiff_slab hρ hf hsρ hsf hK).continuous.comp (continuous_const.prodMk continuous_id)

theorem dir_weighted (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) (v x : Vec) :
    dir v (weighted w ρ f K) x = weighted w ρ (dir v f) K x + weighted w (dir v ρ) f K x := by
  change (ContinuousLinearMap.apply ℝ F v) (fderiv ℝ (weighted w ρ f K) x) = _
  rw [fderiv_weighted_map hρ hf hsρ hsf hK hw]
  simp_rw [show ∀ t, (ContinuousLinearMap.apply ℝ F v) (fderiv ℝ (slab ρ f K t) x) =
    slab ρ (dir v f) K t x + slab (dir v ρ) f K t x from fun t => dir_slab hρ hf hsρ hsf hK v t x, smul_add]
  exact intervalIntegral.integral_add
    ((hw.continuous.smul (continuous_slab_time hρ (contDiff_dir v hf) hsρ ((tsupport_dir v f).trans hsf) hK x)).intervalIntegrable _ _)
    ((hw.continuous.smul (continuous_slab_time (contDiff_dir v hρ) hf ((tsupport_dir v ρ).trans hsρ) hsf hK x)).intervalIntegrable _ _)

end

/-!
## Bogovskii Divergence

For fixed displacement, the divergence is the t-derivative of the product of endpoint densities, yielding two mass terms at the two endpoints.
-/

section

variable {ρ f : Vec → ℝ} {A B R : ℝ}

private def flux (ρ f : Vec → ℝ) (x : Vec) (t : ℝ) (z : Vec) :=
  ρ (x + t • z) * dir z f (x + (t - 1) • z) + f (x + (t - 1) • z) * dir z ρ (x + t • z)

private theorem hasDerivAt_flux (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f) (x z : Vec) (t : ℝ) :
    HasDerivAt (fun s => ρ (x + s • z) * f (x + (s - 1) • z)) (flux ρ f x t z) t := by
  refine (((hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id' t).smul_const z).const_add x)).mul
    ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (((hasDerivAt_id' t).sub_const 1).smul_const z).const_add x))).congr_deriv ?_
  simp only [flux, dir, Function.comp_apply]; ring

private theorem trace_fiber (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f) (x z : Vec) (t : ℝ) :
    traceCLM ℝ Vec (fderiv ℝ (fun y => fiber ρ f id t y z) x) = flux ρ f x t z := by
  have h₁ : DifferentiableAt ℝ (fun y => ρ (y + t • z)) x := (hρ.differentiable (by simp) _).comp x (by fun_prop)
  have h₂ : DifferentiableAt ℝ (fun y => f (y + (t - 1) • z)) x := (hf.differentiable (by simp) _).comp x (by fun_prop)
  have he (L : Vec →L[ℝ] ℝ) : traceCLM ℝ Vec (L.smulRight z) = L z := LinearMap.trace_smulRight L.toLinearMap z
  unfold fiber
  rw [id_eq, fderiv_smul_const (h₁.fun_mul h₂), he, fderiv_fun_mul h₁ h₂, fderiv_comp_add_right,
    fderiv_comp_add_right, add_apply, smul_apply, smul_apply]
  rfl

theorem div_weighted_one (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) (x : Vec) :
    LinearMap.trace ℝ Vec (fderiv ℝ (weighted (fun _ => 1) ρ f id) x).toLinearMap =
      (∫ z, ρ z) * f x - ρ x * ∫ z, f z := by
  let C := closedBall (0 : Vec) (A + B)
  have hC : IsCompact C := isCompact_closedBall _ _
  have hc : Continuous (flux ρ f x).uncurry := by
    have := hρ.continuous_fderiv (by simp); have := hf.continuous_fderiv (by simp)
    have := hρ.continuous; have := hf.continuous
    unfold Function.uncurry flux dir; fun_prop
  have hI : Integrable (flux ρ f x).uncurry ((volume.restrict (uIoc (0 : ℝ) 1)).prod (volume.restrict C)) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod hC)).mono_set (prod_mono_left uIoc_subset_uIcc)
  have hut (z : Vec) : (∫ t in (0 : ℝ)..1, flux ρ f x t z) =
      ρ (x + (1 : ℝ) • z) * f (x + ((1 : ℝ) - 1) • z) - ρ (x + (0 : ℝ) • z) * f (x + ((0 : ℝ) - 1) • z) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_flux hρ hf x z t)
      ((hc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  have hEnd (t : ℝ) : IntegrableOn (fun z => ρ (x + t • z) * f (x + (t - 1) • z)) C := by
    have := hρ.continuous; have := hf.continuous
    exact ContinuousOn.integrableOn_compact hC (by fun_prop)
  have hInt (t : ℝ) : (∫ z in C, ρ (x + t • z) * f (x + (t - 1) • z)) =
      ∫ z, ρ (x + t • z) * f (x + (t - 1) • z) := by
    simpa only [slab, fiber, smul_eq_mul, mul_one] using (slab_eq_setIntegral hsρ hsf (fun _ => (1 : ℝ)) t x).symm
  rw [← traceCLM_apply, fderiv_weighted_map hρ hf hsρ hsf contDiff_id contDiff_const]
  simp_rw [one_smul, fderiv_slab_map hρ hf hsρ hsf contDiff_id, trace_fiber hρ hf]
  rw [intervalIntegral_integral_swap hI]
  simp_rw [hut]
  rw [integral_sub (hEnd 1) (hEnd 0), hInt 1, hInt 0]
  simp only [sub_self, zero_sub, one_smul, zero_smul, neg_smul, add_zero, ← sub_eq_add_neg]
  rw [integral_mul_const, integral_const_mul, integral_add_left_eq_self, integral_sub_left_eq_self]

end

/-!
## Bogovskii Parts

Integrates by parts solely in the displacement variable z for an arbitrary smooth kernel K,
retaining both factors t and 1 − t. Both the identity kernel and constant kernels follow directly.
-/

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ρ f : Vec → ℝ} {K : Vec → F} {A B t : ℝ}

theorem dir_shift (hf : ContDiff ℝ ∞ f) (v x z : Vec) (t : ℝ) :
    dir v (fun y => f (x + t • y)) z = t * dir v f (x + t • z) := by
  have ha : HasFDerivAt (fun y => x + t • y) (t • ContinuousLinearMap.id ℝ Vec) z :=
    ((hasFDerivAt_id z).const_smul t).const_add x
  unfold dir; change fderiv ℝ (f ∘ fun y => x + t • y) z v = _
  rw [((hf.differentiable (by simp) _).hasFDerivAt.comp z ha).fderiv]; simp [smul_eq_mul]

/-- General displacement integration by parts for an arbitrary smooth kernel `K`. -/
theorem slab_parts_general (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (v : Vec) (t : ℝ) (x : Vec) :
    (1 - t) • slab ρ (dir v f) K t x = slab ρ f (dir v K) t x + t • slab (dir v ρ) f K t x := by
  let a := fun z : Vec => f (x + (t - 1) • z)
  let b := fun z : Vec => ρ (x + t • z) • K z
  have ha : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have hb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have ha' : (fun z => fderiv ℝ a z v • b z) = fun z => (t - 1) • fiber ρ (dir v f) K t x z :=
    funext fun z => by
      change dir v a z • b z = _; unfold a b; rw [dir_shift hf]; simp only [fiber, smul_smul]; ring_nf
  have hb' : (fun z => a z • fderiv ℝ b z v) =
      fun z => fiber ρ f (dir v K) t x z + t • fiber (dir v ρ) f K t x z := funext fun z => by
    have hρz : DifferentiableAt ℝ (fun y => ρ (x + t • y)) z :=
      (hρ.differentiable (by simp) _).comp z (by fun_prop)
    have hdb : dir v b z = ρ (x + t • z) • dir v K z + (t * dir v ρ (x + t • z)) • K z := by
      rw [← dir_shift hρ]; unfold dir b; change fderiv ℝ ((fun y => ρ (x + t • y)) • K) z v = _
      rw [(hρz.hasFDerivAt.smul (hK.differentiable (by simp) z).hasFDerivAt).fderiv]; simp
    change a z • dir v b z = _; rw [hdb]; unfold a; simp only [fiber, smul_add, smul_smul]; ring_nf
  have h₁ := integrable_fiber hρ (contDiff_dir v hf) hsρ ((tsupport_dir v f).trans hsf) hK t x
  have h₂ := integrable_fiber hρ hf hsρ hsf (contDiff_dir v hK) t x
  have h₃ := integrable_fiber (contDiff_dir v hρ) hf ((tsupport_dir v ρ).trans hsρ) hsf hK t x
  have hp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (f := a) (g := b) (v := v) (μ := volume)
    (by rw [ha']; exact h₁.smul (t - 1)) (by rw [hb']; exact h₂.add (h₃.smul t))
    (by rw [show (fun z => a z • b z) = fiber ρ f K t x from funext fun z => by simp only [a, b, fiber, smul_smul, mul_comm]]
        exact integrable_fiber hρ hf hsρ hsf hK t x)
    (fun z _ => ha.differentiable (by simp) z) (fun z _ => hb.differentiable (by simp) z)
  rw [ha', hb', integral_add h₂ (show Integrable (fun z => t • fiber (dir v ρ) f K t x z) from h₃.smul t),
    integral_smul, integral_smul, ← neg_smul, neg_sub] at hp
  exact hp.symm

/-- Moving a spatial derivative off the input onto the density and kernel with factor `1 - t`. -/
theorem dir_slab_scaled [CompleteSpace F] (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (v : Vec) (t : ℝ) (x : Vec) :
    (1 - t) • dir v (slab ρ f K t) x = slab ρ f (dir v K) t x + slab (dir v ρ) f K t x := by
  rw [dir_slab hρ hf hsρ hsf hK, smul_add, slab_parts_general hρ hf hsρ hsf hK]; module

theorem slab_parts (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) (v : Vec) (t : ℝ) (x : Vec) :
    (1 - t) • slab ρ (dir v f) id t x = slab ρ f (fun _ => v) t x + t • slab (dir v ρ) f id t x := by
  simpa only [show dir v (id : Vec → Vec) = fun _ => v from funext fun _ => by simp [dir]] using
    slab_parts_general hρ hf hsρ hsf contDiff_id v t x

private theorem mass_slab_far (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A + B) (v : Vec) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * mass (slab ρ (dir v f) id t) ≤ (mass ρ * ‖v‖ + t * (A + B) * mass (dir v ρ)) * mass f := by
  have hvs := (tsupport_dir v ρ).trans hsρ
  have his {ρ' : Vec → ℝ} {K' : Vec → Vec} (hρ' : ContDiff ℝ ∞ ρ') (hA' : tsupport ρ' ⊆ closedBall 0 A)
      (hK' : ContDiff ℝ ∞ K') : Integrable (slab ρ' f K' t) :=
    integrable_segJoin ((contDiff_slab hρ' hf hA' hsf hK').continuous.comp (continuous_id.prodMk continuous_const))
      hA' hsf (by rw [slab_eq_segSlab]; exact support_segSlab (B := fun u z => u • K' z) (fun _ => zero_smul _ _) ht)
  have h := mass_add_le (his (K' := fun _ => v) hρ hsρ contDiff_const)
    ((his (contDiff_dir v hρ) hvs contDiff_id).smul t)
  rw [← show (1 - t) • slab ρ (dir v f) id t = slab ρ f (fun _ => v) t + t • slab (dir v ρ) f id t from
    funext (slab_parts hρ hf hsρ hsf v t), mass_smul, mass_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1] at h
  have hu := integral_norm_slab (integrable_supported hρ.continuous hsρ)
    (integrable_supported hf.continuous hsf) hsρ hsf (norm_nonneg v) (fun _ _ => le_rfl) t
  have hv := integral_norm_slab (integrable_supported (contDiff_dir v hρ).continuous hvs)
    (integrable_supported hf.continuous hsf) hvs hsf hAB (fun _ hz => hz) t
  exact (h.trans (add_le_add hu (mul_le_mul_of_nonneg_left hv ht.1))).trans_eq (by unfold mass; ring)

end

/-!
## Bogovskii Directions

Ordered directional derivatives and scaling of the normalized density, taking the exact derivative mass at unit scale as the constant.
-/

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Vec → F} {R : ℝ}

@[expose] def dirs : List Vec → (Vec → F) → Vec → F
  | [] => id
  | v :: l => fun f => dir v (dirs l f)

theorem dirs_nil (g : Vec → F) : dirs [] g = g := rfl
theorem dirs_cons (v : Vec) (l : List Vec) (g : Vec → F) : dirs (v :: l) g = dir v (dirs l g) := rfl

theorem contDiff_dirs (hg : ContDiff ℝ ∞ g) (l : List Vec) : ContDiff ℝ ∞ (dirs l g) := by
  induction l with | nil => exact hg | cons v _ ih => exact contDiff_dir v ih

theorem tsupport_dirs (g : Vec → F) (l : List Vec) : tsupport (dirs l g) ⊆ tsupport g := by
  induction l with | nil => exact Subset.rfl | cons v _ ih => exact (tsupport_dir v _).trans ih

theorem norm_iterated_dirs (hg : ContDiff ℝ ∞ g) (l : List Vec) (n : ℕ) (x : Vec) :
    ‖iteratedFDeriv ℝ n (dirs l g) x‖ ≤ (l.map norm).prod * ‖iteratedFDeriv ℝ (n + l.length) g x‖ := by
  induction l generalizing n with
  | nil => simp [dirs]
  | cons v l ih =>
    have hd : ContDiff ℝ ∞ (fderiv ℝ (dirs l g)) := (contDiff_dirs hg l).fderiv_right (by simp)
    have h := norm_iteratedFDeriv_clm_apply_const (c := v) (n := n) (x := x) hd.contDiffAt (by simp)
    rw [norm_iteratedFDeriv_fderiv] at h
    refine (h.trans (mul_le_mul_of_nonneg_left (ih (n + 1)) (norm_nonneg _))).trans_eq ?_
    simp only [List.map_cons, List.prod_cons, List.length_cons, mul_assoc]
    rw [show n + 1 + l.length = n + (l.length + 1) by omega]

theorem norm_dirs (hg : ContDiff ℝ ∞ g) (l : List Vec) (x : Vec) :
    ‖dirs l g x‖ ≤ (l.map norm).prod * ‖iteratedFDeriv ℝ l.length g x‖ := by
  have h := norm_iterated_dirs hg l 0 x; rwa [norm_iteratedFDeriv_zero, Nat.zero_add] at h

theorem norm_dirs_unit (hg : ContDiff ℝ ∞ g) {l : List Vec} (hl : ∀ v ∈ l, ‖v‖ ≤ 1) (x : Vec) :
    ‖dirs l g x‖ ≤ ‖iteratedFDeriv ℝ l.length g x‖ := by
  have hm : (l.map norm).prod ≤ 1 := by
    induction l with
    | nil => exact le_rfl
    | cons v l ih =>
      rw [List.map_cons, List.prod_cons]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (ih fun z hz => hl z (List.mem_cons_of_mem _ hz))).trans (hl _ List.mem_cons_self)
  exact (norm_dirs hg l x).trans (mul_le_of_le_one_left (norm_nonneg _) hm)

@[expose] def densityMass (n : ℕ) : ℝ := mass (iteratedFDeriv ℝ n (density zero_lt_one))
theorem densityMass_nonneg (n : ℕ) : 0 ≤ densityMass n := mass_nonneg _

theorem norm_density_deriv (hR : 0 < R) (n : ℕ) (x : Vec) :
    ‖iteratedFDeriv ℝ n (density hR) x‖ =
      ((R ^ 3)⁻¹ * (R ^ n)⁻¹) * ‖iteratedFDeriv ℝ n (density zero_lt_one) (R⁻¹ • x)‖ := by
  rw [show density hR = dilate3 R (density zero_lt_one) from funext (density_rescale hR)]
  exact norm_iteratedFDeriv_dilate3 hR (density_smooth zero_lt_one) n x

theorem mass_density_dirs (hR : 0 < R) {l : List Vec} (hl : ∀ v ∈ l, ‖v‖ ≤ 1) :
    mass (dirs l (density hR)) ≤ (R ^ l.length)⁻¹ * densityMass l.length := by
  have hmass : mass (iteratedFDeriv ℝ l.length (density hR)) = (R ^ l.length)⁻¹ * densityMass l.length := by
    rw [show density hR = dilate3 R (density zero_lt_one) from funext (density_rescale hR)]
    exact mass_iteratedFDeriv_dilate3 hR (density_smooth zero_lt_one) l.length
  rw [← hmass]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_supported ((density_smooth hR).continuous_iteratedFDeriv (by simp))
      ((tsupport_iteratedFDeriv_subset _).trans (density_tsupport hR).subset)).norm
    (ae_of_all _ (norm_dirs_unit (density_smooth _) hl))

theorem mass_density_dir (hR : 0 < R) {v : Vec} (hv : ‖v‖ ≤ 1) :
    mass (dir v (density hR)) ≤ R⁻¹ * densityMass 1 := by
  simpa only [dirs_cons, dirs_nil, List.length_cons, List.length_nil, Nat.zero_add, pow_one] using
    mass_density_dirs (l := [v]) hR (by simpa only [List.mem_singleton, forall_eq] using hv)

theorem mass_density_dir_dir (hR : 0 < R) {v u : Vec} (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    mass (dir u (dir v (density hR))) ≤ (R ^ 2)⁻¹ * densityMass 2 :=
  mass_density_dirs (l := [u, v]) hR (by simp [hu, hv])

@[expose] def densityTop (n : ℕ) : ℝ := sSup (Set.range (fun y => ‖iteratedFDeriv ℝ n (density zero_lt_one) y‖))

theorem le_densityTop (n : ℕ) (x : Vec) : ‖iteratedFDeriv ℝ n (density zero_lt_one) x‖ ≤ densityTop n :=
  le_csSup (((HasCompactSupport.of_support_subset_isCompact (density_compact zero_lt_one).isCompact
    ((subset_tsupport _).trans (tsupport_iteratedFDeriv_subset n))).comp_left norm_zero).isCompact_range
      ((density_smooth zero_lt_one).continuous_iteratedFDeriv (by simp)).norm).bddAbove ⟨x, rfl⟩

theorem densityTop_nonneg (n : ℕ) : 0 ≤ densityTop n := (norm_nonneg _).trans (le_densityTop n 0)

theorem norm_density_dirs (hR : 0 < R) {l : List Vec} (hl : ∀ v ∈ l, ‖v‖ ≤ 1) (x : Vec) :
    ‖dirs l (density hR) x‖ ≤ ((R ^ 3)⁻¹ * (R ^ l.length)⁻¹) * densityTop l.length := by
  refine (norm_dirs_unit (density_smooth hR) hl x).trans ?_
  rw [norm_density_deriv]
  exact mul_le_mul_of_nonneg_left (le_densityTop _ _) (by positivity)

end

/-!
## Bogovskii Log

Split estimate in the time parameter; the far-range integral of t/(1 − t) retains the exact factor log(1/δ) − 1 + δ.
-/

section

variable {δ J H N : ℝ} {ρ f : Vec → ℝ} {A B : ℝ} {w : ℝ → ℝ}

/-! The splitting parameter δ may be chosen independently; J corresponds to derivatives of the displacement factor and H to derivatives of the density. -/
private theorem split_log_bound {g : ℝ → ℝ} (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hg : IntervalIntegrable g volume 0 1) (hfar : ∀ t ∈ Icc 0 (1 - δ), (1 - t) * g t ≤ J + t * H)
    (hnear : ∀ t ∈ Icc (1 - δ) 1, g t ≤ N) :
    (∫ t in (0 : ℝ)..1, g t) ≤ Real.log (1 / δ) * J + (Real.log (1 / δ) - 1 + δ) * H + δ * N := by
  have hlo := sub_nonneg.mpr h₁; have hhi := sub_le_self (1 : ℝ) hδ.le
  have ha := hg.mono_set (by rw [uIcc_of_le hlo, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hhi)
  have hb := hg.mono_set (by rw [uIcc_of_le hhi, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hlo le_rfl)
  have hi : IntervalIntegrable (fun t : ℝ => (1 - t)⁻¹) volume 0 (1 - δ) :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hlo]; exact (continuousOn_const.sub continuousOn_id).inv₀ fun t ht => (by linarith [ht.2] : 0 < 1 - t).ne')
  have hA := intervalIntegral.integral_mono_on hlo ha ((hi.mul_const (J + H)).sub (intervalIntegrable_const (c := H)))
    fun t ht => by rw [le_sub_iff_add_le, le_inv_mul_iff₀ (by linarith [ht.2] : 0 < 1 - t)]; linarith [hfar t ht]
  have he : (∫ t in (0 : ℝ)..1 - δ, (1 - t)⁻¹) = Real.log (1 / δ) := by
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t⁻¹) 1, sub_sub_cancel, sub_zero,
      integral_inv_of_pos hδ zero_lt_one]
  rw [← intervalIntegral.integral_add_adjacent_intervals ha hb]
  refine (add_le_add hA (intervalIntegral.integral_mono_on hhi hb intervalIntegrable_const hnear)).trans_eq ?_
  rw [intervalIntegral.integral_sub (hi.mul_const _) intervalIntegrable_const,
    intervalIntegral.integral_mul_const, he, intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]; ring

/-- Logarithmic estimate for a single input derivative, shared by both weights 1 and t while retaining arbitrary directional norms. -/
theorem mass_weighted_dir_input (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A + B) (hw : Continuous w) (hw₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (v : Vec) :
    mass (weighted w ρ (dir v f) id) ≤
      Real.log (1 / δ) * (mass ρ * ‖v‖ * mass f) +
      (Real.log (1 / δ) - 1 + δ) * ((A + B) * mass (dir v ρ) * mass f) +
      δ * (mass ρ * mass (dir v f) * (A + B)) := by
  let G := fun t => w t • slab ρ (dir v f) id t
  have hs := (tsupport_dir v f).trans hsf
  have hc : Continuous G.uncurry := (hw.comp continuous_fst).smul
    ((contDiff_slab hρ (contDiff_dir v hf) hsρ hs contDiff_id).continuous.comp continuous_swap)
  have hC := isCompact_segJoin (hasCompactSupport_of_tsupport_subset_closedBall hsρ)
    (hasCompactSupport_of_tsupport_subset_closedBall hs)
  have hS (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : Function.support (G t) ⊆ segJoin (tsupport ρ) (tsupport (dir v f)) :=
    fun x hx => support_segSlab (B := fun (u : ℝ) (z : Vec) => u • id z) (fun _ => zero_smul _ _)
      (Ioc_subset_Icc_self ht) fun he => hx (by simp only [G, Pi.smul_apply, slab_eq_segSlab, he, smul_zero])
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : mass (G t) ≤ mass (slab ρ (dir v f) id t) := by
    rw [show G t = w t • slab ρ (dir v f) id t from rfl, mass_smul]
    exact mul_le_of_le_one_left (mass_nonneg _) (hw₁ _ ht)
  refine (integral_norm_time zero_le_one hc hC hS).trans (split_log_bound hδ h₁
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (integrable_Ioc_prod_of_compact (μ := volume) hc hC hS).norm.integral_prod_left) ?_ ?_)
  · intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (sub_le_self _ hδ.le)⟩
    exact (mul_le_mul_of_nonneg_left (hbound _ ht') (sub_nonneg.mpr ht'.2)).trans
      ((mass_slab_far hρ hf hsρ hsf hAB v ht').trans_eq (by ring))
  · intro t ht
    exact (hbound _ ⟨(sub_nonneg.mpr h₁).trans ht.1, ht.2⟩).trans
      (integral_norm_slab (integrable_supported hρ.continuous hsρ)
        (integrable_supported (contDiff_dir v hf).continuous hs) hsρ hs hAB (fun _ hz => hz) t)

private theorem mass_dir_weighted_le (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hw : ContDiff ℝ ∞ w) (v : Vec) :
    mass (dir v (weighted w ρ f id)) ≤
      mass (weighted w ρ (dir v f) id) + mass (weighted w (dir v ρ) f id) := by
  rw [show dir v (weighted w ρ f id) = weighted w ρ (dir v f) id + weighted w (dir v ρ) f id from
    funext (dir_weighted hρ hf hsρ hsf contDiff_id hw v)]
  exact mass_add_le
    (integrable_segJoin (contDiff_weighted hρ (contDiff_dir v hf) hsρ ((tsupport_dir v f).trans hsf) contDiff_id hw).continuous
      hsρ ((tsupport_dir v f).trans hsf) (support_weighted w ρ (dir v f) id))
    (integrable_segJoin (contDiff_weighted (contDiff_dir v hρ) hf ((tsupport_dir v ρ).trans hsρ) hsf contDiff_id hw).continuous
      ((tsupport_dir v ρ).trans hsρ) hsf (support_weighted w (dir v ρ) f id))

/-!
## Bogovskii First

Directional-derivative mass after three-dimensional normalization, keeping the lossless and logarithmic bounds separate.
-/

variable {v u : Vec} {R s P : ℝ}

/-- Fixed density constant required for two directional derivatives. -/
@[expose] def profileCost := 1 + densityMass 1 + densityMass 2
@[expose] def inverseCost := (1 + 17 / 16) * profileCost

private theorem one_le_profileCost : 1 ≤ profileCost := by
  unfold profileCost; linarith [densityMass_nonneg 1, densityMass_nonneg 2]

theorem inverseCost_pos : 0 < inverseCost :=
  mul_pos (by norm_num) (zero_lt_one.trans_le one_le_profileCost)

private theorem weight_le_one (hw : Continuous w) (hw₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ 1) :
    (∫ t in (0 : ℝ)..1, ‖w t‖) ≤ 1 := by
  simpa using intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hw.norm.intervalIntegrable _ _) intervalIntegrable_const hw₁

theorem mass_profile_raw (hR : 0 < R) (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 (R / 16)) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ 1)
    (hP : mass ρ ≤ P) (hP' : mass (dir v ρ) ≤ R⁻¹ * P) :
    mass (dir v (weighted w ρ f id)) ≤ (1 + 17 / 16) * P * (R * mass (dir v f) + mass f) := by
  have hpos := (mass_nonneg _).trans hP; have h₁ := mass_nonneg f; have h₂ := mass_nonneg (dir v f)
  have h₃ := mass_nonneg ρ; have h₄ := mass_nonneg (dir v ρ); have hW := weight_le_one hw.continuous hw₁
  refine (mass_dir_weighted_le hρ hf hsρ hsf hw v).trans ((add_le_add
    (integral_norm_weighted_id hρ (contDiff_dir v hf) hsρ ((tsupport_dir v f).trans hsf) (by positivity) hw.continuous)
    (integral_norm_weighted_id (contDiff_dir v hρ) hf ((tsupport_dir v ρ).trans hsρ) hsf (by positivity) hw.continuous)).trans ?_)
  calc _ = (∫ t in (0 : ℝ)..1, ‖w t‖) * (R / 16 + R) * (mass ρ * mass (dir v f) + mass (dir v ρ) * mass f) := by unfold mass; ring
    _ ≤ 1 * (R / 16 + R) * (P * mass (dir v f) + R⁻¹ * P * mass f) := by gcongr
    _ = (17 / 16) * P * (R * mass (dir v f) + mass f) := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

theorem mass_profile_log (hR : 0 < R) (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 (R / 16)) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ 1)
    (hP : mass ρ ≤ P) (hP' : mass (dir v ρ) ≤ R⁻¹ * P) (hv : ‖v‖ ≤ 1) (hs : 0 < s) (hsR : s ≤ R) :
    mass (dir v (weighted w ρ f id)) ≤ (1 + 17 / 16) * P * ((1 + Real.log (R / s)) * mass f + s * mass (dir v f)) := by
  have hpos := (mass_nonneg _).trans hP; have h₁ := mass_nonneg f; have h₂ := mass_nonneg (dir v f)
  have h₃ := mass_nonneg ρ; have h₄ := mass_nonneg (dir v ρ); have hW := weight_le_one hw.continuous hw₁
  have hδ := (div_le_one hR).2 hsR; have hL := Real.log_nonneg ((one_le_div hs).2 hsR)
  have hA := mass_weighted_dir_input hρ hf hsρ hsf (by positivity) hw.continuous hw₁ (div_pos hs hR) hδ v
  rw [one_div, inv_div] at hA
  have hB := integral_norm_weighted_id (contDiff_dir v hρ) hf ((tsupport_dir v ρ).trans hsρ) hsf (by positivity) hw.continuous
  have hc : Real.log (R / s) - 1 + s / R + (∫ t in (0 : ℝ)..1, ‖w t‖) ≤ 1 + Real.log (R / s) := by linarith
  refine (mass_dir_weighted_le hρ hf hsρ hsf hw v).trans ((add_le_add hA hB).trans ?_)
  calc _ = Real.log (R / s) * (mass ρ * ‖v‖ * mass f) +
        (Real.log (R / s) - 1 + s / R + (∫ t in (0 : ℝ)..1, ‖w t‖)) * ((R / 16 + R) * mass (dir v ρ) * mass f) +
        s / R * (mass ρ * mass (dir v f) * (R / 16 + R)) := by unfold mass; ring
    _ ≤ (1 + Real.log (R / s)) * (P * 1 * mass f) +
        (1 + Real.log (R / s)) * ((R / 16 + R) * (R⁻¹ * P) * mass f) +
        s / R * (P * mass (dir v f) * (R / 16 + R)) := by gcongr; linarith
    _ = (1 + 17 / 16) * P * ((1 + Real.log (R / s)) * mass f) + (17 / 16) * P * (s * mass (dir v f)) := by field_simp; ring
    _ ≤ _ := by rw [mul_add ((1 + 17 / 16) * P)]; gcongr; norm_num

private theorem mass_density_le (hR : 0 < R) : mass (density hR) ≤ profileCost :=
  (integral_norm_density hR).trans_le one_le_profileCost

theorem mass_density_dir_le (hR : 0 < R) (hv : ‖v‖ ≤ 1) :
    mass (dir v (density hR)) ≤ R⁻¹ * profileCost :=
  (mass_density_dir hR hv).trans
    (mul_le_mul_of_nonneg_left (by unfold profileCost; linarith [densityMass_nonneg 2]) (by positivity))

theorem mass_density_dir_dir_le (hR : 0 < R) (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    mass (dir u (dir v (density hR))) ≤ R⁻¹ * (R⁻¹ * profileCost) := by
  refine (mass_density_dir_dir hR hv hu).trans ?_
  rw [← mul_assoc, ← mul_inv, ← sq]
  exact mul_le_mul_of_nonneg_left (by unfold profileCost; linarith [densityMass_nonneg 1]) (by positivity)

theorem mass_first_raw (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    mass (dir v (weighted w (density hR) f id)) ≤ inverseCost * (R * mass (dir v f) + mass f) :=
  mass_profile_raw hR (density_smooth hR) hf (density_tsupport hR).subset hsf
    hw hw₁ (mass_density_le hR) (mass_density_dir_le hR hv)

theorem mass_first_log (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hs : 0 < s) (hsR : s ≤ R) :
    mass (dir v (weighted w (density hR) f id)) ≤
      inverseCost * ((1 + Real.log (R / s)) * mass f + s * mass (dir v f)) :=
  mass_profile_log hR (density_smooth hR) hf (density_tsupport hR).subset hsf
    hw hw₁ (mass_density_le hR) (mass_density_dir_le hR hv) hv hs hsR

end

end CriticalNS.Bogovskii

namespace Mathlib.Meta.Positivity

open Lean Qq CriticalNS

/-- `positivity` extension: `Pulse.CV > 0`. -/
@[positivity CriticalNS.Pulse.CV]
meta def evalPulseCV : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Pulse.CV) =>
    assertInstancesCommute; pure (.positive q(CriticalNS.Pulse.CV_pos))
  | _, _, _ => throwError "not Pulse.CV"

/-- `positivity` extension: `Pulse.coreFactor > 0`. -/
@[positivity CriticalNS.Pulse.coreFactor]
meta def evalPulseCoreFactor : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Pulse.coreFactor) =>
    assertInstancesCommute; pure (.positive q(CriticalNS.Pulse.coreFactor_pos))
  | _, _, _ => throwError "not Pulse.coreFactor"

end Mathlib.Meta.Positivity
