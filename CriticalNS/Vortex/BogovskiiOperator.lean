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

section Shard_BogovskiiKernel

namespace CriticalNS.Bogovskii

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Interval NNReal Real Topology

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
  (rfl)

end Trace

lemma continuous_partial_fderiv {E P G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H : E × P → G} (hH : ContDiff ℝ ∞ H) (x : E) :
    Continuous (fun p : P ↦ fderiv ℝ (fun y ↦ H (y, p)) x) := by
  have heq : (fun p : P ↦ fderiv ℝ (fun y ↦ H (y, p)) x) =
      fun p : P ↦ (fderiv ℝ H (x, p)).comp (ContinuousLinearMap.inl ℝ E P) := by
    funext p
    have h1 : HasFDerivAt (fun y : E ↦ (y, p)) (ContinuousLinearMap.inl ℝ E P) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)
    exact ((hH.differentiable (by simp) (x, p)).hasFDerivAt.comp x h1).fderiv
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ E (E × P) G).flip
    (ContinuousLinearMap.inl ℝ E P)).continuous.comp
    ((hH.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id))

section ParametricHelpers

variable {E P G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable [NormedSpace ℝ P]

omit [MeasurableSpace P] [BorelSpace P] in
private lemma contDiff_graph_smul {F : E × P → G} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (Function.uncurry (fun x : E ↦ fun p : P × ℝ ↦ p.2 • F (x, p.1))) :=
  (contDiff_snd.comp contDiff_snd).smul
    (hF.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))

variable [SecondCountableTopology P] {μ : Measure P} [IsFiniteMeasureOnCompacts μ]

omit [NormedSpace ℝ P] [IsFiniteMeasureOnCompacts μ] in
private lemma integral_graph_smul {g : P → ℝ} (hg : Continuous g) (hs : HasCompactSupport g)
    {H : P → G} (hH : Continuous H) :
    (∫ z, g z • H z ∂μ) =
      ∫ p in (fun z ↦ (z, g z)) '' tsupport g, p.2 • H p.1 ∂μ.map (fun z ↦ (z, g z)) := by
  let γ : P → P × ℝ := fun z ↦ (z, g z)
  have hm : Measurable γ := (continuous_id'.prodMk hg).measurable
  have hi : Function.Injective γ := fun _ _ he ↦ congrArg Prod.fst he
  have hc : Continuous (fun p : P × ℝ ↦ p.2 • H p.1) :=
    continuous_snd.smul (hH.comp continuous_fst)
  rw [Measure.restrict_map hm (hs.isCompact.image (continuous_id'.prodMk hg)).measurableSet,
    Set.preimage_image_eq _ hi, integral_map hm.aemeasurable hc.aestronglyMeasurable]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport g)
    (f := fun z ↦ g z • H z) fun z hz ↦ by rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]).symm

omit [NormedSpace ℝ P] [SecondCountableTopology P] in
private lemma finite_graph {g : P → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    μ.map (fun z ↦ (z, g z)) ((fun z ↦ (z, g z)) '' tsupport g) ≠ ⊤ := by
  rw [Measure.map_apply (continuous_id'.prodMk hg).measurable
      (hs.isCompact.image (continuous_id'.prodMk hg)).measurableSet,
    Set.preimage_image_eq _ (show Function.Injective (fun z ↦ (z, g z)) from
      fun _ _ h ↦ congrArg Prod.fst h)]
  exact hs.isCompact.measure_lt_top.ne

private lemma contDiff_integral_compact_smul
    {g : P → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    {F : E × P → G} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x ↦ ∫ z, g z • F (x, z) ∂μ) := by
  have he (x : E) := integral_graph_smul (μ := μ) hg_cont hg_supp
    (H := fun z ↦ F (x, z)) (hF.continuous.comp (continuous_const.prodMk continuous_id))
  rw [funext he]
  exact (contDiff_graph_smul hF).parametric_integral
    (hg_supp.isCompact.image (continuous_id'.prodMk hg_cont)) Subset.rfl
    (finite_graph (μ := μ) hg_cont hg_supp)

private lemma hasFDerivAt_integral_compact_smul
    {g : P → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    {F : E × P → G} (hF : ContDiff ℝ ∞ F) (x₀ : E) :
    HasFDerivAt (fun x ↦ ∫ z, g z • F (x, z) ∂μ)
      (∫ z, g z • fderiv ℝ (fun x ↦ F (x, z)) x₀ ∂μ) x₀ := by
  have he (x : E) := integral_graph_smul (μ := μ) hg_cont hg_supp
    (H := fun z ↦ F (x, z)) (hF.continuous.comp (continuous_const.prodMk continuous_id))
  rw [funext he, integral_graph_smul hg_cont hg_supp (continuous_partial_fderiv hF x₀)]
  have he' (p : P × ℝ) :
      fderiv ℝ (fun x ↦ p.2 • F (x, p.1)) x₀ = p.2 • fderiv ℝ (fun x ↦ F (x, p.1)) x₀ :=
    (((hF.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x₀).hasFDerivAt.const_smul p.2).fderiv
  simp_rw [← he']
  exact hasFDerivAt_integral_of_contDiffOn (f := fun x p ↦ p.2 • F (x, p.1))
    univ_mem (hg_supp.isCompact.image (continuous_id'.prodMk hg_cont))
    (finite_graph (μ := μ) hg_cont hg_supp) Subset.rfl ((contDiff_graph_smul hF).of_le (by simp)).contDiffOn

private lemma contDiff_intervalIntegral_unit {F : E × ℝ → G} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x ↦ ∫ s in (0 : ℝ)..1, F (x, s)) := by
  exact hF.parametric_intervalIntegral

private lemma hasFDerivAt_intervalIntegral_unit {F : E × ℝ → G} (hF : ContDiff ℝ ∞ F) (x₀ : E) :
    HasFDerivAt (fun x ↦ ∫ s in (0 : ℝ)..1, F (x, s))
      (∫ s in (0 : ℝ)..1, fderiv ℝ (fun x ↦ F (x, s)) x₀) x₀ := by
  exact intervalIntegral.hasFDerivAt_integral_of_contDiffOn (f := fun x s ↦ F (x, s))
    univ_mem (hF.of_le (by simp)).contDiffOn

end ParametricHelpers

section CoreOperator

variable {d : ℕ}

/-- The union of all closed line segments joining points of `K₁` to points of `K₂`. -/
@[expose] def segJoin (K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
    (1 - p.2) • p.1.1 + p.2 • p.1.2) '' ((K₁ ×ˢ K₂) ×ˢ Icc (0 : ℝ) 1)

lemma isCompact_segJoin {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h₁ : IsCompact K₁) (h₂ : IsCompact K₂) :
    IsCompact (segJoin K₁ K₂) :=
  ((h₁.prod h₂).prod isCompact_Icc).image (by fun_prop)

private lemma segJoin_comm (K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))) :
    segJoin K₁ K₂ = segJoin K₂ K₁ := by
  ext x
  constructor <;> rintro ⟨⟨⟨y, z⟩, t⟩, ⟨⟨hy, hz⟩, ht⟩, rfl⟩
  · refine ⟨⟨⟨z, y⟩, 1 - t⟩, ⟨⟨hz, hy⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩, ?_⟩
    simp only [sub_sub_cancel]; abel
  · refine ⟨⟨⟨z, y⟩, 1 - t⟩, ⟨⟨hz, hy⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩, ?_⟩
    simp only [sub_sub_cancel]; abel

private lemma mem_segJoin_of_affine {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    {x z : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hy : (1 + s) • x - s • z ∈ K₁) (hz : z ∈ K₂) :
    x ∈ segJoin K₁ K₂ := by
  have h1s : 0 < 1 + s := by linarith [hs.1]
  have ht0 : 0 ≤ s / (1 + s) := div_nonneg hs.1 h1s.le
  have ht1 : s / (1 + s) ≤ 1 := (div_le_one h1s).2 (by linarith [hs.1])
  refine ⟨⟨⟨(1 + s) • x - s • z, z⟩, s / (1 + s)⟩, ⟨⟨hy, hz⟩, ⟨ht0, ht1⟩⟩, ?_⟩
  dsimp only
  have h1t : 1 - s / (1 + s) = (1 + s)⁻¹ := by field_simp [h1s.ne']; ring
  rw [h1t, smul_sub, smul_smul, inv_mul_cancel₀ h1s.ne', one_smul, smul_smul,
    show (1 + s)⁻¹ * s = s / (1 + s) by ring, sub_add_cancel]

/-- Bilinear compact-interval kernel `A(f, g)` underlying the antisymmetric Bogovskii operator. -/
@[expose] def bogovskiiA (f g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ s in (0 : ℝ)..1, (1 + s) ^ (d - 1) •
    (∫ z : EuclideanSpace ℝ (Fin d), g z • (f ((1 + s) • x - s • z) • (z - x)))

private lemma bogovskiiA_apply (f g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bogovskiiA f g x =
      ∫ s in (0 : ℝ)..1, (1 + s) ^ (d - 1) •
        (∫ z : EuclideanSpace ℝ (Fin d), g z • (f ((1 + s) • x - s • z) • (z - x))) := by
  rfl

/-- Antisymmetric compact-interval Bogovskii operator `B_w f = A(f, w) - A(w, f)`. -/
@[expose] def bogovskiiOp (w f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  bogovskiiA f w x - bogovskiiA w f x

@[simp]
lemma bogovskiiOp_apply (w f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bogovskiiOp w f x = bogovskiiA f w x - bogovskiiA w f x := by
  rfl

private lemma contDiff_bogovskiiAffine :
    ContDiff ℝ ∞ (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      (1 + p.1.2) • p.1.1 - p.1.2 • p.2) :=
  ((contDiff_const.add (contDiff_snd.comp contDiff_fst)).smul
    (contDiff_fst.comp contDiff_fst)).sub
    ((contDiff_snd.comp contDiff_fst).smul contDiff_snd)

private lemma contDiff_bogovskiiA {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    ContDiff ℝ ∞ (bogovskiiA f g) := by
  have hF : ContDiff ℝ ∞ (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      (1 + p.1.2) ^ (d - 1) • (f ((1 + p.1.2) • p.1.1 - p.1.2 • p.2) • (p.2 - p.1.1))) :=
    ((contDiff_const.add (contDiff_snd.comp contDiff_fst)).pow (d - 1)).smul
      ((hf.comp contDiff_bogovskiiAffine).smul (contDiff_snd.sub (contDiff_fst.comp contDiff_fst)))
  have hinner : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∫ z : EuclideanSpace ℝ (Fin d), g z • ((1 + p.2) ^ (d - 1) •
        (f ((1 + p.2) • p.1 - p.2 • z) • (z - p.1)))) :=
    contDiff_integral_compact_smul hg_cont hg_supp hF
  have heq : bogovskiiA f g = fun x ↦ ∫ s in (0 : ℝ)..1,
      ∫ z : EuclideanSpace ℝ (Fin d), g z • ((1 + s) ^ (d - 1) •
        (f ((1 + s) • x - s • z) • (z - x))) := by
    funext x
    rw [bogovskiiA_apply]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← integral_smul]
    congr 1; funext z
    rw [smul_comm]
  rw [heq]
  exact contDiff_intervalIntegral_unit hinner

private lemma support_bogovskiiA_subset (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    Function.support (bogovskiiA f g) ⊆ segJoin (tsupport f) (tsupport g) := by
  intro x hx
  by_contra hnot
  apply hx
  rw [bogovskiiA_apply, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hzero : ∀ z : EuclideanSpace ℝ (Fin d),
      g z • (f ((1 + s) • x - s • z) • (z - x)) = 0 := fun z ↦ by
    by_cases hgz : g z = 0
    · rw [hgz, zero_smul]
    · by_cases hfy : f ((1 + s) • x - s • z) = 0
      · rw [hfy, zero_smul, smul_zero]
      · exact (hnot (mem_segJoin_of_affine hs' (subset_tsupport f hfy)
          (subset_tsupport g hgz))).elim
  simp [hzero]

private lemma tsupport_bogovskiiA_subset {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_supp : HasCompactSupport f) (hg_supp : HasCompactSupport g) :
    tsupport (bogovskiiA f g) ⊆ segJoin (tsupport f) (tsupport g) :=
  closure_minimal (support_bogovskiiA_subset f g) (isCompact_segJoin hf_supp hg_supp).isClosed

/-! ### 3. Exact divergence identity -/

private lemma trace_fderiv_bogovskiiA_integrand (hd : 0 < d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (x z : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    let h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦
      (1 + s) ^ (d - 1) • (f ((1 + s) • y - s • z) • (z - y))
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ h x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (1 + s) ^ d * fderiv ℝ f ((1 + s) • x - s • z) (z - x) -
        (d : ℝ) * (1 + s) ^ (d - 1) * f ((1 + s) • x - s • z) := by
  intro h
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 + s) • y - s • z)
      ((1 + s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := by
    simpa using ((hasFDerivAt_id x).const_smul (1 + s)).sub_const (s • z)
  have hf_diff : HasFDerivAt f (fderiv ℝ f ((1 + s) • x - s • z)) ((1 + s) • x - s • z) :=
    (hf.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ f ((1 + s) • y - s • z))
      ((fderiv ℝ f ((1 + s) • x - s • z)).comp
        ((1 + s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    hf_diff.comp x h1
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ z - y)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    ((hasFDerivAt_const z x).sub (hasFDerivAt_id x)).congr_fderiv (by simp)
  have hh : HasFDerivAt h
      ((1 + s) ^ (d - 1) • (f ((1 + s) • x - s • z) •
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) +
        ((fderiv ℝ f ((1 + s) • x - s • z)).comp
          ((1 + s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))).smulRight (z - x))) x :=
    (hcomp.smul hsub).const_smul ((1 + s) ^ (d - 1))
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_neg, map_smul, map_add, map_neg, smul_neg]
  have htr_id : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = (d : ℝ) := by
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) LinearMap.id = (d : ℝ)
    rw [LinearMap.trace_id, finrank_euclideanSpace_fin]
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      ((((fderiv ℝ f ((1 + s) • x - s • z)).comp
        ((1 + s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))).smulRight (z - x) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (1 + s) * fderiv ℝ f ((1 + s) • x - s • z) (z - x) := by
    have hsm : ((((fderiv ℝ f ((1 + s) • x - s • z)).comp
        ((1 + s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))).smulRight (z - x) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        (((fderiv ℝ f ((1 + s) • x - s • z)).comp
          ((1 + s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) :
            EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
              EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ).smulRight (z - x) := rfl
    rw [hsm, LinearMap.trace_smulRight]
    simp [smul_eq_mul]
  rw [htr_id, htr]
  have hpow : (1 + s) ^ (d - 1) * (1 + s) = (1 + s) ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  simp only [smul_eq_mul]
  linear_combination fderiv ℝ f ((1 + s) • x - s • z) (z - x) * hpow

private lemma hasDerivAt_bogovskii_potential {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (x z : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + t) ^ d * f ((1 + t) • x - t • z))
      ((d : ℝ) * (1 + s) ^ (d - 1) * f ((1 + s) • x - s • z) -
        (1 + s) ^ d * fderiv ℝ f ((1 + s) • x - s • z) (z - x)) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := (hasDerivAt_id s).const_add 1
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ d) ((d : ℝ) * (1 + s) ^ (d - 1)) s :=
    (hlin.pow d).congr_deriv (by ring)
  have haff : HasDerivAt (fun t : ℝ ↦ (1 + t) • x - t • z) (x - z) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) • x) x s := by
      simpa using hlin.smul_const x
    have h2 : HasDerivAt (fun t : ℝ ↦ t • z) z s := by
      simpa using (hasDerivAt_id s).smul_const z
    exact h1.sub h2
  have hf_comp : HasDerivAt (fun t : ℝ ↦ f ((1 + t) • x - t • z))
      (fderiv ℝ f ((1 + s) • x - s • z) (x - z)) s :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s haff
  refine (hpow.mul hf_comp).congr_deriv ?_
  have hneg : x - z = -(z - x) := by abel
  rw [hneg, map_neg]; ring

private lemma trace_fderiv_bogovskiiA (hd : 0 < d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (x : EuclideanSpace ℝ (Fin d)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (bogovskiiA f g) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      f x * (∫ z, g z) - (2 : ℝ) ^ d * ∫ z, g z * f ((2 : ℝ) • x - z) := by
  let F : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (1 + p.1.2) ^ (d - 1) • (f ((1 + p.1.2) • p.1.1 - p.1.2 • p.2) • (p.2 - p.1.1))
  have hF : ContDiff ℝ ∞ F :=
    ((contDiff_const.add (contDiff_snd.comp contDiff_fst)).pow (d - 1)).smul
      ((hf.comp contDiff_bogovskiiAffine).smul (contDiff_snd.sub (contDiff_fst.comp contDiff_fst)))
  let H : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ ∫ z : EuclideanSpace ℝ (Fin d), g z • F (p, z)
  have hH : ContDiff ℝ ∞ H := contDiff_integral_compact_smul hg_cont hg_supp hF
  have hA_eq : bogovskiiA f g = fun y ↦ ∫ s in (0 : ℝ)..1, H (y, s) := by
    funext y
    rw [bogovskiiA_apply]
    dsimp only [H, F]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← integral_smul]
    congr 1; funext z
    rw [smul_comm]
  have hderiv_outer : HasFDerivAt (bogovskiiA f g)
      (∫ s in (0 : ℝ)..1, fderiv ℝ (fun y ↦ H (y, s)) x) x := by
    rw [hA_eq]
    exact hasFDerivAt_intervalIntegral_unit hH x
  have hderiv_inner (s : ℝ) :
      fderiv ℝ (fun y ↦ H (y, s)) x =
        ∫ z : EuclideanSpace ℝ (Fin d), g z • fderiv ℝ (fun y ↦ F ((y, s), z)) x := by
    have hFs : ContDiff ℝ ∞
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F ((p.1, s), p.2)) :=
      hF.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
    exact (hasFDerivAt_integral_compact_smul hg_cont hg_supp hFs x).fderiv
  have htr_outer : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (bogovskiiA f g) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∫ s in (0 : ℝ)..1, traceCLM ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (fun y ↦ H (y, s)) x) := by
    rw [hderiv_outer.fderiv, ← traceCLM_apply]
    exact (ContinuousLinearMap.intervalIntegral_comp_comm
      (traceCLM ℝ (EuclideanSpace ℝ (Fin d)))
      ((continuous_partial_fderiv hH x).intervalIntegrable 0 1)).symm
  rw [htr_outer]
  have htr_inner (s : ℝ) :
      traceCLM ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (fun y ↦ H (y, s)) x) =
        ∫ z : EuclideanSpace ℝ (Fin d), g z * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (fun y ↦ F ((y, s), z)) x :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    rw [hderiv_inner s]
    have hFs : ContDiff ℝ ∞
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F ((p.1, s), p.2)) :=
      hF.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
    have hpart : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun y ↦ F ((y, s), z)) x) :=
      continuous_partial_fderiv hFs x
    have hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        g z • fderiv ℝ (fun y ↦ F ((y, s), z)) x) :=
      (hg_cont.smul hpart).integrable_of_hasCompactSupport
        (hg_supp.mono fun z hz hgz ↦ hz (by ext; simp [hgz]))
    rw [← ContinuousLinearMap.integral_comp_comm
      (traceCLM ℝ (EuclideanSpace ℝ (Fin d))) hint_z]
    congr 1; funext z
    rw [map_smul, smul_eq_mul, traceCLM_apply]
  simp_rw [htr_inner]
  let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    g p.2 * ((1 + p.1) ^ d * fderiv ℝ f ((1 + p.1) • x - p.1 • p.2) (p.2 - x) -
      (d : ℝ) * (1 + p.1) ^ (d - 1) * f ((1 + p.1) • x - p.1 • p.2))
  have hψ_eq (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
      g z * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (fun y ↦ F ((y, s), z)) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = ψ (s, z) := by
    dsimp only [ψ, F]
    rw [trace_fderiv_bogovskiiA_integrand hd hf x z s]
  simp_rw [hψ_eq]
  have hψ_cont : Continuous ψ := by
    have haff : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (1 + p.1) • x - p.1 • p.2) := by fun_prop
    have hfd : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ f ((1 + p.1) • x - p.1 • p.2) (p.2 - x)) :=
      ((hf.continuous_fderiv (by simp)).comp haff).clm_apply (continuous_snd.sub continuous_const)
    exact (hg_cont.comp continuous_snd).mul
      ((((continuous_const.add continuous_fst).pow d).mul hfd).sub
        (((continuous_const.mul ((continuous_const.add continuous_fst).pow (d - 1))).mul
          (hf.continuous.comp haff))))
  have hψ_zero (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) (hz : z ∉ tsupport g) : ψ (s, z) = 0 := by
    dsimp only [ψ]
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hrestrict_z (s : ℝ) : (∫ z : EuclideanSpace ℝ (Fin d), ψ (s, z)) =
      ∫ z in tsupport g, ψ (s, z) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ hψ_zero s z hz).symm
  simp_rw [hrestrict_z]
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hψ_int : Integrable ψ
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (tsupport g))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hψ_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod hg_supp)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
  rw [integral_integral_swap hψ_int]
  have hftc (z : EuclideanSpace ℝ (Fin d)) :
      (∫ s in Ioc (0 : ℝ) 1, ψ (s, z)) =
        g z * (f x - (2 : ℝ) ^ d * f ((2 : ℝ) • x - z)) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hψz : (fun s : ℝ ↦ ψ (s, z)) = fun s ↦ g z *
        (-((d : ℝ) * (1 + s) ^ (d - 1) * f ((1 + s) • x - s • z) -
          (1 + s) ^ d * fderiv ℝ f ((1 + s) • x - s • z) (z - x))) := by
      funext s; dsimp only [ψ]; ring
    rw [hψz, intervalIntegral.integral_const_mul, intervalIntegral.integral_neg]
    have hderiv_s : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (1 + t) ^ d * f ((1 + t) • x - t • z))
          ((d : ℝ) * (1 + s) ^ (d - 1) * f ((1 + s) • x - s • z) -
            (1 + s) ^ d * fderiv ℝ f ((1 + s) • x - s • z) (z - x)) s :=
      fun s _ ↦ hasDerivAt_bogovskii_potential hf x z s
    have hcont_s : Continuous (fun s : ℝ ↦
        (d : ℝ) * (1 + s) ^ (d - 1) * f ((1 + s) • x - s • z) -
          (1 + s) ^ d * fderiv ℝ f ((1 + s) • x - s • z) (z - x)) := by
      have haff : Continuous (fun s : ℝ ↦ (1 + s) • x - s • z) := by fun_prop
      have hfd : Continuous (fun s : ℝ ↦ fderiv ℝ f ((1 + s) • x - s • z) (z - x)) :=
        ((hf.continuous_fderiv (by simp)).comp haff).clm_apply continuous_const
      exact ((continuous_const.mul ((continuous_const.add continuous_id).pow (d - 1))).mul
        (hf.continuous.comp haff)).sub (((continuous_const.add continuous_id).pow d).mul hfd)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s (hcont_s.intervalIntegrable 0 1)]
    norm_num
  simp_rw [hftc]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])]
  have hint₁ : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ g z * f x) :=
    (hg_cont.integrable_of_hasCompactSupport hg_supp).mul_const (f x)
  have hint₂ : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      g z * ((2 : ℝ) ^ d * f ((2 : ℝ) • x - z))) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (hg_supp.mul_right)
  have hsplit : (fun z : EuclideanSpace ℝ (Fin d) ↦
        g z * (f x - (2 : ℝ) ^ d * f ((2 : ℝ) • x - z))) =
      fun z ↦ g z * f x - g z * ((2 : ℝ) ^ d * f ((2 : ℝ) • x - z)) := by
    funext z; ring
  rw [hsplit, integral_sub hint₁ hint₂, integral_mul_const, mul_comm (∫ z, g z)]
  congr 1
  rw [← integral_const_mul]
  congr 1; funext z; ring

/-- Exact divergence identity for the antisymmetric compact-interval Bogovskii operator:
`div (B_w f)(x) = f(x) * ∫ w - w(x) * ∫ f`. -/
private theorem trace_fderiv_bogovskiiOp (hd : 0 < d) {w f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w)
    (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin d)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (bogovskiiOp w f) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      f x * (∫ z, w z) - w x * (∫ z, f z) := by
  have hOp : bogovskiiOp w f = fun y ↦ bogovskiiA f w y - bogovskiiA w f y :=
    funext (bogovskiiOp_apply w f)
  have hA1 : DifferentiableAt ℝ (bogovskiiA f w) x :=
    (contDiff_bogovskiiA hf hw.continuous hw_supp).differentiable (by simp) x
  have hA2 : DifferentiableAt ℝ (bogovskiiA w f) x :=
    (contDiff_bogovskiiA hw hf.continuous hf_supp).differentiable (by simp) x
  have hsub : fderiv ℝ (bogovskiiOp w f) x =
      fderiv ℝ (bogovskiiA f w) x - fderiv ℝ (bogovskiiA w f) x := by
    rw [hOp]; exact fderiv_sub hA1 hA2
  rw [hsub]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      ((fderiv ℝ (bogovskiiA f w) x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) -
        (fderiv ℝ (bogovskiiA w f) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) = _
  rw [map_sub, trace_fderiv_bogovskiiA hd hf hw.continuous hw_supp x,
    trace_fderiv_bogovskiiA hd hw hf.continuous hf_supp x]
  have hcancel : (∫ z : EuclideanSpace ℝ (Fin d), f z * w ((2 : ℝ) • x - z)) =
      ∫ z : EuclideanSpace ℝ (Fin d), w z * f ((2 : ℝ) • x - z) := by
    rw [← integral_sub_left_eq_self (fun z ↦ w z * f ((2 : ℝ) • x - z))
      volume ((2 : ℝ) • x)]
    congr 1; funext z
    rw [sub_sub_cancel, mul_comm]
  rw [hcancel]; ring

end CoreOperator

end CriticalNS.Bogovskii

end Shard_BogovskiiKernel

section Shard_CompensationCore

/-! Links the compensating amplitudes on the finite time grid to the lower bound on the peak of the physical increment. -/

namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


open Scale Energy
open scoped Real

@[expose] def orbitCount := Fintype.card Rotations.Gamma

theorem orbitCount_eq : orbitCount = 24 := Rotations.card_gamma

theorem orbitCount_pos : 0 < orbitCount := by rw [orbitCount_eq]; decide

private theorem active_count {J : Finset ℤ} (s : ℝ) :
    (J.filter (fun j : ℤ => |s - j| ≤ 2/3)).card * (2 * orbitCount) ≤ 96 := by
  rw [orbitCount_eq]
  have h := two_windows (s := s) J
  omega

@[expose] def CV : ℝ := 20 * π / 7
@[expose] def coreFactor := coefficient orbitCount CV / 4

theorem CV_pos : 0 < CV := by unfold CV; positivity

theorem coreFactor_pos : 0 < coreFactor :=
  div_pos (coefficient_pos orbitCount_pos CV_pos) (by norm_num)

variable {b l C : ℝ}

theorem comparison_small (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ 1)
    (hc : 0 ≤ C) (hbig : 4*C ≤ b) : C * (l/b)^3 ≤ 1/4 := by
  have hb' : 0 < b := by linarith
  have h1 : 0 ≤ l/b := by positivity
  have h2 : l/b ≤ 1 := (div_le_one hb').mpr (hl'.trans hb)
  have h3 : (l/b)^3 ≤ l/b := pow_le_of_le_one h1 h2 (by decide)
  refine (mul_le_mul_of_nonneg_left h3 hc).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hb']
  linarith [mul_le_of_le_one_right hc hl']

private theorem core_from_comparison {ξ y : Vec} {K : Hill.Kernel} {x z : Torus} {V : Vec}
    (hb : 4 ≤ b) (hl : 0 < l) (hl' : l ≤ 1) (hc : 0 ≤ C) (hbig : 4*C ≤ b)
    (hξ : ‖ξ‖ = 1) (hk : K.rOut = 1/b^4)
    (hx : flatDist x z ≤ l/b/4) (hy : ‖y‖ = flatDist x z / (l/b))
    (he : ‖V - Hill.average K (Hill.V ξ) y‖ ≤ C * (l/b)^3) : 3/2 ≤ ‖V‖ := by
  have hb' : (1:ℝ) ≤ b := by linarith
  have hb₀ : 0 < b := by linarith
  apply Hill.core_stable hξ _ _ (he.trans (comparison_small hb' hl hl' hc hbig))
  · rw [hk]
    exact one_div_le_one_div_of_le (by norm_num)
      (hb.trans (le_self_pow₀ hb' (by decide)))
  · rw [hy, div_le_iff₀ (by positivity : 0 < l/b)]
    linarith

theorem core_parameters [Scale.Exponents] (pace : Pace) {d g : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (C : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      4 ≤ pace.B N n ∧ pace.L d g N n ≤ 1 ∧ 4*C ≤ pace.B N n ∧ 2*loss C/coreFactor ≤ pace.B N n := by
  have h : ∀ᶠ b : ℝ in atTop, 4 ≤ b ∧ d ≤ b ∧ 4*C ≤ b ∧ 2*loss C/coreFactor ≤ b :=
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and (eventually_ge_atTop _)))
  filter_upwards [pace.eventually_B h] with N hN
  intro n
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hN n
  exact ⟨h₁, (div_le_one (pace.B_pos _ _)).mpr ((pace.δ_le_start hd hg _ _).trans h₂), h₃, h₄⟩

/-! In each nonzero compensating window, an arbitrary rotated copy suffices, while the remaining copies still enter the separation estimates. -/
theorem compensation_core [Scale.Exponents] {ι : Type*} [DecidableEq ι] {I : Finset ι}
    {A r : ι → ℝ} {X : ι → Torus} {W : ι → Slice} {z : Slice}
    {s e d η p : ℝ} {J : Finset ℤ}
    (hb : 1 ≤ b) (hl : 0 < l) (hc : 0 ≤ C) (hsize : 2*loss C/coreFactor ≤ b)
    (hη : 0 < η) (hs : η ≤ 1/16)
    (he : 1 ≤ e) (hd : min e 1 ≤ d) (hp : p ≤ 1/16) (hg : adjacent s ⊆ J)
    (hcount : I.card ≤ 96)
    (hamp : ∀ j ∈ I, 0 ≤ A j ∧ 0 < r j ∧ A j * r j ^ 3 ≤ C * τ b)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → l * separation b ≤ flatDist (X i) (X j))
    (ht : ∀ x, ∀ j ∈ I, ‖W j x‖ ≤ C * r j ^ 3 / (r j + flatDist x (X j)/l)^3)
    (hz : ∀ x, ‖z x‖ ≤ C)
    (hcomp : ∀ j ∈ J, let u := compAmp orbitCount CV (τ b) (fill η e d p) window s j
      0 < u → ∃ i ∈ I, A i = u ∧ ∀ x, flatDist x (X i) ≤ l/b/4 → 3/2 ≤ ‖W i x‖) :
    ∃ y : Torus, ∀ x, flatDist x y ≤ l/b/4 →
      coreFactor * (b^2/l) ≤ ‖packet b l I A W z x‖ := by
  have hb' : 0 < b := by linarith
  obtain ⟨j,hj,hA⟩ := comp_large orbitCount_pos CV_pos (τ_pos hb') window_nonneg
    (fun _ => window_pair) hη hs hd he hp hg
  have hpos := mul_pos coreFactor_pos (inv_pos.mpr (τ_pos hb'))
  obtain ⟨i,hi,heq,hcore⟩ := hcomp j hj (hpos.trans_le hA)
  exact ⟨X i, fun x hx => packet_lower hb hl hc coreFactor_pos hsize hcount hamp hi
    (heq.symm ▸ hA) (hsep i hi) (ht x) hx (hcore x hx) (hz x)⟩


end CriticalNS.Pulse

end Shard_CompensationCore

section Shard_BogovskiiUse

/-! Section 5: support of the nonsingular kernel, three-dimensional normalization, and correction for nonzero mean. -/

namespace CriticalNS.Bogovskii

open Set MeasureTheory Metric
open scoped ContDiff

variable {d : ℕ} {w f : EuclideanSpace ℝ (Fin d) → ℝ}

theorem segJoin_subset_convex {K L U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : Convex ℝ U) (hK : K ⊆ U) (hL : L ⊆ U) :
    segJoin K L ⊆ U := by
  rintro _ ⟨⟨⟨x, y⟩, t⟩, ⟨⟨hx, hy⟩, ht⟩, rfl⟩
  exact hU (hK hx) (hL hy) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private theorem tsupport_bogovskiiOp_subset (hw : HasCompactSupport w) (hf : HasCompactSupport f) :
    tsupport (bogovskiiOp w f) ⊆ segJoin (tsupport f) (tsupport w) := by
  refine closure_minimal ?_ (isCompact_segJoin hf hw).isClosed
  intro x hx
  by_contra h
  have h' : x ∉ segJoin (tsupport w) (tsupport f) := by rwa [segJoin_comm]
  have ha : bogovskiiA f w x = 0 := not_not.mp (mt (@support_bogovskiiA_subset d f w x) h)
  have hb : bogovskiiA w f x = 0 := not_not.mp (mt (@support_bogovskiiA_subset d w f x) h')
  exact hx (by rw [bogovskiiOp_apply, ha, hb, sub_self])

private theorem compact_bogovskiiOp (hw : HasCompactSupport w) (hf : HasCompactSupport f) :
    HasCompactSupport (bogovskiiOp w f) :=
  (isCompact_segJoin hf hw).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_bogovskiiOp_subset hw hf)

private theorem tsupport_bogovskiiOp_subset_convexHull (hw : HasCompactSupport w)
    (hf : HasCompactSupport f) :
    tsupport (bogovskiiOp w f) ⊆ convexHull ℝ (tsupport f ∪ tsupport w) :=
  (tsupport_bogovskiiOp_subset hw hf).trans (segJoin_subset_convex (convex_convexHull _ _)
    (subset_union_left.trans (subset_convexHull _ _))
    (subset_union_right.trans (subset_convexHull _ _)))

private theorem contDiff_bogovskiiOp (hw : ContDiff ℝ ∞ w) (hsw : HasCompactSupport w)
    (hf : ContDiff ℝ ∞ f) (hsf : HasCompactSupport f) :
    ContDiff ℝ ∞ (bogovskiiOp w f) :=
  (contDiff_bogovskiiA hf hw.continuous hsw).sub (contDiff_bogovskiiA hw hf.continuous hsf)

variable {R : ℝ}

/-! The kernel has radius R/16, with closed support strictly contained in B(0, R/8). -/
@[expose] def density (hR : 0 < R) : Vec → ℝ :=
  (Hill.bump (show 0 < R / 16 by positivity)).normed volume

theorem density_smooth (hR : 0 < R) : ContDiff ℝ ∞ (density hR) :=
  (Hill.bump _).contDiff_normed (n := ⊤)

theorem density_nonneg (hR : 0 < R) (x : Vec) : 0 ≤ density hR x :=
  (Hill.bump _).nonneg_normed x

theorem density_unit (hR : 0 < R) : (∫ x, density hR x) = 1 :=
  (Hill.bump _).integral_normed

theorem density_compact (hR : 0 < R) : HasCompactSupport (density hR) :=
  (Hill.bump _).hasCompactSupport_normed

private theorem density_support (hR : 0 < R) : tsupport (density hR) ⊆ ball 0 (R / 8) := by
  rw [density, tsupport, Hill.Kernel.support_normed_eq, closure_ball _ (ne_of_gt (Hill.bump _).rOut_pos)]
  exact closedBall_subset_ball (show R / 16 < R / 8 by linarith)

theorem density_radial (hR : 0 < R) (g : Vec ≃ₗᵢ[ℝ] Vec) (x : Vec) :
    density hR (g x) = density hR x :=
  Hill.bump_normed_isometry _ g x

theorem density_rescale (hR : 0 < R) (x : Vec) :
    density hR x = (R ^ 3)⁻¹ * density zero_lt_one (R⁻¹ • x) := by
  rw [density, density, Hill.normed_dilation, Hill.normed_dilation, smul_smul, ← mul_assoc]
  congr 1
  · field_simp
  · congr 2
    field_simp

private theorem div_normalized (hR : 0 < R) {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) (x : Vec) :
    LinearMap.trace ℝ Vec (fderiv ℝ (bogovskiiOp (density hR) g) x).toLinearMap =
      g x - density hR x * ∫ z, g z := by
  rw [trace_fderiv_bogovskiiOp (d := 3) (by decide) (density_smooth hR) (density_compact hR)
    hg hs, density_unit, mul_one]

private theorem support_normalized (hR : 0 < R) {g : Vec → ℝ} (hs : tsupport g ⊆ ball 0 R) :
    tsupport (bogovskiiOp (density hR) g) ⊆ ball 0 R := by
  have hc : HasCompactSupport g :=
    (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport g)
      (hs.trans ball_subset_closedBall)
  exact (tsupport_bogovskiiOp_subset (density_compact hR) hc).trans
    (segJoin_subset_convex (convex_ball _ _) hs
      ((density_support hR).trans (ball_subset_ball (by linarith))))

end CriticalNS.Bogovskii

end Shard_BogovskiiUse

section Shard_BogovskiiShear

/-! Segment operator of Section 5, integrated over displacement z and segment
parameter t with endpoints x + tz and x + (t − 1)z, avoiding division at both
t = 0 and t = 1. -/

namespace CriticalNS.Bogovskii

open Set Filter Metric MeasureTheory
open scoped ContDiff Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ρ f : Vec → ℝ} {K : Vec → F} {w : ℝ → ℝ} {A B t : ℝ}

@[expose] def fiber (ρ f : Vec → ℝ) (K : Vec → F) (t : ℝ) (x z : Vec) : F :=
  (ρ (x + t • z) * f (x + (t-1) • z)) • K z

@[expose] def slab (ρ f : Vec → ℝ) (K : Vec → F) (t : ℝ) (x : Vec) : F :=
  ∫ z, fiber ρ f K t x z

/-! Setting K = id and w = 1 gives the divergence inverse, while w = t componentwise yields the transpose of the curl preimage. -/
@[expose] def weighted (w : ℝ → ℝ) (ρ f : Vec → ℝ) (K : Vec → F) (x : Vec) : F :=
  ∫ t in (0 : ℝ)..1, w t • slab ρ f K t x

theorem ends_sub (x z : Vec) (t : ℝ) :
    x + t • z - (x + (t-1) • z) = z := by module

theorem affine_ends (x z : Vec) (t : ℝ) :
    (1-t) • (x + t • z) + t • (x + (t-1) • z) = x := by module

theorem fiber_ne_zero {x z : Vec} (h : fiber ρ f K t x z ≠ 0) :
    x + t • z ∈ tsupport ρ ∧ x + (t-1) • z ∈ tsupport f := by
  refine ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩
  · intro he
    exact h (by simp [fiber, he])
  · intro he
    exact h (by simp [fiber, he])

theorem displacement_le (hρ : tsupport ρ ⊆ closedBall 0 A)
    (hf : tsupport f ⊆ closedBall 0 B) {x z : Vec} (h : fiber ρ f K t x z ≠ 0) :
    ‖z‖ ≤ A+B := by
  obtain ⟨h₁,h₂⟩ := fiber_ne_zero h
  have hx := hρ h₁
  have hy := hf h₂
  rw [mem_closedBall, dist_zero_right] at hx hy
  calc
    _ = ‖x + t • z - (x + (t-1) • z)‖ := by rw [ends_sub]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hx hy)

theorem fiber_eq_zero (hρ : tsupport ρ ⊆ closedBall 0 A)
    (hf : tsupport f ⊆ closedBall 0 B) (K : Vec → F) (t : ℝ) (x z : Vec)
    (hz : z ∉ closedBall (0 : Vec) (A+B)) : fiber ρ f K t x z = 0 := by
  by_contra h
  exact hz (by rw [mem_closedBall, dist_zero_right]; exact displacement_le hρ hf h)

theorem slab_eq_setIntegral (hρ : tsupport ρ ⊆ closedBall 0 A)
    (hf : tsupport f ⊆ closedBall 0 B) (K : Vec → F) (t : ℝ) (x : Vec) :
    slab ρ f K t x = ∫ z in closedBall (0 : Vec) (A+B), fiber ρ f K t x z :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero (fiber_eq_zero hρ hf K t x)).symm

private theorem support_slab (ρ f : Vec → ℝ) (K : Vec → F) (ht : t ∈ Icc (0:ℝ) 1) :
    Function.support (slab ρ f K t) ⊆ segJoin (tsupport ρ) (tsupport f) := by
  intro x hx
  by_contra h
  have he (z : Vec) : fiber ρ f K t x z = 0 := by
    by_contra hn
    exact h ⟨⟨⟨x + t • z,x + (t-1) • z⟩,t⟩,⟨fiber_ne_zero hn,ht⟩,affine_ends x z t⟩
  exact hx (by simp [slab, he])

theorem support_weighted (w : ℝ → ℝ) (ρ f : Vec → ℝ) (K : Vec → F) :
    Function.support (weighted w ρ f K) ⊆ segJoin (tsupport ρ) (tsupport f) := by
  intro x hx
  by_contra h
  apply hx
  unfold weighted
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_eq_zero_of_forall_eq_zero fun q hq => ?_
  have he : slab ρ f K q x = 0 := by
    by_contra hn
    exact h (support_slab ρ f K (Ioc_subset_Icc_self hq) hn)
  rw [he, smul_zero]

theorem tsupport_weighted (w : ℝ → ℝ) (hρ : HasCompactSupport ρ)
    (hf : HasCompactSupport f) (K : Vec → F) :
    tsupport (weighted w ρ f K) ⊆ segJoin (tsupport ρ) (tsupport f) :=
  closure_minimal (support_weighted w ρ f K) (isCompact_segJoin hρ hf).isClosed

section Family
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
    {u v : P → Vec → ℝ}

private theorem contDiffOn_slab_family (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u.uncurry (U ×ˢ univ)) (hv : ContDiffOn ℝ ∞ v.uncurry (U ×ˢ univ))
    (hsu : ∀ p ∈ U, tsupport (u p) ⊆ closedBall 0 A)
    (hsv : ∀ p ∈ U, tsupport (v p) ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) :
    ContDiffOn ℝ ∞ (fun q : (P × Vec) × ℝ =>
      slab (u q.1.1) (v q.1.1) K q.2 q.1.2) ((U ×ˢ univ) ×ˢ univ) := by
  let g := fun (q : (P × Vec) × ℝ) z => fiber (u q.1.1) (v q.1.1) K q.2 q.1.2 z
  let T := ((P × Vec) × ℝ) × Vec
  let C : Set Vec := closedBall 0 (A+B)
  have he : ContDiff ℝ ∞ (fun q : T => (q.1.1.1, q.1.1.2 + q.1.2 • q.2)) := by
    unfold T; fun_prop
  have hg : ContDiff ℝ ∞ (fun q : T => (q.1.1.1, q.1.1.2 + (q.1.2-1) • q.2)) := by
    unfold T; fun_prop
  have h : ContDiffOn ℝ ∞ g.uncurry (((U ×ˢ univ) ×ˢ univ) ×ˢ C) := by
    refine ((hu.comp he.contDiffOn ?_).mul (hv.comp hg.contDiffOn ?_)).smul
      (hK.comp contDiff_snd).contDiffOn
    all_goals exact fun _ hq => ⟨hq.1.1.1,mem_univ _⟩
  have hC := isCompact_closedBall (0 : Vec) (A+B)
  refine (ContDiffOn.parametric_integral (μ := volume) (f := g)
    ((hU.prod isOpen_univ).prod isOpen_univ) hC Subset.rfl h hC.measure_lt_top.ne).congr ?_
  intro q hq
  exact slab_eq_setIntegral (hsu _ hq.1.1) (hsv _ hq.1.1) _ _ _

private theorem contDiffOn_weighted_family (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u.uncurry (U ×ˢ univ)) (hv : ContDiffOn ℝ ∞ v.uncurry (U ×ˢ univ))
    (hsu : ∀ p ∈ U, tsupport (u p) ⊆ closedBall 0 A)
    (hsv : ∀ p ∈ U, tsupport (v p) ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) :
    ContDiffOn ℝ ∞ (fun q : P × Vec => weighted w (u q.1) (v q.1) K q.2)
      (U ×ˢ univ) := by
  have h := contDiffOn_slab_family hU hu hv hsu hsv hK
  refine ContDiffOn.parametric_intervalIntegral (f := fun q : P × Vec => fun t =>
    w t • slab (u q.1) (v q.1) K t q.2) (hU.prod isOpen_univ) ?_
  exact ((hw.comp contDiff_snd).contDiffOn.smul h).mono (prod_mono_right (subset_univ _))

private theorem contDiff_slab_family (hu : ContDiff ℝ ∞ u.uncurry) (hv : ContDiff ℝ ∞ v.uncurry)
    (hsu : ∀ p, tsupport (u p) ⊆ closedBall 0 A) (hsv : ∀ p, tsupport (v p) ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (fun q : (P × Vec) × ℝ =>
      slab (u q.1.1) (v q.1.1) K q.2 q.1.2) := by
  simpa [contDiffOn_univ] using contDiffOn_slab_family isOpen_univ hu.contDiffOn hv.contDiffOn
    (fun p _ => hsu p) (fun p _ => hsv p) hK

private theorem contDiff_weighted_family (hu : ContDiff ℝ ∞ u.uncurry) (hv : ContDiff ℝ ∞ v.uncurry)
    (hsu : ∀ p, tsupport (u p) ⊆ closedBall 0 A) (hsv : ∀ p, tsupport (v p) ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun q : P × Vec => weighted w (u q.1) (v q.1) K q.2) := by
  have h := contDiff_slab_family hu hv hsu hsv hK
  exact ((hw.comp contDiff_snd).smul h).parametric_intervalIntegral

end Family

theorem contDiff_slab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (fun q : Vec × ℝ => slab ρ f K q.2 q.1) := by
  have h := contDiff_slab_family (u := fun _ : ℝ => ρ) (v := fun _ : ℝ => f)
    (hρ.comp contDiff_snd) (hf.comp contDiff_snd) (fun _ => hsρ) (fun _ => hsf) hK
  exact h.comp (f := fun q : Vec × ℝ => ((0,q.1),q.2)) (by fun_prop)

theorem contDiff_weighted (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (weighted w ρ f K) := by
  have h := contDiff_slab hρ hf hsρ hsf hK
  exact ((hw.comp contDiff_snd).smul h).parametric_intervalIntegral

end CriticalNS.Bogovskii

end Shard_BogovskiiShear

section Shard_BogovskiiMass

/-! Segment coordinates are given by two Lebesgue-measure-preserving
translations. The L¹ and pointwise bounds of the operator retain the supremum
and integral of K over the displacement ball, respectively. -/

namespace CriticalNS.Bogovskii

open Set Filter Metric MeasureTheory
open scoped ContDiff Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ρ f : Vec → ℝ} {K : Vec → F} {w : ℝ → ℝ} {A B t : ℝ}

@[expose] def endPoints (t : ℝ) : Vec × Vec ≃ᵐ Vec × Vec where
  toFun p := (p.1+t • p.2, p.1+(t-1) • p.2)
  invFun p := ((1-t) • p.1 + t • p.2, p.1-p.2)
  left_inv p := by
    exact Prod.ext (affine_ends _ _ _) (ends_sub _ _ _)
  right_inv p := by
    ext1 <;> dsimp <;> module
  measurable_toFun := by
    change Measurable (fun p : Vec × Vec => (p.1+t • p.2,p.1+(t-1) • p.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : Vec × Vec => ((1-t) • p.1+t • p.2,p.1-p.2))
    fun_prop

theorem measurePreserving_endPoints (t : ℝ) :
    MeasurePreserving (endPoints t) (volume.prod volume) (volume.prod volume) := by
  have hs : MeasurePreserving (fun p : Vec × Vec => (p.1, p.2 + (t-1) • p.1))
      (volume.prod volume) (volume.prod volume) :=
    MeasurePreserving.skew_product (g := fun x y => y + (t-1) • x)
      (MeasurePreserving.id _) (by fun_prop)
      (Eventually.of_forall fun x => map_add_right_eq_self _ _)
  have he : (endPoints t : Vec × Vec → Vec × Vec) =
      (fun p : Vec × Vec => (p.1 + p.2, p.2)) ∘
      (fun p : Vec × Vec => (p.1, p.2 + (t-1) • p.1)) ∘ Prod.swap := by
    funext p
    ext1
    · change p.1 + t • p.2 = p.2 + (p.1 + (t-1) • p.2)
      module
    · rfl
  rw [he]
  exact (measurePreserving_add_prod _ _).comp (hs.comp Measure.measurePreserving_swap)

theorem integral_ends (t : ℝ) (g : Vec × Vec → F)
    (hg : Integrable g (volume.prod volume)) :
    (∫ x, ∫ z, g (x + t • z, x + (t-1) • z)) = ∫ u, ∫ y, g (u,y) := by
  have h := measurePreserving_endPoints t
  rw [← integral_prod g hg, ← h.integral_comp' g]
  exact (integral_prod _ (h.integrable_comp_of_integrable hg)).symm

private theorem integral_ends_mul (t : ℝ) (hρ : Integrable ρ) (hf : Integrable f) :
    (∫ x, ∫ z, ρ (x+t • z) * f (x+(t-1) • z)) = (∫ u, ρ u) * ∫ y, f y := by
  rw [integral_ends t (fun p => ρ p.1 * f p.2) (hρ.mul_prod hf),
    ← integral_prod _ (hρ.mul_prod hf), integral_prod_mul]

private theorem integral_norm_slab (hρ : Integrable ρ) (hf : Integrable f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    {M : ℝ} (hM : 0 ≤ M) (hK : ∀ z, ‖z‖ ≤ A+B → ‖K z‖ ≤ M) (t : ℝ) :
    (∫ x, ‖slab ρ f K t x‖) ≤ ((∫ u, ‖ρ u‖) * ∫ y, ‖f y‖) * M := by
  let g := fun p : Vec × Vec => (‖ρ p.1‖ * ‖f p.2‖) * M
  have hg : Integrable g (volume.prod volume) := (hρ.norm.mul_prod hf.norm).mul_const M
  have he : (∫ u, ∫ y, g (u,y)) = ((∫ u, ‖ρ u‖) * ∫ y, ‖f y‖) * M := by
    rw [← integral_prod g hg]
    unfold g
    rw [integral_mul_const, integral_prod_mul (fun u => ‖ρ u‖) (fun y => ‖f y‖)]
  rw [← he, ← integral_ends t g hg]
  have hp := (measurePreserving_endPoints t).integrable_comp_of_integrable hg
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    hp.integral_prod_left
  filter_upwards [hp.prod_right_ae] with x hx
  refine norm_integral_le_of_norm_le hx (Eventually.of_forall fun z => ?_)
  change ‖fiber ρ f K t x z‖ ≤ (‖ρ (x+t • z)‖ * ‖f (x+(t-1) • z)‖) * M
  by_cases hz : fiber ρ f K t x z = 0
  · rw [hz, norm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM
  · have h := hK z (displacement_le hsρ hsf hz)
    rw [fiber,norm_smul,norm_mul]
    exact mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem norm_slab (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    {U V : ℝ} (hρ : ∀ x, ‖ρ x‖ ≤ U) (hf : ∀ x, ‖f x‖ ≤ V)
    (hK : Continuous K) (t : ℝ) (x : Vec) :
    ‖slab ρ f K t x‖ ≤ (U*V) * ∫ z in closedBall (0 : Vec) (A+B), ‖K z‖ := by
  rw [slab_eq_setIntegral hsρ hsf, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((hK.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).const_mul _)
    (Eventually.of_forall fun z => ?_)
  rw [fiber, norm_smul, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hρ _) (hf _) (norm_nonneg _) ((norm_nonneg _).trans (hρ 0))) (norm_nonneg _)

private theorem norm_slab_const (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    {U V M : ℝ} (hρ : ∀ x, ‖ρ x‖ ≤ U) (hf : ∀ x, ‖f x‖ ≤ V)
    (hK : ∀ z, ‖z‖ ≤ A+B → ‖K z‖ ≤ M) (t : ℝ) (x : Vec) :
    ‖slab ρ f K t x‖ ≤ U*V*M * volume.real (closedBall (0 : Vec) (A+B)) := by
  rw [slab_eq_setIntegral hsρ hsf]
  refine norm_setIntegral_le_of_norm_le_const
    (isCompact_closedBall _ _).measure_lt_top fun z hz => ?_
  rw [fiber,norm_smul,norm_mul]
  rw [mem_closedBall,dist_zero_right] at hz
  have hU := (norm_nonneg _).trans (hρ 0)
  have hV := (norm_nonneg _).trans (hf 0)
  exact mul_le_mul (mul_le_mul (hρ _) (hf _) (norm_nonneg _) hU)
    (hK _ hz) (norm_nonneg _) (mul_nonneg hU hV)

theorem integral_norm_time {G : ℝ → Vec → F} {a b : ℝ} {C : Set Vec}
    (hab : a ≤ b) (hG : Continuous G.uncurry) (hC : IsCompact C)
    (hs : ∀ t ∈ Ioc a b, Function.support (G t) ⊆ C) :
    (∫ x, ‖∫ t in a..b, G t x‖) ≤ ∫ t in a..b, ∫ x, ‖G t x‖ := by
  have hi : Integrable G.uncurry ((volume.restrict (Ioc a b)).prod volume) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure Vec)), Measure.prod_restrict]
    refine IntegrableOn.of_inter_support (measurableSet_Ioc.prod .univ) ?_
    refine (hG.continuousOn.integrableOn_compact ((show IsCompact (Icc a b) from isCompact_Icc).prod hC)).mono_set ?_
    exact fun q hq => ⟨Ioc_subset_Icc_self hq.1.1, hs _ hq.1.1 hq.2⟩
  rw [intervalIntegral.integral_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hab]
  refine le_trans ?_ (integral_integral_swap (f := fun t x => ‖G t x‖) hi.norm).symm.le
  exact integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
    hi.norm.integral_prod_right (Eventually.of_forall fun x => norm_integral_le_integral_norm _)

private theorem norm_weighted_of_uniform (hw : Continuous w) (x : Vec) {C : ℝ}
    (hC : ∀ t ∈ Icc (0:ℝ) 1, ‖slab ρ f K t x‖ ≤ C) :
    ‖weighted w ρ f K x‖ ≤ (∫ t in (0:ℝ)..1, ‖w t‖) * C := by
  rw [weighted, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((hw.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_const C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC _ (Ioc_subset_Icc_self ht)) (norm_nonneg _)

private theorem integral_norm_weighted (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : Continuous w)
    {M : ℝ} (hM : 0 ≤ M) (hKM : ∀ z, ‖z‖ ≤ A+B → ‖K z‖ ≤ M) :
    (∫ x, ‖weighted w ρ f K x‖) ≤ (∫ t in (0:ℝ)..1, ‖w t‖) *
      (((∫ u, ‖ρ u‖) * ∫ y, ‖f y‖) * M) := by
  have hρc : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsρ)
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsf)
  have hc : Continuous (Function.uncurry (fun (t : ℝ) (x : Vec) => w t • slab ρ f K t x)) :=
    (hw.comp continuous_fst).smul
      ((contDiff_slab hρ hf hsρ hsf hK).continuous.comp continuous_swap)
  refine le_trans (integral_norm_time zero_le_one hc (isCompact_segJoin hρc hfc) ?_) ?_
  · intro t ht x hx
    apply support_slab ρ f K (Ioc_subset_Icc_self ht)
    intro he
    exact hx (by simp only [he, smul_zero])
  · rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← integral_mul_const]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
      integral_nonneg (fun _ => norm_nonneg _))
      ((hw.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_const _) ?_
    filter_upwards with t
    simp only [norm_smul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_norm_slab
      (hρ.continuous.integrable_of_hasCompactSupport hρc)
      (hf.continuous.integrable_of_hasCompactSupport hfc) hsρ hsf hM hKM t) (norm_nonneg _)

private theorem norm_weighted (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    {U V : ℝ} (hρ : ∀ x, ‖ρ x‖ ≤ U) (hf : ∀ x, ‖f x‖ ≤ V)
    (hK : Continuous K) (hw : Continuous w) (x : Vec) :
    ‖weighted w ρ f K x‖ ≤ (∫ t in (0:ℝ)..1, ‖w t‖) *
      ((U*V) * ∫ z in closedBall (0 : Vec) (A+B), ‖K z‖) :=
  norm_weighted_of_uniform hw x fun t _ => norm_slab hsρ hsf hρ hf hK t x

theorem integral_norm_weighted_id (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A+B) (hw : Continuous w) :
    (∫ x, ‖weighted w ρ f id x‖) ≤ (∫ t in (0:ℝ)..1, ‖w t‖) *
      (((∫ u, ‖ρ u‖) * ∫ y, ‖f y‖) * (A+B)) :=
  integral_norm_weighted hρ hf hsρ hsf contDiff_id hw hAB (fun _ hz => hz)

theorem integral_weight_one : (∫ _ in (0:ℝ)..1, ‖(1:ℝ)‖) = 1 := by simp

theorem integral_weight_id : (∫ t in (0:ℝ)..1, ‖id t‖) = 1/2 := by
  have h : (∫ t in (0:ℝ)..1, ‖id t‖) = ∫ t in (0:ℝ)..1, t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => Real.norm_of_nonneg ht.1
  rw [h,integral_id]
  norm_num

end CriticalNS.Bogovskii

end Shard_BogovskiiMass

section Shard_BogovskiiScale

/-! Exact moments of the displacement ball and endpoint estimates for the three-dimensionally normalized density. -/

namespace CriticalNS.Bogovskii

open Set Filter Metric MeasureTheory
open scoped ContDiff Topology Real

variable {R A B U V : ℝ} {ρ f : Vec → ℝ} {w : ℝ → ℝ}

/-! First moment of the three-dimensional displacement ball. -/
theorem integral_displacement (hR : 0 ≤ R) :
    (∫ z in closedBall (0 : Vec) R, ‖z‖) = π * R^4 := by
  let g := (Iic R).indicator (fun r => r)
  have he : (closedBall (0 : Vec) R).indicator (fun x => ‖x‖) = fun x => g ‖x‖ := by
    funext x
    simp only [g,indicator,mem_closedBall,dist_zero_right,mem_Iic]
  have h : (∫ r in Ioi (0:ℝ), r^2*g r) = ∫ r in (0:ℝ)..R, r^3 := by
    rw [intervalIntegral.integral_of_le hR, ← Ioi_inter_Iic,
      ← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    by_cases hr : r ∈ Iic R
    · simp only [g,indicator_of_mem hr]
      ring
    · simp only [g,indicator_of_notMem hr,mul_zero]
  rw [← integral_indicator measurableSet_closedBall,he,Hill.radial_integral g,h,integral_pow]
  norm_num
  ring

theorem norm_weighted_id (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 B) (hAB : 0 ≤ A+B)
    (hρ : ∀ x, ‖ρ x‖ ≤ U) (hf : ∀ x, ‖f x‖ ≤ V) (hw : Continuous w) (x : Vec) :
    ‖weighted w ρ f id x‖ ≤ (∫ t in (0:ℝ)..1, ‖w t‖) * ((U*V) * (π*(A+B)^4)) := by
  rw [← integral_displacement hAB]
  exact norm_weighted hsρ hsf hρ hf continuous_id hw x

theorem density_tsupport (hR : 0 < R) :
    tsupport (density hR) = closedBall 0 (R/16) := by
  rw [density,tsupport,Hill.Kernel.support_normed_eq,closure_ball _ (ne_of_gt (Hill.bump _).rOut_pos)]
  rfl

theorem integral_norm_density (hR : 0 < R) : (∫ x, ‖density hR x‖) = 1 := by
  simp_rw [Real.norm_of_nonneg (density_nonneg hR _)]
  exact density_unit hR

@[expose] def densityUpper : ℝ :=
  1 / ∫ y, (Hill.bump (show 0 < (1:ℝ)/16 by norm_num)).raw y

private theorem densityUpper_pos : 0 < densityUpper :=
  div_pos one_pos ((Hill.bump _).integral_pos (μ := volume))

private theorem norm_density (hR : 0 < R) (x : Vec) :
    ‖density hR x‖ ≤ (R^3)⁻¹ * densityUpper := by
  rw [Real.norm_of_nonneg (density_nonneg hR _),density_rescale]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold density densityUpper Hill.Kernel.normed
  refine div_le_div_of_nonneg_right ?_ ((Hill.bump _).integral_pos (μ := volume)).le
  exact ((ContDiffBumpBase.ofInnerProductSpace Vec).mem_Icc 2 _).2

private theorem integral_norm_weighted_density (hR : 0 < R)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 R) (hw : Continuous w) :
    (∫ x, ‖weighted w (density hR) f id x‖) ≤
      (∫ t in (0:ℝ)..1, ‖w t‖) * (17/16) * R * ∫ y, ‖f y‖ := by
  refine le_trans (integral_norm_weighted_id (density_smooth hR) hf
    (density_tsupport hR).subset hs (by positivity) hw) ?_
  rw [integral_norm_density]
  exact le_of_eq (by ring)

private theorem norm_weighted_density (hR : 0 < R) (hs : tsupport f ⊆ closedBall 0 R)
    (hf : ∀ x, ‖f x‖ ≤ V) (hw : Continuous w) (x : Vec) :
    ‖weighted w (density hR) f id x‖ ≤
      (∫ t in (0:ℝ)..1, ‖w t‖) * (densityUpper*π*(17/16)^4) * R * V := by
  refine le_trans (norm_weighted_id (density_tsupport hR).subset hs (by positivity)
    (norm_density hR) hf hw x) ?_
  exact le_of_eq (by field_simp; ring)

private theorem integral_norm_weighted_one (hR : 0 < R)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 R) :
    (∫ x, ‖weighted (fun _ => 1) (density hR) f id x‖) ≤ (17/16) * R * ∫ y, ‖f y‖ := by
  simpa only [integral_weight_one,one_mul] using
    integral_norm_weighted_density hR hf hs (show Continuous (fun _ : ℝ => (1:ℝ)) from continuous_const)

private theorem integral_norm_weighted_time (hR : 0 < R)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 R) :
    (∫ x, ‖weighted id (density hR) f id x‖) ≤ (17/32) * R * ∫ y, ‖f y‖ := by
  have h := integral_norm_weighted_density hR hf hs (show Continuous (id : ℝ → ℝ) from continuous_id)
  rw [integral_weight_id] at h
  exact h.trans_eq (by ring)

end CriticalNS.Bogovskii

end Shard_BogovskiiScale

section Shard_BogovskiiDerivative

/-! For fixed t, x-derivatives fall solely on the two endpoint functions, avoiding differentiation of any singular kernel. -/

namespace CriticalNS.Bogovskii

open Set Filter Metric MeasureTheory
open scoped ContDiff Topology

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ρ f : Vec → ℝ} {K : Vec → F} {w : ℝ → ℝ} {A B : ℝ}

@[expose] def dir (v : Vec) (g : Vec → F) (x : Vec) := fderiv ℝ g x v

theorem contDiff_dir (v : Vec) {g : Vec → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (dir v g) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

theorem tsupport_dir (v : Vec) (g : Vec → F) :
    tsupport (dir v g) ⊆ tsupport g := tsupport_fderiv_apply_subset ℝ v

private theorem contDiff_fiber (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hK : ContDiff ℝ ∞ K) (t : ℝ) :
    ContDiff ℝ ∞ (fun q : Vec × Vec => fiber ρ f K t q.1 q.2) := by
  unfold fiber
  fun_prop

variable [CompleteSpace F] [CompleteSpace G]

private theorem fderiv_slab_map (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (L : (Vec →L[ℝ] F) →L[ℝ] G) (t : ℝ) (x : Vec) :
    L (fderiv ℝ (slab ρ f K t) x) =
      ∫ z in closedBall 0 (A+B), L (fderiv ℝ (fun y => fiber ρ f K t y z) x) := by
  have hC := isCompact_closedBall (0 : Vec) (A+B)
  have h := contDiff_fiber hρ hf hK t
  have hd := hasFDerivAt_integral_of_contDiffOn (x₀ := x) (μ := volume)
    (f := fiber ρ f K t) univ_mem hC hC.measure_lt_top.ne Subset.rfl
    (h.of_le (by simp)).contDiffOn
  rw [show slab ρ f K t = _ from funext (slab_eq_setIntegral hsρ hsf K t),hd.fderiv]
  exact (L.integral_comp_comm
    ((continuous_partial_fderiv h x).continuousOn.integrableOn_compact hC)).symm

private theorem fderiv_weighted_map (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w)
    (L : (Vec →L[ℝ] F) →L[ℝ] G) (x : Vec) :
    L (fderiv ℝ (weighted w ρ f K) x) =
      ∫ t in (0:ℝ)..1, w t • L (fderiv ℝ (slab ρ f K t) x) := by
  have hs := contDiff_slab hρ hf hsρ hsf hK
  have h : ContDiff ℝ ∞ (fun p : Vec × ℝ => w p.2 • slab ρ f K p.2 p.1) :=
    (hw.comp contDiff_snd).smul hs
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (x₀ := x) (μ := volume)
    (a := 0) (b := 1) (f := fun y t => w t • slab ρ f K t y) univ_mem
    (h.of_le (by simp)).contDiffOn
  unfold weighted
  rw [hd.fderiv,← L.intervalIntegral_comp_comm
    ((continuous_partial_fderiv h x).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have ht : ContDiff ℝ ∞ (slab ρ f K t) := hs.comp (contDiff_id.prodMk contDiff_const)
  change L (fderiv ℝ (w t • slab ρ f K t) x) = _
  rw [((ht.differentiable (by simp) x).hasFDerivAt.const_smul (w t)).fderiv,map_smul]

omit [CompleteSpace F] in
private theorem dir_fiber (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f) (K : Vec → F)
    (v : Vec) (t : ℝ) (x z : Vec) :
    dir v (fun y => fiber ρ f K t y z) x =
      fiber ρ (dir v f) K t x z + fiber (dir v ρ) f K t x z := by
  have h₁ : DifferentiableAt ℝ (fun y => ρ (y+t • z)) x :=
    (hρ.differentiable (by simp) _).comp x (by fun_prop)
  have h₂ : DifferentiableAt ℝ (fun y => f (y+(t-1) • z)) x :=
    (hf.differentiable (by simp) _).comp x (by fun_prop)
  unfold dir fiber
  rw [fderiv_smul_const (h₁.fun_mul h₂),fderiv_fun_mul h₁ h₂,fderiv_comp_add_right,
    fderiv_comp_add_right,ContinuousLinearMap.smulRight_apply,add_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    add_smul,mul_comm (f _)]

omit [CompleteSpace F] in
private theorem integrableOn_fiber (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hK : ContDiff ℝ ∞ K) (t : ℝ) (x : Vec) (R : ℝ) :
    IntegrableOn (fiber ρ f K t x) (closedBall (0:Vec) R) := by
  have hc : Continuous (fiber ρ f K t x) :=
    (contDiff_fiber hρ hf hK t).continuous.comp (continuous_const.prodMk continuous_id)
  exact hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

theorem dir_slab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (v : Vec) (t : ℝ) (x : Vec) :
    dir v (slab ρ f K t) x =
      slab ρ (dir v f) K t x + slab (dir v ρ) f K t x := by
  have h := fderiv_slab_map hρ hf hsρ hsf hK (ContinuousLinearMap.apply ℝ F v) t x
  change dir v (slab ρ f K t) x =
    ∫ z in closedBall 0 (A+B), dir v (fun y => fiber ρ f K t y z) x at h
  rw [h,slab_eq_setIntegral hsρ ((tsupport_dir v f).trans hsf),
    slab_eq_setIntegral ((tsupport_dir v ρ).trans hsρ) hsf]
  simp_rw [dir_fiber hρ hf]
  exact integral_add (integrableOn_fiber hρ (contDiff_dir v hf) hK t x _)
    (integrableOn_fiber (contDiff_dir v hρ) hf hK t x _)

omit [CompleteSpace F] in
theorem continuous_slab_time (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (x : Vec) : Continuous (fun t => slab ρ f K t x) :=
  (contDiff_slab hρ hf hsρ hsf hK).continuous.comp (continuous_const.prodMk continuous_id)

theorem dir_weighted (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) (v x : Vec) :
    dir v (weighted w ρ f K) x =
      weighted w ρ (dir v f) K x + weighted w (dir v ρ) f K x := by
  have h := fderiv_weighted_map hρ hf hsρ hsf hK hw (ContinuousLinearMap.apply ℝ F v) x
  change dir v (weighted w ρ f K) x = ∫ t in (0:ℝ)..1,
    w t • dir v (slab ρ f K t) x at h
  rw [h]
  simp_rw [dir_slab hρ hf hsρ hsf hK,smul_add]
  exact intervalIntegral.integral_add
    ((hw.continuous.smul (continuous_slab_time hρ (contDiff_dir v hf) hsρ
      ((tsupport_dir v f).trans hsf) hK x)).intervalIntegrable _ _)
    ((hw.continuous.smul (continuous_slab_time (contDiff_dir v hρ) hf
      ((tsupport_dir v ρ).trans hsρ) hsf hK x)).intervalIntegrable _ _)

end CriticalNS.Bogovskii

end Shard_BogovskiiDerivative

section Shard_BogovskiiDivergence

/-! For fixed displacement, the divergence is the t-derivative of the product of endpoint densities, yielding two mass terms at the two endpoints. -/

namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff

variable {ρ f : Vec → ℝ} {A B R : ℝ}

private def flux (ρ f : Vec → ℝ) (x : Vec) (t : ℝ) (z : Vec) :=
  ρ (x+t • z) * dir z f (x+(t-1) • z) + f (x+(t-1) • z) * dir z ρ (x+t • z)

private theorem continuous_flux (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (x : Vec) : Continuous (flux ρ f x).uncurry := by
  have hρ' := hρ.continuous_fderiv (by simp)
  have hf' := hf.continuous_fderiv (by simp)
  have h₁ := hρ.continuous
  have h₂ := hf.continuous
  unfold Function.uncurry flux dir
  fun_prop

private theorem hasDerivAt_flux (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (x z : Vec) (t : ℝ) :
    HasDerivAt (fun s => ρ (x+s • z) * f (x+(s-1) • z)) (flux ρ f x t z) t := by
  have h₁ : HasDerivAt (fun s : ℝ => x+s • z) z t := by
    simpa using ((hasDerivAt_id' t).smul_const z).const_add x
  have h₂ : HasDerivAt (fun s : ℝ => x+(s-1) • z) z t := by
    simpa using (((hasDerivAt_id' t).sub_const 1).smul_const z).const_add x
  have hρ' := (hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h₁
  have hf' := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h₂
  refine (hρ'.mul hf').congr_deriv ?_
  simp only [flux,dir,Function.comp_apply]
  ring

private theorem trace_fiber (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (x z : Vec) (t : ℝ) :
    traceCLM ℝ Vec (fderiv ℝ (fun y => fiber ρ f id t y z) x) = flux ρ f x t z := by
  have h₁ : DifferentiableAt ℝ (fun y => ρ (y+t • z)) x :=
    (hρ.differentiable (by simp) _).comp x (by fun_prop)
  have h₂ : DifferentiableAt ℝ (fun y => f (y+(t-1) • z)) x :=
    (hf.differentiable (by simp) _).comp x (by fun_prop)
  have he (L : Vec →L[ℝ] ℝ) : traceCLM ℝ Vec (L.smulRight z) = L z := by
    change LinearMap.trace ℝ Vec (L.toLinearMap.smulRight z) = _
    exact LinearMap.trace_smulRight _ _
  unfold fiber
  rw [id_eq,fderiv_smul_const (h₁.fun_mul h₂),he,fderiv_fun_mul h₁ h₂,
    fderiv_comp_add_right,fderiv_comp_add_right,add_apply,smul_apply,smul_apply]
  rfl

private theorem integral_endpoint (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hsf : tsupport f ⊆ closedBall 0 B) (x : Vec) (t : ℝ) :
    (∫ z in closedBall 0 (A+B), ρ (x+t • z) * f (x+(t-1) • z)) =
     ∫ z, ρ (x+t • z) * f (x+(t-1) • z) := by
  simpa only [slab, fiber, smul_eq_mul,mul_one] using
    (slab_eq_setIntegral hsρ hsf (fun _ => (1:ℝ)) t x).symm

theorem div_weighted_one (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (x : Vec) :
    LinearMap.trace ℝ Vec (fderiv ℝ (weighted (fun _ => 1) ρ f id) x).toLinearMap =
      (∫ z, ρ z) * f x - ρ x * ∫ z, f z := by
  let C := closedBall (0 : Vec) (A+B)
  have hC : IsCompact C := isCompact_closedBall _ _
  have hc := continuous_flux hρ hf x
  have hI : Integrable (flux ρ f x).uncurry
      ((volume.restrict (uIoc (0:ℝ) 1)).prod (volume.restrict C)) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod hC)).mono_set
      (prod_mono_left uIoc_subset_uIcc)
  have hut (z : Vec) : (∫ t in (0:ℝ)..1, flux ρ f x t z) =
      ρ (x+(1:ℝ) • z) * f (x+((1:ℝ)-1) • z) -
      ρ (x+(0:ℝ) • z) * f (x+((0:ℝ)-1) • z) := by
    have ht : Continuous (fun t => flux ρ f x t z) :=
      hc.comp (continuous_id.prodMk continuous_const)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_flux hρ hf x z t) (ht.intervalIntegrable _ _)
  have hEnd (t : ℝ) :
      IntegrableOn (fun z => ρ (x+t • z) * f (x+(t-1) • z)) C := by
    have h₁ := hρ.continuous
    have h₂ := hf.continuous
    exact ContinuousOn.integrableOn_compact hC (by fun_prop)
  rw [← traceCLM_apply, fderiv_weighted_map hρ hf hsρ hsf contDiff_id contDiff_const]
  simp_rw [one_smul,fderiv_slab_map hρ hf hsρ hsf contDiff_id,trace_fiber hρ hf]
  rw [intervalIntegral_integral_swap hI]
  simp_rw [hut]
  rw [integral_sub (hEnd 1) (hEnd 0),integral_endpoint hsρ hsf,integral_endpoint hsρ hsf]
  simp only [sub_self,zero_sub,one_smul,zero_smul,neg_smul,add_zero,← sub_eq_add_neg]
  rw [integral_mul_const,integral_const_mul,integral_add_left_eq_self,integral_sub_left_eq_self]

private theorem div_weighted_density (hR : 0 < R) (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ closedBall 0 R) (x : Vec) :
    LinearMap.trace ℝ Vec (fderiv ℝ (weighted (fun _ => 1) (density hR) f id) x).toLinearMap =
      f x - density hR x * ∫ z, f z := by
  rw [div_weighted_one (density_smooth hR) hf (density_tsupport hR).subset hs,
    density_unit,one_mul]

end CriticalNS.Bogovskii

end Shard_BogovskiiDivergence

section Shard_BogovskiiParts

/-! Integrates by parts solely in the displacement variable z, retaining both factors t and 1 − t. -/
namespace CriticalNS.Bogovskii
open Set Filter Metric MeasureTheory
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ρ f : Vec → ℝ} {K : Vec → F} {A B t : ℝ}

theorem integrable_fiber (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (t : ℝ) (x : Vec) : Integrable (fiber ρ f K t x) := by
  exact (integrableOn_fiber hρ hf hK t x (A+B)).integrable_of_forall_notMem_eq_zero
    (fiber_eq_zero hsρ hsf K t x)

private theorem integrable_slab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (ht : t ∈ Icc (0:ℝ) 1) : Integrable (slab ρ f K t) := by
  have hρc : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsρ)
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsf)
  have hc : Continuous (slab ρ f K t) := (contDiff_slab hρ hf hsρ hsf hK).continuous.comp
    (continuous_id.prodMk continuous_const)
  exact hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_segJoin hρc hfc)
      (support_slab ρ f K ht))

theorem dir_shift (hf : ContDiff ℝ ∞ f) (v x z : Vec) (t : ℝ) :
    dir v (fun y => f (x+t • y)) z = t * dir v f (x+t • z) := by
  have ha : HasFDerivAt (fun y => x+t • y) (t • ContinuousLinearMap.id ℝ Vec) z :=
    ((hasFDerivAt_id z).const_smul t).const_add x
  unfold dir
  change fderiv ℝ (f ∘ fun y => x+t • y) z v = _
  rw [((hf.differentiable (by simp) _).hasFDerivAt.comp z ha).fderiv]
  simp [smul_eq_mul]

private theorem dir_shift_smul_id (hρ : ContDiff ℝ ∞ ρ) (v x z : Vec) (t : ℝ) :
    dir v (fun y => ρ (x+t • y) • y) z =
      ρ (x+t • z) • v + (t * dir v ρ (x+t • z)) • z := by
  have h : DifferentiableAt ℝ (fun y => ρ (x+t • y)) z :=
    (hρ.differentiable (by simp) _).comp z (by fun_prop)
  rw [← dir_shift hρ]
  unfold dir
  change fderiv ℝ ((fun y : Vec => ρ (x+t • y)) • (id : Vec → Vec)) z v = _
  rw [(h.hasFDerivAt.smul (hasFDerivAt_id z)).fderiv]
  simp

theorem slab_parts (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (v : Vec) (t : ℝ) (x : Vec) :
    (1-t) • slab ρ (dir v f) id t x =
      slab ρ f (fun _ => v) t x + t • slab (dir v ρ) f id t x := by
  let a := fun z : Vec => f (x+(t-1) • z)
  let b := fun z : Vec => ρ (x+t • z) • z
  have ha : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have hb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have ha' : (fun z => fderiv ℝ a z v • b z) =
      fun z => (t-1) • fiber ρ (dir v f) id t x z := by
    funext z
    change dir v a z • b z = _
    unfold a b
    rw [dir_shift hf]
    simp only [fiber, id_eq,smul_smul]
    ring_nf
  have hb' : (fun z => a z • fderiv ℝ b z v) =
      fun z => fiber ρ f (fun _ => v) t x z + t • fiber (dir v ρ) f id t x z := by
    funext z
    change a z • dir v b z = _
    unfold a b
    rw [dir_shift_smul_id hρ]
    simp only [fiber, id_eq, smul_add, smul_smul]
    ring_nf
  have hab : (fun z => a z • b z) = fiber ρ f id t x := by
    funext z
    simp only [a,b,fiber,id_eq,smul_smul,mul_comm]
  have h₁ := integrable_fiber hρ (contDiff_dir v hf) hsρ
    ((tsupport_dir v f).trans hsf) contDiff_id t x
  have h₂ := integrable_fiber hρ hf hsρ hsf
    (show ContDiff ℝ ∞ (fun _ : Vec => v) from contDiff_const) t x
  have h₃ := integrable_fiber (contDiff_dir v hρ) hf
    ((tsupport_dir v ρ).trans hsρ) hsf contDiff_id t x
  have hp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (f := a) (g := b)
    (v := v) (μ := volume) (by rw [ha']; exact h₁.smul (t-1))
    (by rw [hb']; exact h₂.add (h₃.smul t))
    (by rw [hab]; exact integrable_fiber hρ hf hsρ hsf contDiff_id t x)
    (fun z _ => ha.differentiable (by simp) z) (fun z _ => hb.differentiable (by simp) z)
  rw [ha', hb', integral_add h₂ (show Integrable (fun z => t • fiber (dir v ρ) f id t x z) from h₃.smul t), integral_smul, integral_smul,
    ← neg_smul, neg_sub] at hp
  exact hp.symm

/-! L¹ mass in physical Euclidean coordinates. -/
@[expose] def mass (g : Vec → F) : ℝ := ∫ x, ‖g x‖

omit [NormedSpace ℝ F] in
theorem mass_nonneg (g : Vec → F) : 0 ≤ mass g := integral_nonneg fun _ => norm_nonneg _

omit [NormedSpace ℝ F] in
theorem mass_add_le {g h : Vec → F} (hg : Integrable g) (hh : Integrable h) :
    mass (g+h) ≤ mass g + mass h := by
  unfold mass
  rw [← integral_add hg.norm hh.norm]
  exact integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
    (hg.norm.add hh.norm) (Eventually.of_forall fun x => norm_add_le _ _)

theorem mass_smul (c : ℝ) (g : Vec → F) : mass (c • g) = ‖c‖ * mass g := by
  simp only [mass,Pi.smul_apply,norm_smul,integral_const_mul]

omit [NormedSpace ℝ F] in
theorem integrable_supported {g : Vec → F} (hg : Continuous g)
    (hs : tsupport g ⊆ closedBall 0 A) : Integrable g :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hs))

private theorem mass_slab_near (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A+B) (v : Vec) (t : ℝ) :
    mass (slab ρ (dir v f) id t) ≤ (mass ρ * mass (dir v f)) * (A+B) :=
  integral_norm_slab (integrable_supported hρ.continuous hsρ)
    (integrable_supported (contDiff_dir v hf).continuous ((tsupport_dir v f).trans hsf))
    hsρ ((tsupport_dir v f).trans hsf) hAB (fun _ hz => hz) t

private theorem mass_slab_far (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A+B) (v : Vec) (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t) * mass (slab ρ (dir v f) id t) ≤
      (mass ρ * ‖v‖ + t * (A+B) * mass (dir v ρ)) * mass f := by
  have hvs := (tsupport_dir v ρ).trans hsρ
  have he : (1-t) • slab ρ (dir v f) id t =
      slab ρ f (fun _ => v) t + t • slab (dir v ρ) f id t :=
    funext (slab_parts hρ hf hsρ hsf v t)
  have h₀ : ContDiff ℝ ∞ (fun _ : Vec => v) := contDiff_const
  have h₁ := integrable_slab hρ hf hsρ hsf h₀ ht
  have h₂ := integrable_slab (contDiff_dir v hρ) hf hvs hsf contDiff_id ht
  have h := mass_add_le h₁ (h₂.smul t)
  rw [← he,mass_smul,mass_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
    Real.norm_of_nonneg ht.1] at h
  have hu : mass (slab ρ f (fun _ => v) t) ≤ (mass ρ * mass f) * ‖v‖ :=
    integral_norm_slab (integrable_supported hρ.continuous hsρ)
      (integrable_supported hf.continuous hsf) hsρ hsf (norm_nonneg _) (fun _ _ => le_rfl) t
  have hv : mass (slab (dir v ρ) f id t) ≤ (mass (dir v ρ) * mass f) * (A+B) :=
    integral_norm_slab (integrable_supported (contDiff_dir v hρ).continuous hvs)
      (integrable_supported hf.continuous hsf) hvs hsf hAB (fun _ hz => hz) t
  exact (h.trans (add_le_add hu (mul_le_mul_of_nonneg_left hv ht.1))).trans_eq (by ring)

end CriticalNS.Bogovskii

end Shard_BogovskiiParts

section Shard_BogovskiiDirections

/-! Ordered directional derivatives and scaling of the normalized density, taking the exact derivative mass at unit scale as the constant. -/
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Vec → F} {R : ℝ}

@[expose] def dirs : List Vec → (Vec → F) → Vec → F
  | [] => id
  | v :: l => fun f => dir v (dirs l f)

theorem dirs_nil (g : Vec → F) : dirs [] g = g := rfl

theorem dirs_cons (v : Vec) (l : List Vec) (g : Vec → F) :
    dirs (v::l) g = dir v (dirs l g) := rfl

theorem contDiff_dirs (hg : ContDiff ℝ ∞ g) (l : List Vec) : ContDiff ℝ ∞ (dirs l g) := by
  induction l with
  | nil => exact hg
  | cons v _ ih => exact contDiff_dir v ih

theorem tsupport_dirs (g : Vec → F) (l : List Vec) : tsupport (dirs l g) ⊆ tsupport g := by
  induction l with
  | nil => exact Subset.rfl
  | cons v _ ih => exact (tsupport_dir v _).trans ih

theorem norm_iterated_dirs (hg : ContDiff ℝ ∞ g) (l : List Vec) (n : ℕ) (x : Vec) :
    ‖iteratedFDeriv ℝ n (dirs l g) x‖ ≤
      (l.map norm).prod * ‖iteratedFDeriv ℝ (n+l.length) g x‖ := by
  induction l generalizing n with
  | nil => simp [dirs]
  | cons v l ih =>
    have hd : ContDiff ℝ ∞ (fderiv ℝ (dirs l g)) :=
      (contDiff_dirs hg l).fderiv_right (by simp)
    have h := norm_iteratedFDeriv_clm_apply_const (c := v) (n := n) (x := x)
      hd.contDiffAt (by simp)
    rw [norm_iteratedFDeriv_fderiv] at h
    refine (h.trans (mul_le_mul_of_nonneg_left (ih (n+1)) (norm_nonneg _))).trans_eq ?_
    simp only [List.map_cons,List.prod_cons,List.length_cons,mul_assoc]
    rw [show n+1+l.length = n+(l.length+1) by omega]

theorem norm_dirs (hg : ContDiff ℝ ∞ g) (l : List Vec) (x : Vec) :
    ‖dirs l g x‖ ≤ (l.map norm).prod * ‖iteratedFDeriv ℝ l.length g x‖ := by
  have h := norm_iterated_dirs hg l 0 x
  rw [norm_iteratedFDeriv_zero,Nat.zero_add] at h
  exact h

theorem norm_dirs_unit (hg : ContDiff ℝ ∞ g) {l : List Vec}
    (hl : ∀ v ∈ l, ‖v‖ ≤ 1) (x : Vec) : ‖dirs l g x‖ ≤ ‖iteratedFDeriv ℝ l.length g x‖ := by
  have hm : (l.map norm).prod ≤ 1 := by
    induction l with
    | nil => exact le_rfl
    | cons v l ih =>
      rw [List.map_cons,List.prod_cons]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))).trans
        (hl _ List.mem_cons_self)
  exact (norm_dirs hg l x).trans (mul_le_of_le_one_left (norm_nonneg _) hm)

@[expose] def densityMass (n : ℕ) : ℝ := mass (iteratedFDeriv ℝ n (density zero_lt_one))

theorem densityMass_nonneg (n : ℕ) : 0 ≤ densityMass n := mass_nonneg _

private theorem densityMass_zero : densityMass 0 = 1 := by
  simp only [densityMass,mass,norm_iteratedFDeriv_zero,integral_norm_density]

theorem norm_density_deriv (hR : 0 < R) (n : ℕ) (x : Vec) :
    ‖iteratedFDeriv ℝ n (density hR) x‖ =
      ((R^3)⁻¹ * (R^n)⁻¹) * ‖iteratedFDeriv ℝ n (density zero_lt_one) (R⁻¹ • x)‖ := by
  have hd : ContDiff ℝ n (density zero_lt_one) := (density_smooth _).of_le (by simp)
  have hg : ContDiff ℝ n (fun y => density zero_lt_one (R⁻¹ • y)) :=
    hd.comp (contDiff_id.const_smul _)
  rw [show density hR = (R^3)⁻¹ • (fun y => density zero_lt_one (R⁻¹ • y)) from
    funext (density_rescale hR),iteratedFDeriv_const_smul_apply hg.contDiffAt,
    iteratedFDeriv_comp_const_smul _ hd,norm_smul,norm_smul,inv_pow,
    Real.norm_of_nonneg (by positivity : 0 ≤ (R^3)⁻¹),
    Real.norm_of_nonneg (by positivity : 0 ≤ (R^n)⁻¹),mul_assoc]

private theorem mass_density_deriv (hR : 0 < R) (n : ℕ) :
    mass (iteratedFDeriv ℝ n (density hR)) = (R^n)⁻¹ * densityMass n := by
  unfold densityMass mass
  simp_rw [norm_density_deriv hR n]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y => ‖iteratedFDeriv ℝ n (density zero_lt_one) y‖) hR.le]
  simp only [Vec,Axis,finrank_euclideanSpace_fin,smul_eq_mul]
  field_simp

theorem mass_density_dirs (hR : 0 < R) {l : List Vec}
    (hl : ∀ v ∈ l, ‖v‖ ≤ 1) :
    mass (dirs l (density hR)) ≤ (R^l.length)⁻¹ * densityMass l.length := by
  rw [← mass_density_deriv hR]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
  · exact (integrable_supported
      ((density_smooth hR).continuous_iteratedFDeriv (by simp))
      ((tsupport_iteratedFDeriv_subset _).trans (density_tsupport hR).subset)).norm
  · exact Filter.Eventually.of_forall (norm_dirs_unit (density_smooth _) hl)

theorem mass_density_dir (hR : 0 < R) {v : Vec} (hv : ‖v‖ ≤ 1) :
    mass (dir v (density hR)) ≤ R⁻¹ * densityMass 1 := by
  simpa only [dirs_cons,dirs_nil,List.length_cons,List.length_nil,Nat.zero_add,pow_one] using
    mass_density_dirs (l := [v]) hR (by simpa only [List.mem_singleton,forall_eq] using hv)

theorem mass_density_dir_dir (hR : 0 < R) {v u : Vec} (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    mass (dir u (dir v (density hR))) ≤ (R^2)⁻¹ * densityMass 2 := by
  exact mass_density_dirs (l := [u,v]) hR (by simp [hu,hv])

@[expose] def densityTop (n : ℕ) : ℝ :=
  sSup (Set.range (fun y => ‖iteratedFDeriv ℝ n (density zero_lt_one) y‖))

theorem le_densityTop (n : ℕ) (x : Vec) :
    ‖iteratedFDeriv ℝ n (density zero_lt_one) x‖ ≤ densityTop n := by
  have hs : HasCompactSupport (iteratedFDeriv ℝ n (density zero_lt_one)) :=
    HasCompactSupport.of_support_subset_isCompact (density_compact zero_lt_one).isCompact
      ((subset_tsupport _).trans (tsupport_iteratedFDeriv_subset n))
  have hc : Continuous (iteratedFDeriv ℝ n (density zero_lt_one)) :=
    (density_smooth zero_lt_one).continuous_iteratedFDeriv (by simp)
  have h : IsCompact (Set.range (fun y => ‖iteratedFDeriv ℝ n (density zero_lt_one) y‖)) :=
    (hs.comp_left (g := fun z => ‖z‖) norm_zero).isCompact_range hc.norm
  exact le_csSup h.bddAbove ⟨x,rfl⟩

theorem densityTop_nonneg (n : ℕ) : 0 ≤ densityTop n :=
  (norm_nonneg _).trans (le_densityTop n 0)

theorem norm_density_dirs (hR : 0 < R) {l : List Vec}
    (hl : ∀ v ∈ l, ‖v‖ ≤ 1) (x : Vec) :
    ‖dirs l (density hR) x‖ ≤ ((R^3)⁻¹ * (R^l.length)⁻¹) * densityTop l.length := by
  refine (norm_dirs_unit (density_smooth hR) hl x).trans ?_
  rw [norm_density_deriv]
  exact mul_le_mul_of_nonneg_left (le_densityTop _ _) (by positivity)

end CriticalNS.Bogovskii

end Shard_BogovskiiDirections

section Shard_BogovskiiLog

/-! Split estimate in the time parameter; the far-range integral of t/(1 − t) retains the exact factor log(1/δ) − 1 + δ. -/
namespace CriticalNS.Bogovskii

open Set Metric MeasureTheory
open scoped ContDiff Topology

variable {δ J H N : ℝ} {ρ f : Vec → ℝ} {A B : ℝ} {w : ℝ → ℝ}

/-! The splitting parameter δ may be chosen independently; J corresponds to derivatives of the displacement factor and H to derivatives of the density. -/
private theorem split_log_bound {g : ℝ → ℝ}
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hg : IntervalIntegrable g volume 0 1)
    (hfar : ∀ t ∈ Icc 0 (1-δ), (1-t) * g t ≤ J + t*H)
    (hnear : ∀ t ∈ Icc (1-δ) 1, g t ≤ N) :
    (∫ t in (0:ℝ)..1, g t) ≤
      Real.log (1/δ) * J + (Real.log (1/δ) - 1 + δ) * H + δ * N := by
  have hlo : 0 ≤ 1-δ := sub_nonneg.mpr h₁
  have hhi : 1-δ ≤ 1 := sub_le_self _ hδ.le
  have ha : IntervalIntegrable g volume 0 (1-δ) := hg.mono_set (by
    rw [uIcc_of_le hlo,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hhi)
  have hb : IntervalIntegrable g volume (1-δ) 1 := hg.mono_set (by
    rw [uIcc_of_le hhi,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hlo le_rfl)
  have hpos (t : ℝ) (ht : t ∈ Icc 0 (1-δ)) : 0 < 1-t := by linarith [ht.2]
  have hi : IntervalIntegrable (fun t : ℝ => (1-t)⁻¹) volume 0 (1-δ) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlo]
    exact (continuousOn_const.sub continuousOn_id).inv₀ (fun t ht => (hpos t ht).ne')
  have hA : (∫ t in (0:ℝ)..1-δ, g t) ≤
      ∫ t in (0:ℝ)..1-δ, (1-t)⁻¹ * (J+H) - H := by
    refine intervalIntegral.integral_mono_on hlo ha
      ((hi.mul_const _).sub intervalIntegrable_const) ?_
    intro t ht
    rw [le_sub_iff_add_le,le_inv_mul_iff₀ (hpos t ht)]
    linarith [hfar t ht]
  have hB : (∫ t in (1-δ)..1, g t) ≤ ∫ _ in (1-δ)..1, N :=
    intervalIntegral.integral_mono_on hhi hb intervalIntegrable_const hnear
  have he : (∫ t in (0:ℝ)..1-δ, (1-t)⁻¹) = Real.log (1/δ) := by
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t⁻¹) 1,
      sub_sub_cancel,sub_zero,integral_inv_of_pos hδ zero_lt_one]
  rw [← intervalIntegral.integral_add_adjacent_intervals ha hb]
  refine (add_le_add hA hB).trans_eq ?_
  rw [intervalIntegral.integral_sub (hi.mul_const _) intervalIntegrable_const,
    intervalIntegral.integral_mul_const, he, intervalIntegral.integral_const,
    intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  ring

private theorem intervalIntegrable_mass {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ → Vec → F} {C : Set Vec} (hG : Continuous G.uncurry)
    (hC : IsCompact C) (hs : ∀ t ∈ Ioc (0:ℝ) 1, Function.support (G t) ⊆ C) :
    IntervalIntegrable (fun t => mass (G t)) volume 0 1 := by
  have hi : Integrable G.uncurry ((volume.restrict (Ioc 0 1)).prod volume) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure Vec)),Measure.prod_restrict]
    refine IntegrableOn.of_inter_support (measurableSet_Ioc.prod .univ) ?_
    have hI : IsCompact (Icc (0:ℝ) 1) := isCompact_Icc
    refine (hG.continuousOn.integrableOn_compact (hI.prod hC)).mono_set ?_
    exact fun q hq => ⟨Ioc_subset_Icc_self hq.1.1,hs _ hq.1.1 hq.2⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hi.norm.integral_prod_left

/-- Logarithmic estimate for a single input derivative, shared by both weights 1 and t while retaining arbitrary directional norms. -/
theorem mass_weighted_dir_input (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A+B) (hw : Continuous w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (v : Vec) :
    mass (weighted w ρ (dir v f) id) ≤
      Real.log (1/δ) * (mass ρ * ‖v‖ * mass f) +
      (Real.log (1/δ) - 1 + δ) * ((A+B) * mass (dir v ρ) * mass f) +
      δ * (mass ρ * mass (dir v f) * (A+B)) := by
  let G := fun t => w t • slab ρ (dir v f) id t
  have hs := (tsupport_dir v f).trans hsf
  have hc : Continuous G.uncurry :=
    (hw.comp continuous_fst).smul
      ((contDiff_slab hρ (contDiff_dir v hf) hsρ hs contDiff_id).continuous.comp continuous_swap)
  have hρc : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsρ)
  have hfc : HasCompactSupport (dir v f) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hs)
  have hS (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      Function.support (G t) ⊆ segJoin (tsupport ρ) (tsupport (dir v f)) := by
    intro x hx
    refine support_slab ρ (dir v f) id (Ioc_subset_Icc_self ht) ?_
    intro he
    exact hx (by simp only [G,Pi.smul_apply,he,smul_zero])
  have hC := isCompact_segJoin hρc hfc
  have hbound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      mass (G t) ≤ mass (slab ρ (dir v f) id t) := by
    unfold G
    rw [mass_smul]
    exact mul_le_of_le_one_left (mass_nonneg _) (hw₁ _ ht)
  refine (integral_norm_time zero_le_one hc hC hS).trans
    (split_log_bound hδ h₁ (intervalIntegrable_mass hc hC hS) ?_ ?_)
  · intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans (sub_le_self _ hδ.le)⟩
    refine (mul_le_mul_of_nonneg_left (hbound _ ht') (sub_nonneg.mpr ht'.2)).trans ?_
    exact (mass_slab_far hρ hf hsρ hsf hAB v ht').trans_eq (by ring)
  · intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨(sub_nonneg.mpr h₁).trans ht.1,ht.2⟩
    exact (hbound _ ht').trans (mass_slab_near hρ hf hsρ hsf hAB v t)

private theorem integrable_weighted {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Vec → F} (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) :
    Integrable (weighted w ρ f K) := by
  have hρc : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsρ)
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsf)
  exact (contDiff_weighted hρ hf hsρ hsf hK hw).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_segJoin hρc hfc)
      (support_weighted w ρ f K))

private theorem mass_dir_weighted_le (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hw : ContDiff ℝ ∞ w) (v : Vec) :
    mass (dir v (weighted w ρ f id)) ≤
      mass (weighted w ρ (dir v f) id) + mass (weighted w (dir v ρ) f id) := by
  have he : dir v (weighted w ρ f id) =
      weighted w ρ (dir v f) id + weighted w (dir v ρ) f id :=
    funext (dir_weighted hρ hf hsρ hsf contDiff_id hw v)
  rw [he]
  exact mass_add_le
    (integrable_weighted hρ (contDiff_dir v hf) hsρ
      ((tsupport_dir v f).trans hsf) contDiff_id hw)
    (integrable_weighted (contDiff_dir v hρ) hf ((tsupport_dir v ρ).trans hsρ)
      hsf contDiff_id hw)

private theorem mass_dir_weighted_raw (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A+B) (hw : ContDiff ℝ ∞ w) (v : Vec) :
    mass (dir v (weighted w ρ f id)) ≤
      (∫ t in (0:ℝ)..1, ‖w t‖) * (A+B) *
        (mass ρ * mass (dir v f) + mass (dir v ρ) * mass f) := by
  refine (mass_dir_weighted_le hρ hf hsρ hsf hw v).trans ?_
  have h := integral_norm_weighted_id hρ (contDiff_dir v hf) hsρ
    ((tsupport_dir v f).trans hsf) hAB hw.continuous
  have h' := integral_norm_weighted_id (contDiff_dir v hρ) hf
    ((tsupport_dir v ρ).trans hsρ) hsf hAB hw.continuous
  exact (add_le_add h h').trans_eq (by unfold mass; ring)

private theorem mass_dir_weighted_log (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hAB : 0 ≤ A+B) (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (v : Vec) :
    mass (dir v (weighted w ρ f id)) ≤
      Real.log (1/δ) * (mass ρ * ‖v‖ * mass f) +
      (Real.log (1/δ) - 1 + δ + (∫ t in (0:ℝ)..1, ‖w t‖)) *
        ((A+B) * mass (dir v ρ) * mass f) +
      δ * (mass ρ * mass (dir v f) * (A+B)) := by
  refine (mass_dir_weighted_le hρ hf hsρ hsf hw v).trans ?_
  have h := mass_weighted_dir_input hρ hf hsρ hsf hAB hw.continuous hw₁ hδ h₁ v
  have h' := integral_norm_weighted_id (contDiff_dir v hρ) hf
    ((tsupport_dir v ρ).trans hsρ) hsf hAB hw.continuous
  exact (add_le_add h h').trans_eq (by unfold mass; ring)

end CriticalNS.Bogovskii

end Shard_BogovskiiLog

section Shard_BogovskiiFirst

/-! Directional-derivative mass after three-dimensional normalization, keeping the lossless and logarithmic bounds separate. -/
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff

variable {ρ f : Vec → ℝ} {v u : Vec} {R s P : ℝ} {w : ℝ → ℝ}

/-- Fixed density constant required for two directional derivatives. -/
@[expose] def profileCost := 1 + densityMass 1 + densityMass 2

@[expose] def inverseCost := (1 + 17/16) * profileCost

private theorem one_le_profileCost : 1 ≤ profileCost := by
  unfold profileCost
  linarith [densityMass_nonneg 1,densityMass_nonneg 2]

private theorem profileCost_pos : 0 < profileCost := zero_lt_one.trans_le one_le_profileCost

theorem inverseCost_pos : 0 < inverseCost := mul_pos (by norm_num) profileCost_pos

private theorem weight_bounds (hw : Continuous w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1) :
    (∫ t in (0:ℝ)..1, ‖w t‖) ∈ Icc (0:ℝ) 1 := by
  refine ⟨intervalIntegral.integral_nonneg zero_le_one (fun _ _ => norm_nonneg _),?_⟩
  refine (intervalIntegral.integral_mono_on zero_le_one (hw.norm.intervalIntegrable _ _)
    intervalIntegrable_const hw₁).trans_eq ?_
  simp

theorem mass_profile_raw (hR : 0 < R) (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 (R/16)) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hP : mass ρ ≤ P) (hP' : mass (dir v ρ) ≤ R⁻¹ * P) :
    mass (dir v (weighted w ρ f id)) ≤
      (1+17/16)*P * (R * mass (dir v f) + mass f) := by
  have hpos := (mass_nonneg _).trans hP
  have h₁ := mass_nonneg f
  have h₂ := mass_nonneg (dir v f)
  have h₃ := mass_nonneg ρ
  have h₄ := mass_nonneg (dir v ρ)
  have hW := (weight_bounds hw.continuous hw₁).2
  refine (mass_dir_weighted_raw hρ hf hsρ hsf (by positivity) hw v).trans ?_
  calc
    _ ≤ 1 * (R/16+R) * (P * mass (dir v f) + R⁻¹ * P * mass f) := by gcongr
    _ = (17/16)*P * (R * mass (dir v f) + mass f) := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

theorem mass_profile_log (hR : 0 < R) (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 (R/16)) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hP : mass ρ ≤ P) (hP' : mass (dir v ρ) ≤ R⁻¹ * P)
    (hv : ‖v‖ ≤ 1) (hs : 0 < s) (hsR : s ≤ R) :
    mass (dir v (weighted w ρ f id)) ≤
      (1+17/16)*P * ((1+Real.log (R/s)) * mass f + s * mass (dir v f)) := by
  have hpos := (mass_nonneg _).trans hP
  have h₁ := mass_nonneg f
  have h₂ := mass_nonneg (dir v f)
  have h₃ := mass_nonneg ρ
  have h₄ := mass_nonneg (dir v ρ)
  have hW := (weight_bounds hw.continuous hw₁).2
  have hδ := (div_le_one hR).2 hsR
  have hL := Real.log_nonneg ((one_le_div hs).2 hsR)
  have h := mass_dir_weighted_log hρ hf hsρ hsf (by positivity) hw hw₁ (div_pos hs hR) hδ v
  rw [one_div,inv_div] at h
  refine h.trans ?_
  have hc : Real.log (R/s) - 1 + s/R + (∫ t in (0:ℝ)..1, ‖w t‖) ≤ 1 + Real.log (R/s) := by
    linarith
  calc
    _ ≤ (1+Real.log (R/s)) * (P * 1 * mass f) +
        (1+Real.log (R/s)) * ((R/16+R) * (R⁻¹ * P) * mass f) +
        s/R * (P * mass (dir v f) * (R/16+R)) := by
      gcongr
      linarith
    _ = (1+17/16)*P * ((1+Real.log (R/s)) * mass f) + (17/16)*P * (s * mass (dir v f)) := by
      field_simp
      ring
    _ ≤ _ := by
      rw [mul_add ((1+17/16)*P)]
      gcongr
      norm_num

private theorem mass_density_le (hR : 0 < R) : mass (density hR) ≤ profileCost :=
  (integral_norm_density hR).trans_le one_le_profileCost

theorem mass_density_dir_le (hR : 0 < R) (hv : ‖v‖ ≤ 1) :
    mass (dir v (density hR)) ≤ R⁻¹ * profileCost := by
  refine (mass_density_dir hR hv).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold profileCost
  linarith [densityMass_nonneg 2]

theorem mass_density_dir_dir_le (hR : 0 < R) (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    mass (dir u (dir v (density hR))) ≤ R⁻¹ * (R⁻¹ * profileCost) := by
  refine (mass_density_dir_dir hR hv hu).trans ?_
  rw [← mul_assoc,← mul_inv,← sq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold profileCost
  linarith [densityMass_nonneg 1]

theorem mass_first_raw (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    mass (dir v (weighted w (density hR) f id)) ≤
      inverseCost * (R * mass (dir v f) + mass f) :=
  mass_profile_raw hR (density_smooth hR) hf (density_tsupport hR).subset hsf
    hw hw₁ (mass_density_le hR) (mass_density_dir_le hR hv)

theorem mass_first_log (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) (hs : 0 < s) (hsR : s ≤ R) :
    mass (dir v (weighted w (density hR) f id)) ≤
      inverseCost * ((1 + Real.log (R/s)) * mass f + s * mass (dir v f)) :=
  mass_profile_log hR (density_smooth hR) hf (density_tsupport hR).subset hsf
    hw hw₁ (mass_density_le hR) (mass_density_dir_le hR hv) hv hs hsR

end CriticalNS.Bogovskii

end Shard_BogovskiiFirst
