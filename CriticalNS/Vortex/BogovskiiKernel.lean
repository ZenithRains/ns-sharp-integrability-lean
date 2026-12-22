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
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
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

/-- The trace of a continuous endomorphism of a finite-dimensional Hausdorff topological vector
space, as a continuous linear functional. Continuity is automatic: `V →L[𝕜] V` is a
finite-dimensional Hausdorff topological vector space over the complete field `𝕜`, and every
linear map out of such a space is continuous. -/
noncomputable def traceCLM : (V →L[𝕜] V) →L[𝕜] 𝕜 :=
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
def segJoin (K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
    (1 - p.2) • p.1.1 + p.2 • p.1.2) '' ((K₁ ×ˢ K₂) ×ˢ Icc (0 : ℝ) 1)

lemma isCompact_segJoin {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h₁ : IsCompact K₁) (h₂ : IsCompact K₂) :
    IsCompact (segJoin K₁ K₂) :=
  ((h₁.prod h₂).prod isCompact_Icc).image (by fun_prop)

lemma segJoin_comm (K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))) :
    segJoin K₁ K₂ = segJoin K₂ K₁ := by
  ext x
  constructor <;> rintro ⟨⟨⟨y, z⟩, t⟩, ⟨⟨hy, hz⟩, ht⟩, rfl⟩
  · refine ⟨⟨⟨z, y⟩, 1 - t⟩, ⟨⟨hz, hy⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩, ?_⟩
    simp only [sub_sub_cancel]; abel
  · refine ⟨⟨⟨z, y⟩, 1 - t⟩, ⟨⟨hz, hy⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩, ?_⟩
    simp only [sub_sub_cancel]; abel

lemma mem_segJoin_of_affine {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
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
def bogovskiiA (f g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ s in (0 : ℝ)..1, (1 + s) ^ (d - 1) •
    (∫ z : EuclideanSpace ℝ (Fin d), g z • (f ((1 + s) • x - s • z) • (z - x)))

lemma bogovskiiA_apply (f g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bogovskiiA f g x =
      ∫ s in (0 : ℝ)..1, (1 + s) ^ (d - 1) •
        (∫ z : EuclideanSpace ℝ (Fin d), g z • (f ((1 + s) • x - s • z) • (z - x))) := by
  rfl

/-- Antisymmetric compact-interval Bogovskii operator `B_w f = A(f, w) - A(w, f)`. -/
def bogovskiiOp (w f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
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

lemma contDiff_bogovskiiA {f g : EuclideanSpace ℝ (Fin d) → ℝ}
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

lemma support_bogovskiiA_subset (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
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

lemma tsupport_bogovskiiA_subset {f g : EuclideanSpace ℝ (Fin d) → ℝ}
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
theorem trace_fderiv_bogovskiiOp (hd : 0 < d) {w f : EuclideanSpace ℝ (Fin d) → ℝ}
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
