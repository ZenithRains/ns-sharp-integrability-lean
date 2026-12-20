/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team
-/

module
/-
Extracted from PDEAtlas, PDE/Analysis/ODE/Flow/HigherEstimates.lean at c11d50e04cce483dad4da0d43d70e4bbec6150da.
Adapted for this project. Kept lines 55 to 214 and selected the required flow modules.
-/

public import PDE.Analysis.ODE.Flow.HigherVariation
public import PDE.Analysis.ODE.Flow.IntegralEstimates
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open Set Filter Metric ContinuousLinearMap MeasureTheory
open scoped NNReal Topology Interval

noncomputable section

namespace PDE.Analysis.ODE

universe u

section Integral

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → E → F} {a b t r : ℝ}

omit [FiniteDimensional ℝ E] in
/-- For a smooth family of order `m`, the derivatives of order `j ≤ m` at a fixed point are
continuous in time. -/
theorem continuousOn_iteratedFDeriv_slice {m j : ℕ} (hG : IsSmoothFamilyOn m G (Icc a b))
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
theorem hasFDerivAt_integral_of_isSmoothFamilyOn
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
theorem iteratedFDeriv_integral_of_isSmoothFamilyOn [CompleteSpace F] {m : ℕ}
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
/-- The derivatives of order at least two of the identity vanish. -/
theorem iteratedFDeriv_id_eq_zero {j : ℕ} (hj : 2 ≤ j) (x : E) :
    iteratedFDeriv ℝ j (fun y : E ↦ y) x = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 + 1 := ⟨j - 2, by omega⟩
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  have hfd : (fun y : E ↦ fderiv ℝ (fun z : E ↦ z) y) = fun _ ↦ ContinuousLinearMap.id ℝ E :=
    funext fun y ↦ fderiv_fun_id
  rw [hfd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i), Pi.zero_apply, map_zero]

/-- A flow line is its initial point plus the integral of the field along it. -/
theorem IsLipschitzFieldOn.flowOn_eq_add_integral (hv : IsLipschitzFieldOn v a b K)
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
theorem IsC1FieldOn.isSmoothFamilyOn_comp_flowOn (hv : IsC1FieldOn v Dv a b K)
    (hsm : IsSmoothFamilyOn m v (Icc a b)) (ht : t ∈ Icc a b) :
    IsSmoothFamilyOn m (fun ρ y ↦ v ρ (flowOn v a b ρ t y)) (Icc a b) :=
  hsm.comp (hv.isSmoothFamilyOn_flowOn hsm ht)

/-- **The equation of the derivatives of the flow maps.** For `j ≤ m` the derivative of order `j`
of the flow map solves `∂ᵣ D^j X(r) = D^j (v r ∘ X(r))` within `[a, b]`. -/
theorem IsC1FieldOn.hasDerivWithinAt_iteratedFDeriv_flowOn (hv : IsC1FieldOn v Dv a b K)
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
