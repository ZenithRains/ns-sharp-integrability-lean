/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team
-/

module

public import PDE.Analysis.ODE.Flow.Variation

/-!
# Flow estimates on an invariant set

Let `S` be a convex set that every map `flowOn v a b s t` sends into itself, for example the
closed upper half-plane for a field tangent to its boundary. Along flow lines starting in `S` the
first and second variations only see the field on `S`, so bounds `‖v‖ ≤ V`, `‖Dv‖ ≤ K₁`,
`‖D²v‖ ≤ K₂` and `[D²v]_α ≤ K₃` on `S` control the flow on `S`, whatever the field does outside.
With `τ = |s - t|` and `L = exp (K₁ τ)`:

* `‖J‖ ≤ L` and `‖J - id‖ ≤ L - 1` for the first variation `J`; the flow maps are
  `L`-Lipschitz on `S` and move points by at most `V τ`;
* the second variation is bounded by `K₂ τ exp (3 K₁ τ)`, so `J` is Lipschitz on `S`, and it is
  `α`-Hölder on `S` with the constant `secondVariationHolderConst K₁ K₂ K₃ τ`;
* the flow and the first variation are Lipschitz in the final and in the initial time.

## Main results

* `IsC1FieldOn.norm_variationOn_le_of_invariant`, `IsC1FieldOn.norm_flowOn_sub_le_of_invariant`,
  `IsLipschitzFieldOn.norm_flowOn_sub_self_le_of_invariant`,
  `IsC1FieldOn.norm_variationOn_sub_id_le_of_invariant`.
* `IsC2FieldOn.norm_secondVariationOn_le_of_invariant`,
  `IsC2FieldOn.norm_variationOn_sub_le_of_invariant`,
  `IsC2FieldOn.norm_secondVariationOn_sub_le_of_invariant`,
  `IsC2FieldOn.norm_secondVariationOn_sub_le_rpow_of_invariant`.
* `IsLipschitzFieldOn.norm_flowOn_final_sub_le_of_invariant`,
  `IsC1FieldOn.norm_flowOn_initial_sub_le_of_invariant`,
  `IsC1FieldOn.norm_variationOn_final_sub_le_of_invariant`,
  `IsC2FieldOn.norm_variationOn_initial_sub_le_of_invariant`.
-/

@[expose] public section

noncomputable section

open Set Filter Metric
open scoped NNReal Topology

namespace PDE.Analysis.ODE

/-! ### Elementary bounds -/

/-- `gronwallBound 0 K K x = exp (K x) - 1`. -/
theorem gronwallBound_zero_self (K x : ℝ) : gronwallBound 0 K K x = Real.exp (K * x) - 1 := by
  by_cases hK : K = 0
  · subst hK
    simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK, div_self hK]
    ring

/-- `exp y - 1 ≤ y exp y`. -/
theorem exp_sub_one_le_mul_exp (y : ℝ) : Real.exp y - 1 ≤ y * Real.exp y := by
  have h := Real.add_one_le_exp (-y)
  have hpos := Real.exp_pos y
  have hmul : Real.exp (-y) * Real.exp y = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith

/-- `gronwallBound δ K ε x ≤ (δ + ε x) exp (K x)` for nonnegative `K` and `ε`. -/
theorem gronwallBound_le_add_mul_exp {δ K ε x : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound δ K ε x ≤ (δ + ε * x) * Real.exp (K * x) := by
  rcases hK.eq_or_lt with rfl | hKpos
  · simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hKpos.ne']
    have h1 := exp_sub_one_le_mul_exp (K * x)
    have h2 : ε / K * (Real.exp (K * x) - 1) ≤ ε * x * Real.exp (K * x) := by
      calc ε / K * (Real.exp (K * x) - 1) ≤ ε / K * (K * x * Real.exp (K * x)) := by
            gcongr
        _ = ε * x * Real.exp (K * x) := by field_simp
    nlinarith [Real.exp_pos (K * x)]

section Gronwall

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Grönwall's inequality between two times.** If `e` has derivatives within `[a, b]` and
`‖e'‖ ≤ K ‖e‖ + A` between `t` and `s`, then `‖e s‖ ≤ gronwallBound ‖e t‖ K A |s - t|`. Only
the bound between the two times is used. -/
theorem norm_le_gronwallBound_of_uIcc {e e' : ℝ → F} {a b t s δ K A : ℝ}
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b)
    (he : ∀ r ∈ Icc a b, HasDerivWithinAt e (e' r) (Icc a b) r) (he₀ : ‖e t‖ ≤ δ)
    (hbound : ∀ r ∈ uIcc t s, ‖e' r‖ ≤ K * ‖e r‖ + A) :
    ‖e s‖ ≤ gronwallBound δ K A |s - t| := by
  have hsub : uIcc t s ⊆ Icc a b := uIcc_subset_Icc ht hs
  have ht' : t ∈ Icc (min t s) (max t s) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hs' : s ∈ Icc (min t s) (max t s) := ⟨min_le_right _ _, le_max_right _ _⟩
  exact norm_le_gronwallBound_of_hasDerivWithinAt ht'
    (fun r hr ↦ (he r (hsub hr)).mono hsub) he₀ (fun r hr ↦ hbound r hr) hs'

end Gronwall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {v : ℝ → E → E} {Dv : ℝ → E → E →L[ℝ] E} {D2v : ℝ → E → E →L[ℝ] E →L[ℝ] E}
  {a b : ℝ} {K₀ Q₀ : ℝ≥0} {S : Set E} {K₁ K₂ K₃ V α : ℝ}

/-! ### The flow and its first variation -/

namespace IsLipschitzFieldOn

omit [FiniteDimensional ℝ E] in
/-- **Lipschitz dependence on the final time** on an invariant set. No Lipschitz bound on `v`
is needed: `flowOn` is either a chosen solution through `(t, x)`, whose speed is at most `V` on
`S`, or the constant `x`. -/
theorem norm_flowOn_final_sub_le_of_invariant
    (hS : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, MapsTo (flowOn v a b s t) S S)
    (hV : ∀ r ∈ Icc a b, ∀ y ∈ S, ‖v r y‖ ≤ V) {s s' t : ℝ} (hs : s ∈ Icc a b)
    (hs' : s' ∈ Icc a b) (ht : t ∈ Icc a b) {x : E} (hx : x ∈ S) :
    ‖flowOn v a b s t x - flowOn v a b s' t x‖ ≤ V * |s - s'| := by
  by_cases hsol : ∃ γ : ℝ → E, γ t = x ∧ ∀ r ∈ Icc a b, HasDerivAt γ (v r (γ r)) r
  · have hflow : (fun r ↦ flowOn v a b r t x) = hsol.choose := by
      funext r
      simp only [flowOn, hsol, ↓reduceDIte]
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r ↦ flowOn v a b r t x) (f' := fun r ↦ v r (flowOn v a b r t x))
      (fun r hr ↦ by
        rw [hflow, show flowOn v a b r t x = hsol.choose r from congrFun hflow r]
        exact (hsol.choose_spec.2 r hr).hasDerivWithinAt)
      (fun r hr ↦ hV r hr _ (hS r hr t ht hx)) hs' hs
    rwa [Real.norm_eq_abs] at h
  · have hconst (r : ℝ) : flowOn v a b r t x = x := by
      simp only [flowOn, hsol, ↓reduceDIte]
    rw [hconst, hconst, sub_self, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans (hV s hs x hx)) (abs_nonneg _)

omit [FiniteDimensional ℝ E] in
/-- **Displacement bound on an invariant set.** If `‖v‖ ≤ V` on `S` and the flow keeps `S`,
flow lines from `S` move at speed at most `V`. -/
theorem norm_flowOn_sub_self_le_of_invariant
    (hS : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, MapsTo (flowOn v a b s t) S S)
    (hV : ∀ r ∈ Icc a b, ∀ y ∈ S, ‖v r y‖ ≤ V) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) {x : E} (hx : x ∈ S) : ‖flowOn v a b s t x - x‖ ≤ V * |s - t| := by
  have hself : flowOn v a b t t x = x := by
    by_cases hsol : ∃ γ : ℝ → E, γ t = x ∧ ∀ r ∈ Icc a b, HasDerivAt γ (v r (γ r)) r
    · simp only [flowOn, hsol, ↓reduceDIte]
      exact hsol.choose_spec.1
    · simp only [flowOn, hsol, ↓reduceDIte]
  simpa only [hself] using norm_flowOn_final_sub_le_of_invariant hS hV hs ht ht hx

end IsLipschitzFieldOn

namespace IsC1FieldOn

/-- **Bound of the first variation on an invariant set:** `‖J‖ ≤ exp (K₁ |s - t|)` when
`‖Dv‖ ≤ K₁` on `S`. -/
theorem norm_variationOn_le_of_invariant (hv : IsC1FieldOn v Dv a b K₀)
    (hS : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, MapsTo (flowOn v a b s t) S S)
    (hDv : ∀ r ∈ Icc a b, ∀ y ∈ S, ‖Dv r y‖ ≤ K₁) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) {x : E} (hx : x ∈ S) :
    ‖variationOn v Dv a b s t x‖ ≤ Real.exp (K₁ * |s - t|) := by
  have h := norm_le_gronwallBound_of_hasDerivWithinAt
    (e := fun r ↦ variationOn v Dv a b r t x) (δ := 1) (K := K₁) (A := 0) ht
    (fun r hr ↦ hv.hasDerivWithinAt_variationOn hr ht x)
    (by rw [hv.variationOn_self ht]; exact ContinuousLinearMap.norm_id_le)
    (fun r hr ↦ by
      rw [add_zero]
      exact ((Dv r _).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_right (hDv r hr _ (hS r hr t ht hx)) (norm_nonneg _))) hs
  rwa [gronwallBound_ε0, one_mul] at h

/-- **Lipschitz dependence on the initial point** on a convex invariant set. -/
theorem norm_flowOn_sub_le_of_invariant (hv : IsC1FieldOn v Dv a b K₀) (hSc : Convex ℝ S)
    (hS : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, MapsTo (flowOn v a b s t) S S)
    (hDv : ∀ r ∈ Icc a b, ∀ y ∈ S, ‖Dv r y‖ ≤ K₁) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖flowOn v a b s t x - flowOn v a b s t y‖ ≤ Real.exp (K₁ * |s - t|) * ‖x - y‖ :=
  hSc.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := flowOn v a b s t)
    (f' := fun z ↦ variationOn v Dv a b s t z)
    (fun z _ ↦ (hv.hasFDerivAt_flowOn hs ht z).hasFDerivWithinAt)
    (fun _ hz ↦ hv.norm_variationOn_le_of_invariant hS hDv hs ht hz) hy hx

/-- **The first variation is close to the identity:** `‖J - id‖ ≤ exp (K₁ |s - t|) - 1`. -/
theorem norm_variationOn_sub_id_le_of_invariant (hv : IsC1FieldOn v Dv a b K₀)
    (hS : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, MapsTo (flowOn v a b s t) S S)
    (hDv : ∀ r ∈ Icc a b, ∀ y ∈ S, ‖Dv r y‖ ≤ K₁) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) {x : E} (hx : x ∈ S) :
    ‖variationOn v Dv a b s t x - ContinuousLinearMap.id ℝ E‖ ≤
      Real.exp (K₁ * |s - t|) - 1 := by
  have h := norm_le_gronwallBound_of_hasDerivWithinAt
    (e := fun r ↦ variationOn v Dv a b r t x - ContinuousLinearMap.id ℝ E) (δ := 0) (K := K₁)
    (A := K₁) ht
    (fun r hr ↦ by
      simpa using (hv.hasDerivWithinAt_variationOn hr ht x).sub_const
        (ContinuousLinearMap.id ℝ E))
    (by rw [hv.variationOn_self ht, sub_self, norm_zero])
    (fun r hr ↦ by
      have hD := hDv r hr _ (hS r hr t ht hx)
      have hsplit : (Dv r (flowOn v a b r t x)).comp (variationOn v Dv a b r t x) =
          (Dv r (flowOn v a b r t x)).comp
            (variationOn v Dv a b r t x - ContinuousLinearMap.id ℝ E) +
            Dv r (flowOn v a b r t x) := by
        rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, sub_add_cancel]
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ hD)
      exact ((Dv r _).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _)))
    hs
  rwa [gronwallBound_zero_self] at h

/-- **Lipschitz dependence of the first variation on the final time.** -/
theorem norm_variationOn_final_sub_le_of_invariant (hv : IsC1FieldOn v Dv a b K₀)
    (hS : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, MapsTo (flowOn v a b s t) S S)
    (hDv : ∀ r ∈ Icc a b, ∀ y ∈ S, ‖Dv r y‖ ≤ K₁) {s s' t : ℝ} (hs : s ∈ Icc a b)
    (hs' : s' ∈ Icc a b) (ht : t ∈ Icc a b) {x : E} (hx : x ∈ S) :
    ‖variationOn v Dv a b s t x - variationOn v Dv a b s' t x‖ ≤
      K₁ * Real.exp (K₁ * (b - a)) * |s - s'| := by
  have hK₁ : 0 ≤ K₁ := (norm_nonneg _).trans (hDv t ht x hx)
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r ↦ variationOn v Dv a b r t x) (fun r hr ↦ hv.hasDerivWithinAt_variationOn hr ht x)
    (fun r hr ↦ by
      have hJ : ‖variationOn v Dv a b r t x‖ ≤ Real.exp (K₁ * (b - a)) := by
        refine (hv.norm_variationOn_le_of_invariant hS hDv hr ht hx).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hK₁))
        rw [abs_le]; constructor <;> linarith [hr.1, hr.2, ht.1, ht.2]
      exact ((Dv r _).opNorm_comp_le _).trans
        (mul_le_mul (hDv r hr _ (hS r hr t ht hx)) hJ (norm_nonneg _) hK₁)) hs' hs
  rwa [Real.norm_eq_abs] at h

/-- **Lipschitz dependence of the flow on the initial time** on a convex invariant set, through
the cocycle law. -/
theorem norm_flowOn_initial_sub_le_of_invariant (hv : IsC1FieldOn v Dv a b K₀)
    (hSc : Convex ℝ S) (hS : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, MapsTo (flowOn v a b s t) S S)
    (hDv : ∀ r ∈ Icc a b, ∀ y ∈ S, ‖Dv r y‖ ≤ K₁) (hV : ∀ r ∈ Icc a b, ∀ y ∈ S, ‖v r y‖ ≤ V)
    {s t t' : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b) {x : E}
    (hx : x ∈ S) :
    ‖flowOn v a b s t x - flowOn v a b s t' x‖ ≤ Real.exp (K₁ * |s - t|) * (V * |t - t'|) := by
  have hL := hv.isLipschitzFieldOn
  rw [← hL.flowOn_flowOn hs ht ht' x]
  refine (hv.norm_flowOn_sub_le_of_invariant hSc hS hDv hs ht hx
    (hS t ht t' ht' hx)).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [norm_sub_rev]
  exact IsLipschitzFieldOn.norm_flowOn_sub_self_le_of_invariant hS hV ht ht' hx

end IsC1FieldOn

/-! ### The second variation -/

/-- The bound `K₂ τ exp (3 K₁ τ)` of the second variation over a time span `τ`. -/
def secondVariationBound (K₁ K₂ τ : ℝ) : ℝ :=
  K₂ * τ * Real.exp (3 * K₁ * τ)

/-- The `α`-Hölder constant of the second variation over a time span `τ`:
`τ L (3 K₂ L σ + K₃ L³) + 2 σ` with `L = exp (K₁ τ)` and `σ = secondVariationBound K₁ K₂ τ`. -/
def secondVariationHolderConst (K₁ K₂ K₃ τ : ℝ) : ℝ :=
  τ * Real.exp (K₁ * τ) * (3 * K₂ * Real.exp (K₁ * τ) * secondVariationBound K₁ K₂ τ +
    K₃ * Real.exp (3 * K₁ * τ)) + 2 * secondVariationBound K₁ K₂ τ

/-- The second-variation bound is monotone in the time span. -/
theorem secondVariationBound_mono {K₁ K₂ τ τ' : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hτ : 0 ≤ τ) (hττ' : τ ≤ τ') :
    secondVariationBound K₁ K₂ τ ≤ secondVariationBound K₁ K₂ τ' := by
  unfold secondVariationBound
  have h₁ : Real.exp (3 * K₁ * τ) ≤ Real.exp (3 * K₁ * τ') :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hττ' (by positivity))
  have h₂ : K₂ * τ ≤ K₂ * τ' := mul_le_mul_of_nonneg_left hττ' hK₂
  exact mul_le_mul h₂ h₁ (Real.exp_pos _).le (by nlinarith)

end PDE.Analysis.ODE
