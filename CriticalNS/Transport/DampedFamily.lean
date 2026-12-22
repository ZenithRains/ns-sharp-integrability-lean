module

public import CriticalNS.Transport.AtlasHigherEquation

/-!
# 时间连续的空间光滑族

时间积分视为空间参数依赖的线性方程，逆变分也由线性方程给出。
两次都只用线性方程的光滑依赖，不把全局 Lipschitz 指数引入定量估计。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set MeasureTheory ContinuousLinearMap PDE.Analysis PDE.Analysis.ODE
open scoped NNReal

variable {a b s t : ℝ} {n : ℕ}

section Primitive

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G H : ℝ → E → F}

/-- 只要求时间连续，两个端点均可作为基点或目标点。 -/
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

/-- 空间微分和时间求导交换。只需已知的右端在空间可微且一阶导数联合连续。 -/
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

/-- 固定起点，随终点变化的逆变分在参数空间上光滑。 -/
theorem smooth_inverse_variation (hv : IsC1FieldOn v Dv a b K)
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

/-- 固定终点时，反向特征映射同样是空间光滑族，导数直到 n 阶。 -/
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

/-- 物质导数与空间微分的交换公式。只将已知的时间导数与空间一阶求导交换，
不对漂移作时间求导。 -/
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
