module

public import CriticalNS.Results.DampedIntervalEnergy
public import CriticalNS.Foundation.WeakLimit

/-!
# 闭区间上的指定能量解

时间支撑严格包含于开区间的充要条件和初值条件分别保留。
方程在开区间上按原测试定义给出，所有迹及正则性取同一实线解。
-/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set
open scoped Real NNReal

variable {I : Set ℝ} {E : ℝ → ℝ} {u : Velocity} {T c : ℝ} {K : ℝ≥0}

theorem Test.to_univ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → Torus → F} (h : Test I φ) : Test univ φ := by
  obtain ⟨hs,A,hA,_,hz⟩ := h
  exact ⟨hs,A,hA,subset_univ _,hz⟩

theorem Test.outside_time {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → Torus → F} (h : Test I φ) {t : ℝ} (ht : t ∉ I) (x : Torus) : φ t x = 0 := by
  obtain ⟨_,_,_,hA,hz⟩ := h
  exact hz t (fun h => ht (hA h)) x

theorem timeSpace_restrict (I : Set ℝ) :
    timeSpace I = (timeSpace univ).restrict (I ×ˢ univ) := by
  rw [timeSpace,timeSpace,Measure.restrict_univ,Measure.restrict_prod_eq_prod_univ]

theorem restrict_test_integral {f : ℝ × Torus → ℝ}
    (hf : Integrable f (timeSpace univ) ∧ (∫ z, f z ∂timeSpace univ) = 0)
    (h₀ : ∀ t ∉ I, ∀ x, f (t,x) = 0) :
    Integrable f (timeSpace I) ∧ (∫ z, f z ∂timeSpace I) = 0 := by
  rw [timeSpace_restrict]
  exact ⟨hf.1.restrict,(setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := I ×ˢ (univ : Set Torus)) (f := f) (fun z hz => h₀ z.1 (fun h => hz ⟨h,trivial⟩) z.2)).trans hf.2⟩

theorem SolvesOn.restrict (h : SolvesOn univ u) (I : Set ℝ) : SolvesOn I u := by
  refine ⟨⟨?_,fun K hK _ => h.local_l2.memLp_compact K hK (subset_univ _)⟩,?_,?_⟩
  · rw [timeSpace_restrict]
    exact h.local_l2.aestronglyMeasurable.restrict
  · intro ψ hψ
    refine restrict_test_integral (h.div_free ψ hψ.to_univ) fun t ht x => ?_
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((hψ.partialX i).outside_time ht x)
  intro φ hφ hd
  refine restrict_test_integral (h.momentum φ hφ.to_univ hd) fun t ht x => ?_
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := (hφ.linear i).outside_time ht x
  exact add_eq_zero_iff_eq_neg.mpr (by
    rw [mul_eq_zero_of_right _ hi,Finset.sum_eq_zero
      (fun j _ => mul_eq_zero_of_right _ (((hφ.component i).partialX j).outside_time ht x)),neg_zero])

abbrev LocalizedSolver : Prop :=
  ∀ E : ℝ → ℝ, LipEnergy E → ∀ x₀ : Torus, ∀ {c : ℝ}, 0 < c →
    ∃ u : Velocity, Profile E u ∧
      ∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(E t)}

theorem interval_solution (h : LocalizedSolver) (hT : 0 ≤ T)
    (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hK : LipschitzOnWith K E (Icc 0 T))
    (x₀ : Torus) (hc : 0 < c) :
    let A := joinedEnergy hT (joinSlope T K E) E
    ∃ u : Velocity, Profile A u ∧ SolvesOn (Ioo 0 T) u ∧ EqOn (energy u) E (Icc 0 T) ∧
      (AtRest (u 0) ↔ E 0 = 0) ∧ IsCompact (timeSupport u) ∧
      (timeSupport u ⊆ Ioo 0 T ↔ VanishesNearEndpoints T E) ∧
      (∀ t ∈ Icc 0 T, 0 < E t → ¬ WeakThree (u t)) ∧
      ∀ t ∈ Icc 0 T, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(E t)} := by
  intro A
  have hA := joinedEnergy_lipEnergy hT hK
  have he : EqOn A E (Icc 0 T) := joinedEnergy_eq hT _ hE
  obtain ⟨u,hu,hcurl⟩ := h A hA x₀ hc
  refine ⟨u,hu,hu.solves.restrict _,fun t ht => (hu.energy_eq t).trans (he ht),?_,?_,?_,?_,?_⟩
  · rw [hu.rest_iff,he (left_mem_Icc.mpr hT)]
  · rw [hu.timeSupport_eq]
    exact hA.compact_support
  · rw [hu.timeSupport_eq]
    exact joinedEnergy_support_iff hT _ hE
  · intro t ht hp
    exact hu.not_weakThree t ((he ht).symm ▸ hp)
  intro t ht
  rw [← he ht]
  exact hcurl t

theorem interval_subtype_solution (h : LocalizedSolver) (hT : 0 ≤ T)
    {e : Icc 0 T → ℝ} (he : ∀ t, 0 ≤ e t) (hK : LipschitzWith K e) (x₀ : Torus) (hc : 0 < c) :
    ∃ (A : ℝ → ℝ) (u : Velocity), LipEnergy A ∧ (∀ t : Icc 0 T, A t = e t) ∧
      Profile A u ∧ SolvesOn (Ioo 0 T) u ∧
      (∀ t : Icc 0 T, energy u t = e t) ∧
      (AtRest (u 0) ↔ e ⟨0,left_mem_Icc.mpr hT⟩ = 0) ∧ IsCompact (timeSupport u) ∧
      (timeSupport u ⊆ Ioo 0 T ↔
        ∃ ε : ℝ, 0 < ε ∧ ∀ t : Icc 0 T, (t:ℝ) < ε ∨ T-ε < t → e t = 0) ∧
      ∀ t : Icc 0 T, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(e t)} := by
  let E := e ∘ projIcc 0 T hT
  have he' (t : Icc 0 T) : E t = e t := by simp only [E,Function.comp_apply,projIcc_of_mem hT t.property]
  have hE : ∀ t ∈ Icc 0 T, 0 ≤ E t := fun t _ => he _
  have hK' : LipschitzOnWith K E (Icc 0 T) := by
    simpa only [mul_one] using (hK.comp (LipschitzWith.projIcc hT)).lipschitzOnWith (s := Icc 0 T)
  obtain ⟨u,hu,hsol,hener,hrest,hcompact,hsupp,_,hcurl⟩ :=
    interval_solution h hT hE hK' x₀ hc
  refine ⟨_,u,joinedEnergy_lipEnergy hT hK',fun t =>
    (joinedEnergy_eq hT _ hE t.property).trans (he' t),hu,hsol,
    fun t => (hener t.property).trans (he' t),?_,hcompact,?_,?_⟩
  · have hzero : E 0 = e ⟨0,left_mem_Icc.mpr hT⟩ := he' ⟨0,left_mem_Icc.mpr hT⟩
    rw [hrest,hzero]
  · rw [hsupp]
    constructor
    · rintro ⟨ε,hε,hz⟩
      exact ⟨ε,hε,fun t ht => (he' t).symm.trans (hz _ t.property ht)⟩
    rintro ⟨ε,hε,hz⟩
    exact ⟨ε,hε,fun t ht hn => (he' ⟨t,ht⟩).trans (hz ⟨t,ht⟩ hn)⟩
  intro t
  rw [← he' t]
  exact hcurl _ t.property

theorem vanishesNearEndpoints_of_velocity (he : EqOn (energy u) E (Icc 0 T))
    (hs : timeSupport u ⊆ Ioo 0 T) : VanishesNearEndpoints T E := by
  refine vanishesNearEndpoints_of_support he ((closure_mono ?_).trans hs)
  intro t ht hrest
  exact ht (by
    unfold energy
    refine integral_eq_zero_of_ae ?_
    filter_upwards [show u t =ᵐ[dx] 0 from hrest] with x hx
    simp [hx])

theorem compact_interval_iff (h : LocalizedSolver) (hT : 0 ≤ T)
    (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hK : LipschitzOnWith K E (Icc 0 T)) :
    (∃ u : Velocity, SolvesOn (Ioo 0 T) u ∧ EqOn (energy u) E (Icc 0 T) ∧
      IsCompact (timeSupport u) ∧ timeSupport u ⊆ Ioo 0 T) ↔ VanishesNearEndpoints T E := by
  constructor
  · rintro ⟨u,_,he,_,hs⟩
    exact vanishesNearEndpoints_of_velocity he hs
  intro hv
  obtain ⟨u,_,hsol,he,_,hcomp,hs,_⟩ := interval_solution h hT hE hK 0 zero_lt_one
  exact ⟨u,hsol,he,hcomp,hs.mpr hv⟩

theorem zero_initial_iff (h : LocalizedSolver) (hT : 0 ≤ T)
    (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hK : LipschitzOnWith K E (Icc 0 T)) :
    (∃ u : Velocity, SolvesOn (Ioo 0 T) u ∧ ContinuousLp 2 u ∧
      EqOn (energy u) E (Icc 0 T) ∧ AtRest (u 0)) ↔ E 0 = 0 := by
  constructor
  · rintro ⟨u,_,hcont,he,hrest⟩
    have hu : MemLp (u 0) 2 dx := by simpa using hcont.memLp 0
    exact (he (left_mem_Icc.mpr hT)).symm.trans ((energy_eq_zero_iff hu).mpr hrest)
  intro hz
  obtain ⟨u,hu,hsol,he,hrest,_⟩ := interval_solution h hT hE hK 0 zero_lt_one
  exact ⟨u,hsol,hu.continuous_lp _ (by norm_num) (by norm_num),he,hrest.mpr hz⟩

end CriticalNS
