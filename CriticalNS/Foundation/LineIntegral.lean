module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel

/-! 连续函数沿平移路径分段微分的积分恒等式。允许每条路径有不同的有限例外集。 -/

@[expose] public section
noncomputable section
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

/-- 先对单位时间段积分，再用平移不变性。无须全局光滑或统一分段。 -/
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
