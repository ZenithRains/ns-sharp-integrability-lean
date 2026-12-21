module

public import Hexagon.Quantitative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 对选定解求临界系数的精确上极限。只比较同一解的超水平集，不涉及不同解之间的最优性。 -/

@[expose] public section
noncomputable section
namespace Hexagon

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real ContDiff

variable {a : ℝ} {E : ℝ → ℝ} {u : Velocity} {t : ℝ}

theorem limsup_log_of_bounds {f : ℝ → ℝ} (ha : 0 < a)
    (hu : ∀ H : ℝ, a < H → ∀ᶠ R : ℝ in atTop, f R ≤ Real.exp (H * Tail.logWeight R))
    (hl : ∀ c : ℝ, c < a → ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧
      ∀ j, Real.exp (c * Tail.logWeight (r j)) ≤ f (r j)) :
    limsup (fun R => Real.log (max 1 (f R)) / Tail.logWeight R) atTop = a := by
  let S := {H : ℝ | ∀ᶠ R : ℝ in atTop, Real.log (max 1 (f R)) / Tail.logWeight R ≤ H}
  have hp := Tail.logWeight_tendsto.eventually (eventually_gt_atTop (0:ℝ))
  have ht (H : ℝ) (hH : a < H) : H ∈ S := by
    filter_upwards [hu H hH,hp] with R hR hr
    rw [div_le_iff₀ hr,Real.log_le_iff_le_exp (lt_max_of_lt_left zero_lt_one)]
    exact max_le (Real.one_le_exp (mul_nonneg (ha.trans hH).le hr.le)) hR
  have hb : a ∈ lowerBounds S := by
    intro H hH
    by_contra! h
    obtain ⟨c,hc,hc'⟩ := exists_between h
    obtain ⟨r,hr,hj⟩ := hl c hc'
    obtain ⟨j,h₁,h₂⟩ := (hr.eventually (Eventually.and hH hp)).exists
    rw [div_le_iff₀ h₂,Real.log_le_iff_le_exp (lt_max_of_lt_left zero_lt_one)] at h₁
    exact (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hc h₂)).not_ge
      ((hj j).trans ((le_max_right _ _).trans h₁))
  rw [limsup_eq]
  change sInf S = a
  exact le_antisymm (le_of_forall_gt_imp_ge_of_dense fun H hH => csInf_le ⟨a,hb⟩ (ht H hH))
    (le_csInf ⟨_,ht _ (lt_add_one a)⟩ hb)

theorem DistributionRate.limsup_at (h : DistributionRate E u a) (ha : 0 < a) (ht : 0 < E t) :
    limsup (fun R => Real.log (max 1 (R^3 * superlevel (u t) R)) / Tail.logWeight R) atTop = a := by
  refine limsup_log_of_bounds (f := fun R => R^3 * superlevel (u t) R) ha
    (fun H hH => (h.1 H hH).mono fun _ hR => hR t) ?_
  intro c hc
  obtain ⟨r,hr,hj⟩ := h.2 c hc t ht
  exact ⟨r,hr,fun j => (hj j).2⟩

theorem DistributionRate.limsup_uniform (h : DistributionRate E u a) (ha : 0 < a) (ht : 0 < E t) :
    limsup (fun R => Real.log (max 1 (⨆ s : ℝ, R^3 * superlevel (u s) R)) /
      Tail.logWeight R) atTop = a := by
  refine limsup_log_of_bounds (f := fun R => ⨆ s : ℝ, R^3 * superlevel (u s) R) ha
    (fun H hH => (h.1 H hH).mono fun _ hR => ciSup_le hR) ?_
  intro c hc
  obtain ⟨r,hr,hj⟩ := h.2 c hc t ht
  refine ⟨r,hr,fun j => (hj j).2.trans (le_ciSup (f := fun s => r j ^ 3 * superlevel (u s) (r j)) ?_ t)⟩
  refine ⟨r j ^ 3,?_⟩
  rintro _ ⟨s,rfl⟩
  exact mul_le_of_le_one_right (pow_nonneg (hj j).1.le _) measureReal_le_one

theorem localized_distribution_limsup (hE : LipEnergy E) (x₀ : Torus) {c : ℝ} (hc : 0 < c) :
    ∃ u : Velocity, Profile E u ∧
      (∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(E t)}) ∧
      (∀ t, 0 < E t →
        limsup (fun R => Real.log (max 1 (R^3 * superlevel (u t) R)) / Tail.logWeight R)
          atTop = Slow.tailCoefficient Scale.γ₁ 28) ∧
      ((∃ t, 0 < E t) →
        limsup (fun R => Real.log (max 1 (⨆ s : ℝ, R^3 * superlevel (u s) R)) /
          Tail.logWeight R) atTop = Slow.tailCoefficient Scale.γ₁ 28) := by
  obtain ⟨u,hu,hs,ht⟩ := localized_with_distribution hE x₀ hc
  have ha := Slow.tailCoefficient_pos Scale.γ₁_pos (by norm_num : (0:ℝ) < 28)
  refine ⟨u,hu,hs,fun _ he => ht.limsup_at ha he,?_⟩
  rintro ⟨t,he⟩
  exact ht.limsup_uniform ha he

end Hexagon
