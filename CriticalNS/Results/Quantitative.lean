module

public import CriticalNS.Results.Existence
public import CriticalNS.Iteration.SlowDistribution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 命题 4.2。上下界来自同一局域极限，先固定解，再选阈值两侧的任意常数。
上界对时间一致，下界的序列允许依赖正能量时刻。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter Scale
open scoped Real Topology ContDiff

variable {E : ℝ → ℝ} {u : Velocity} {a : ℝ}

/-- 在 W(R) = √(log R log log R) 尺度上，a 为该解的双侧临界系数。 -/
def DistributionRate (E : ℝ → ℝ) (u : Velocity) (a : ℝ) : Prop :=
  (∀ H : ℝ, a < H → ∀ᶠ R : ℝ in atTop, ∀ t : ℝ,
    R^3 * superlevel (u t) R ≤ Real.exp (H * Tail.logWeight R)) ∧
  ∀ c : ℝ, c < a → ∀ t, 0 < E t →
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ j : ℕ, 0 < r j ∧
      Real.exp (c * Tail.logWeight (r j)) ≤ (r j)^3 * superlevel (u t) (r j)

theorem DistributionRate.translate (h : DistributionRate E u a) (x₀ : Torus) :
    DistributionRate E (fun t x => u t (x-x₀)) a := by
  simpa only [DistributionRate,sub_eq_add_neg,superlevel_translate] using h

theorem DistributionRate.bounds (h : DistributionRate E u a) (ha : 0 < a) :
    ∃ c H : ℝ, 0 < c ∧ c < H ∧
      (∀ᶠ R : ℝ in atTop, (⨆ t : ℝ, R^3 * superlevel (u t) R) ≤
        Real.exp (H * √(Real.log R * Real.log (Real.log R)))) ∧
      ∀ t, 0 < E t → ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ j : ℕ, 0 < r j ∧
        Real.exp (c * √(Real.log (r j) * Real.log (Real.log (r j)))) ≤
          (r j)^3 * superlevel (u t) (r j) := by
  refine ⟨a/2,2*a,half_pos ha,by linarith,?_,h.2 _ (half_lt_self ha)⟩
  filter_upwards [h.1 (2*a) (by linarith)] with R hR
  exact ciSup_le hR

theorem Scheme.Iterates.distribution {w : ℕ → Velocity} {c : ℝ} {N : ℕ}
    (h : Scheme.Iterates Pace.logarithmic E c N w) (hN : 28 ≤ N) (hE : LipEnergy E) :
    DistributionRate E (limitField w) (Slow.tailCoefficient γ₁ 28) := by
  have h₀ : Pace.logarithmic.slow N := ⟨rfl,hN⟩
  have h₁ := Pace.logarithmic.slow_start h₀
  obtain ⟨C,hC,hi⟩ := h.2.2
  have hp := fun t ht => h.peaks hE (t := t) ht
  have he : Pace.logarithmic.B N = Slow.B 28 N := by
    funext n
    simp only [Pace.B,ite_eq_left h₀]
  rw [he,Pace.logarithmic.L_slow h₀] at hp
  simp only [he,Pace.logarithmic.L_slow h₀] at hi
  have hh {r H : ℝ} := Slow.tails (c := r) (H := H) h₁ (start_pos hE) γ₁_pos
    (by norm_num : (0:ℝ) < 28) hC hi hp
  have ha := Slow.tailCoefficient_pos γ₁_pos (by norm_num : (0:ℝ) < 28)
  exact ⟨fun _ hH => (hh ha hH).1, fun _ hc => (hh hc (lt_add_one _)).2⟩

theorem localized_with_distribution (hE : LipEnergy E) (x₀ : Torus) {c : ℝ} (hc : 0 < c) :
    ∃ u : Velocity, Profile E u ∧
      (∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(E t)}) ∧
      DistributionRate E u (Slow.tailCoefficient γ₁ 28) := by
  obtain ⟨b,hb,hbc,hs⟩ := small_coefficient (1+supEnergy E) c hc
  obtain ⟨N,hN,w,hw⟩ := ((eventually_ge_atTop (28:ℕ)).and
    (Scheme.construct Pace.logarithmic hE hb hs)).exists
  obtain ⟨hp,hl⟩ := hw.localized hE hb
  obtain ⟨hp',hl'⟩ := hp.at_center hl x₀
  refine ⟨_,hp',fun t => (hl' t).trans (closure_mono ?_),(hw.distribution hN hE).translate x₀⟩
  exact fun _ hx => lt_of_lt_of_le hx (mul_le_mul_of_nonneg_right hbc (Real.sqrt_nonneg _))

/-- 公开版命题 4.2。 -/
theorem proposition42 (E : ℝ → ℝ) (he : ∀ t, 0 ≤ E t) (hs : ContDiff ℝ ∞ E)
    (hc : HasCompactSupport E) :
    ∃ u : Velocity, Profile E u ∧ ∃ c H : ℝ, 0 < c ∧ c < H ∧
      (∀ᶠ R : ℝ in atTop, (⨆ t : ℝ, R^3 * superlevel (u t) R) ≤
        Real.exp (H * √(Real.log R * Real.log (Real.log R)))) ∧
      ∀ t, 0 < E t → ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ j : ℕ, 0 < r j ∧
        Real.exp (c * √(Real.log (r j) * Real.log (Real.log (r j)))) ≤
          (r j)^3 * superlevel (u t) (r j) := by
  have hE : LipEnergy E := ⟨he,hc,hs.lipschitzWith_of_hasCompactSupport hc (by simp)⟩
  obtain ⟨u,hu,_,hr⟩ := localized_with_distribution hE 0 zero_lt_one
  exact ⟨u,hu,hr.bounds (Slow.tailCoefficient_pos γ₁_pos (by norm_num))⟩

end CriticalNS
