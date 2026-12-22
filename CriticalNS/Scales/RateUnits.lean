module

public import CriticalNS.Scales.RateGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Normalized time windows, energy gaps, and single-step margins across scale regimes.
Negative power rates couple to frequency scales solely through asymptotic divergence at infinity. -/

@[expose] public section
noncomputable section
namespace CriticalNS.Pace

open Scale Filter
open scoped Real Topology NNReal

section
variable (pace : Pace) {N n : ℕ} {d g : ℝ}

theorem δ_le_start (hd : 0 < d) (hg : 0 ≤ g) (N n : ℕ) : pace.δ d g N n ≤ d := by
  induction n with
  | zero => exact (pace.δ_zero d g N).le
  | succ n ih =>
    rw [pace.δ_succ]
    exact (mul_le_of_le_one_right (pace.δ_pos hd g N n).le (η_le_one (pace.B_ge_one N n) hg)).trans ih

theorem η_tendsto (hg : 0 < g) (N : ℕ) :
    Tendsto (fun n => η (pace.B N n) g) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hg).comp (pace.B_tendsto N)

theorem δ_ratio_zero (hd : 0 < d) (hg : 0 < g) (N : ℕ) :
    Tendsto (fun n => pace.B N (n+1) * pace.L d g N (n+1) /
      (pace.B N n * pace.L d g N n)) atTop (𝓝 0) := by
  simp_rw [pace.B_mul_L]
  refine (pace.η_tendsto hg N).congr fun n => ?_
  rw [pace.δ_succ,mul_div_cancel_left₀ _ (pace.δ_pos hd g N n).ne']
  rfl

theorem δ_tendsto (hd : 0 < d) (hg : 0 < g) (N : ℕ) :
    Tendsto (pace.δ d g N) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => pace.δ d g N (n+1)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (pace.δ_pos hd _ _ _).le) (fun n => ?_)
      (show Tendsto (fun n => d * η (pace.B N n) g) atTop (𝓝 0) by
        simpa using (pace.η_tendsto hg N).const_mul d)
    rw [pace.δ_succ]
    exact mul_le_mul_of_nonneg_right (pace.δ_le_start hd hg.le N n) (η_pos (pace.B_pos N n) g).le
  exact (tendsto_add_atTop_iff_nat 1).mp ht

theorem eventually_η_small (hg : 0 < g) :
    ∀ᶠ N in atTop, ∀ n : ℕ, η (pace.B N n) g ≤ 1/16 := by
  have h : Tendsto (fun b : ℝ => η b g) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hg
  exact pace.eventually_B (h.eventually_le_const (by norm_num : (0:ℝ) < 1/16))

theorem eventually_scaled_lip {E : ℝ → ℝ} {K : ℝ≥0} (he : LipschitzWith K E)
    (hd : 0 < d) (hg : 0 ≤ g) (hg' : g ≤ 2) :
    ∀ᶠ N in atTop, ∀ (n : ℕ) (s t : ℝ),
      |energyAt E (pace.B N n) (pace.δ d g N n) s - energyAt E (pace.B N n) (pace.δ d g N n) t| ≤
        √(η (pace.B N n) g) * |s-t| := by
  have hB : ∀ᶠ b : ℝ in atTop, K * d ≤ b^3 :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).eventually (eventually_ge_atTop _)
  filter_upwards [pace.eventually_B hB] with N hN
  intro n s t
  exact (scaled_lipschitz he (pace.B_pos N n) (pace.δ_pos hd g N n) s t).trans
    (mul_le_mul_of_nonneg_right
      (scaled_rate K.coe_nonneg (pace.B_ge_one N n) (pace.δ_le_start hd hg N n) (hN n) hg') (abs_nonneg _))

theorem eventually_spacing_small (hd : 0 < d) (hg : 0 ≤ g) :
    ∀ᶠ N in atTop, ∀ n : ℕ, spacing (pace.B N n) (pace.δ d g N n) ≤ 1 := by
  have hB : ∀ᶠ b : ℝ in atTop, d^2 ≤ b^4 :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).eventually (eventually_ge_atTop _)
  filter_upwards [pace.eventually_B hB] with N hN
  intro n
  have hb := pace.B_pos N n
  rw [spacing, div_le_iff₀ (by positivity), one_mul]
  exact (pow_le_pow_left₀ (pace.δ_pos hd g N n).le (pace.δ_le_start hd hg N n) 2).trans (hN n)

theorem δ_antitone (hd : 0 < d) (hg : 0 ≤ g) (N : ℕ) :
    Antitone (pace.δ d g N) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [pace.δ_succ]
  exact mul_le_of_le_one_right (pace.δ_pos hd _ _ _).le (η_le_one (pace.B_ge_one _ _) hg)
theorem L_antitone {d g : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (N : ℕ) :
    Antitone (pace.L d g N) := by
  intro i j hij
  exact (div_le_div_of_nonneg_right (pace.δ_antitone hd hg N hij) (pace.B_pos N j).le).trans
    (div_le_div_of_nonneg_left (pace.δ_pos hd g N i).le (pace.B_pos N i) (pace.B_monotone N hij))

theorem earlier_ratio_precise (N n : ℕ) :
    (∑ i ∈ Finset.range n, pace.B N i / pace.B N n) ≤ 1 - pace.B N 0 / pace.B N n := by
  have h := previous_sum (pace.B_double N) n
  norm_num at h
  rw [← Finset.sum_div, ← div_self (pace.B_pos N n).ne',← sub_div]
  exact div_le_div_of_nonneg_right h (pace.B_pos N n).le

theorem earlier_ratio (N n : ℕ) :
    (∑ i ∈ Finset.range n, pace.B N i / pace.B N n) ≤ 1 :=
  (pace.earlier_ratio_precise N n).trans (sub_le_self _ (div_pos (pace.B_pos N 0) (pace.B_pos N n)).le)

variable {i : ℕ}

theorem earlier_jet (hd : 0 < d) (hg : 0 ≤ g) (hi : i ≤ n) (k : ℕ) :
    let b := pace.B N i
    let β := pace.B N n
    let α := U b (pace.L d g N i) / U β (pace.L d g N n)
    let Λ := pace.L d g N i / pace.L d g N n
    α / Λ^k = (b/β)^((k:ℝ)+3/2) * (pace.δ d g N n / pace.δ d g N i)^(k+1) ∧
    α / Λ^k ≤ (b/β)^((k:ℝ)+3/2) ∧ (b/β)^((k:ℝ)+3/2) ≤ b/β := by
  have hδ : pace.B N n * pace.L d g N n ≤ pace.B N i * pace.L d g N i := by
    rw [pace.B_mul_L,pace.B_mul_L]
    exact pace.δ_antitone hd hg N hi
  have h := prior_jet_factor (pace.B_pos N i) (pace.B_monotone N hi) (pace.L_pos hd g N n) hδ k
  rw [pace.B_mul_L,pace.B_mul_L] at h
  exact ⟨h.1,h.2,Real.rpow_le_self_of_le_one
    (div_pos (pace.B_pos N i) (pace.B_pos N n)).le ((div_le_one (pace.B_pos N n)).mpr (pace.B_monotone N hi))
    (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩

end

section StepContext

/-- Bundled single-step physical parameters `(b, a, l, D, q₁, q₂, ρ, m)` at stage `(N, n)`,
eliminating repetitive multi-line scale-positivity preambles in inductive step proofs. -/
structure StepContext (pace : Pace) (d g₁ g₂ : ℝ) (N n : ℕ) where
  hd : 0 < d

namespace StepContext

variable {pace : Pace} {d g₁ g₂ : ℝ} {N n : ℕ}

@[simp] def b (_ctx : StepContext pace d g₁ g₂ N n) : ℝ := pace.B N n
@[simp] def a (_ctx : StepContext pace d g₁ g₂ N n) : ℝ := pace.δ d g₁ N n
@[simp] def l (_ctx : StepContext pace d g₁ g₂ N n) : ℝ := pace.L d g₁ N n
@[simp] def D (ctx : StepContext pace d g₁ g₂ N n) : ℝ := 1 / ctx.l
@[simp] def q₁ (ctx : StepContext pace d g₁ g₂ N n) : ℝ := η ctx.b g₁
@[simp] def q₂ (ctx : StepContext pace d g₁ g₂ N n) : ℝ := η ctx.b g₂
@[simp] def ρ (_ctx : StepContext pace d g₁ g₂ N n) : ℝ := pace.ρ N n
@[simp] def m (_ctx : StepContext pace d g₁ g₂ N n) : ℝ := Scale.m N n

theorem b_pos (ctx : StepContext pace d g₁ g₂ N n) : 0 < ctx.b := pace.B_pos N n
theorem b_ge_one (ctx : StepContext pace d g₁ g₂ N n) : 1 ≤ ctx.b := pace.B_ge_one N n
theorem a_pos (ctx : StepContext pace d g₁ g₂ N n) : 0 < ctx.a := pace.δ_pos ctx.hd g₁ N n
theorem l_pos (ctx : StepContext pace d g₁ g₂ N n) : 0 < ctx.l := pace.L_pos ctx.hd g₁ N n
theorem D_pos (ctx : StepContext pace d g₁ g₂ N n) : 0 < ctx.D := one_div_pos.mpr ctx.l_pos
theorem b_mul_l (ctx : StepContext pace d g₁ g₂ N n) : ctx.b * ctx.l = ctx.a :=
  pace.B_mul_L d g₁ N n
theorem q₁_pos (ctx : StepContext pace d g₁ g₂ N n) : 0 < ctx.q₁ := η_pos ctx.b_pos g₁
theorem q₂_pos (ctx : StepContext pace d g₁ g₂ N n) : 0 < ctx.q₂ := η_pos ctx.b_pos g₂
theorem ρ_pos (ctx : StepContext pace d g₁ g₂ N n) : 0 < ctx.ρ := pace.ρ_pos N n
theorem ρ_le_one (ctx : StepContext pace d g₁ g₂ N n) : ctx.ρ ≤ 1 := pace.ρ_le_one N n

end StepContext
end StepContext

end CriticalNS.Pace
