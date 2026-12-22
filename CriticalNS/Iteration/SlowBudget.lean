module

public import CriticalNS.Scales.SlowTransition
public import CriticalNS.Iteration.GridLaplace
public import CriticalNS.Iteration.GridResidualScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Residual Restoration Budget under Parametric Logarithmic Scales
-/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Slow

open Scale Filter Damped CriticalNS.Fourier CriticalNS.Scheme
open scoped Real ENNReal Topology

variable {N n : ℕ} {r K C i j k θ d g h S₀ X : ℝ}

theorem laplace_factor (hK : 0 ≤ K) (hk : k < K) (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ k * B K N n ≤ B K N (n + 1) := by
  have ht : Tendsto (fun x : ℝ => C * x ^ (-(K - k))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hk)).const_mul C
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_m
    (ht.eventually (gt_mem_nhds zero_lt_one))] with N hN hn
  intro n
  have hm := m_pos hN n
  rw [← div_le_one (B_pos hN _ _), mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (ratio_le hN hK n) (by positivity)).trans ?_
  rw [mul_assoc, ← Real.rpow_add hm, show k + -K = -(K - k) by ring]
  exact (hn n).le

theorem eventual_laplace_factor (Q : ℝ) (hX : 0 ≤ X) (j : ℕ) (hK : (j : ℝ) < K) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      (1 + X * m N n ^ j + 48 * gridLaplaceCost Q) * B K N n ≤ B K N (n + 1) := by
  have hc := gridLaplaceCost_pos Q
  have hp : 0 ≤ 1 + X + 48 * gridLaplaceCost Q := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ), laplace_factor
    ((Nat.cast_nonneg j).trans hK.le) hK hp] with N hN hn
  intro n
  have h := hn n
  rw [Real.rpow_natCast] at h
  have hx : 1 ≤ m N n ^ j := one_le_pow₀ (Tail.m_ge_one hN n)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (B_pos hN _ n).le) h
  nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hx)]

theorem stress_factor (hr : 0 ≤ r) (hK : 0 < K) (hθ : 0 < θ) (hS : 0 ≤ S₀) (j : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, S₀ * m N n ^ j * B K N n ^ (-θ) ≤ ρ r N (n + 1) / 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), polynomial_rpow_lt hK hθ
    (show 0 ≤ 2 * (2 : ℝ) ^ r * S₀ by positivity) (j + r) zero_lt_one] with N hN ha
  intro n
  have hm := m_pos hN n
  have hb := B_pos hN K n
  have hmn := m_pos hN (n + 1)
  have hstep : m N (n + 1) ≤ 2 * m N n := by rw [m_succ]; linarith [Tail.m_ge_one hN n]
  have hp : m N (n + 1) ^ r ≤ (2 : ℝ) ^ r * m N n ^ r := by
    have h₁ := Real.rpow_le_rpow hmn.le hstep hr
    rwa [Real.mul_rpow (by norm_num) hm.le] at h₁
  have ht := (ha n K le_rfl).le
  rw [Real.rpow_add hm] at ht
  rw [ρ_eq_inv, ← one_div, div_right_comm, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hp (by positivity :
    0 ≤ S₀ * m N n ^ j * B K N n ^ (-θ))).trans
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact le_trans (le_of_eq (by ring)) ht

theorem price_factors (hr : 0 ≤ r) (hK : 0 < K) (hi : i + r < K)
    (hθ : 0 < θ) (hC : 0 ≤ C) (hS : 0 ≤ S₀) (j : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      C * m N n ^ i * (B K N n / B K N (n + 1)) +
        S₀ * m N n ^ j * B K N n ^ (-θ) ≤ ρ r N (n + 1) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    transition hr hK.le hi hθ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC),
    stress_factor hr hK hθ hS j] with N hN hf hs
  intro n
  have hm := m_pos hN n
  have hb := B_pos hN K n
  have ht := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (Real.rpow_pos_of_pos hb (-θ)).le) (by positivity :
      0 ≤ 2 * C * m N n ^ i)).trans (hf n).2.1
  linarith only [ht, hs n]

theorem budget_next (hN : 1 ≤ N) (hd : 0 < d) {F : Residual}
    (hf : DualPrice (1 / L d g K N n) F C (S₀ * η (B K N n) h))
    (hh : C * (B K N n / B K N (n + 1)) + S₀ * B K N n ^ (-(h - g)) ≤ ρ r N (n + 1)) :
    residualBudget (B K N (n + 1)) (δ d g K N (n + 1)) (B K N n • F) ≤
      ENNReal.ofReal (ρ r N (n + 1)) := by
  have hb := B_pos hN K n
  have hδ := δ_pos hd g K N n
  refine (budget_restored_le hb (L_pos hd hN g K n) (B_pos hN K (n + 1))
    (δ_pos hd g K N (n + 1)) hf.force_nonneg hf.stress_nonneg hf.force hf.stress).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [B_mul_L hN, δ_succ hN, η, mul_div_assoc C]
  rw [show -(h - g) = -h - -g by ring, Real.rpow_sub hb] at hh
  refine le_trans ?_ hh
  apply le_of_eq
  field_simp [hδ.ne']

theorem eventual_price_restore (hr : 0 ≤ r) (hd : 0 < d) (hgh : g < h)
    (hC : 0 ≤ C) (hS : 0 ≤ S₀) (i j : ℕ) (hK : (i : ℝ) + r < K) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ F : Residual,
      DualPrice (1 / L d g K N n) F (C * m N n ^ i) (S₀ * m N n ^ j * η (B K N n) h) →
      residualBudget (B K N (n + 1)) (δ d g K N (n + 1)) (B K N n • F) ≤
        ENNReal.ofReal (ρ r N (n + 1)) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), price_factors hr
    (lt_of_le_of_lt (add_nonneg (Nat.cast_nonneg i) hr) hK) hK (sub_pos.mpr hgh) hC hS j]
    with N hN hp
  intro n F hf
  exact budget_next hN hd hf (by simpa only [Real.rpow_natCast] using hp n)

theorem eventual_restore (hr : 16 < r) (hd : 0 < d) (Q : ℝ) {U : ℝ}
    (hU : 0 ≤ U) (hX : 0 ≤ X) (hK : r + 2 < K) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      (1 + X * m N n ^ 9 + 48 * gridLaplaceCost Q) * B K N n ≤ B K N (n + 1) ∧
      ∀ F : Residual,
        DualPrice (1 / L d γ₁ K N n) F (gridStepForce Q U * m N n ^ 2)
          (gridStepStress Q U * m N n ^ 4 * η (B K N n) γ₂) →
        residualBudget (B K N (n + 1)) (δ d γ₁ K N (n + 1)) (B K N n • F) ≤
          ENNReal.ofReal (ρ r N (n + 1)) := by
  filter_upwards [eventual_laplace_factor Q hX 9 (by push_cast; linarith),
    eventual_price_restore (r := r) (by linarith) hd γ₁_lt_γ₂ (gridStepForce_nonneg Q hU)
      (gridStepStress_nonneg Q hU) 2 4 (by push_cast; linarith)]
    with N hl hf
  exact fun n => ⟨hl n, hf n⟩

end CriticalNS.Slow
