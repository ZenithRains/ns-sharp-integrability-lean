module

public import CriticalNS.Scales.Units
public import CriticalNS.Foundation.DyadicBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 统一选择所有迭代步的最小波长与占用率。保留对数深度的精确区间和四次损失。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal

open Fourier
variable {N n k : ℕ} {d g q D a : ℝ}

theorem depth_interval (ha : 0 < a) (hlo : a ≤ D/2^k) (hhi : D/2^k < 2*a) :
    (k : ℝ) ≤ Real.log (D/a) / Real.log 2 ∧
    Real.log (D/a) / Real.log 2 < k+1 := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₁ : (2:ℝ)^k ≤ D/a := (le_div_iff₀ ha).mpr (by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hlo)
  have h₂ : D/a < (2:ℝ)^(k+1) := (div_lt_iff₀ ha).mpr (by
    rw [pow_succ]; exact ((div_lt_iff₀ (by positivity)).mp hhi).trans_eq (by ring))
  have h₃ := Real.log_le_log (by positivity) h₁
  have h₄ := Real.log_lt_log ((by positivity : (0:ℝ) < 2^k).trans_le h₁) h₂
  rw [Real.log_pow] at h₃ h₄
  push_cast at h₄
  exact ⟨(le_div_iff₀ h2).mpr h₃, (div_lt_iff₀ h2).mpr h₄⟩

theorem depth_log (hd : 0 < d) (g q : ℝ) (N n : ℕ) :
    Real.log ((1/L d g N n) / η (B N n) q) =
    (1+q)*m N n ^ 3 - Real.log d + g*(P (m N n) - P N) := by
  rw [Real.log_div (one_div_ne_zero (L_pos hd _ _ _).ne') (η_pos (B_pos _ _) _).ne',
    log_domain hd, η, Real.log_rpow (B_pos _ _), B, Real.log_exp]
  ring

def depthCost (d g q : ℝ) := 1 + (1+q+|Real.log d|+g)/Real.log 2

theorem depthCost_pos (d : ℝ) (hg : 0 ≤ g) (hq : 0 ≤ q) : 0 < depthCost d g q := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold depthCost
  positivity

theorem depth_le (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q) (hm : 1 ≤ m N n)
    (hlo : η (B N n) q ≤ (1/L d g N n)/2^k) :
    (k : ℝ) + 1 ≤ depthCost d g q * m N n ^ 4 := by
  have ha := η_pos (B_pos N n) q
  have hpow : (2:ℝ)^k ≤ (1/L d g N n) / η (B N n) q :=
    (le_div_iff₀ ha).mpr (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hlo)
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, depth_log hd] at h
  have hp : P (m N n) - P N ≤ m N n ^ 4 :=
    (sub_le_self _ (sq_nonneg _)).trans (P_bound hm)
  have h3 : m N n ^ 3 ≤ m N n ^ 4 := pow_le_pow_right₀ hm (by decide)
  have h1 : (1:ℝ) ≤ m N n ^ 4 := one_le_pow₀ hm
  have hz : -Real.log d ≤ |Real.log d| * m N n ^ 4 :=
    (neg_le_abs _).trans (le_mul_of_one_le_right (abs_nonneg _) h1)
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold depthCost
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  refine (add_le_add ?_ h1).trans_eq (add_comm _ _)
  rw [le_div_iff₀ h2]
  linarith [mul_le_mul_of_nonneg_left hp hg,
    mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1+q)]

theorem polynomial_ρ_small (C : ℝ) (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ r * ρ N n < ε := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero r).const_mul C
  rw [mul_zero] at h
  simpa only [mul_assoc, ρ] using eventually_m (h.eventually_lt_const he)

theorem eventual_depth (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∃ k : ℕ, η (B N n) q ≤ (1/L d g N n)/2^k ∧
      (1/L d g N n)/2^k < 2*η (B N n) q ∧
      (k : ℝ) + 1 ≤ depthCost d g q * m N n ^ 4 := by
  filter_upwards [eventually_m (eventually_ge_atTop (1:ℝ)), eventually_B (eventually_ge_atTop d)]
    with N hm hb
  intro n
  have hl : L d g N n ≤ 1 := (div_le_one (B_pos N n)).mpr ((δ_le_start hd hg N n).trans (hb n))
  have hh := (η_le_one (B_ge_one N n) hq).trans ((one_le_div (L_pos hd g N n)).mpr hl)
  obtain ⟨r, _, k, hk, hk', he⟩ := exists_dyadic_cutoff (η_pos (B_pos N n) q) hh
  have he' : r = (1/L d g N n)/2^k := (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans he)
  subst r
  exact ⟨k,hk,hk',depth_le hd hg hq (hm n) hk⟩

end CriticalNS.Scale
