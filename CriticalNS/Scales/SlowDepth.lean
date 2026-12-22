module

public import CriticalNS.Scales.SlowScales
public import CriticalNS.Scales.BandDepth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 慢参数下的真实频带深度为 O(m² log m)。此处保留深度和对数因子，
避免把深度替换成 m⁴ 后无法用 ρ=m⁻²⁰ 吸收局域应力。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Slow

open Scale Filter
open scoped Real Topology

variable {d g K q : ℝ} {N n k : ℕ}

def logFactor (x : ℝ) := 1 + Real.log x

theorem logFactor_ge (hN : 1 ≤ N) (n : ℕ) : 1 ≤ logFactor (m N n) :=
  le_add_of_nonneg_right (Real.log_nonneg (Tail.m_ge_one hN n))

theorem S_nonneg (hN : 1 ≤ N) (n : ℕ) : 0 ≤ S N n :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (m_nonneg _ _) (Real.log_nonneg (Tail.m_ge_one hN i))

theorem S_upper (hN : 1 ≤ N) (n : ℕ) : S N n ≤ m N n ^ 2 * Real.log (m N n) := by
  have hm := m_pos hN n
  have hl := Real.log_nonneg (Tail.m_ge_one hN n)
  calc
    _ ≤ ∑ _ ∈ Finset.range n, m N n * Real.log (m N n) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h : m N i ≤ m N n := add_le_add le_rfl
        (Nat.cast_le.mpr (Finset.mem_range.mp hi).le)
      exact mul_le_mul h (Real.log_le_log (m_pos hN i) h)
        (Real.log_nonneg (Tail.m_ge_one hN i)) hm.le
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg N)) hm.le) hl

def depthScale (d g q K : ℝ) := 1 + ((1+q)*K+|Real.log d|+g*K)/Real.log 2

theorem depthScale_pos (d : ℝ) (hg : 0 ≤ g) (hq : 0 ≤ q) (hK : 0 ≤ K) :
    0 < depthScale d g q K := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold depthScale
  positivity

theorem log_depth (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (n : ℕ) :
    Real.log ((1/L d g K N n)/η (B K N n) q) ≤
      ((1+q)*K+|Real.log d|+g*K) * (m N n^2 * logFactor (m N n)) := by
  have hm := Tail.m_ge_one hN n
  have hn := (m_pos hN n).le
  have hl := logFactor_ge hN n
  have ht : Real.log (m N n) ≤ logFactor (m N n) := le_add_of_nonneg_left zero_le_one
  have h₀ : 1 ≤ m N n^2 * logFactor (m N n) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hm) hl
  have h₁ := mul_le_mul (le_self_pow₀ hm (by decide : (2:ℕ) ≠ 0)) ht
    (Real.log_nonneg hm) (sq_nonneg _)
  have h₂ := (S_upper hN n).trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  have h₃ := (neg_le_abs (Real.log d)).trans (le_mul_of_one_le_right (abs_nonneg _) h₀)
  rw [Real.log_div (one_div_ne_zero (L_pos hd hN _ _ _).ne') (η_pos (B_pos hN _ _) _).ne',
    log_domain hN hd,η,Real.log_rpow (B_pos hN _ _),log_B hN]
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (1+q)*K),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hg hK)]

theorem depth_le (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (hlo : η (B K N n) q ≤ (1/L d g K N n)/2^k) :
    (k:ℝ)+1 ≤ depthScale d g q K * m N n^2 * logFactor (m N n) := by
  have ha := η_pos (B_pos hN K n) q
  have hpow : (2:ℝ)^k ≤ (1/L d g K N n)/η (B K N n) q :=
    (le_div_iff₀ ha).mpr (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hlo)
  have h := (Real.log_le_log (by positivity) hpow).trans (log_depth hN hd hg hq hK n)
  rw [Real.log_pow] at h
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [depthScale,mul_assoc,add_mul,one_mul,div_mul_eq_mul_div,add_comm (k:ℝ)]
  exact add_le_add (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (Tail.m_ge_one hN n)) (logFactor_ge hN n)) ((le_div_iff₀ h₂).mpr h)

end CriticalNS.Slow
