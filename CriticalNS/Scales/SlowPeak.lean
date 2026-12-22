module

public import CriticalNS.Scales.SlowSum
public import CriticalNS.Scales.TailLog
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 真实峰值尺度与命题 4.2 中的对数权重。保留乘法常数及首阶极限。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Slow

open Scale Filter
open scoped Real Topology

variable {N : ℕ} {A a b d g K : ℝ} {r : ℕ → ℝ}

theorem loglog_limit (hN : 1 ≤ N) (hA : 0 < A)
    (hr : Tendsto (fun n => Real.log (r n) / (m N n^2 * Real.log (m N n)))
      atTop (𝓝 A)) :
    Tendsto (fun n => Real.log (Real.log (r n)) / Real.log (m N n)) atTop (𝓝 2) := by
  have hm := Real.tendsto_log_atTop.comp (m_tendsto N)
  have h₁ := (hr.log hA.ne').div_atTop hm
  have h₂ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hm
  have ht := (h₁.add h₂).add_const 2
  rw [zero_add,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 1),
    hr.eventually (lt_mem_nhds hA)] with n hn hx
  have hx' := m_pos hN n
  have hl := Real.log_pos hn
  have hu : 0 < Real.log (r n) := (div_pos_iff_of_pos_right (by positivity :
    0 < m N n^2 * Real.log (m N n))).mp hx
  simp only [Function.comp_apply, id]
  rw [Real.log_div hu.ne' (by positivity),Real.log_mul (by positivity) hl.ne',
    Real.log_pow, Nat.cast_ofNat]
  field_simp
  ring

theorem weight_limit (hN : 1 ≤ N) (hA : 0 < A)
    (hr : Tendsto (fun n => Real.log (r n) / (m N n^2 * Real.log (m N n)))
      atTop (𝓝 A)) :
    Tendsto (fun n => Tail.logWeight (r n) / (m N n * Real.log (m N n)))
      atTop (𝓝 √(A*2)) := by
  refine (hr.mul (loglog_limit hN hA hr)).sqrt.congr' ?_
  filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 1),
    hr.eventually (lt_mem_nhds hA)] with n hn hx
  have hm := m_pos hN n
  have hl := Real.log_pos hn
  have hu : 0 < Real.log (r n) := (div_pos_iff_of_pos_right (by positivity :
    0 < m N n^2 * Real.log (m N n))).mp hx
  rw [div_mul_div_comm,show (m N n^2 * Real.log (m N n)) * Real.log (m N n) =
    (m N n * Real.log (m N n))^2 by ring,Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq (by positivity)]
  rfl

def peak (a d g K : ℝ) (N n : ℕ) := a * B K N n^2 / L d g K N n

theorem peak_pos (hN : 1 ≤ N) (ha : 0 < a) (hd : 0 < d) (g K : ℝ) (n : ℕ) :
    0 < peak a d g K N n :=
  div_pos (mul_pos ha (pow_pos (B_pos hN K n) _)) (L_pos hd hN _ _ _)

theorem peak_log (hN : 1 ≤ N) (ha : 0 < a) (hd : 0 < d) (g K : ℝ) :
    Tendsto (fun n => Real.log (peak a d g K N n) / (m N n^2 * Real.log (m N n)))
      atTop (𝓝 (g*K/2)) := by
  refine (quadratic_limit hN (Real.log a-Real.log d) (3*K) (g*K)).congr fun n => ?_
  have hb := B_pos hN K n
  rw [peak,div_eq_mul_one_div (a * B K N n^2),Real.log_mul (by positivity)
    (one_div_pos.mpr (L_pos hd hN _ _ _)).ne', Real.log_mul ha.ne' (by positivity),
    Real.log_pow,log_B hN,log_domain hN hd,Nat.cast_ofNat]
  ring

theorem peak_tendsto (hN : 1 ≤ N) (ha : 0 < a) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K) :
    Tendsto (peak a d g K N) atTop atTop := by
  have hp := (peak_log hN ha hd g K).pos_mul_atTop (by positivity) (square_log N)
  refine (Real.tendsto_exp_atTop.comp hp).congr' ?_
  filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 1)] with n hn
  have hm := m_pos hN n
  have hl := Real.log_pos hn
  simp only [Function.comp_apply,div_mul_cancel₀ _
    (by positivity : m N n ^2*Real.log (m N n) ≠ 0),Real.exp_log (peak_pos hN ha hd g K n)]

theorem peak_weight (hN : 1 ≤ N) (ha : 0 < a) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K) :
    Tendsto (fun n => Tail.logWeight (peak a d g K N n) / (m N n * Real.log (m N n)))
      atTop (𝓝 √(g*K)) := by
  simpa using weight_limit hN (by positivity) (peak_log hN ha hd g K)


theorem cubic_log (hN : 1 ≤ N) (hb : 0 < b) (K : ℝ) :
    Tendsto (fun n => Real.log (b * B K N n^3) / (m N n * Real.log (m N n)))
      atTop (𝓝 (3*K)) := by
  refine (linear_limit hN (Real.log b) (3*K)).congr fun n => ?_
  have hx := B_pos hN K n
  rw [Real.log_mul hb.ne' (by positivity),Real.log_pow,Nat.cast_ofNat,log_B hN]
  ring

theorem cubic_log_succ (hN : 1 ≤ N) (hb : 0 < b) (K : ℝ) :
    Tendsto (fun n => Real.log (b * B K N (n+1)^3) / (m N n * Real.log (m N n)))
      atTop (𝓝 (3*K)) := by
  have hs : 1 ≤ N+1 := by omega
  have hl := (m_div_n (N+1)).div (m_div_n N) one_ne_zero
  have ht := (log_m_div_log_n hs).div (log_m_div_log_n hN) one_ne_zero
  have he := ((cubic_log hs hb K).mul hl).mul ht
  rw [div_one,mul_one,mul_one] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ),(m_tendsto N).eventually (eventually_gt_atTop 1)]
    with n hn hm
  have hm' : 1 < m (N+1) n := lt_trans hm (by rw [m,m,Nat.cast_add,Nat.cast_one]; linarith)
  have hl' := Real.log_pos hm'
  have hl₀ := Real.log_pos hm
  have hl₁ := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  have hx := m_pos hs n
  have hy := m_pos hN n
  rw [show B K N (n+1) = B K (N+1) n by
    rw [B,B,show m N (n+1)=m (N+1) n by simp [m];ring]]
  simp only [Pi.div_apply]
  field_simp


theorem cubic_above {c : ℝ} (hN : 1 ≤ N) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hg : 0 < g) (hK : 0 < K) (hc : c*√(g*K) < 3*K) :
    ∀ᶠ n in atTop, Real.exp (c * Tail.logWeight (peak a d g K N n)) ≤ b * B K N n^3 := by
  have he := ((peak_weight hN ha hd hg hK).const_mul c).eventually_lt (cubic_log hN hb K) hc
  filter_upwards [(linear_log N).eventually (eventually_gt_atTop 0),he] with n hn ht
  have hm := B_pos hN K n
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hn] at ht
  exact (Real.lt_log_iff_exp_lt (by positivity)).mp ht |>.le

theorem cubic_below_succ {C : ℝ} (hN : 1 ≤ N) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hg : 0 < g) (hK : 0 < K) (hC : 3*K < C*√(g*K)) :
    ∀ᶠ n in atTop, b * B K N (n+1)^3 ≤ Real.exp (C * Tail.logWeight (peak a d g K N n)) := by
  have he := (cubic_log_succ hN hb K).eventually_lt ((peak_weight hN ha hd hg hK).const_mul C) hC
  filter_upwards [(linear_log N).eventually (eventually_gt_atTop 0),he] with n hn ht
  have hm := B_pos hN K (n+1)
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hn] at ht
  exact (Real.log_lt_iff_lt_exp (by positivity)).mp ht |>.le

end CriticalNS.Slow
