module

public import CriticalNS.Scales.SlowDepth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 慢尺度的对数和。直接将 log(m/x) ≤ m/x−1 逐项求和，
得到误差至多 n(n+1)/2，无须积分比较或 Stirling 公式。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Slow

open Scale Filter
open scoped Real Topology

variable {N n : ℕ} {x y : ℝ}

def T (N n : ℕ) := ∑ i ∈ Finset.range n, m N i

theorem T_eq (N n : ℕ) : T N n = ((m N n^2 - m N n) - ((N:ℝ)^2 - N))/2 := by
  induction n with
  | zero => simp [T,m]
  | succ n ih =>
    rw [T,Finset.sum_range_succ,← T,ih,m_succ]
    ring

theorem log_gap (hx : 0 < x) (hxy : x ≤ y) :
    x * Real.log y ≤ x * Real.log x + (y-x) := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (hx.trans_le hxy) hx)) hx.le
  rw [Real.log_div (hx.trans_le hxy).ne' hx.ne',mul_sub x (y/x),mul_div_cancel₀ _ hx.ne'] at h
  linarith

theorem S_estimate (hN : 1 ≤ N) (n : ℕ) :
    T N n * Real.log (m N n) - (n:ℝ)*(n+1)/2 ≤ S N n ∧
    S N n ≤ T N n * Real.log (m N n) := by
  have hi (i : ℕ) (h : i ∈ Finset.range n) : m N i ≤ m N n :=
    add_le_add le_rfl (Nat.cast_le.mpr (Finset.mem_range.mp h).le)
  constructor
  · have hs := Finset.sum_le_sum (s := Finset.range n) fun i h =>
      log_gap (m_pos hN i) (hi i h)
    rw [← Finset.sum_mul, Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,← T,← S] at hs
    have ht : (n:ℝ)*m N n - T N n = (n:ℝ)*(n+1)/2 := by
      rw [T_eq,m]
      ring
    rw [ht] at hs
    linarith
  · rw [T, Finset.sum_mul]
    exact Finset.sum_le_sum fun i h => mul_le_mul_of_nonneg_left
      (Real.log_le_log (m_pos hN i) (hi i h)) (m_nonneg N i)

theorem T_limit (hN : 1 ≤ N) :
    Tendsto (fun n => T N n / (m N n)^2) atTop (𝓝 (1/2)) := by
  have hx := (m_tendsto N).inv_tendsto_atTop
  have ht := (((tendsto_const_nhds (x:=(1:ℝ))).sub hx).sub
    ((hx.pow 2).const_mul ((N:ℝ)^2 - N))).div_const 2
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero] at ht
  refine ht.congr fun n => ?_
  have hm := m_pos hN n
  rw [T_eq, Pi.inv_apply]
  field_simp

theorem S_squeeze (hN : 1 ≤ N) (hx : 1 < m N n) :
    T N n/(m N n)^2 - (Real.log (m N n))⁻¹/2 ≤
      S N n/((m N n)^2 * Real.log (m N n)) ∧
    S N n/((m N n)^2 * Real.log (m N n)) ≤ T N n/(m N n)^2 := by
  have hs := S_estimate hN n
  have hm := m_pos hN n
  have hl := Real.log_pos hx
  have hh : (n:ℝ)+1 ≤ m N n := by
    rw [m,add_comm]
    exact add_le_add (by exact_mod_cast hN) le_rfl
  have hb : (n:ℝ)*((n:ℝ)+1) ≤ m N n^2 := by
    rw [sq]
    exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans hh) hh (by positivity) hm.le
  constructor
  · field_simp
    linarith only [hs.1, hb]
  · field_simp
    linarith only [hs.2]

theorem S_limit (hN : 1 ≤ N) :
    Tendsto (fun n => S N n / ((m N n)^2 * Real.log (m N n))) atTop (𝓝 (1/2)) := by
  have h := T_limit hN
  have hl := (Real.tendsto_log_atTop.comp (m_tendsto N)).inv_tendsto_atTop
  have hs := h.sub (hl.div_const 2)
  simp only [zero_div,sub_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hs h ?_ ?_
  · filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 1)] with n hn
    exact (S_squeeze hN hn).1
  · filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 1)] with n hn
    exact (S_squeeze hN hn).2

theorem linear_log (N : ℕ) :
    Tendsto (fun n => m N n * Real.log (m N n)) atTop atTop :=
  (m_tendsto N).atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp (m_tendsto N))

theorem square_log (N : ℕ) :
    Tendsto (fun n => m N n^2 * Real.log (m N n)) atTop atTop :=
  ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (m_tendsto N)).atTop_mul_atTop₀
    (Real.tendsto_log_atTop.comp (m_tendsto N))

theorem linear_limit (hN : 1 ≤ N) (a b : ℝ) :
    Tendsto (fun n => (a + b*m N n*Real.log (m N n)) /
      (m N n * Real.log (m N n))) atTop (𝓝 b) := by
  have h := ((tendsto_const_nhds (x:=a)).div_atTop (linear_log N)).add_const b
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 1)] with n hn
  have hm := m_pos hN n
  have hl := Real.log_pos hn
  field_simp

theorem quadratic_limit (hN : 1 ≤ N) (a b c : ℝ) :
    Tendsto (fun n => (a + b*m N n*Real.log (m N n) + c*S N n) /
      (m N n^2 * Real.log (m N n))) atTop (𝓝 (c/2)) := by
  have h := ((linear_limit hN a b).div_atTop (m_tendsto N)).add ((S_limit hN).const_mul c)
  rw [zero_add,mul_one_div] at h
  refine h.congr' ?_
  filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 1)] with n hn
  have hm := m_pos hN n
  have hl := Real.log_pos hn
  field_simp

theorem log_domain_m {d : ℝ} (hN : 1 ≤ N) (hd : 0 < d) (g K : ℝ) :
    Tendsto (fun n => Real.log (1/L d g K N n) / (m N n^2 * Real.log (m N n)))
      atTop (𝓝 (g*K/2)) := by
  refine (quadratic_limit hN (-Real.log d) K (g*K)).congr fun n => ?_
  rw [log_domain hN hd, sub_eq_add_neg, add_comm (-Real.log d)]

theorem log_B_m (hN : 1 ≤ N) (K : ℝ) :
    Tendsto (fun n => Real.log (B K N n) / (m N n * Real.log (m N n)))
      atTop (𝓝 K) := by
  refine (linear_limit hN 0 K).congr fun n => ?_
  rw [log_B hN,zero_add]

theorem m_div_n (N : ℕ) : Tendsto (fun n : ℕ => m N n / n) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x:=(N:ℝ))).div_atTop
    tendsto_natCast_atTop_atTop).add_const 1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [m,add_div,div_self (by positivity)]

theorem log_m_div_log_n (hN : 1 ≤ N) :
    Tendsto (fun n : ℕ => Real.log (m N n) / Real.log n) atTop (𝓝 1) := by
  have h := (((m_div_n N).log one_ne_zero).div_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).add_const 1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hl := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  simp only [Function.comp_apply]
  rw [Real.log_div (m_pos hN n).ne' (by positivity),sub_div,div_self hl.ne']
  ring

/-- 原文以 n 为分母。这里 N 和 K 固定，两个极限无需 K>22。 -/
theorem slower {d : ℝ} (hN : 1 ≤ N) (hd : 0 < d) (g K : ℝ) :
    Tendsto (fun n : ℕ => Real.log (1/L d g K N n) / ((n:ℝ)^2 * Real.log n))
      atTop (𝓝 (g*K/2)) ∧
    Tendsto (fun n : ℕ => Real.log (B K N n) / (n * Real.log n))
      atTop (𝓝 K) := by
  have ha := ((log_domain_m hN hd g K).mul ((m_div_n N).pow 2)).mul (log_m_div_log_n hN)
  have hb := ((log_B_m hN K).mul (m_div_n N)).mul (log_m_div_log_n hN)
  rw [one_pow,mul_one,mul_one] at ha
  rw [mul_one,mul_one] at hb
  refine ⟨ha.congr' ?_,hb.congr' ?_⟩
  all_goals
    filter_upwards [eventually_gt_atTop (1:ℕ),(m_tendsto N).eventually (eventually_gt_atTop 1)]
      with n hn hx
    have hm := m_pos hN n
    have hl := Real.log_pos hx
    have hl' := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
    field_simp

end CriticalNS.Slow
