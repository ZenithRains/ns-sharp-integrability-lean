module

public import CriticalNS.Scales.SlowPeak
public import CriticalNS.Scales.Closure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 上尾所需的纯序与有限和步骤。择步只需阈值列趋向正无穷，
不要求单调。慢参数下另给几何常数的显式选择。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Slow

open Scale Filter
open scoped Real Topology

variable {N : ℕ} {C d g K q : ℝ} {w : ℕ → Velocity}

theorem eventual_between {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {P : ℕ → Prop} (hp : ∀ᶠ n in atTop, P n) :
    ∀ᶠ R in atTop, ∃ n, P n ∧ r n ≤ R ∧ R ≤ r (n+1) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop (r m)] with R hR
  by_contra hh
  have h (n : ℕ) (hn : m ≤ n) : r n ≤ R := by
    induction n,hn using Nat.le_induction with
    | base => exact hR
    | succ n hn ih => exact (not_le.mp fun hl => hh ⟨n,hm n hn,ih,hl⟩).le
  obtain ⟨n,hn,hl⟩ := ((eventually_ge_atTop m).and
    (hr.eventually (eventually_gt_atTop R))).exists
  exact not_lt_of_ge (h n hn) hl

theorem weight_mono {r R : ℝ} (hr : 0 < r) (hs : 1 ≤ Real.log r) (h : r ≤ R) :
    Tail.logWeight r ≤ Tail.logWeight R := by
  have hl := Real.log_le_log hr h
  have hc := zero_lt_one.trans_le hs
  exact Real.sqrt_le_sqrt (mul_le_mul hl (Real.log_le_log hc hl)
    (Real.log_nonneg hs) (hc.le.trans hl))

def prefixCost (q C : ℝ) := C*q/(q-1)

theorem prefixCost_pos (hq : 1 < q) (hC : 0 < C) : 0 < prefixCost q C :=
  div_pos (mul_pos hC (zero_lt_one.trans hq)) (sub_pos.mpr hq)

theorem prefix_geometric {r : ℕ → ℝ} (hq : 1 < q) (hC : 0 ≤ C)
    (hr : ∀ n, 0 ≤ r n) (hs : ∀ n, q * r n ≤ r (n+1))
    (hw : ∀ n t x, ‖w n t x‖ ≤ C * r n) (n : ℕ) (t : ℝ) (x : Torus) :
    ‖approx w (n+1) t x‖ ≤ prefixCost q C * r n := by
  have hp : 0 < q-1 := sub_pos.mpr hq
  have hc : 0 ≤ C/(q-1) := div_nonneg hC hp.le
  have he : prefixCost q C = C/(q-1) + C := by
    rw [prefixCost]
    field_simp
    ring
  induction n with
  | zero =>
    rw [approx_succ,approx_zero,zero_add,he]
    exact (hw 0 t x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (hr 0))
  | succ n ih =>
    rw [approx_succ,Pi.add_apply,Pi.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add ih (hw _ t x)).trans ?_)
    rw [he,add_mul (C/(q-1)) C (r (n+1))]
    refine add_le_add ?_ le_rfl
    rw [← he,prefixCost,mul_div_right_comm,mul_assoc _ q]
    exact mul_le_mul_of_nonneg_left (hs n) hc

theorem B_growth (hN : 1 ≤ N) (hK : 0 ≤ K) (n : ℕ) :
    (2:ℝ)^K * B K N n ≤ B K N (n+1) := by
  have hm := m_pos hN n
  have hs : 2 ≤ m N (n+1) := by rw [m_succ]; linarith [Tail.m_ge_one hN n]
  rw [B,B,m_succ,mul_add,mul_one,Real.rpow_add (by positivity),mul_comm]
  rw [m_succ] at hs
  exact mul_le_mul (Real.rpow_le_rpow hm.le (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg hK hm.le)) (Real.rpow_le_rpow (by norm_num) hs hK)
      (by positivity) (by positivity)

theorem peak_growth (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 ≤ g) (hK : 0 ≤ K) (n : ℕ) :
    ((2:ℝ)^K)^3 * (B K N n^2/L d g K N n) ≤
      B K N (n+1)^2/L d g K N (n+1) := by
  have ht := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (B_pos hN _ n).le) (B_growth hN hK n) 3
  have hδ : δ d g K N (n+1) ≤ δ d g K N n := by
    rw [δ_succ hN]
    exact mul_le_of_le_one_right (δ_pos hd g K N n).le
      (Real.rpow_le_one_of_one_le_of_nonpos (B_ge_one hN hK n) (neg_nonpos.mpr hg))
  rw [L,L,div_div_eq_mul_div,div_div_eq_mul_div,← pow_succ,← pow_succ,← mul_div_assoc,
    ← mul_pow]
  refine (div_le_div_of_nonneg_right ht (δ_pos hd g K N n).le).trans ?_
  exact div_le_div_of_nonneg_left (pow_nonneg (B_pos hN _ _).le _) (δ_pos hd g K N (n+1)) hδ

theorem peak_prefix (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 ≤ g) (hK : 0 < K)
    (hC : 0 ≤ C) (hw : ∀ n t x, ‖w n t x‖ ≤ C * B K N n^2 / L d g K N n)
    (n : ℕ) (t : ℝ) (x : Torus) :
    ‖approx w (n+1) t x‖ ≤ peak (2*prefixCost (((2:ℝ)^K)^3) C) d g K N n / 2 := by
  have hq := one_lt_pow₀ (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hK)
    (by decide : (3:ℕ) ≠ 0)
  refine (prefix_geometric hq hC (fun i => div_nonneg (sq_nonneg _) (L_pos hd hN _ _ i).le)
    (peak_growth hN hd hg hK.le) (fun i s y => (hw i s y).trans_eq (mul_div_assoc _ _ _))
    n t x).trans_eq ?_
  unfold peak
  ring

end CriticalNS.Slow
