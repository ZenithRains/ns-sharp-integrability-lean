module

public import CriticalNS.Foundation.TailMoment
public import CriticalNS.Scales.TailLog
public import CriticalNS.Scales.TailSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Parametric Logarithmic Stage Scales

Defines the slow logarithmic frequency growth `B_n = m_n^{K m_n}` and polynomial residual decay
`ρ_n = m_n^{-r}` for arbitrary continuous real exponents `K > 0` and `r > 0`.
-/
@[expose] public section
noncomputable section
namespace CriticalNS.Slow

open Scale Filter
open scoped Real Topology

variable {r K g d : ℝ} {N n : ℕ}

def B (K : ℝ) (N n : ℕ) := m N n ^ (K * m N n)

def ρ (r : ℝ) (N n : ℕ) := m N n ^ (-r)

def S (N n : ℕ) := ∑ i ∈ Finset.range n, m N i * Real.log (m N i)

def δ (d g K : ℝ) (N n : ℕ) := d * Real.exp (-(g * K) * S N n)

def L (d g K : ℝ) (N n : ℕ) := δ d g K N n / B K N n

theorem m_pos (hN : 1 ≤ N) (n : ℕ) : 0 < m N n :=
  zero_lt_one.trans_le (Tail.m_ge_one hN n)

theorem B_pos (hN : 1 ≤ N) (K : ℝ) (n : ℕ) : 0 < B K N n :=
  Real.rpow_pos_of_pos (m_pos hN n) _

theorem B_ge_one (hN : 1 ≤ N) (hK : 0 ≤ K) (n : ℕ) : 1 ≤ B K N n :=
  Real.one_le_rpow (Tail.m_ge_one hN n) (mul_nonneg hK (m_nonneg _ _))

theorem log_B (hN : 1 ≤ N) (K : ℝ) (n : ℕ) :
    Real.log (B K N n) = K * m N n * Real.log (m N n) :=
  Real.log_rpow (m_pos hN n) _

theorem B_step (hN : 1 ≤ N) (hK : 0 ≤ K) (n : ℕ) :
    B K N n * m N n ^ K ≤ B K N (n + 1) := by
  rw [B, B, ← Real.rpow_add (m_pos hN n), m_succ, mul_add, mul_one]
  exact Real.rpow_le_rpow (m_nonneg _ _) (le_add_of_nonneg_right zero_le_one)
    (add_nonneg (mul_nonneg hK (m_nonneg _ _)) hK)

theorem B_ratio (hN : 1 ≤ N) (hK : 0 ≤ K) (n : ℕ) :
    m N n ^ K ≤ B K N (n + 1) / B K N n :=
  (le_div_iff₀ (B_pos hN K n)).mpr ((mul_comm _ _).trans_le (B_step hN hK n))

theorem B_tendsto (hN : 1 ≤ N) (hK : 0 < K) : Tendsto (B K N) atTop atTop := by
  apply tendsto_atTop_mono (f := fun n => m N n ^ K) ?_
    ((tendsto_rpow_atTop hK).comp (m_tendsto N))
  exact fun n => Real.rpow_le_rpow_of_exponent_le (Tail.m_ge_one hN n)
    (le_mul_of_one_le_right hK.le (Tail.m_ge_one hN n))

theorem S_succ (N n : ℕ) :
    S N (n + 1) = S N n + m N n * Real.log (m N n) := Finset.sum_range_succ _ _

theorem δ_pos (hd : 0 < d) (g K : ℝ) (N n : ℕ) : 0 < δ d g K N n :=
  mul_pos hd (Real.exp_pos _)

theorem L_pos (hd : 0 < d) (hN : 1 ≤ N) (g K : ℝ) (n : ℕ) :
    0 < L d g K N n := div_pos (δ_pos hd g K N n) (B_pos hN K n)

theorem B_mul_L (hN : 1 ≤ N) (d g K : ℝ) (n : ℕ) :
    B K N n * L d g K N n = δ d g K N n := mul_div_cancel₀ _ (B_pos hN K n).ne'

theorem δ_zero (d g K : ℝ) (N : ℕ) : δ d g K N 0 = d := by simp [δ, S]

theorem δ_succ (hN : 1 ≤ N) (d g K : ℝ) (n : ℕ) :
    δ d g K N (n + 1) = δ d g K N n * B K N n ^ (-g) := by
  rw [δ, δ, S_succ, mul_add, Real.exp_add, Real.rpow_def_of_pos (B_pos hN K n), log_B hN]
  rw [mul_assoc]
  congr 3
  ring

theorem δ_ratio_zero (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K) :
    Tendsto (fun n => δ d g K N (n + 1) / δ d g K N n) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop hg).comp (B_tendsto hN hK)).congr fun n => ?_
  rw [δ_succ hN, mul_div_cancel_left₀ _ (δ_pos hd _ _ _ _).ne']
  rfl

theorem log_domain (hN : 1 ≤ N) (hd : 0 < d) (g K : ℝ) (n : ℕ) :
    Real.log (1 / L d g K N n) =
      K * m N n * Real.log (m N n) - Real.log d + g * K * S N n := by
  rw [one_div, Real.log_inv, L, Real.log_div (δ_pos hd _ _ _ _).ne' (B_pos hN _ _).ne',
    δ, Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp, log_B hN]
  ring

theorem log_B_le (hN : 1 ≤ N) (hK : 0 ≤ K) (hKN : K ≤ N) (n : ℕ) :
    Real.log (B K N n) ≤ m N n ^ 3 := by
  have hm := m_pos hN n
  have hk : K ≤ m N n := hKN.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
  rw [log_B hN]
  refine (mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos hm).trans (sub_le_self _ zero_le_one))
    (mul_nonneg hK hm.le)).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hm.le) hm.le).trans_eq
    (by ring)

theorem S_le (hN : 1 ≤ N) (hK : 0 ≤ K) (hKN : K ≤ N) (n : ℕ) :
    K * S N n ≤ P (m N n) - P N := by
  induction n with
  | zero => simp [S, m]
  | succ n ih =>
    rw [S_succ, mul_add, ← mul_assoc, ← log_B hN, m_succ]
    linarith [P_succ (m N n), log_B_le hN hK hKN n]

theorem log_domain_le (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 ≤ g)
    (hK : 0 ≤ K) (hKN : K ≤ N) (n : ℕ) :
    Real.log (1 / L d g K N n) ≤ Real.log (1 / Scale.L d g N n) := by
  rw [log_domain hN hd, Scale.log_domain hd, ← log_B hN, mul_assoc]
  exact add_le_add (sub_le_sub_right (log_B_le hN hK hKN n) _)
    (mul_le_mul_of_nonneg_left (S_le hN hK hKN n) hg)

theorem ρ_eq_inv (r : ℝ) (N n : ℕ) : ρ r N n = (m N n ^ r)⁻¹ :=
  Real.rpow_neg (m_nonneg N n) r

end CriticalNS.Slow
