module

public import CriticalNS.Transport.Hill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 三维乘积权的慢变界。取 n=6 时为正权重引理中的 36 次幂。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter
open scoped Real ContDiff

def decayWeight (u : Vec) (n : ℕ) : ℝ :=
  ∏ j : Axis, 1 / (1 + (u j)^2)^n
theorem decayWeight_shift (u v : Vec) (n : ℕ) :
    decayWeight (u-v) n ≤ (1+‖v‖)^(6*n) * decayWeight u n := by
  have hcoord : ∀ j : Axis,
      1 / (1 + ((u - v) j) ^ 2) ^ n ≤ (1 + ‖v‖) ^ (2 * n) * (1 / (1 + (u j) ^ 2) ^ n) := by
    intro j
    have ha_eq : u j = (u - v) j + v j := by simp
    set a := (u - v) j
    set b := v j
    have hb_norm : |b| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) v j
    have h2a : 2 * |a| ≤ 1 + a ^ 2 := by
      have hsq : 0 ≤ (1 - |a|) ^ 2 := sq_nonneg (1 - |a|)
      have habs : |a| ^ 2 = a ^ 2 := sq_abs a
      linarith
    have hab : a * b ≤ |a| * |b| := by
      rw [← abs_mul]
      exact le_abs_self (a * b)
    have hstep1 : 1 + (a + b) ^ 2 ≤ (1 + |b|) ^ 2 * (1 + a ^ 2) := by
      have h2ab : 2 * (a * b) ≤ 2 * |a| * |b| := by linarith
      have hmul : (2 * |a|) * |b| ≤ (1 + a ^ 2) * |b| :=
        mul_le_mul_of_nonneg_right h2a (abs_nonneg b)
      have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
      have ha2b2 : 0 ≤ a ^ 2 * b ^ 2 := by positivity
      have hb0 : 0 ≤ |b| * (1 + a ^ 2) := by positivity
      nlinarith
    have hstep2 : (1 + |b|) ^ 2 ≤ (1 + ‖v‖) ^ 2 := by
      gcongr
    have hbase : 1 + (u j) ^ 2 ≤ (1 + ‖v‖) ^ 2 * (1 + a ^ 2) := by
      rw [ha_eq]
      calc
        1 + (a + b) ^ 2 ≤ (1 + |b|) ^ 2 * (1 + a ^ 2) := hstep1
        _ ≤ (1 + ‖v‖) ^ 2 * (1 + a ^ 2) := by gcongr
    have hpow : (1 + (u j) ^ 2) ^ n ≤ ((1 + ‖v‖) ^ 2 * (1 + a ^ 2)) ^ n :=
      pow_le_pow_left₀ (by positivity) hbase n
    have hpow' : (1 + (u j) ^ 2) ^ n ≤ (1 + ‖v‖) ^ (2 * n) * (1 + a ^ 2) ^ n := by
      calc
        (1 + (u j) ^ 2) ^ n ≤ ((1 + ‖v‖) ^ 2 * (1 + a ^ 2)) ^ n := hpow
        _ = ((1 + ‖v‖) ^ 2) ^ n * (1 + a ^ 2) ^ n := mul_pow _ _ _
        _ = (1 + ‖v‖) ^ (2 * n) * (1 + a ^ 2) ^ n := by rw [← pow_mul]
    have hpos_a : 0 < (1 + a ^ 2) ^ n := by positivity
    have hpos_u : 0 < (1 + (u j) ^ 2) ^ n := by positivity
    rw [mul_one_div, div_le_iff₀ hpos_a, div_mul_eq_mul_div, le_div_iff₀ hpos_u]
    linarith
  calc
    decayWeight (u - v) n
      = ∏ j : Axis, 1 / (1 + ((u - v) j) ^ 2) ^ n := rfl
    _ ≤ ∏ j : Axis, (1 + ‖v‖) ^ (2 * n) * (1 / (1 + (u j) ^ 2) ^ n) := by
      gcongr with j
      exact hcoord j
    _ = (∏ _j : Axis, (1 + ‖v‖) ^ (2 * n)) * ∏ j : Axis, 1 / (1 + (u j) ^ 2) ^ n :=
      Finset.prod_mul_distrib
    _ = (1 + ‖v‖) ^ (6 * n) * decayWeight u n := by
      rw [decayWeight, Finset.prod_const, Finset.card_univ, show Fintype.card Axis = 3 from Fintype.card_fin 3, ← pow_mul]
      ring_nf

theorem decayWeight_lower (u : Vec) (n : ℕ) :
    1 / (1 + ‖u‖)^(6*n) ≤ decayWeight u n := by
  have hshift := decayWeight_shift u u n
  have hzero : decayWeight (u - u) n = 1 := by
    simp [decayWeight]
  rw [hzero] at hshift
  have hpos : 0 < (1 + ‖u‖) ^ (6 * n) := by positivity
  rw [div_le_iff₀ hpos]
  linarith


theorem decayWeight_upper (u : Vec) (n : ℕ) :
    decayWeight u n ≤ 1 / (1 + ‖u‖^2)^n := by
  unfold decayWeight
  rw [Fin.prod_univ_three, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hprod : 1 + ((u 0)^2 + (u 1)^2 + (u 2)^2) ≤
      (1 + (u 0)^2) * (1 + (u 1)^2) * (1 + (u 2)^2) := by
    have h0 : 0 ≤ (u 0)^2 := sq_nonneg _
    have h1 : 0 ≤ (u 1)^2 := sq_nonneg _
    have h2 : 0 ≤ (u 2)^2 := sq_nonneg _
    have h01 : 0 ≤ (u 0)^2 * (u 1)^2 := by positivity
    have h02 : 0 ≤ (u 0)^2 * (u 2)^2 := by positivity
    have h12 : 0 ≤ (u 1)^2 * (u 2)^2 := by positivity
    have h012 : 0 ≤ (u 0)^2 * (u 1)^2 * (u 2)^2 := by positivity
    linarith
  have hrew : (1 / (1 + (u 0)^2)^n) * (1 / (1 + (u 1)^2)^n) * (1 / (1 + (u 2)^2)^n) =
      1 / ((1 + (u 0)^2) * (1 + (u 1)^2) * (1 + (u 2)^2))^n := by
    rw [mul_pow, mul_pow]
    ring
  rw [hrew]
  gcongr

theorem decayWeight_norm_bound (u : Vec) (n : ℕ) :
    decayWeight u n ≤ (2:ℝ)^n / (1 + ‖u‖)^(2*n) := by
  refine (decayWeight_upper u n).trans ?_
  have hsq : (1 + ‖u‖)^2 ≤ 2 * (1 + ‖u‖^2) := by
    have : 0 ≤ (1 - ‖u‖)^2 := sq_nonneg _
    linarith
  have hpow : (1 + ‖u‖)^(2 * n) ≤ (2 : ℝ)^n * (1 + ‖u‖^2)^n := by
    calc (1 + ‖u‖)^(2 * n) = ((1 + ‖u‖)^2)^n := pow_mul _ _ _
      _ ≤ (2 * (1 + ‖u‖^2))^n := by gcongr
      _ = (2 : ℝ)^n * (1 + ‖u‖^2)^n := mul_pow _ _ _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem decayWeight_pos (u : Vec) (n : ℕ) : 0 < decayWeight u n :=
  lt_of_lt_of_le (by positivity) (decayWeight_lower u n)

theorem decayWeight_smooth (n : ℕ) : ContDiff ℝ ∞ (fun u : Vec => decayWeight u n) := by
  have h (i : Axis) : ContDiff ℝ ∞ (fun u : Vec => 1 / (1 + (u i)^2)^n) :=
    contDiff_const.div ((contDiff_const.add
      ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).contDiff.pow 2)).pow n) (fun _ => by positivity)
  simp only [decayWeight, Fin.prod_univ_three]
  exact ((h 0).mul (h 1)).mul (h 2)


end CriticalNS.Scheme
