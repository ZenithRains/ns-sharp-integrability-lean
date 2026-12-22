module

public import CriticalNS.Uniqueness.RegularityProject
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 单位三维环面的有限 Fourier 投影。频率立方体的模式数为 (2n+1)³。
Lᵖ 到 L² 的损失正好是模式数的 1/p−1/2 次幂。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Regularity

open CriticalNS.Fourier MeasureTheory Filter
open scoped Real RealInnerProductSpace ENNReal Topology

variable {u v : Slice} {p q : ℝ}

theorem integral_inner_le (hpq : Real.HolderConjugate p q)
    (hu : MemLp u (ENNReal.ofReal p) dx) (hv : MemLp v (ENNReal.ofReal q) dx) :
    |∫ x, ⟪u x, v x⟫ ∂dx| ≤
      (eLpNorm u (ENNReal.ofReal p) dx).toReal * (eLpNorm v (ENNReal.ofReal q) dx).toReal := by
  let _ : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    ENNReal.holderConjugate_iff.mpr hpq.inv_add_inv_ennreal
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := dx) hpq
    (f := fun x => ‖u x‖) (g := fun x => ‖v x‖)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _) hu.norm hv.norm
  rw [← lp_rpow_eq_integral hpq.pos hu, ← lp_rpow_eq_integral hpq.symm.pos hv,
    one_div,one_div,Real.rpow_rpow_inv ENNReal.toReal_nonneg hpq.ne_zero,
    Real.rpow_rpow_inv ENNReal.toReal_nonneg hpq.symm.ne_zero] at hh
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (hu.norm.integrable_mul hv.norm)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)).trans hh

def loss (p : ℝ) := 3 * (1/p-1/2)

theorem loss_nonneg (hp : 0 < p) (hp' : p ≤ 2) : 0 ≤ loss p :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (one_div_le_one_div_of_le hp hp'))

theorem factor_eq (n : ℕ) (hpq : Real.HolderConjugate p q) :
    (√((frequencyCube n).card:ℝ))^(1-2/q) = (2*(n:ℝ)+1)^loss p := by
  have h : 3 * ((1/2:ℝ) * (1-2/q)) = loss p := by
    rw [loss,one_div p,div_eq_mul_inv 2 q]
    linarith only [hpq.inv_add_inv_eq_one]
  rw [card_frequencyCube,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast_mul (by positivity),Nat.cast_ofNat,h]

theorem project_Lq (n : ℕ) (hpq : Real.HolderConjugate p q) (hp : p ≤ 2) (u : Slice) :
    (eLpNorm (project n u) (ENNReal.ofReal q) dx).toReal ≤
      (2*(n:ℝ)+1)^loss p * √(squareMass n u) := by
  have hq : 2 ≤ q := by
    rw [hpq.conjugate_eq,le_div_iff₀ hpq.sub_one_pos]
    linarith
  have hs := (smooth_project n u).memLp
  have ht : (eLpNorm (project n u) (ENNReal.ofReal 2) dx).toReal ≤ √(squareMass n u) := by
    rw [ENNReal.ofReal_ofNat, project_L2]
  refine (lp_interpolate zero_lt_two hq (hs _) (Real.sqrt_nonneg _) (by positivity)
    ht (Eventually.of_forall (project_sup n u)) (hs _)).trans_eq ?_
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), factor_eq n hpq,
    mul_left_comm,← Real.rpow_add_of_nonneg (Real.sqrt_nonneg _)
      (div_nonneg zero_le_two hpq.symm.nonneg)
      (sub_nonneg.mpr ((div_le_one hpq.symm.pos).mpr hq)),add_sub_cancel,Real.rpow_one]

theorem project_Lp_L2 (n : ℕ) (hp : 1 < p) (hp' : p ≤ 2)
    (hu : MemLp u (ENNReal.ofReal p) dx) :
    √(squareMass n u) ≤
      (2*(n:ℝ)+1)^loss p * (eLpNorm u (ENNReal.ofReal p) dx).toReal := by
  have hq : Real.HolderConjugate p (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hm := squareMass_nonneg n u
  rcases hm.eq_or_lt with h | h
  · rw [← h, Real.sqrt_zero]
    positivity
  have hh := integral_inner_le hq hu ((smooth_project n u).memLp _)
  rw [mass_inner n (hu.integrable (by simpa using ENNReal.ofReal_le_ofReal hp.le)),
    abs_of_nonneg hm] at hh
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr h)
  rw [← sq, Real.sq_sqrt hm, mul_assoc, mul_left_comm]
  exact hh.trans (mul_le_mul_of_nonneg_left (project_Lq n hq hp' u) ENNReal.toReal_nonneg)

theorem project_Lp_Lq (n : ℕ) (hpq : Real.HolderConjugate p q) (hp : p ≤ 2)
    (hu : MemLp u (ENNReal.ofReal p) dx) :
    (eLpNorm (project n u) (ENNReal.ofReal q) dx).toReal ≤
      (2*(n:ℝ)+1)^(2*loss p) * (eLpNorm u (ENNReal.ofReal p) dx).toReal := by
  refine (project_Lq n hpq hp u).trans ?_
  refine (mul_le_mul_of_nonneg_left (project_Lp_L2 n hpq.lt hp hu) (by positivity)).trans_eq ?_
  rw [← mul_assoc,← Real.rpow_add (by positivity),two_mul (loss p)]

end CriticalNS.Regularity
