module

public import CriticalNS.Correction.RadiusWindow
public import CriticalNS.Vortex.DampedCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 第 5 节局域修正的标量权重。先保留频带逐项的两个来源，再用三次质量界
和一次点值界消去 d。导数落在频带上的项另用质量界，不损失最小波长。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Damped
variable {b d R X : ℝ}

def bandPeak (b d : ℝ) := τ b / d^3
def bandMass (b d : ℝ) := √b * d^2 * sigma d
def localMass (b R d : ℝ) := min (bandMass b d) (R^3 * bandPeak b d)
def linearStress (b R d : ℝ) := (√b)⁻¹ * localMass b R d / R
def linearForce (b R d : ℝ) := (√b)⁻¹ * localMass b R d * (R⁻¹^2 + R⁻¹*d⁻¹)

theorem bandPeak_pos (hb : 0 < b) (hd : 0 < d) : 0 < bandPeak b d :=
  div_pos (τ_pos hb) (pow_pos hd _)

theorem bandMass_pos (hb : 0 < b) (hd : 0 < d) : 0 < bandMass b d :=
  mul_pos (mul_pos (Real.sqrt_pos.mpr hb) (pow_pos hd _)) (sigma_pos hd)

theorem localMass_pos (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) : 0 < localMass b R d :=
  lt_min (bandMass_pos hb hd) (mul_pos (pow_pos hr _) (bandPeak_pos hb hd))

theorem bandMass_le (hb : 0 < b) (hd : 0 < d) : bandMass b d ≤ √b * d := by
  unfold bandMass
  rw [sq,← mul_assoc,mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (mul_sigma_le_one hd)

theorem linearStress_pos (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) : 0 < linearStress b R d :=
  div_pos (mul_pos (by positivity) (localMass_pos hb hr hd)) hr

theorem linearStress_mass (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearStress b R d ≤ d^2 * sigma d / R := by
  have hp := Real.sqrt_pos.mpr hb
  unfold linearStress localMass
  apply div_le_div_of_nonneg_right _ hr.le
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_pos.mpr hp).le).trans_eq ?_
  unfold bandMass
  field_simp

theorem linearStress_le (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearStress b R d ≤ d / R := by
  refine (linearStress_mass hb hr hd).trans (div_le_div_of_nonneg_right ?_ hr.le)
  rw [sq,mul_assoc]
  exact mul_le_of_le_one_right hd.le (mul_sigma_le_one hd)

theorem linearStress_peak (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearStress b R d ≤ R^2 / (b^2 * d^3) := by
  have hp := Real.sqrt_pos.mpr hb
  unfold linearStress localMass
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_pos.mpr hp).le) hr.le).trans_eq ?_
  unfold bandPeak τ
  field_simp
  rw [Real.sq_sqrt hb.le]

theorem linearStress_fourth (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearStress b R d ^ 4 ≤ 1 / (b^2 * R) := by
  have hp := linearStress_pos hb hr hd
  rw [pow_succ]
  refine (mul_le_mul (pow_le_pow_left₀ hp.le (linearStress_le hb hr hd) 3)
    (linearStress_peak hb hr hd) hp.le (by positivity)).trans_eq ?_
  field_simp

theorem linearForce_eq (b R d : ℝ) :
    linearForce b R d = linearStress b R d * (R⁻¹ + d⁻¹) := by
  unfold linearForce linearStress
  simp only [div_eq_mul_inv]
  ring

theorem linearForce_le (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearForce b R d ≤ (linearStress b R d + 1) / R := by
  rw [linearForce_eq,mul_add,add_div,← div_eq_mul_inv,← div_eq_mul_inv]
  exact add_le_add le_rfl ((div_le_div_of_nonneg_right (linearStress_le hb hr hd) hd.le).trans_eq
    (by field_simp))


end CriticalNS.Scale
