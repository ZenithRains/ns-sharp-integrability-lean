module

public import CriticalNS.Transport.Hill
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Hill 涡的方向导数。系数 dk、db 乘以内积 ⟪x,h⟫ 后才是方向导数。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

def dk (x : Vec) : ℝ := if ‖x‖ ≤ 1 then -(15 / 2) else 0
def db (x : Vec) : ℝ := if ‖x‖ ≤ 1 then 0 else -(15 / (2 * R x ^ 7))

def dV (ξ x h : Vec) : Vec :=
  ((dk x + b x) * ⟪x, h⟫) • ξ +
  ((b x * z ξ x) • h + (db x * ⟪x, h⟫ * z ξ x + b x * ⟪h, ξ⟫) • x)

def dq (ξ x h : Vec) : ℝ :=
  ⟪V ξ x, dV ξ x h⟫ - dk x * ⟪x, h⟫ +
  3 / 2 * (dk x * ⟪x, h⟫) * s ξ x +
  3 / 2 * k x * (2 * ⟪x, h⟫ - 2 * z ξ x * ⟪h, ξ⟫)

def dflux (ξ : Vec) (i j : Axis) (x h : Vec) : ℝ :=
  dV ξ x h i * V ξ x j + V ξ x i * dV ξ x h j -
    dk x * ⟪x, h⟫ * ξ i * ξ j - dq ξ x h * axis i j

variable {u : ℝ → Vec} {h : Vec} {t : ℝ}

theorem deriv_coord (hu : HasDerivAt u h t) (i : Axis) :
    HasDerivAt (fun r => u r i) (h i) t :=
  (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ hu

theorem deriv_z (hu : HasDerivAt u h t) (ξ : Vec) :
    HasDerivAt (fun r => z ξ (u r)) ⟪h, ξ⟫ t := by
  simpa only [inner_zero_right, zero_add, z] using
    hu.inner ℝ (hasDerivAt_const t ξ)

theorem deriv_s (hu : HasDerivAt u h t) (ξ : Vec) :
    HasDerivAt (fun r => s ξ (u r)) (2 * ⟪u t, h⟫ - 2 * z ξ (u t) * ⟪h, ξ⟫) t := by
  simpa [s] using! hu.norm_sq.sub ((deriv_z hu ξ).pow 2)

theorem deriv_radius (hu : HasDerivAt u h t) (hx : 0 < ‖u t‖) :
    HasDerivAt (fun r => ‖u r‖) (⟪u t, h⟫ / ‖u t‖) t := by
  have ht := hu.norm_sq.sqrt (pow_ne_zero 2 hx.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at ht
  convert ht using 1
  field_simp

theorem deriv_k (hu : HasDerivAt u h t) (hx : ‖u t‖ ≠ 1) :
    HasDerivAt (fun r => k (u r)) (dk (u t) * ⟪u t, h⟫) t := by
  rcases hx.lt_or_gt with h₁ | h₁
  · rw [dk, ite_eq_left h₁.le]
    have hd := (hu.norm_sq.const_sub 1).const_mul (15 / 4 : ℝ)
    convert hd.congr_of_eventuallyEq (f₁ := fun r => k (u r)) ?_ using 1
    · ring
    filter_upwards [hu.continuousAt.norm.eventually (gt_mem_nhds h₁)] with r hr
    exact congrArg ((15 / 4 : ℝ) * ·) (cut_inside (le_of_lt hr))
  · rw [dk, ite_eq_right h₁.not_ge, zero_mul]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hu.continuousAt.norm.eventually (lt_mem_nhds h₁)] with r hr
    rw [k, cut_outside (le_of_lt hr), mul_zero]

theorem deriv_a (hu : HasDerivAt u h t) (hx : ‖u t‖ ≠ 1) :
    HasDerivAt (fun r => a (u r)) ((dk (u t) + b (u t)) * ⟪u t, h⟫) t := by
  rcases hx.lt_or_gt with h₁ | h₁
  · rw [dk, ite_eq_left h₁.le, b_inside h₁.le]
    have hd := (hu.norm_sq.const_mul 3).const_sub (5 / 2 : ℝ)
    convert hd.congr_of_eventuallyEq (f₁ := fun r => a (u r)) ?_ using 1
    · ring
    filter_upwards [hu.continuousAt.norm.eventually (gt_mem_nhds h₁)] with r hr
    exact a_inside (le_of_lt hr)
  · have hp := zero_lt_one.trans h₁
    rw [dk, ite_eq_right h₁.not_ge, zero_add, b, R_outside h₁.le]
    have hd := ((hasDerivAt_const t (1 : ℝ)).div
      (((deriv_radius hu hp).pow 3).const_mul 2) (by simp only [Pi.pow_apply]; positivity)).neg
    convert hd.congr_of_eventuallyEq (f₁ := fun r => a (u r)) ?_ using 1
    · norm_num
      field_simp
    filter_upwards [hu.continuousAt.norm.eventually (lt_mem_nhds h₁)] with r hr
    rw [a, cut_outside (le_of_lt hr), R_outside (le_of_lt hr), mul_zero, zero_sub]
    rfl

theorem deriv_b (hu : HasDerivAt u h t) (hx : ‖u t‖ ≠ 1) :
    HasDerivAt (fun r => b (u r)) (db (u t) * ⟪u t, h⟫) t := by
  rcases hx.lt_or_gt with h₁ | h₁
  · rw [db, ite_eq_left h₁.le, zero_mul]
    refine (hasDerivAt_const t (3 / 2 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hu.continuousAt.norm.eventually (gt_mem_nhds h₁)] with r hr
    exact b_inside (le_of_lt hr)
  · have hp := zero_lt_one.trans h₁
    rw [db, ite_eq_right h₁.not_ge, R_outside h₁.le]
    have hd := (hasDerivAt_const t (3 : ℝ)).div
      (((deriv_radius hu hp).pow 5).const_mul 2) (by simp only [Pi.pow_apply]; positivity)
    convert hd.congr_of_eventuallyEq (f₁ := fun r => b (u r)) ?_ using 1
    · norm_num
      field_simp
      ring
    filter_upwards [hu.continuousAt.norm.eventually (lt_mem_nhds h₁)] with r hr
    rw [b, R_outside (le_of_lt hr)]
    rfl

theorem deriv_V (hu : HasDerivAt u h t) (hx : ‖u t‖ ≠ 1) (ξ : Vec) :
    HasDerivAt (fun r => V ξ (u r)) (dV ξ (u t) h) t :=
  ((deriv_a hu hx).smul_const ξ).add (((deriv_b hu hx).mul (deriv_z hu ξ)).smul hu)

theorem deriv_input (hu : HasDerivAt u h t) (hx : ‖u t‖ ≠ 1) (ξ : Vec) :
    HasDerivAt (fun r => input ξ (u r)) ((dk (u t) * ⟪u t, h⟫) • ξ) t :=
  (deriv_k hu hx).smul_const ξ

theorem deriv_pot (hu : HasDerivAt u h t) (hx : ‖u t‖ ≠ 1) (ξ : Vec) :
    HasDerivAt (fun r => pot ξ (u r)) ⟪input ξ (u t) - V ξ (u t), h⟫ t := by
  convert ((deriv_k hu hx).sub (deriv_a hu hx)).mul (deriv_z hu ξ) using 1
  · rfl
  simp only [Pi.sub_apply, input, V, inner_sub_left, inner_add_left,
    real_inner_smul_left, real_inner_comm ξ h]
  ring

theorem deriv_q (hu : HasDerivAt u h t) (hx : ‖u t‖ ≠ 1) (ξ : Vec) :
    HasDerivAt (fun r => q ξ (u r)) (dq ξ (u t) h) t := by
  have hk := deriv_k hu hx
  convert (((deriv_V hu hx ξ).norm_sq.div_const 2).sub hk).add
    ((hk.const_mul (3 / 2 : ℝ)).mul (deriv_s hu ξ)) using 1
  · rfl
  unfold dq
  ring

theorem deriv_flux (hu : HasDerivAt u h t) (hx : ‖u t‖ ≠ 1) (ξ : Vec) (i j : Axis) :
    HasDerivAt (fun r => flux ξ i j (u r)) (dflux ξ i j (u t) h) t := by
  have hv := deriv_V hu hx ξ
  have hi := deriv_coord (deriv_input hu hx ξ) i
  exact (((deriv_coord hv i).mul (deriv_coord hv j)).sub (hi.mul_const (ξ j))).sub
    ((deriv_q hu hx ξ).mul_const (axis i j))


end CriticalNS.Hill
