module

public import CriticalNS.Transport.HillDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 引理 2.3 的逐点消去。利用雅可比的反对称部分统一处理球内外。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

variable {ξ : Vec}

theorem radial_div (x : Vec) :
    dk x + 5 * b x + db x * ‖x‖ ^ 2 = 0 := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [dk, ite_eq_left hx, db, ite_eq_left hx, b_inside hx]
    norm_num
  · have hh := le_of_not_ge hx
    have hp : 0 < ‖x‖ := zero_lt_one.trans_le hh
    rw [dk, ite_eq_right hx, db, ite_eq_right hx, b, R_outside hh]
    field_simp
    ring

theorem radial_travel (x : Vec) :
    dk x * (a x - 1 + b x * ‖x‖ ^ 2) = -3 * k x ∧
    dk x * b x = 3 / 2 * dk x := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [dk, ite_eq_left hx, a_inside hx, b_inside hx, k, cut_inside hx]
    constructor <;> ring
  · rw [dk, ite_eq_right hx, k, cut_outside (le_of_not_ge hx)]
    constructor <;> ring

theorem dV_apply (ξ x h : Vec) (i : Axis) :
    dV ξ x h i = (dk x + b x) * ⟪x, h⟫ * ξ i +
      (b x * z ξ x * h i + (db x * ⟪x, h⟫ * z ξ x + b x * ⟪h, ξ⟫) * x i) := rfl

theorem div_V (ξ x : Vec) : ∑ j, dV ξ x (axis j) j = 0 := by
  calc
    _ = ∑ j : Axis, ((dk x + 2 * b x) * (x j * ξ j) + b x * z ξ x +
        db x * z ξ x * x j ^ 2) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dV_apply, inner_axis, axis_inner, axis_apply, ite_eq_left rfl]
      ring
    _ = (dk x + 5 * b x + db x * ‖x‖ ^ 2) * z ξ x := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
        ← Finset.mul_sum, ← inner_sum, ← EuclideanSpace.real_norm_sq_eq]
      simp only [Finset.card_univ, Axis, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat, z]
      ring
    _ = 0 := by rw [radial_div, zero_mul]

theorem dV_contract (ξ x y : Vec) (i : Axis) :
    ∑ j, dV ξ x (axis j) i * y j = dV ξ x y i := by
  calc
    _ = ∑ j : Axis, ((dk x + b x) * ξ i * (x j * y j) + b x * z ξ x * (axis j i * y j) +
        (db x * z ξ x * x i * (x j * y j) + b x * x i * (y j * ξ j))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dV_apply, inner_axis, axis_inner]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum, dV_apply,
        axis_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      ring

theorem skew_dV (ξ x y h : Vec) :
    ⟪dV ξ x y, h⟫ - ⟪y, dV ξ x h⟫ =
      dk x * (⟪x, y⟫ * ⟪h, ξ⟫ - ⟪x, h⟫ * ⟪y, ξ⟫) := by
  simp only [dV, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm h ξ, real_inner_comm x y]
  ring

theorem travel_direction (hξ : ‖ξ‖ = 1) (x h : Vec) :
    ⟪dV ξ x (V ξ x), h⟫ - dk x * z ξ x * ⟪h, ξ⟫ = dq ξ x h := by
  obtain ⟨h₁, h₂⟩ := radial_travel x
  have he := skew_dV ξ x (V ξ x) h
  rw [real_inner_comm (V ξ x) x, inner_V_x, inner_V_ξ hξ] at he
  rw [dq, s]
  linear_combination he + (z ξ x * ⟪h, ξ⟫ - ⟪x, h⟫) * h₁ +
    ((‖x‖ ^ 2 - z ξ x ^ 2) * ⟪x, h⟫) * h₂

theorem div_flux (hξ : ‖ξ‖ = 1) (x : Vec) (i : Axis) :
    ∑ j, dflux ξ i j x (axis j) = 0 := by
  have hs : ∑ j, (dk x * ⟪x, axis j⟫ * ξ i * ξ j) = dk x * z ξ x * ξ i := by
    rw [z, inner_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_axis]
    ring
  have hq : ∑ j, dq ξ x (axis j) * axis i j = dq ξ x (axis i) := by
    simp [mul_ite]
  unfold dflux
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    dV_contract, ← Finset.mul_sum, div_V, hs, hq, mul_zero, add_zero]
  exact sub_eq_zero.mpr (by simpa only [inner_axis, axis_inner] using travel_direction hξ x (axis i))

end CriticalNS.Hill
