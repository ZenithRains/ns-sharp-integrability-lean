module

public import CriticalNS.Foundation.Statement
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 引理 2.3 的单位 Hill 涡。截断半径给出跨球面的统一表达。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

def axis (i : Axis) : Vec := EuclideanSpace.single i 1

@[simp] theorem axis_apply (i j : Axis) : axis i j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [axis]
  · simp [axis, h, Ne.symm h]

@[simp] theorem axis_norm (i : Axis) : ‖axis i‖ = 1 := by
  simp [EuclideanSpace.norm_eq]

@[simp] theorem inner_axis (x : Vec) (i : Axis) : ⟪x, axis i⟫ = x i := by
  simp [axis, EuclideanSpace.inner_single_right]

@[simp] theorem axis_inner (x : Vec) (i : Axis) : ⟪axis i, x⟫ = x i := by
  rw [real_inner_comm, inner_axis]

theorem inner_sum (x y : Vec) : ⟪x, y⟫ = ∑ i, x i * y i := by
  simp only [PiLp.inner_apply, Real.inner_apply]

theorem coord_le (x : Vec) (i : Axis) : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i

def R (x : Vec) := max 1 ‖x‖
def cut (x : Vec) := max 0 (1 - ‖x‖ ^ 2)
def k (x : Vec) := (15 / 4 : ℝ) * cut x
def a (x : Vec) := 3 * cut x - 1 / (2 * R x ^ 3)
def b (x : Vec) := 3 / (2 * R x ^ 5)
def z (ξ x : Vec) : ℝ := ⟪x, ξ⟫
def s (ξ x : Vec) := ‖x‖ ^ 2 - z ξ x ^ 2
def input (ξ x : Vec) := k x • ξ
def V (ξ x : Vec) := a x • ξ + (b x * z ξ x) • x
def pot (ξ x : Vec) := (k x - a x) * z ξ x
def q (ξ x : Vec) := ‖V ξ x‖ ^ 2 / 2 - k x + 3 / 2 * k x * s ξ x

/-- 减去标量部分后的张量，每一行散度为零。 -/
def flux (ξ : Vec) (i j : Axis) (x : Vec) : ℝ :=
  V ξ x i * V ξ x j - input ξ x i * ξ j - q ξ x * axis i j

variable {ξ x : Vec}

theorem R_one (x : Vec) : 1 ≤ R x := le_max_left _ _
theorem R_pos (x : Vec) : 0 < R x := zero_lt_one.trans_le (R_one _)
theorem norm_le_R (x : Vec) : ‖x‖ ≤ R x := le_max_right _ _

theorem cut_inside (hx : ‖x‖ ≤ 1) : cut x = 1 - ‖x‖ ^ 2 :=
  max_eq_right (by nlinarith [norm_nonneg x])

theorem cut_outside (hx : 1 ≤ ‖x‖) : cut x = 0 := max_eq_left (by nlinarith)

theorem R_inside (hx : ‖x‖ ≤ 1) : R x = 1 := max_eq_left hx
theorem R_outside (hx : 1 ≤ ‖x‖) : R x = ‖x‖ := max_eq_right hx

theorem a_inside (hx : ‖x‖ ≤ 1) : a x = 5 / 2 - 3 * ‖x‖ ^ 2 := by
  rw [a, cut_inside hx, R_inside hx]
  ring

theorem b_inside (hx : ‖x‖ ≤ 1) : b x = 3 / 2 := by rw [b, R_inside hx]; norm_num

theorem V_inside (ξ : Vec) (hx : ‖x‖ ≤ 1) :
    V ξ x = (5 / 2 - 3 * ‖x‖ ^ 2) • ξ + (3 / 2 * z ξ x) • x := by
  rw [V, a_inside hx, b_inside hx]

theorem V_outside (ξ : Vec) (hx : 1 ≤ ‖x‖) :
    V ξ x = (-(1 / (2 * ‖x‖ ^ 3))) • ξ + (3 / (2 * ‖x‖ ^ 5) * z ξ x) • x := by
  rw [V, a, b, cut_outside hx, R_outside hx, mul_zero, zero_sub]

theorem z_bound (hξ : ‖ξ‖ = 1) (x : Vec) : |z ξ x| ≤ ‖x‖ := by
  simpa [hξ, z] using abs_real_inner_le_norm x ξ

theorem s_eq (hξ : ‖ξ‖ = 1) (x : Vec) : s ξ x = ‖x - z ξ x • ξ‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    hξ, mul_one, sq_abs, s, z]
  ring

theorem inner_V_ξ (hξ : ‖ξ‖ = 1) (x : Vec) :
    ⟪V ξ x, ξ⟫ = a x + b x * z ξ x ^ 2 := by
  rw [V, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hξ, z]
  ring

theorem inner_V_x (ξ x : Vec) : ⟪V ξ x, x⟫ = (a x + b x * ‖x‖ ^ 2) * z ξ x := by
  rw [V, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm x ξ, z]
  ring

/-- 投影到同一方向后有正的统一下界，故正核平均不会抵消。 -/
theorem core_direction (hξ : ‖ξ‖ = 1) (hx : ‖x‖ ≤ 1 / 2) :
    7 / 4 ≤ ⟪V ξ x, ξ⟫ := by
  have hx' : ‖x‖ ≤ 1 := by linarith
  rw [inner_V_ξ hξ, a_inside hx', b_inside hx']
  nlinarith [norm_nonneg x, sq_nonneg (z ξ x)]

theorem core_norm (hξ : ‖ξ‖ = 1) (hx : ‖x‖ ≤ 1 / 2) :
    7 / 4 ≤ ‖V ξ x‖ :=
  (core_direction hξ hx).trans ((le_abs_self _).trans (z_bound hξ (V ξ x)))

theorem R_continuous : Continuous R := continuous_const.max continuous_norm
theorem cut_continuous : Continuous cut :=
  continuous_const.max (continuous_const.sub (continuous_norm.pow 2))
theorem k_continuous : Continuous k := continuous_const.mul cut_continuous
theorem a_continuous : Continuous a :=
  (continuous_const.mul cut_continuous).sub
    (continuous_const.div (continuous_const.mul (R_continuous.pow 3))
      (fun x => by have := R_pos x; positivity))
theorem b_continuous : Continuous b :=
  continuous_const.div (continuous_const.mul (R_continuous.pow 5))
    (fun x => by have := R_pos x; positivity)
theorem z_continuous (ξ : Vec) : Continuous (z ξ) := continuous_id.inner continuous_const
theorem s_continuous (ξ : Vec) : Continuous (s ξ) :=
  (continuous_norm.pow 2).sub ((z_continuous ξ).pow 2)
theorem input_continuous (ξ : Vec) : Continuous (input ξ) := k_continuous.smul continuous_const
theorem V_continuous (ξ : Vec) : Continuous (V ξ) :=
  (a_continuous.smul continuous_const).add
    ((b_continuous.mul (z_continuous ξ)).smul continuous_id)
theorem pot_continuous (ξ : Vec) : Continuous (pot ξ) :=
  (k_continuous.sub a_continuous).mul (z_continuous ξ)
theorem q_continuous (ξ : Vec) : Continuous (q ξ) :=
  ((((V_continuous ξ).norm.pow 2).div_const _).sub k_continuous).add
    ((continuous_const.mul k_continuous).mul (s_continuous ξ))

theorem flux_continuous (ξ : Vec) (i j : Axis) : Continuous (flux ξ i j) := by
  have hv (l : Axis) : Continuous (fun x => V ξ x l) :=
    (EuclideanSpace.proj l).continuous.comp (V_continuous ξ)
  have hi : Continuous (fun x => input ξ x i) :=
    (EuclideanSpace.proj i).continuous.comp (input_continuous ξ)
  exact (((hv i).mul (hv j)).sub (hi.mul continuous_const)).sub
    ((q_continuous ξ).mul continuous_const)

theorem V_sq (hξ : ‖ξ‖ = 1) (x : Vec) :
    ‖V ξ x‖ ^ 2 = a x ^ 2 + (2 * a x * b x + b x ^ 2 * ‖x‖ ^ 2) * z ξ x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv => lhs; rhs; rw [V]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_V_ξ hξ, inner_V_x]
  ring

theorem q_inside (hξ : ‖ξ‖ = 1) (hx : ‖x‖ ≤ 1) :
    q ξ x = (15 * s ξ x - 9 * s ξ x ^ 2 + 9 * z ξ x ^ 4 - 5) / 8 := by
  rw [q, V_sq hξ, a_inside hx, b_inside hx, k, cut_inside hx, s]
  ring

theorem q_outside (hξ : ‖ξ‖ = 1) (hx : 1 ≤ ‖x‖) :
    q ξ x = (‖x‖ ^ 2 + 3 * z ξ x ^ 2) / (8 * ‖x‖ ^ 8) := by
  have h : 0 < ‖x‖ := zero_lt_one.trans_le hx
  rw [q, V_sq hξ, a, b, k, cut_outside hx, R_outside hx]
  field_simp
  ring

theorem q_trace (hξ : ‖ξ‖ = 1) (hx : ‖x‖ = 1) :
    q ξ x = 1 / 2 - 3 * s ξ x / 8 := by
  rw [q_outside hξ hx.ge, s, hx]
  ring

theorem input_support (ξ : Vec) : tsupport (input ξ) ⊆ Metric.closedBall (0 : Vec) 1 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  exact hx (by simp [input, k, cut_outside h.le])

theorem input_compact (ξ : Vec) : HasCompactSupport (input ξ) :=
  (isCompact_closedBall (0 : Vec) 1).of_isClosed_subset (isClosed_tsupport _) (input_support ξ)

theorem k_nonneg (x : Vec) : 0 ≤ k x := mul_nonneg (by norm_num) (le_max_left _ _)

theorem norm_input (hξ : ‖ξ‖ = 1) (x : Vec) : ‖input ξ x‖ = k x := by
  rw [input, norm_smul, hξ, mul_one, Real.norm_of_nonneg (k_nonneg x)]


end CriticalNS.Hill
