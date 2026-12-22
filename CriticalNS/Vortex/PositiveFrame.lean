module

public import CriticalNS.Transport.Hill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# 正权重引理的九个方向

用有序指标对同时编号单位方向与线性系数。对角给坐标方向，上三角给和，
下三角给按指标递增顺序取的差。交换两指标即可配对，无需逐个枚举九项。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open Hill MeasureTheory
open scoped RealInnerProductSpace

abbrev Dir := Axis × Axis
abbrev Mat := Axis → Axis → ℝ

@[simp] theorem card_dir : Fintype.card Dir = 9 := by simp [Dir, Axis]

def orientation (d : Dir) : ℝ := if d.2 < d.1 then -1 else 1

def direction (d : Dir) : Vec :=
  if d.1 = d.2 then axis d.1
  else (Real.sqrt 2)⁻¹ • (axis d.2 + orientation d • axis d.1)

def coefficient (d : Dir) : Mat →ₗ[ℝ] ℝ where
  toFun H := orientation d * H d.1 d.2
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_left_comm _ _ _

def dyad (d : Dir) (i j : Axis) : ℝ := direction d i * direction d j

@[simp] theorem direction_diag (i : Axis) : direction (i, i) = axis i := ite_eq_left rfl

theorem direction_plus {i j : Axis} (h : i < j) :
    direction (i, j) = (Real.sqrt 2)⁻¹ • (axis i + axis j) := by
  simp [direction, h.ne, orientation, not_lt.mpr h.le, add_comm]

theorem direction_minus {i j : Axis} (h : i < j) :
    direction (j, i) = (Real.sqrt 2)⁻¹ • (axis i - axis j) := by
  simp [direction, h.ne', orientation, h, sub_eq_add_neg]

theorem coefficient_apply (d : Dir) (H : Mat) :
    coefficient d H = orientation d * H d.1 d.2 := rfl

@[simp] theorem coefficient_diag (i : Axis) (H : Mat) :
    coefficient (i, i) H = H i i := by simp [coefficient_apply, orientation]

theorem coefficient_plus {i j : Axis} (h : i < j) (H : Mat) :
    coefficient (i, j) H = H i j := by
  simp [coefficient_apply, orientation, not_lt.mpr h.le]

theorem coefficient_minus {i j : Axis} (h : i < j) (H : Mat) :
    coefficient (j, i) H = -H j i := by
  simp [coefficient_apply, orientation, h]

theorem direction_norm (d : Dir) : ‖direction d‖ = 1 := by
  obtain ⟨i, j⟩ := d
  rcases lt_trichotomy i j with h | h | h
  · have hv : ‖axis i + axis j‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real]
      simp [h.ne]
      norm_num
    rw [direction_plus h, norm_smul, hv, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (by positivity)]
  · subst j
    simp
  · have hv : ‖axis j - axis i‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real]
      simp [h.ne]
      norm_num
    rw [direction_minus h, norm_smul, hv, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (by positivity)]

theorem direction_support (i j k : Axis) :
    direction (i, j) k ≠ 0 ↔ k = i ∨ k = j := by
  by_cases hij : i = j
  · subst j
    simp [eq_comm]
  by_cases hki : k = i
  · subst k
    have ho : orientation (i, j) ≠ 0 := by unfold orientation; split <;> norm_num
    simp [direction, hij, Ne.symm hij, ho, show Real.sqrt 2 ≠ 0 by positivity]
  · simp [direction, hij, hki, Ne.symm hki, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne, eq_comm]

theorem direction_swap_orthogonal {i j : Axis} (h : i ≠ j) :
    ⟪direction (i, j), direction (j, i)⟫ = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [direction_plus h, direction_minus h]
    simp [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      h.ne, h.ne']
  · rw [real_inner_comm, direction_plus h, direction_minus h]
    simp [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      h.ne, h.ne']

theorem direction_injective : Function.Injective direction := by
  rintro ⟨i, j⟩ ⟨k, l⟩ he
  have hs (a : Axis) : a = i ∨ a = j ↔ a = k ∨ a = l := by
    rw [← direction_support, ← direction_support, he]
  have hk := (hs k).mpr (Or.inl rfl)
  have hl := (hs l).mpr (Or.inr rfl)
  have hi := (hs i).mp (Or.inl rfl)
  have hj := (hs j).mp (Or.inr rfl)
  have hd : (i = k ∧ j = l) ∨ (i = l ∧ j = k ∧ i ≠ j) := by grind
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hij⟩
  · rfl
  · have hz := direction_swap_orthogonal hij
    rw [he, real_inner_self_eq_norm_sq, direction_norm] at hz
    norm_num at hz

theorem ncard_directions : (Set.range direction).ncard = 9 := by
  rw [Set.ncard_range_of_injective direction_injective, Nat.card_eq_fintype_card, card_dir]

theorem dyad_plus {i j : Axis} (h : i < j) (k l : Axis) :
    dyad (i, j) k l = (axis i k + axis j k) * (axis i l + axis j l) / 2 := by
  simp only [dyad, direction_plus h, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  field_simp
  rw [Real.sq_sqrt (by norm_num)]
  ring

theorem dyad_minus {i j : Axis} (h : i < j) (k l : Axis) :
    dyad (j, i) k l = (axis i k - axis j k) * (axis i l - axis j l) / 2 := by
  simp only [dyad, direction_minus h, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp
  rw [Real.sq_sqrt (by norm_num)]
  ring

theorem dyad_pair (i j k l : Axis) :
    dyad (i, j) k l + dyad (j, i) k l =
      axis i k * axis i l + axis j k * axis j l := by
  rcases lt_trichotomy i j with h | h | h
  · rw [dyad_plus h, dyad_minus h]; ring
  · subst j; simp [dyad]
  · rw [dyad_plus h, dyad_minus h]; ring

theorem coefficient_pair {H : Mat} (hs : ∀ i j, H i j = H j i) (i j k l : Axis) :
    coefficient (i, j) H * dyad (i, j) k l + coefficient (j, i) H * dyad (j, i) k l =
      H i j * (axis i k * axis j l + axis j k * axis i l) := by
  rcases lt_trichotomy i j with h | h | h
  · rw [coefficient_plus h, coefficient_minus h, dyad_plus h, dyad_minus h, hs j i]; ring
  · subst j; rw [coefficient_diag, dyad, direction_diag]; ring
  · rw [coefficient_plus h, coefficient_minus h, dyad_plus h, dyad_minus h, hs j i]; ring

theorem sum_pair (f : Dir → ℝ) :
    2 * ∑ d, f d = ∑ i : Axis, ∑ j : Axis, (f (i, j) + f (j, i)) := by
  rw [two_mul, Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

theorem sum_dyad (k l : Axis) : (∑ d : Dir, dyad d k l) = 3 * axis k l := by
  have h := sum_pair (fun d => dyad d k l)
  simp_rw [dyad_pair] at h
  rw [← mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0), h]
  by_cases he : k = l
  · subst l
    norm_num [Finset.sum_add_distrib, Axis]
  · simp [Finset.sum_add_distrib, he, Ne.symm he]

theorem decompose {H : Mat} (hs : ∀ i j, H i j = H j i) (k l : Axis) :
    (∑ d : Dir, coefficient d H * dyad d k l) = H k l := by
  have h := sum_pair (fun d => coefficient d H * dyad d k l)
  simp_rw [coefficient_pair hs] at h
  rw [← mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0), h]
  simp [mul_add, Finset.sum_add_distrib, Hill.axis_apply, hs l k, two_mul]

theorem coefficient_abs (d : Dir) (H : Mat) :
    |coefficient d H| = |H d.1 d.2| := by
  rw [coefficient_apply, orientation]
  split <;> simp

theorem coefficient_le (d : Dir) (H : Mat) : |coefficient d H| ≤ ‖H‖ := by
  rw [coefficient_abs, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm (H d.1) d.2).trans (norm_le_pi_norm H d.1)

/-- Mat 采用所有分量绝对值的最大值范数。每个系数泛函的范数恰为一。 -/
theorem coefficient_opNorm (d : Dir) : ‖(coefficient d).toContinuousLinearMap‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun H => ?_
    rw [one_mul, Real.norm_eq_abs]
    exact coefficient_le d H
  · let H : Mat := fun _ _ => 1
    have h := (coefficient d).toContinuousLinearMap.le_opNorm H
    change ‖coefficient d H‖ ≤ _ at h
    rw [Real.norm_eq_abs, coefficient_abs] at h
    simpa [H] using h

theorem coefficient_abs_sum (H : Mat) :
    (∑ d : Dir, |coefficient d H|) = ∑ i, ∑ j, |H i j| := by
  simp only [coefficient_abs, Fintype.sum_prod_type]

theorem dyad_abs_le (d : Dir) (i j : Axis) : |dyad d i j| ≤ 1 := by
  have hh (k : Axis) : |direction d k| ≤ 1 := (coord_le _ _).trans (direction_norm d).le
  rw [dyad, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hh i)).trans (hh j)

theorem dyad_trace (d : Dir) : ∑ i, dyad d i i = 1 := by
  change ∑ i, direction d i * direction d i = 1
  rw [← Hill.inner_sum, real_inner_self_eq_norm_sq, direction_norm, one_pow]

theorem coefficient_sum {H : Mat} (hs : ∀ i j, H i j = H j i) :
    ∑ d : Dir, coefficient d H = ∑ i, H i i := by
  calc
    _ = ∑ d : Dir, coefficient d H * ∑ i, dyad d i i := by simp [dyad_trace]
    _ = ∑ i, ∑ d : Dir, coefficient d H * dyad d i i := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => decompose hs i i

/-- 轨迹平均的目标值，A 的等向贡献恰为 3A。 -/
def target (A : ℝ) (H : Mat) (d : Dir) : ℝ := A + coefficient d H

theorem target_identity {H : Mat} (hs : ∀ i j, H i j = H j i) (A : ℝ) (i j : Axis) :
    ∑ d : Dir, target A H d * dyad d i j = H i j + 3 * A * axis i j := by
  simp only [target, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_dyad, decompose hs]
  ring

theorem target_mass {H : Mat} (hs : ∀ i j, H i j = H j i) (A : ℝ) :
    ∑ d : Dir, target A H d = 9 * A + ∑ i, H i i := by
  rw [show target A H = fun d => A + coefficient d H from rfl,
    Finset.sum_add_distrib, coefficient_sum hs]
  simp

theorem target_perturbation {H : Mat} {A B E : ℝ} {d : Dir} {m : ℝ}
    (hb : |H d.1 d.2| ≤ B) (he : |m - target A H d| ≤ E) :
    A - B - E ≤ m ∧ m ≤ A + B + E := by
  rw [← coefficient_abs d H, abs_le] at hb
  rw [target, abs_le] at he
  constructor <;> linarith

theorem quarter_bounds {H : Mat} {A m : ℝ} {d : Dir}
    (hb : |H d.1 d.2| ≤ A / 4) (he : |m - target A H d| ≤ A / 4) :
    A / 2 ≤ m ∧ m ≤ 3 * A / 2 := by
  constructor <;> linarith [target_perturbation hb he]

/-- 对角分量提供更精确的总质量上界，非对角分量完全抵消。 -/
theorem target_mass_bounds {H : Mat} (hs : ∀ i j, H i j = H j i) {A B : ℝ}
    (hb : ∀ i, |H i i| ≤ B) :
    |(∑ d : Dir, target A H d) - 9 * A| ≤ 3 * B := by
  rw [target_mass hs, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [Axis] using Finset.sum_le_card_nsmul Finset.univ (fun i : Axis => |H i i|) B
    (fun i _ => hb i)

theorem mass_perturbation {H : Mat} (hs : ∀ i j, H i j = H j i) {A B E : ℝ} {m : Dir → ℝ}
    (hb : ∀ i, |H i i| ≤ B) (he : ∀ d, |m d - target A H d| ≤ E) :
    |(∑ d, m d) - 9 * A| ≤ 3 * B + 9 * E := by
  have h : |∑ d, (m d - target A H d)| ≤ 9 * E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun d => |m d - target A H d|) E
      (fun d _ => he d)
  rw [Finset.sum_sub_distrib] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [abs_le.mp (target_mass_bounds (A := A) hs hb)]

end CriticalNS.Scheme
