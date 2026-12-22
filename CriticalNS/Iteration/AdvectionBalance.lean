module

public import CriticalNS.Iteration.LocalAdvection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 用短、长频带两条尺度曲线在正半轴的交点选取分界。保留完整分母和活动半径依赖，也给分项幂次。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal

open Real

theorem balance_crossing {b R d : ℝ} (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    let P := fun t : ℝ => (1/R + b/R^2) * t
    let Q := fun t : ℝ => b⁻¹ * R^2 / t^3
    let X := R / (b*(R+b))^((1:ℝ)/4)
    0 < X ∧ P X = Q X ∧
      P X = (R+b)^((3:ℝ)/4) / (R*b^((1:ℝ)/4)) ∧
      min (P d) (Q d) ≤ P X := by
  intro P Q X
  have hRb : 0 < R + b := by positivity
  set u := b ^ ((1 : ℝ) / 4)
  set v := (R + b) ^ ((1 : ℝ) / 4)
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have huv : (b * (R + b)) ^ ((1 : ℝ) / 4) = u * v := mul_rpow hb.le hRb.le
  have hu4 : u ^ 4 = b := by rw [← rpow_mul_natCast hb.le]; norm_num
  have hv4 : v ^ 4 = R + b := by rw [← rpow_mul_natCast hRb.le]; norm_num
  have hv3 : (R + b) ^ ((3 : ℝ) / 4) = v ^ 3 := by
    symm; rw [← rpow_mul_natCast hRb.le]; norm_num
  have hX_pos : 0 < X := by positivity
  have hX_eq : X = R / (u * v) := by simp only [X, huv]
  have hPX : P X = (R + b) ^ ((3 : ℝ) / 4) / (R * b ^ ((1 : ℝ) / 4)) := by
    change (1 / R + b / R ^ 2) * X = (R + b) ^ ((3 : ℝ) / 4) / (R * u)
    rw [hX_eq, hv3]; field_simp; linarith
  have hPQ : P X = Q X := by
    rw [hPX, hv3]
    change v ^ 3 / (R * u) = b⁻¹ * R ^ 2 / X ^ 3
    rw [hX_eq]; field_simp; linarith
  refine ⟨hX_pos, hPQ, hPX, ?_⟩
  rcases le_total d X with h | h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h (by positivity))
  · have hQd : Q d ≤ Q X :=
      (div_le_div_iff₀ (pow_pos hd 3) (pow_pos hX_pos 3)).mpr
        (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
    exact (min_le_right _ _).trans (hQd.trans hPQ.symm.le)

theorem crossing_margin {b R : ℝ} (hb : 0 < b) (hr : 0 < R) :
    (R+b)^((3:ℝ)/4) / (R*b^((1:ℝ)/4)) ≤
      (b*R)^(-(1:ℝ)/4) + Real.sqrt b/R := by
  have hRb : 0 < R + b := by linarith
  have hx0 : 0 < R / (R + b) := div_pos hr hRb
  have hx1 : R / (R + b) ≤ 1 := (div_le_one hRb).mpr (by linarith)
  have hy0 : 0 < b / (R + b) := div_pos hb hRb
  have hy1 : b / (R + b) ≤ 1 := (div_le_one hRb).mpr (by linarith)
  have hpow_x : R / (R + b) ≤ (R / (R + b)) ^ ((3:ℝ)/4) := by
    simpa using rpow_le_rpow_of_exponent_ge hx0 hx1 (by norm_num : (3:ℝ)/4 ≤ 1)
  have hpow_y : b / (R + b) ≤ (b / (R + b)) ^ ((3:ℝ)/4) := by
    simpa using rpow_le_rpow_of_exponent_ge hy0 hy1 (by norm_num : (3:ℝ)/4 ≤ 1)
  have hsum : 1 ≤ (R ^ ((3:ℝ)/4) + b ^ ((3:ℝ)/4)) / (R + b) ^ ((3:ℝ)/4) := by
    have h1 : 1 = R / (R + b) + b / (R + b) := by field_simp
    rw [h1, add_div, ← div_rpow hr.le hRb.le, ← div_rpow hb.le hRb.le]
    linarith
  have hsub : (R + b) ^ ((3:ℝ)/4) ≤ R ^ ((3:ℝ)/4) + b ^ ((3:ℝ)/4) := by
    exact ( one_le_div (rpow_pos_of_pos hRb _) ).mp hsum
  have hden : 0 < R * b ^ ((1:ℝ)/4) := by positivity
  rw [div_le_iff₀ hden]
  calc
    (R + b) ^ ((3:ℝ)/4) ≤ R ^ ((3:ℝ)/4) + b ^ ((3:ℝ)/4) := hsub
    _ = ((b * R) ^ (-(1:ℝ)/4) + Real.sqrt b / R) * (R * b ^ ((1:ℝ)/4)) := by
      have hterm1 : (b * R) ^ (-(1:ℝ)/4) * (R * b ^ ((1:ℝ)/4)) = R ^ ((3:ℝ)/4) := by
        rw [mul_rpow hb.le hr.le]
        calc
          b ^ (-(1:ℝ)/4) * R ^ (-(1:ℝ)/4) * (R * b ^ ((1:ℝ)/4))
              = (b ^ (-(1:ℝ)/4) * b ^ ((1:ℝ)/4)) * (R ^ (-(1:ℝ)/4) * R ^ (1:ℝ)) := by
                rw [rpow_one]; ring
          _ = 1 * R ^ ((3:ℝ)/4) := by
            rw [← rpow_add hb, ← rpow_add hr]
            norm_num
          _ = R ^ ((3:ℝ)/4) := one_mul _
      have hterm2 : (Real.sqrt b / R) * (R * b ^ ((1:ℝ)/4)) = b ^ ((3:ℝ)/4) := by
        rw [sqrt_eq_rpow]
        calc
          (b ^ ((1:ℝ)/2) / R) * (R * b ^ ((1:ℝ)/4))
              = b ^ ((1:ℝ)/2) * b ^ ((1:ℝ)/4) := by
                field_simp [hr.ne']
          _ = b ^ ((3:ℝ)/4) := by
            rw [← rpow_add hb]
            norm_num
      linarith

theorem crossing_in_window {b R : ℝ} (hb : 1 ≤ b) (hr : 2 * √b ≤ R) :
    let X := R / (b*(R+b))^((1:ℝ)/4)
    1 ≤ X ∧ X ≤ R ∧ (X^4*b*(R+b) = R^4) := by
  intro X
  have hb0 : 0 ≤ b := by linarith
  have hsqrt : 1 ≤ √b := by
    rw [← sqrt_one]
    exact sqrt_le_sqrt hb
  have hR2 : 2 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have h4b : 4 * b ≤ R ^ 2 := by
    have hsq : (2 * √b) ^ 2 ≤ R ^ 2 := by
      nlinarith [sq_nonneg (R - 2 * √b), sqrt_nonneg b]
    have h4 : (2 * √b) ^ 2 = 4 * b := by
      calc (2 * √b) ^ 2 = 4 * (√b) ^ 2 := by ring
      _ = 4 * b := by rw [sq_sqrt hb0]
    linarith
  have hbR : 8 * (b * R) ≤ R ^ 4 := by
    have h2R : 2 * R ≤ R ^ 2 := by nlinarith
    calc 8 * (b * R) = (4 * b) * (2 * R) := by ring
    _ ≤ R ^ 2 * R ^ 2 := mul_le_mul h4b h2R (by positivity) (by positivity)
    _ = R ^ 4 := by ring
  have hbb : 16 * (b * b) ≤ R ^ 4 := by
    calc 16 * (b * b) = (4 * b) * (4 * b) := by ring
    _ ≤ R ^ 2 * R ^ 2 := mul_le_mul h4b h4b (by positivity) (by positivity)
    _ = R ^ 4 := by ring
  have hprod_le : b * (R + b) ≤ R ^ 4 := by
    have hR4_pos : 0 ≤ R ^ 4 := by positivity
    have hexp : b * (R + b) = b * R + b * b := by ring
    linarith
  have hprod_ge : 1 ≤ b * (R + b) := by nlinarith
  have hprod_pos : 0 < b * (R + b) := by linarith
  set D := (b * (R + b)) ^ ((1 : ℝ) / 4)
  have hD_pos : 0 < D := by positivity
  have hD4 : D ^ 4 = b * (R + b) := by
    rw [← rpow_natCast D 4, ← rpow_mul (le_of_lt hprod_pos)]
    have h14 : ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 := by ring
    rw [h14, rpow_one]
  have hD_ge_one : 1 ≤ D := one_le_rpow hprod_ge (by linarith)
  have hD_le_R : D ≤ R := by
    have hR4_eq : (R ^ 4) ^ ((1 : ℝ) / 4) = R := by
      have hR4_nonneg : 0 ≤ R := le_of_lt hR0
      rw [← rpow_natCast R 4, ← rpow_mul hR4_nonneg]
      have h41 : ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 := by ring
      rw [h41, rpow_one]
    calc D ≤ (R ^ 4) ^ ((1 : ℝ) / 4) := rpow_le_rpow (le_of_lt hprod_pos) hprod_le (by linarith)
    _ = R := hR4_eq
  refine ⟨?_, ?_, ?_⟩
  · change 1 ≤ R / D
    rwa [one_le_div hD_pos]
  · change R / D ≤ R
    exact div_le_self (le_of_lt hR0) hD_ge_one
  · change (R / D) ^ 4 * b * (R + b) = R ^ 4
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    calc (R / D) ^ 4 * b * (R + b)
      _ = (R / D) ^ 4 * (b * (R + b)) := by ring
      _ = (R / D) ^ 4 * D ^ 4 := by rw [hD4]
      _ = R ^ 4 := by field_simp

theorem active_crossing_bound {b R κ : ℝ} (hb : 0 < b) (hk : 0 < κ) (hr : κ*b ≤ R) :
    (R+b)^((3:ℝ)/4) / (R*b^((1:ℝ)/4)) ≤
    ((κ+1)^((3:ℝ)/4) / κ) * (√b)⁻¹ := by
  have hkb : 0 < κ * b := by positivity
  have hR : 0 < R := lt_of_lt_of_le hkb hr
  have hRb_div : (R + b) / R ≤ (κ + 1) / κ := by
    rw [div_le_div_iff₀ hR hk]
    nlinarith
  have hpow1 : ((R + b) / R) ^ ((3 : ℝ) / 4) ≤ ((κ + 1) / κ) ^ ((3 : ℝ) / 4) :=
    rpow_le_rpow (by positivity) hRb_div (by norm_num)
  have hpow2 : (κ * b) ^ ((1 : ℝ) / 4) ≤ R ^ ((1 : ℝ) / 4) :=
    rpow_le_rpow hkb.le hr (by norm_num)
  have h_lhs : (R + b) ^ ((3 : ℝ) / 4) / R =
      ((R + b) / R) ^ ((3 : ℝ) / 4) / R ^ ((1 : ℝ) / 4) := by
    have hRsplit : R = R ^ ((3 : ℝ) / 4) * R ^ ((1 : ℝ) / 4) := by
      rw [← rpow_add hR]
      norm_num
    rw [div_rpow (by positivity) hR.le]
    nth_rw 2 [hRsplit]
    rw [← div_div]
  have h_rhs : ((κ + 1) / κ) ^ ((3 : ℝ) / 4) / (κ * b) ^ ((1 : ℝ) / 4) / b ^ ((1 : ℝ) / 4) =
      ((κ + 1) ^ ((3 : ℝ) / 4) / κ) * (√b)⁻¹ := by
    have hksplit : κ ^ ((3 : ℝ) / 4) * κ ^ ((1 : ℝ) / 4) = κ := by
      rw [← rpow_add hk]
      norm_num
    have hbsplit : b ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4) = √b := by
      rw [← rpow_add hb, sqrt_eq_rpow]
      norm_num
    have hdenom : κ ^ ((3 : ℝ) / 4) * (κ ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4)) =
        κ * √b := by
      calc κ ^ ((3 : ℝ) / 4) * (κ ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4))
          = (κ ^ ((3 : ℝ) / 4) * κ ^ ((1 : ℝ) / 4)) * (b ^ ((1 : ℝ) / 4) * b ^ ((1 : ℝ) / 4)) := by ring
        _ = κ * √b := by rw [hksplit, hbsplit]
    rw [div_rpow (by positivity) hk.le, mul_rpow hk.le hb.le, div_div, div_div, hdenom,
      ← div_div, div_eq_mul_inv]
  have h_mono : ((R + b) / R) ^ ((3 : ℝ) / 4) / R ^ ((1 : ℝ) / 4) ≤
      ((κ + 1) / κ) ^ ((3 : ℝ) / 4) / (κ * b) ^ ((1 : ℝ) / 4) :=
    div_le_div₀ (by positivity) hpow1 (by positivity) hpow2
  calc (R + b) ^ ((3 : ℝ) / 4) / (R * b ^ ((1 : ℝ) / 4))
      = ((R + b) ^ ((3 : ℝ) / 4) / R) / b ^ ((1 : ℝ) / 4) := by rw [div_div]
    _ = (((R + b) / R) ^ ((3 : ℝ) / 4) / R ^ ((1 : ℝ) / 4)) / b ^ ((1 : ℝ) / 4) := by rw [h_lhs]
    _ ≤ (((κ + 1) / κ) ^ ((3 : ℝ) / 4) / (κ * b) ^ ((1 : ℝ) / 4)) / b ^ ((1 : ℝ) / 4) :=
        div_le_div_of_nonneg_right h_mono (by positivity)
    _ = ((κ + 1) ^ ((3 : ℝ) / 4) / κ) * (√b)⁻¹ := h_rhs

end CriticalNS.Scale
