module

public import Hexagon.RateUnits
public import Hexagon.DampedPrefixNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 截断时间的两个尺度

L 表示放大后的物理周期。截断使用较短的窗口。
保留热尾的准确 B 幂和空间封顶时损失的 C log B，不将对数记入常数。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

variable (pace : Pace)

open Hexagon.Fourier

variable {L B d C β c δ cE T γ : ℝ}

def timeFraction (cE δ : ℝ) : ℝ := cE * min 1 (√δ)

def heatCap (B d C : ℝ) : ℝ := C * bandTime d (√B)⁻¹ * Real.log B

def domainCap (B L β : ℝ) : ℝ := β * √B * L^2

def timeCap (B L d C β : ℝ) : ℝ := min (heatCap B d C) (domainCap B L β)

theorem timeFraction_pos (hcE : 0 < cE) (hδ : 0 < δ) : 0 < timeFraction cE δ :=
  mul_pos hcE (lt_min zero_lt_one (Real.sqrt_pos.mpr hδ))

theorem heatCap_pos (hB : 1 < B) (hd : 0 < d) (hC : 0 < C) : 0 < heatCap B d C :=
  mul_pos (mul_pos hC (bandTime_pos hd (inv_pos.mpr (Real.sqrt_pos.mpr
    (zero_lt_one.trans hB))))) (Real.log_pos hB)

theorem domainCap_pos (hB : 0 < B) (hL : 0 < L) (hβ : 0 < β) : 0 < domainCap B L β :=
  mul_pos (mul_pos hβ (Real.sqrt_pos.mpr hB)) (pow_pos hL _)

theorem timeCap_pos (hB : 1 < B) (hL : 0 < L) (hd : 0 < d) (hC : 0 < C) (hβ : 0 < β) :
    0 < timeCap B L d C β :=
  lt_min (heatCap_pos hB hd hC) (domainCap_pos (zero_lt_one.trans hB) hL hβ)

/-- 恢复到原始坐标后，第二个时间上限恰为 β。 -/
theorem domainCap_physical (hB : 0 < B) (hL : 0 < L) (β : ℝ) :
    domainCap B L β * Scale.timeUnit B L⁻¹ = β := by
  have hs := Real.sqrt_pos.mpr hB
  rw [domainCap, Scale.timeUnit, Scale.U]
  field_simp

theorem timeCap_physical (hB : 0 < B) (hL : 0 < L) (d C β : ℝ) :
    timeCap B L d C β * Scale.timeUnit B L⁻¹ ≤ β :=
  (mul_le_mul_of_nonneg_right (min_le_right _ _) (Scale.timeUnit_pos hB (inv_pos.mpr hL)).le).trans_eq
    (domainCap_physical hB hL β)

/-- 热截断产生精确的衰减指数，c 与 C 只通过乘积进入指数。 -/
theorem heatCap_factor (hB : 1 < B) (hd : 0 < d) (hC : 0 < C) (c : ℝ) :
    bandTime d (√B)⁻¹ / heatCap B d C *
        Real.exp (-(c * heatCap B d C / (2 * bandTime d (√B)⁻¹))) =
      (C * Real.log B)⁻¹ * B ^ (-(c*C/2)) := by
  have hB' := zero_lt_one.trans hB
  have hl := Real.log_pos hB
  rw [heatCap, bandTime_scale, Real.rpow_def_of_pos hB']
  congr 1
  · field_simp
  · congr 1; field_simp

theorem heatCap_factor_le (hB : 1 < B) (hd : 0 < d) (hC : 0 < C)
    (hsize : 1 ≤ C * Real.log B) {m : ℝ} (hm : 2*m ≤ c*C) :
    bandTime d (√B)⁻¹ / heatCap B d C *
        Real.exp (-(c * heatCap B d C / (2 * bandTime d (√B)⁻¹))) ≤ B ^ (-m) := by
  rw [heatCap_factor hB hd hC]
  have hB' := zero_lt_one.trans hB
  exact (mul_le_of_le_one_left (Real.rpow_pos_of_pos hB' _).le
    (inv_le_one_of_one_le₀ hsize)).trans
    (Real.rpow_le_rpow_of_exponent_le hB.le (by linarith))

theorem domainCap_scale (hB : 0 < B) (h : domainCap B L β ≤ heatCap B d C) :
    β * L^2 ≤ C * Real.log B * d^2 := by
  rw [domainCap, heatCap, bandTime_scale] at h
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hB)
  convert h using 1 <;> ring

theorem domainCap_wave_lower (hB : 1 < B) (hC : 0 < C)
    (h : domainCap B L β ≤ heatCap B d C) :
    β * L^2 / (C * Real.log B) ≤ d^2 := by
  rw [div_le_iff₀ (mul_pos hC (Real.log_pos hB)), mul_comm (d^2)]
  exact domainCap_scale (zero_lt_one.trans hB) h

theorem domainCap_factor (hB : 0 < B) (hL : 0 < L) (hβ : 0 < β)
    (hd : 0 < d) (h : domainCap B L β ≤ heatCap B d C) :
    L^3 * Scale.τ B * (d^2)⁻¹ / domainCap B L β ≤
      C * Real.log B * (B^2)⁻¹ / (L * β^2) := by
  have hs := Real.sqrt_pos.mpr hB
  have he : L^3 * Scale.τ B * (d^2)⁻¹ / domainCap B L β =
      (β * L^2 / d^2) * (B^2)⁻¹ / (L * β^2) := by
    rw [domainCap, Scale.τ]
    field_simp
    rw [Real.sq_sqrt hB.le]
  rw [he]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos hd 2)).mpr (domainCap_scale hB h))
      (by positivity)) (by positivity)

theorem timeFraction_sq (hL : 0 ≤ L) (hδ : 0 ≤ δ) (cE : ℝ) :
    L * timeFraction cE δ ^ 2 = cE^2 * min L (L*δ) := by
  have hsq : min 1 (√δ) ^ 2 = min 1 δ := by
    rcases le_total (√δ) 1 with h | h
    · have h' := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rw [Real.sq_sqrt hδ, one_pow] at h'
      rw [min_eq_right h, Real.sq_sqrt hδ, min_eq_right h']
    · have h' := pow_le_pow_left₀ zero_le_one h 2
      rw [Real.sq_sqrt hδ, one_pow] at h'
      rw [min_eq_left h, min_eq_left h', one_pow]
  rw [timeFraction, mul_pow, hsq, mul_left_comm L, mul_min_of_nonneg _ _ hL, mul_one]

theorem timeFraction_lower (hB : 1 ≤ B) (hL : 1 ≤ L) (hγ : γ ≤ 1) (hδ : 0 ≤ δ)
    (h : L * δ = B ^ (1-γ)) (cE : ℝ) :
    cE^2 ≤ L * timeFraction cE δ ^ 2 := by
  rw [timeFraction_sq (zero_le_one.trans hL) hδ, h]
  exact le_mul_of_one_le_right (sq_nonneg _) (le_min hL (Real.one_le_rpow hB (sub_nonneg.mpr hγ)))

/-- 时间截断的尺度关系由原始迭代公式直接推出。 -/
theorem period_mul_next {e : ℝ} (he : 0 < e) (γ : ℝ) (N n : ℕ) :
    (pace.L e γ N n)⁻¹ * pace.δ e γ N (n+1) =
      pace.B N n ^ (1-γ) := by
  have hL := pace.L_pos he γ N n
  have hB := pace.B_pos N n
  rw [pace.δ_succ, ← pace.B_mul_L, sub_eq_add_neg, Real.rpow_add hB, Real.rpow_one]
  field_simp

theorem domainCap_factor_public (hB : 1 < B) (hL : 1 ≤ L) (hd : 0 < d)
    (hδ : 0 < δ) (hcE : 0 < cE) (hC : 0 < C)
    (he : L * δ = B ^ (1-Scale.γ₁))
    (h : domainCap B L (timeFraction cE δ) ≤ heatCap B d C) :
    L^3 * Scale.τ B * (d^2)⁻¹ / domainCap B L (timeFraction cE δ) ≤
      C * Real.log B * (B^2)⁻¹ / cE^2 := by
  have hl := Real.log_pos hB
  exact (domainCap_factor (zero_lt_one.trans hB) (zero_lt_one.trans_le hL)
    (timeFraction_pos hcE hδ) hd h).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hcE _)
        (timeFraction_lower hB.le hL (by norm_num [Scale.γ₁]) hδ.le he _))

/-- 两种上限都远大于时间格距的定量版本。 -/
theorem spacing_domainCap (hB : 0 < B) (L β : ℝ) :
    domainCap B L β / Scale.τ B = β * L^2 * B^2 := by
  rw [domainCap, Scale.τ, div_inv_eq_mul]
  linear_combination β * L^2 * B * Real.sq_sqrt hB.le

theorem spacing_timeCap (hB : 1 < B) (hL : 1 ≤ L) (hd : B ^ (-γ) ≤ d)
    (hδ : 0 < δ) (hcE : 0 < cE) (hC : 0 < C)
    (he : L * δ = B ^ (1-Scale.γ₁)) :
    min (C * Real.log B * B ^ (2-2*γ)) (cE * B^2) ≤
      timeCap B L d C (timeFraction cE δ) / Scale.τ B := by
  have hB' := zero_lt_one.trans hB
  have hd' := (Real.rpow_pos_of_pos hB' _).trans_le hd
  have hT := bandTime_pos hd' (inv_pos.mpr (Real.sqrt_pos.mpr hB'))
  have hτ := Scale.τ_pos hB'
  have hβ := timeFraction_pos hcE hδ
  rw [timeCap, ← min_div_div_right hτ.le, spacing_domainCap hB']
  apply min_le_min
  · have h := inv_anti₀ (div_pos hτ hT) (spacing_heat_margin hB' hd)
    rw [← Real.rpow_neg hB'.le, inv_div, neg_sub] at h
    refine (mul_le_mul_of_nonneg_left h (mul_pos hC (Real.log_pos hB)).le).trans_eq ?_
    unfold heatCap; ring
  · have h := timeFraction_lower hB.le hL (by norm_num [Scale.γ₁]) hδ.le he cE
    have h' : cE ≤ timeFraction cE δ * L^2 := by
      apply le_of_sq_le_sq _ (by positivity)
      refine h.trans ?_
      rw [mul_pow, mul_comm L]
      exact mul_le_mul_of_nonneg_left
        ((le_self_pow₀ hL (by decide : 2 ≠ 0)).trans
          (le_self_pow₀ (one_le_pow₀ hL) (by decide))) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)

end Hexagon.Damped
