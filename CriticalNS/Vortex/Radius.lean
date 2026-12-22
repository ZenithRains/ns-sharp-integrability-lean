module

public import CriticalNS.Transport.EnergyStep
public import CriticalNS.Vortex.ShellScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 第 5 节真实时间与单位环面坐标。b 为 B，a 为本步能量 δ，D=b/a。
平方半径在全线上 Lipschitz。后续只在正半径的时刻求半径导数。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Radial
variable {b a c d g s t : ℝ} {E : ℝ → ℝ} {K : ℝ≥0}

def energyTime (E : ℝ → ℝ) (b a t : ℝ) := E (timeUnit b (a/b) * t) / a

def shellRadius (E : ℝ → ℝ) (c b a t : ℝ) :=
  c * (b/a) * √(E (timeUnit b (a/b) * t))

theorem energyTime_eq (E : ℝ → ℝ) (hb : 0 < b) (ha : 0 < a) (t : ℝ) :
    energyTime E b a t = energyAt E b a (t / τ b) := by
  have h := time_spacing hb (div_pos ha hb)
  rw [mul_div_cancel₀ _ hb.ne'] at h
  rw [energyTime,energyAt,← h]
  congr 2
  have hτ := τ_pos hb
  field_simp

theorem energyTime_lip (he : LipschitzWith K E) (hb : 0 < b) (ha : 0 < a) (s t : ℝ) :
    |energyTime E b a s - energyTime E b a t| ≤ (K:ℝ)*a / b^4 * (|s-t| / τ b) := by
  rw [energyTime_eq E hb ha,energyTime_eq E hb ha]
  apply (scaled_lipschitz he hb ha _ _).trans_eq
  rw [← sub_div, abs_div, abs_of_pos (τ_pos hb)]

theorem shellRadius_nonneg (hc : 0 ≤ c) (hb : 0 < b) (ha : 0 < a) (E : ℝ → ℝ) (t : ℝ) :
    0 ≤ shellRadius E c b a t := by unfold shellRadius; positivity

theorem shellRadius_upper (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a) (t : ℝ) :
    shellRadius E c b a t < (b/a)/40 := by
  have hd := div_pos hb ha
  have he := (le_supEnergy hE (timeUnit b (a/b) * t)).trans
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
  have h := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) hc.le).trans_lt hsmall
  unfold shellRadius
  linarith [mul_lt_mul_of_pos_right h hd]

theorem shellRadius_sq (he : ∀ t, 0 ≤ E t) (c b a t : ℝ) :
    shellRadius E c b a t ^ 2 = c^2 * (b/a)^2 * E (timeUnit b (a/b) * t) := by
  rw [shellRadius,mul_pow,Real.sq_sqrt (he _),mul_pow]

theorem shellRadius_sq_lip (he : ∀ t, 0 ≤ E t) (hK : LipschitzWith K E)
    (hb : 0 < b) (ha : 0 < a) (c s t : ℝ) :
    |shellRadius E c b a s ^ 2 - shellRadius E c b a t ^ 2| ≤
      c^2 * b ^ (-(1/2:ℝ)) * K * |s-t| := by
  have ht := timeUnit_pos hb (div_pos ha hb)
  have h := hK.dist_le_mul (timeUnit b (a/b) * s) (timeUnit b (a/b) * t)
  rw [Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos ht] at h
  rw [shellRadius_sq he,shellRadius_sq he,← mul_sub,abs_mul,
    abs_of_nonneg (show 0 ≤ c^2*(b/a)^2 by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c^2*(b/a)^2)).trans_eq ?_
  rw [← time_viscosity hb (div_pos ha hb)]
  field_simp


theorem shellRadius_sq_energy (he : ∀ t, 0 ≤ E t) (ha : 0 < a) (c b t : ℝ) :
    shellRadius E c b a t ^ 2 = c^2 * b^2 / a * energyTime E b a t := by
  rw [shellRadius_sq he, energyTime]
  field_simp

theorem shellRadius_sq_lower (he : ∀ t, 0 ≤ E t) (hb : 0 < b) (ha : 0 < a)
    (ht : 2 * η b g ≤ energyTime E b a t) (c : ℝ) :
    (2*c^2 / a) * b^(2-g) ≤ shellRadius E c b a t ^ 2 := by
  rw [shellRadius_sq_energy he ha]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ c^2*b^2/a))
  rw [η,sub_eq_add_neg,Real.rpow_add hb,Real.rpow_two]
  ring

theorem shellRadius_lower (he : ∀ t, 0 ≤ E t) (hc : 0 < c) (hb : 0 < b) (ha : 0 < a)
    (ht : 2 * η b g ≤ energyTime E b a t) :
    √(2*c^2 / a) * b^(1-g/2) ≤ shellRadius E c b a t := by
  have h := Real.sqrt_le_sqrt (shellRadius_sq_lower he hb ha ht c)
  rw [Real.sqrt_sq (shellRadius_nonneg hc.le hb ha E t),
    Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (b ^ (2-g)),
    ← Real.rpow_mul hb.le, show (2-g)*(1/2) = 1-g/2 by ring] at h
  exact h

theorem shellRadius_floor (he : ∀ t, 0 ≤ E t) (hc : 0 < c) (hb : 0 < b) (ha : 0 < a)
    (had : a ≤ d) (ht : 2 * η b g ≤ energyTime E b a t) :
    √(2*c^2 / d) * b^(1-g/2) ≤ shellRadius E c b a t := by
  refine le_trans ?_ (shellRadius_lower he hc hb ha ht)
  gcongr

theorem shellRadius_margin :
    1 - γ₁/2 = (1999/2000:ℝ) ∧ 1 - γ₁/2 - 19/20 = (99/2000:ℝ) := by
  norm_num [γ₁]

theorem shellRadius_pos (he : ∀ t, 0 ≤ E t) (hc : 0 < c) (hb : 0 < b) (ha : 0 < a)
    (ht : 2 * η b g ≤ energyTime E b a t) : 0 < shellRadius E c b a t :=
  lt_of_lt_of_le (by positivity) (shellRadius_lower he hc hb ha ht)


end CriticalNS.Scale
