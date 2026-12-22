module

public import CriticalNS.Iteration.LocalGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 非线性局域化的尺度。按 d 与 R/√B 比较，使内球导数项与大波长的上界
同为 √B/R。当旧场非零时 e > 2，可使用更强的 R ≥ √(2c²/δ) B。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Damped
variable {b R d a c : ℝ}

theorem adaptive_band {b R d : ℝ} (hb : 1 ≤ b) (hR : (√b) ≤ R) (hd : 0 < d) :
    1 ≤ R / (√b) ∧ R / (√b) ≤ R ∧
    (d ≤ R / (√b) →
      max 1 d / R ≤ 1 / (√b) ∧ b * d / R^2 ≤ (√b) / R) ∧
    (R / (√b) ≤ d → b⁻¹ * R^2 / d^3 ≤ (√b) / R) := by
  have hb0 : 0 < b := by positivity
  have hsb1 : 1 ≤ (√b) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hb
  have hsb0 : 0 < (√b) := by positivity
  have hR0 : 0 < R := lt_of_lt_of_le hsb0 hR
  have hsq : (√b) ^ 2 = b := Real.sq_sqrt (by positivity)
  have h1 : 1 ≤ R / (√b) := by
    rw [le_div_iff₀ hsb0, one_mul]
    exact hR
  have h2 : R / (√b) ≤ R := by
    rw [div_le_iff₀ hsb0]
    calc
      R = R * 1 := (mul_one R).symm
      _ ≤ R * (√b) := mul_le_mul_of_nonneg_left hsb1 hR0.le
  refine ⟨h1, h2, ?_, ?_⟩
  · intro hd_le
    have hds : d * (√b) ≤ R := (le_div_iff₀ hsb0).mp hd_le
    refine ⟨?_, ?_⟩
    · rw [div_le_div_iff₀ hR0 hsb0, one_mul]
      exact (le_div_iff₀ hsb0).mp (max_le h1 hd_le)
    · rw [div_le_div_iff₀ (by positivity) hR0]
      have hmul : 0 ≤ (√b) * R := by positivity
      have hbd : b * d * R = (√b) * R * (d * (√b)) := by
        calc
          b * d * R = (√b) ^ 2 * d * R := by rw [hsq]
          _ = (√b) * R * (d * (√b)) := by ring
      calc
        b * d * R = (√b) * R * (d * (√b)) := hbd
        _ ≤ (√b) * R * R := mul_le_mul_of_nonneg_left hds hmul
        _ = (√b) * R ^ 2 := by ring
  · intro hd_ge
    have hRds : R ≤ d * (√b) := (div_le_iff₀ hsb0).mp hd_ge
    rw [div_le_div_iff₀ (by positivity) hR0]
    have hpow : R ^ 3 ≤ (d * (√b)) ^ 3 :=
      pow_le_pow_left₀ hR0.le hRds 3
    have hcube : (d * (√b)) ^ 3 = b * (√b) * d ^ 3 := by
      calc
        (d * (√b)) ^ 3 = (√b) ^ 2 * (√b) * d ^ 3 := by ring
        _ = b * (√b) * d ^ 3 := by rw [hsq]
    rw [hcube] at hpow
    calc
      b⁻¹ * R ^ 2 * R = b⁻¹ * R ^ 3 := by ring
      _ ≤ b⁻¹ * (b * (√b) * d ^ 3) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = b⁻¹ * b * ((√b) * d ^ 3) := by ring
      _ = (√b) * d ^ 3 := by rw [inv_mul_cancel₀ hb0.ne', one_mul]

theorem advection_mass_inner (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    (√b)⁻¹ * bandMass b d / R + √b * bandMass b d / R^2 ≤
      d/R + b*d/R^2 := by
  have hp := Real.sqrt_pos.mpr hb
  refine add_le_add ?_ ?_
  · apply div_le_div_of_nonneg_right _ hr.le
    exact (mul_le_mul_of_nonneg_left (bandMass_le hb hd) (inv_pos.mpr hp).le).trans_eq
      (by field_simp)
  · apply div_le_div_of_nonneg_right _ (sq_nonneg R)
    exact (mul_le_mul_of_nonneg_left (bandMass_le hb hd) hp.le).trans_eq
      (by rw [← mul_assoc,← sq,Real.sq_sqrt hb.le])

theorem advection_outer (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    (√b)⁻¹ * bandMass b d / R * (1 + d⁻¹) ≤ 2 * (max 1 d / R) := by
  have hp := Real.sqrt_pos.mpr hb
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (bandMass_le hb hd) (inv_pos.mpr hp).le) hr.le)
      (by positivity : 0 ≤ 1 + d⁻¹)).trans ?_
  rw [inv_mul_cancel_left₀ hp.ne', show d/R*(1+d⁻¹) = (d+1)/R by field_simp,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [le_max_left 1 d,le_max_right 1 d]) hr.le

theorem advection_large (hb : 0 < b) (hd : 0 < d) (R : ℝ) :
    √b * R^2 * bandPeak b d = b⁻¹ * R^2 / d^3 := by
  have hp := Real.sqrt_pos.mpr hb
  unfold bandPeak τ
  field_simp


theorem advection_split (hb : 1 ≤ b) (hr : √b ≤ R) (hd : 0 < d) :
    (d ≤ R / √b →
      d ≤ R ∧
      (√b)⁻¹ * bandMass b d / R + √b * bandMass b d / R^2 ≤
        1 / √b + √b / R ∧
      (√b)⁻¹ * bandMass b d / R * (1 + d⁻¹) ≤ 2 * (1 / √b)) ∧
    (R / √b ≤ d → 1 ≤ min d R ∧ √b * R^2 * bandPeak b d ≤ √b/R) := by
  have hb' := zero_lt_one.trans_le hb
  have hr' := (Real.sqrt_pos.mpr hb').trans_le hr
  obtain ⟨h₁,h₂,hs,hl⟩ := adaptive_band hb hr hd
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := hs h
    have h' := (div_le_div_of_nonneg_right (le_max_right 1 d) hr'.le).trans ha
    exact ⟨h.trans h₂, (advection_mass_inner hb' hr' hd).trans (add_le_add h' hb),
      (advection_outer hb' hr' hd).trans (mul_le_mul_of_nonneg_left ha (by norm_num))⟩
  · intro h
    exact ⟨le_min (h₁.trans h) (h₁.trans h₂),(advection_large hb' hd R).le.trans (hl h)⟩

theorem radius_active {E : ℝ → ℝ} {t : ℝ} (he : ∀ t, 0 ≤ E t) (hc : 0 < c)
    (hb : 0 < b) (ha : 0 < a) (ht : 2 ≤ energyTime E b a t) :
    √(2*c^2 / a) * b ≤ shellRadius E c b a t := by
  have h : 2 * η b 0 ≤ energyTime E b a t := by simpa [η] using ht
  simpa using shellRadius_lower he hc hb ha h

theorem advection_active_gain {E : ℝ → ℝ} {t : ℝ} (he : ∀ t, 0 ≤ E t) (hc : 0 < c)
    (hb : 0 < b) (ha : 0 < a) (ht : 2 ≤ energyTime E b a t) :
    √b / shellRadius E c b a t ≤ (√(2*c^2/a))⁻¹ * b^(-(1/2:ℝ)) := by
  refine (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
    (radius_active he hc hb ha ht)).trans_eq ?_
  rw [Real.rpow_neg hb.le,← Real.sqrt_eq_rpow]
  have hp := Real.sqrt_pos.mpr hb
  field_simp
  exact Real.sq_sqrt hb.le


end CriticalNS.Scale
