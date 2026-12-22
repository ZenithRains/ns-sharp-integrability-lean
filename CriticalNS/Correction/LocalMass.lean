module

public import CriticalNS.Correction.LocalNumbers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 局域质量在 h = min d R 上仍有原来的 σ(d) 衰减。波长超过 R 时，
以体积乘峰值，保留 R/d 的三次幂及 b 的额外两次负幂。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Damped
variable {b R d : ℝ}

theorem localMass_volume (b R d : ℝ) :
    localMass b R d ≤ τ b * (R/d)^3 := by
  refine (min_le_right _ _).trans_eq ?_
  rw [bandPeak,div_pow]
  ring

theorem localMass_clipped (hb : 1 ≤ b) (hr : 1 ≤ R) (hd : 0 < d) :
    localMass b R d ≤ √b * (min d R)^2 * sigma d := by
  have hb' := zero_lt_one.trans_le hb
  have hr' := zero_lt_one.trans_le hr
  rcases le_total d R with h|h
  · rw [min_eq_left h]
    exact min_le_left _ _
  rw [min_eq_right h,sigma,min_eq_right (inv_le_one_of_one_le₀ (hr.trans h))]
  refine (localMass_volume b R d).trans ?_
  have h₀ := Real.sqrt_pos.mpr hb'
  have h₁ : R ≤ b^2*d^2 :=
    (h.trans (le_self_pow₀ (hr.trans h) (by decide : (2:ℕ) ≠ 0))).trans
      (le_mul_of_one_le_left (sq_nonneg d) (one_le_pow₀ hb))
  unfold τ
  field_simp
  nlinarith only [h₁, congrArg (fun x : ℝ => b*d^2*x) (Real.sq_sqrt hb'.le)]

theorem localMass_unit (hb : 1 ≤ b) (hr : 1 ≤ R) (hd : 0 < d) :
    localMass b R d / min d R ≤ √b * (min d R * sigma d) ∧
    localMass b R d / (min d R)^2 ≤ √b * sigma d := by
  have hh := lt_min hd (zero_lt_one.trans_le hr)
  have hm := localMass_clipped hb hr hd
  constructor
  · rw [div_le_iff₀ hh]
    exact hm.trans_eq (by ring)
  rw [div_le_iff₀ (sq_pos_of_pos hh)]
  exact hm.trans_eq (by ring)

theorem localMass_derivatives (hb : 1 ≤ b) (hr : 1 ≤ R) (hd : 0 < d) :
    localMass b R d / min d R ≤ √b ∧ localMass b R d / (min d R)^2 ≤ √b := by
  obtain ⟨h₁,h₂⟩ := localMass_unit hb hr hd
  exact ⟨h₁.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sigma_pos hd).le).trans (mul_sigma_le_one hd))),
    h₂.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (sigma_le_one _))⟩

theorem localMass_interpolate (hb : 1 ≤ b) (hr : 1 ≤ R) (hd : 0 < d) :
    let h := min d R
    let V := bandPeak b d * localMass b R d
    V ≤ (h/d)^2 * sigma d / (b*d) ∧ V / h^2 ≤ sigma d / (b*d^3) := by
  intro h V
  have hb' := zero_lt_one.trans_le hb
  have hh : 0 < h := lt_min hd (zero_lt_one.trans_le hr)
  have hp := Real.sqrt_pos.mpr hb'
  have hv : V ≤ (h/d)^2 * sigma d / (b*d) := by
    refine (mul_le_mul_of_nonneg_left (localMass_clipped hb hr hd) (bandPeak_pos hb' hd).le).trans_eq ?_
    unfold h bandPeak τ
    field_simp
  exact ⟨hv,(div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq (by field_simp)⟩


theorem localMass_energy_tail (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    let V := bandPeak b d * localMass b R d
    V ≤ R^3/(b^3*d^6) ∧ (R ≤ d → V / (min d R)^2 ≤ R/(b^3*d^6)) := by
  intro V
  have hv : V ≤ R^3/(b^3*d^6) := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (bandPeak_pos hb hd).le).trans_eq ?_
    rw [bandPeak,show τ b/d^3 * (R^3 * (τ b/d^3)) = R^3*τ b^2/(d^3)^2 by ring, ← τ_sq hb]
    field_simp
  refine ⟨hv,fun h => ?_⟩
  rw [min_eq_right h]
  exact (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq (by field_simp)

theorem localMass_energy (hb : 1 ≤ b) (hr : 1 ≤ R) (hd : 0 < d) :
    let V := bandPeak b d * localMass b R d
    V ≤ 1/(b*d) ∧ V / (min d R)^2 ≤ 1/(b*d^3) := by
  have hb' := zero_lt_one.trans_le hb
  have hr' := zero_lt_one.trans_le hr
  obtain ⟨h₁,h₂⟩ := localMass_interpolate hb hr hd
  have hh := div_pos (lt_min hd hr') hd
  have h : (min d R / d)^2 ≤ 1 :=
    pow_le_one₀ hh.le ((div_le_one hd).mpr (min_le_left _ _))
  exact ⟨h₁.trans (div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (sigma_pos hd).le h).trans (sigma_le_one _)) (by positivity)),
    h₂.trans (div_le_div_of_nonneg_right (sigma_le_one _) (by positivity))⟩


end CriticalNS.Scale
