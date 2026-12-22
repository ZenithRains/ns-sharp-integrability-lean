module

public import CriticalNS.Correction.PulseNorms
public import CriticalNS.Iteration.PulsePairs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
第 4 节单个脉冲的各项尺度。从一个三阶矩上界和半径下界逐项
导出振幅、速度、导数及黏性价格。仅速度质量和一阶矩付出对数。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Damped
open scoped Real

variable {l r b c A P : ℝ} {K : Hill.Kernel} {ξ : Vec}

theorem wave_price (hb : 0 < b) (hr : 0 < r) (hc : 0 < c) (hmin : c ≤ b*r)
    (h₃ : |A| * r^3 ≤ P * τ b) (q : ℕ) :
    |A| * r^3 / r^q ≤ P / c^q * b^((q:ℝ)-3/2) := by
  have he := pow_le_pow_left₀ hc.le hmin q
  rw [mul_pow] at he
  have hpow : b^((q:ℝ)-3/2) = b^q * τ b := by
    rw [τ_rpow hb, sub_eq_add_neg, Real.rpow_add hb, Real.rpow_natCast]
  rw [hpow, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hr _) (pow_pos hc _)]
  refine (mul_le_mul h₃ he (by positivity)
    ((by positivity : 0 ≤ |A| * r^3).trans h₃)).trans_eq ?_
  ring

theorem wave_first_moment (hb : 0 < b) (hr : 0 < r) (hc : 0 < c) (hmin : c ≤ b*r)
    (h₃ : |A| * r^3 ≤ P * τ b) : |A| * r ≤ P / c^2 * √b := by
  have h := wave_price hb hr hc hmin h₃ 2
  rw [show (2:ℕ) - (3:ℝ)/2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow] at h
  exact le_trans (le_of_eq (by field_simp)) h

theorem wave_amplitude (hb : 0 < b) (hr : 0 < r) (hc : 0 < c) (hmin : c ≤ b*r)
    (h₃ : |A| * r^3 ≤ P * τ b) :
    |A| ≤ P / c^3 * b^((3/2:ℝ)) ∧ |A| / r ≤ P / c^4 * b^((5/2:ℝ)) := by
  have h := wave_price hb hr hc hmin h₃ 3
  have h' := wave_price hb hr hc hmin h₃ 4
  rw [show (3:ℕ) - (3:ℝ)/2 = 3/2 by norm_num] at h
  rw [show (4:ℕ) - (3:ℝ)/2 = 5/2 by norm_num] at h'
  exact ⟨le_trans (le_of_eq (by field_simp)) h, le_trans (le_of_eq (by field_simp)) h'⟩

theorem wave_mass_scale (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (h₃ : |A| * r^3 ≤ P * τ b) (y : Torus) :
    let u := A • profile l r K ξ y
    (∫ x, ‖u x‖ ∂boxVolume l) +
      (∫ x, flatDist x y/l * ‖spatialGradient l⁻¹ u x‖ ∂boxVolume l) ≤
      4*π * velocityCost * P * τ b * (1 + Real.log (1/(l*r))) := by
  have ha := mul_pos hl hr
  have hm := profileLog_le ha (by linarith)
  have hn : 0 ≤ 1 + Real.log (1/(l*r)) := add_nonneg zero_le_one
    (Real.log_nonneg ((le_div_iff₀ ha).mpr (by linarith)))
  have hu := velocityCost_pos
  refine (wave_mass_moment hl hr hr' hK hξ y A).trans ?_
  rw [mul_assoc (4*π*velocityCost) P]
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (by positivity)) hn)

theorem wave_gradient_scale (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hb : 0 < b) (hc : 0 < c)
    (hmin : c ≤ b*r) (h₃ : |A| * r^3 ≤ P * τ b) (y : Torus) :
    (∫ x, ‖spatialGradient l⁻¹ (A • profile l r K ξ y) x‖ ∂boxVolume l) ≤
      profileSlopeCost * (P/c) * b^(-(1/2:ℝ)) := by
  have hs := profileSlopeCost_pos
  refine (wave_gradient_mass hl hr hr' hK hξ y A).trans ?_
  rw [mul_assoc profileSlopeCost (P/c)]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans
    (mul_le_mul_of_nonneg_left (new_second_moment hb hc hmin h₃) hs.le)
  exact pow_le_one₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr
    (by linarith [mul_pos hl hr]))

theorem wave_laplacian_scale (hl : 0 < l) (hr : 0 < r) (hk : l*r*(1+K.rOut) ≤ 1/4)
    (hξ : ‖ξ‖ = 1) (hb : 0 < b) (hc : 0 < c)
    (hmin : c ≤ b*r) (h₃ : |A| * r^3 ≤ P * τ b) (y : Torus) :
    (∫ x, ‖physicalLaplace l⁻¹ (A • profile l r K ξ y) x‖ ∂boxVolume l) ≤
      3 * hessianConstant * (P/c^2) * √b := by
  have hs := hessianConstant_pos
  rw [mul_assoc (3 * hessianConstant)]
  exact (wave_laplacian_mass hl hr hk hξ y A).trans
    (mul_le_mul_of_nonneg_left (wave_first_moment hb hr hc hmin h₃) (by positivity))

theorem wave_top_scale (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hb : 0 < b) (hc : 0 < c)
    (hmin : c ≤ b*r) (h₃ : |A| * r^3 ≤ P * τ b) (y x : Torus) :
    let u := A • profile l r K ξ y
    ‖u x‖ ≤ valueTailCost greenCost * (P / c^3) * b^((3/2:ℝ)) ∧
      ‖spatialGradient l⁻¹ u x‖ ≤ gradientTailCost greenCost * (P / c^4) * b^((5/2:ℝ)) := by
  obtain ⟨h₀,h₁⟩ := wave_top hl hr hr' hK hξ y A x
  obtain ⟨ha,ha'⟩ := wave_amplitude hb hr hc hmin h₃
  exact ⟨h₀.trans ((mul_le_mul_of_nonneg_left ha value_cost_pos.le).trans_eq
    (mul_assoc _ _ _).symm), h₁.trans
      ((mul_le_mul_of_nonneg_left ha' gradient_cost_pos.le).trans_eq (mul_assoc _ _ _).symm)⟩

theorem wave_viscosity (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hb : 0 < b) (hc : 0 < c)
    (hmin : c ≤ b*r) (h₃ : |A| * r^3 ≤ P * τ b) (y : Torus) :
    let u := A • profile l r K ξ y
    let ν := b^(-(1/2:ℝ))
    ν * (∫ x, ‖physicalLaplace l⁻¹ u x‖ ∂boxVolume l) ≤
      3 * hessianConstant * (P/c^2) ∧
    ν * (∫ x, ‖spatialGradient l⁻¹ u x‖ ∂boxVolume l) ≤
      profileSlopeCost * (P/c) * b⁻¹ := by
  have ha := mul_pos hl hr
  have hk : l*r*(1+K.rOut) ≤ 1/4 := by nlinarith
  have hν := (Real.rpow_pos_of_pos hb (-(1/2:ℝ))).le
  constructor
  · refine (mul_le_mul_of_nonneg_left
      (wave_laplacian_scale hl hr hk hξ hb hc hmin h₃ y) hν).trans_eq ?_
    rw [mul_left_comm, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hb).ne', mul_one]
  · refine (mul_le_mul_of_nonneg_left
      (wave_gradient_scale hl hr hr' hK hξ hb hc hmin h₃ y) hν).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hb, show -(1/2:ℝ) + -(1/2:ℝ) = -1 by norm_num,
      Real.rpow_neg_one]

theorem older_mass {S : ℝ} (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hA : |A| * r ≤ S * √b) (y : Torus) :
    let u := A • profile l r K ξ y
    (∫ x, ‖u x‖ ∂boxVolume l) ≤
      4*π * velocityCost * (S * √b) * r^2 * (1 + Real.log (1/(l*r))) ∧
    (∫ x, ‖spatialGradient l⁻¹ u x‖ ∂boxVolume l) ≤
      profileSlopeCost * (S * √b) * r := by
  have ha := mul_pos hl hr
  have hg := profileSlopeCost_pos
  have hu := velocityCost_pos
  constructor
  · refine (le_add_of_nonneg_right
      (integral_nonneg (μ := boxVolume l) (fun x => mul_nonneg
        (div_nonneg (flatDist_nonneg x y) hl.le) (norm_nonneg _)))).trans
      ((wave_mass_moment hl hr hr' hK hξ y A).trans ?_)
    have hm := profileLog_le ha (by linarith)
    have hn : 0 ≤ 1 + Real.log (1/(l*r)) := add_nonneg zero_le_one
      (Real.log_nonneg ((le_div_iff₀ ha).mpr (by linarith)))
    refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans
      (mul_le_mul_of_nonneg_right ?_ hn)
    rw [mul_assoc (4*π*velocityCost), show |A| * r^3 = |A| * r * r^2 by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (sq_nonneg _)) (by positivity)
  · refine (wave_gradient_mass hl hr hr' hK hξ y A).trans
      ((mul_le_of_le_one_right (by positivity) ?_).trans ?_)
    · exact pow_le_one₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))
    rw [pow_two, ← mul_assoc |A|, mul_assoc profileSlopeCost (S * √b)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hr.le) hg.le

end CriticalNS.Pulse
