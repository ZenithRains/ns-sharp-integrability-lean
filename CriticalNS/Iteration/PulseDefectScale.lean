module

public import CriticalNS.Iteration.PulseStress
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
第 4 节带振幅的剖面误差与自能。平滑宽度 b⁻⁴ 产生 b⁻⁸，
周期比例产生 b^(-6+γ)，仅误差张量保留对数。最后单列原稿所需幂次。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Damped
open scoped Real

variable {l r b γ c A C D L M : ℝ} {K : Hill.Kernel} {ξ : Vec}

theorem profile_ratio_cube (hl : 0 < l) (hr : 0 < r) (hb : 0 < b)
    (hl' : l ≤ D/b) (hr' : r ≤ C*b^(-1+γ/3)) :
    (l*r)^3 ≤ (D*C)^3 * b^(-6+γ) := by
  have ha := mul_le_mul hl' hr' hr.le (hl.le.trans hl')
  refine (pow_le_pow_left₀ (mul_pos hl hr).le ha 3).trans_eq ?_
  rw [div_eq_mul_inv, ← Real.rpow_neg_one b,
    show D * b^(-1:ℝ) * (C * b^(-1+γ/3)) =
      (D*C) * (b^(-1:ℝ)*b^(-1+γ/3)) by ring,
    ← Real.rpow_add hb, mul_pow, ← Real.rpow_mul_natCast hb.le]
  congr 2
  push_cast
  ring

theorem kernel_radius_le_one (hb : 1 ≤ b) (hK : K.rOut ≤ 1/b^4) : K.rOut ≤ 1 :=
  hK.trans (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hb) |>.trans_eq one_div_one)

theorem smoothing_rate (hb : 0 < b) (hK : K.rOut ≤ 1/b^4) :
    K.rOut^2 ≤ b^(-(8:ℝ)) := by
  refine (pow_le_pow_left₀ K.rOut_pos.le hK 2).trans_eq ?_
  rw [Real.rpow_neg hb.le, one_div, inv_pow, ← pow_mul]
  norm_num

theorem profile_energy (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) :
    |(∫ x, ‖(A • profile l r K ξ y) x‖^2 ∂boxVolume l) - CV*r^3*A^2| ≤
      A^2 * r^3 * (smoothingEnergyCost*K.rOut^2 + periodicEnergyCost greenCost * (l*r)^3) := by
  have ha := mul_pos hl hr
  have hg := green_comparison ha hr' hK hξ
  have he := hg.energyw_unit ha (by nlinarith) hξ
  rw [integral_boxVolume hl]
  simp only [profile, Pi.smul_apply]
  rw [translated_energy_eq, ← mul_assoc,
    show CV*r^3*A^2 = ((l^3)⁻¹ * A^2) * ((l*r)^3 * CV) by field_simp,
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (l^3)⁻¹ * A^2)]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (l^3)⁻¹ * A^2)).trans_eq
    (by field_simp)

theorem profile_energy_rate (hl : 0 < l) (hr : 0 < r) (hb : 1 ≤ b) (hs : l*r ≤ 1/100)
    (hl' : l ≤ D/b) (hr' : r ≤ C*b^(-1+γ/3)) (hK : K.rOut ≤ 1/b^4)
    (hξ : ‖ξ‖ = 1) (hA : A^2 * r^3 ≤ M) (y : Torus) :
    |(∫ x, ‖(A • profile l r K ξ y) x‖^2 ∂boxVolume l) - CV*r^3*A^2| ≤
      M * (smoothingEnergyCost * b^(-(8:ℝ)) +
        periodicEnergyCost greenCost * ((D*C)^3 * b^(-6+γ))) := by
  have hb' : 0 < b := by linarith
  have hM := (show 0 ≤ A^2 * r^3 by positivity).trans hA
  have hp := (green_comparison (mul_pos hl hr) hs (kernel_radius_le_one hb hK) hξ
    ).periodic_energy_nonneg (mul_pos hl hr)
  have hq := smoothingEnergyCost_nonneg
  refine (profile_energy hl hr hs (kernel_radius_le_one hb hK) hξ y A).trans ?_
  exact mul_le_mul hA (add_le_add (mul_le_mul_of_nonneg_left (smoothing_rate hb' hK) hq)
    (mul_le_mul_of_nonneg_left (profile_ratio_cube hl hr hb' hl' hr') hp))
    (by positivity) hM

theorem shifted_error_rate (hl : 0 < l) (hr : 0 < r) (hb : 1 ≤ b) (hs : l*r ≤ 1/100)
    (hl' : l ≤ D/b) (hr' : r ≤ C*b^(-1+γ/3)) (hK : K.rOut ≤ 1/b^4)
    (hξ : ‖ξ‖ = 1) (hA : A^2 * r^3 ≤ M) (hL : 1 ≤ L)
    (hlog : profileLog (l*r) ≤ L) (y : Torus) :
    let Q := shiftedError l r K ξ y A
    tensorMass (boxVolume l) Q + r * physicalL1 l⁻¹ (physicalDiv l⁻¹ Q) ≤
      M * (defectSmoothingCost * b^(-(8:ℝ)) +
        defectPeriodicCost * ((D*C)^3 * b^(-6+γ)) * L) := by
  have hb' : 0 < b := by linarith
  have hM := (show 0 ≤ A^2 * r^3 by positivity).trans hA
  have hp := defectPeriodicCost_pos
  have hq := defectSmoothingCost_pos
  have hL' : 0 < L := by linarith
  refine (shifted_error hl hr hs (kernel_radius_le_one hb hK) hξ hL hlog y A).trans ?_
  exact mul_le_mul hA (add_le_add (mul_le_mul_of_nonneg_left (smoothing_rate hb' hK) hq.le)
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (profile_ratio_cube hl hr hb' hl' hr') hp.le) hL'.le))
    (by positivity) hM

theorem defect_rate_le {σ X Y Z : ℝ} (hb : 1 ≤ b) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hZ : 0 ≤ Z) (hL : 0 ≤ L) (hσ : σ ≤ 8) (hγ : σ ≤ 6-γ) :
    X * b^(-(8:ℝ)) + Y * (Z * b^(-6+γ)) * L ≤ (X + Y*Z*L) * b^(-σ) := by
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hb (neg_le_neg hσ)) hX) ?_
  rw [← mul_assoc Y, mul_right_comm (Y*Z)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hb (by linarith : -6+γ ≤ -σ)) (by positivity)

theorem profile_ratio_nonneg (hl : 0 < l) (hr : 0 < r) (hb : 0 < b)
    (hl' : l ≤ D/b) (hr' : r ≤ C*b^(-1+γ/3)) : 0 ≤ (D*C)^3 := by
  have hD : 0 < D := (mul_pos hl hb).trans_le ((le_div_iff₀ hb).mp hl')
  have hC := nonneg_of_mul_nonneg_left (hr.le.trans hr') (Real.rpow_pos_of_pos hb _)
  positivity

theorem profile_energy_scale {σ : ℝ} (hl : 0 < l) (hr : 0 < r) (hb : 1 ≤ b) (hs : l*r ≤ 1/100)
    (hl' : l ≤ D/b) (hr' : r ≤ C*b^(-1+γ/3)) (hK : K.rOut ≤ 1/b^4)
    (hξ : ‖ξ‖ = 1) (hA : A^2 * r^3 ≤ M) (hσ : σ ≤ 8) (hγ : σ ≤ 6-γ) (y : Torus) :
    |(∫ x, ‖(A • profile l r K ξ y) x‖^2 ∂boxVolume l) - CV*r^3*A^2| ≤
      M * (smoothingEnergyCost + periodicEnergyCost greenCost * (D*C)^3) * b^(-σ) := by
  have hM := (show 0 ≤ A^2 * r^3 by positivity).trans hA
  have hp := (green_comparison (mul_pos hl hr) hs (kernel_radius_le_one hb hK) hξ
    ).periodic_energy_nonneg (mul_pos hl hr)
  refine (profile_energy_rate hl hr hb hs hl' hr' hK hξ hA y).trans ?_
  rw [mul_assoc M]
  apply mul_le_mul_of_nonneg_left _ hM
  simpa only [mul_one] using defect_rate_le hb smoothingEnergyCost_nonneg hp
    (profile_ratio_nonneg hl hr (by linarith) hl' hr') zero_le_one hσ hγ

def defectPrice (M D C L : ℝ) :=
  M * (defectSmoothingCost + defectPeriodicCost * (D*C)^3 * L)

theorem shifted_error_scale {σ : ℝ} (hl : 0 < l) (hr : 0 < r) (hb : 1 ≤ b)
    (hs : l*r ≤ 1/100) (hl' : l ≤ D/b) (hr' : r ≤ C*b^(-1+γ/3)) (hK : K.rOut ≤ 1/b^4)
    (hξ : ‖ξ‖ = 1) (hA : A^2 * r^3 ≤ M) (hL : 1 ≤ L) (hlog : profileLog (l*r) ≤ L)
    (hσ : σ ≤ 8) (hγ : σ ≤ 6-γ) (hc : 0 < c) (hmin : c ≤ b*r) (y : Torus) :
    let Q := shiftedError l r K ξ y A
    tensorMass (boxVolume l) Q ≤ defectPrice M D C L * b^(-σ) ∧
    physicalL1 l⁻¹ (physicalDiv l⁻¹ Q) ≤ defectPrice M D C L / c * b^(1-σ) := by
  have hb' : 0 < b := by linarith
  have hM := (show 0 ≤ A^2 * r^3 by positivity).trans hA
  have hi := defect_rate_le hb defectSmoothingCost_pos.le defectPeriodicCost_pos.le
    (profile_ratio_nonneg hl hr hb' hl' hr') (by linarith : 0 ≤ L) hσ hγ
  have hh := (shifted_error_rate hl hr hb hs hl' hr' hK hξ hA hL hlog y).trans
    (mul_le_mul_of_nonneg_left hi hM)
  rw [← mul_assoc M] at hh
  intro Q
  have hn : 0 ≤ physicalL1 l⁻¹ (physicalDiv l⁻¹ Q) := by
    rw [physicalL1_boxVolume (inv_pos.mpr hl)]
    exact integral_nonneg fun _ => norm_nonneg _
  refine ⟨(le_add_of_nonneg_right (mul_nonneg hr.le hn)).trans hh, ?_⟩
  have hd := (le_add_of_nonneg_left (tensorMass_nonneg _ _)).trans hh
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c]
  refine (mul_le_mul_of_nonneg_right hmin hn).trans ?_
  rw [mul_assoc b]
  refine (mul_le_mul_of_nonneg_left hd hb'.le).trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add hb', Real.rpow_one, mul_left_comm]
  rfl

theorem shifted_error_fourth (hl : 0 < l) (hr : 0 < r) (hb : 1 ≤ b)
    (hs : l*r ≤ 1/100) (hl' : l ≤ D/b) (hr' : r ≤ C*b^(-1+γ/3)) (hK : K.rOut ≤ 1/b^4)
    (hξ : ‖ξ‖ = 1) (hA : A^2 * r^3 ≤ M) (hL : 1 ≤ L) (hlog : profileLog (l*r) ≤ L)
    (hγ : γ ≤ 2) (hc : 0 < c) (hmin : c ≤ b*r) (y : Torus) :
    let Q := shiftedError l r K ξ y A
    tensorMass (boxVolume l) Q ≤ defectPrice M D C L * b^(-(4:ℝ)) ∧
    physicalL1 l⁻¹ (physicalDiv l⁻¹ Q) ≤ defectPrice M D C L / c * b^(-(3:ℝ)) := by
  simpa only [show (1:ℝ)-4 = -3 by norm_num] using
    shifted_error_scale hl hr hb hs hl' hr' hK hξ hA hL hlog (by norm_num : (4:ℝ) ≤ 8)
      (by linarith) hc hmin y

end CriticalNS.Pulse
