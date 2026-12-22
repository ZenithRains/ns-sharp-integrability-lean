module

public import CriticalNS.Iteration.PulseDrift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
零均值无散场与脉冲的能量配对。将投影移到测试场上，只需控制输入球内的值。
速度的长尾不再引入对数。新旧脉冲的核半径、振幅及方向可以各不相同。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale
open scoped Real RealInnerProductSpace

variable {l r s b d A B F : ℝ} {K K' : Hill.Kernel} {ξ η : Vec} {u : Slice} {x y : Torus}

def inputProfile (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (x t : Torus) :=
  periodInput (l*r) K ξ (t-x)

theorem inputProfile_smooth (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (x : Torus) : SmoothSlice (inputProfile l r K ξ x) := by
  intro i
  simpa only [inputProfile, sub_eq_add_neg] using
    smooth_translate (smooth_periodInput (mul_pos hl hr) hk ξ i) (-x)

theorem inputProfile_zero (hl : 0 < l) (hr : 0 < r) (K : Hill.Kernel)
    (ξ : Vec) (x t : Torus) (ht : l*r*(1+K.rOut) ≤ flatDist t x) :
    inputProfile l r K ξ x t = 0 :=
  periodInput_zero (mul_pos hl hr) K ξ (by rwa [centered_dist])

theorem inputProfile_leray (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (x : Torus) :
    leray (inputProfile l r K ξ x) = profile l r K ξ x := by
  unfold inputProfile profile periodVelocity
  simpa only [sub_eq_add_neg] using
    leray_translate (smooth_periodInput (mul_pos hl hr) hk ξ) (-x)

theorem wave_mean (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (x : Torus) (A : ℝ) :
    (∫ t, (A • profile l r K ξ x) t ∂dx) = 0 := by
  rw [← inputProfile_leray hl hr hk, ← leray_smul (inputProfile_smooth hl hr hk ξ x)]
  exact integral_leray ((inputProfile_smooth hl hr hk ξ x).smul A)

theorem inputProfile_mass (hl : 0 < l) (hr : 0 < r) (hk : l*r*(1+K.rOut) < 1/2)
    (hξ : ‖ξ‖ = 1) (x : Torus) (A : ℝ) :
    (∫ t, ‖(A • inputProfile l r K ξ x) t‖ ∂boxVolume l) = 2*π * (|A| * r^3) := by
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, inputProfile]
  rw [integral_const_mul, integral_box_center hl (fun z => ‖periodInput (l*r) K ξ z‖),
    integral_boxVolume hl, integral_norm_periodInput (mul_pos hl hr) hk hξ]
  field_simp

theorem inputProfile_pair (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (hu : SmoothSlice u) (hum : (∫ t, u t ∂dx) = 0) (hud : divergenceX u = 0)
    (ξ : Vec) (x : Torus) (A : ℝ) :
    (∫ t, ⟪u t, (A • profile l r K ξ x) t⟫ ∂boxVolume l) =
    (∫ t, ⟪u t, (A • inputProfile l r K ξ x) t⟫ ∂boxVolume l) := by
  have hs := inputProfile_smooth hl hr hk ξ x
  rw [integral_boxVolume hl, integral_boxVolume hl, ← inputProfile_leray hl hr hk,
    ← leray_smul hs, ← integral_inner_leray_self_adjoint hu (hs.smul A),
    leray_eq_self hum hud]

theorem local_pair_bound (hl : 0 < l) (hr : 0 < r) (hk : l*r*(1+K.rOut) < 1/2)
    (hξ : ‖ξ‖ = 1) (hu : SmoothSlice u) (hum : (∫ t, u t ∂dx) = 0) (hud : divergenceX u = 0)
    (hF : ∀ t, flatDist t x < l*r*(1+K.rOut) → ‖u t‖ ≤ F) (A : ℝ) :
    |∫ t, ⟪u t, (A • profile l r K ξ x) t⟫ ∂boxVolume l| ≤ 2*π * (|A| * r^3) * F := by
  have hk' : l*r*K.rOut < 1/2 := by linarith [mul_pos hl hr]
  have hi : Integrable (fun t => ‖(A • inputProfile l r K ξ x) t‖) (boxVolume l) :=
    ((inputProfile_smooth hl hr hk' ξ x).smul A).continuous.norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [inputProfile_pair hl hr hk' hu hum hud, ← inputProfile_mass hl hr hk hξ x A,
    ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.mul_const F) (ae_of_all _ fun t => ?_)
  rcases lt_or_ge (flatDist t x) (l*r*(1+K.rOut)) with ht | ht
  · rw [mul_comm]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hF t ht) (norm_nonneg _))
  simp [inputProfile_zero hl hr K ξ x t ht]

theorem separated_energy_gap (hl : 0 < l) (hr : 0 < r) (hk : l*r*(1+K.rOut) < 1/2)
    (hξ : ‖ξ‖ = 1) (hs : 0 < s) (hs' : l*s ≤ 1/100)
    (hK' : K'.rOut ≤ 1) (hη : ‖η‖ = 1)
    (hd : 0 ≤ d) (hsep : l*d + l*r*(1+K.rOut) ≤ flatDist x y) (A B : ℝ) :
    |∫ t, ⟪(B • profile l s K' η y) t, (A • profile l r K ξ x) t⟫ ∂boxVolume l| ≤
      2*π * (|A| * r^3) * (valueTailCost greenCost * (|B| * s^3) / (s+d)^3) := by
  have hk' : l*s*K'.rOut < 1/2 := by nlinarith [mul_pos hl hs]
  refine local_pair_bound hl hr hk hξ ((smooth_profile hl hs hk' η y).smul B)
    (wave_mean hl hs hk' η y B) (wave_solenoidal hl hs hk' η y B) ?_ A
  intro t ht
  have hty : d ≤ flatDist t y / l := by
    rw [le_div_iff₀ hl]
    have h := flatDist_triangle x t y
    rw [flatDist_comm x t] at h
    linarith
  have hc := value_cost_pos
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (profile_tail hl hs hs' hK' hη y t) (abs_nonneg B)).trans ?_
  rw [← mul_div_assoc, mul_left_comm |B|]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hty) 3)

def crossValueCost : ℝ := 2 * π * (2^3 * valueTailCost greenCost)

theorem crossValueCost_pos : 0 < crossValueCost := by
  have h := value_cost_pos
  unfold crossValueCost
  positivity

theorem separated_energy (hl : 0 < l) (hr : 0 < r) (hk : l*r*(1+K.rOut) < 1/2)
    (hξ : ‖ξ‖ = 1) (hs : 0 < s) (hs' : l*s ≤ 1/100)
    (hK' : K'.rOut ≤ 1) (hη : ‖η‖ = 1)
    (hd : 0 < d) (hcore : r*(1+K.rOut) ≤ d/2)
    (hsep : l*d ≤ flatDist x y) (A B : ℝ) :
    |∫ t, ⟪(B • profile l s K' η y) t, (A • profile l r K ξ x) t⟫ ∂boxVolume l| ≤
      crossValueCost * (|A| * r^3) * (|B| * s^3 / d^3) := by
  have hxy : l*(d/2) + l*r*(1+K.rOut) ≤ flatDist x y := by
    linarith [mul_le_mul_of_nonneg_left hcore hl.le]
  have hc := value_cost_pos
  refine (separated_energy_gap hl hr hk hξ hs hs' hK' hη
    (by positivity : 0 ≤ d/2) hxy A B).trans ?_
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ valueTailCost greenCost * (|B| * s^3))
    (by positivity : 0 < (d/2)^3)
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left hs.le) 3))
    (by positivity : 0 ≤ 2*π*(|A| * r^3))).trans_eq ?_
  unfold crossValueCost
  ring

variable {P Q : ℝ}

theorem new_pair_energy (hl : 0 < l) (hb : 0 < b) (hr : 0 < r)
    (hk : l*r*(1+K.rOut) < 1/2) (hξ : ‖ξ‖ = 1)
    (hs : 0 < s) (hs' : l*s ≤ 1/100) (hK' : K'.rOut ≤ 1) (hη : ‖η‖ = 1)
    (hcore : r*(1+K.rOut) ≤ separation b/2)
    (hsep : l * separation b ≤ flatDist x y)
    (hA : |A| * r^3 ≤ P * τ b) (hB : |B| * s^3 ≤ Q * τ b) :
    |∫ t, ⟪(B • profile l s K' η y) t, (A • profile l r K ξ x) t⟫ ∂boxVolume l| ≤
      crossValueCost * P * Q * b^(-(27/10:ℝ)) := by
  have hd := separation_pos hb
  have hP := nonneg_of_mul_nonneg_left ((show 0 ≤ |A| * r^3 by positivity).trans hA) (τ_pos hb)
  have hc := crossValueCost_pos
  have ht := τ_pos hb
  refine (separated_energy hl hr hk hξ hs hs' hK' hη hd hcore hsep A B).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hA hc.le)
    (div_le_div_of_nonneg_right hB (pow_pos hd _).le)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← pair_value_exponent hb]
  ring

theorem prior_pair_energy (hl : 0 < l) (hb : 0 < b) (hr : 0 < r)
    (hk : l*r*(1+K.rOut) < 1/2) (hξ : ‖ξ‖ = 1)
    (hs : 0 < s) (hs' : l*s ≤ 1/100) (hK' : K'.rOut ≤ 1) (hη : ‖η‖ = 1)
    (hcore : r*(1+K.rOut) ≤ separation b/2)
    (hsep : l * separation b ≤ flatDist x y)
    (hA : |A| * r^3 ≤ P * τ b) (hs₀ : s ≤ b^(-(9/20:ℝ))) (hB : |B| * s ≤ Q * √b) :
    |∫ t, ⟪(B • profile l s K' η y) t, (A • profile l r K ξ x) t⟫ ∂boxVolume l| ≤
      crossValueCost * P * Q * b^(-(8/5:ℝ)) := by
  have hd := separation_pos hb
  have hP := nonneg_of_mul_nonneg_left ((show 0 ≤ |A| * r^3 by positivity).trans hA) (τ_pos hb)
  have hc := crossValueCost_pos
  have ht := τ_pos hb
  refine (separated_energy hl hr hk hξ hs hs' hK' hη hd hcore hsep A B).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hA hc.le)
    (div_le_div_of_nonneg_right (prior_moments hb hs hs₀ hB).1 (pow_pos hd _).le)
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_div_assoc Q, (prior_core_near hb).1, ← (prior_new_exponents hb).1]
  ring

theorem broad_pair_energy (hl : 0 < l) (hb : 0 < b) (hr : 0 < r)
    (hk : l*r*(1+K.rOut) < 1/2) (hξ : ‖ξ‖ = 1)
    (hu : SmoothSlice u) (hum : (∫ t, u t ∂dx) = 0) (hud : divergenceX u = 0)
    (hF : ∀ t, ‖u t‖ ≤ F * b^((19/20:ℝ))) (hA : |A| * r^3 ≤ P * τ b) (x : Torus) :
    |∫ t, ⟪u t, (A • profile l r K ξ x) t⟫ ∂boxVolume l| ≤
      2*π * P * F * b^(-(11/20:ℝ)) := by
  have hF₀ := (norm_nonneg _).trans (hF 0)
  refine (local_pair_bound hl hr hk hξ hu hum hud (fun t _ => hF t) A).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA
    (by positivity : 0 ≤ 2*π)) hF₀).trans_eq ?_
  rw [← (drift_exponents hb).1]
  ring

theorem correction_pair_energy (hl : 0 < l) (hb : 0 < b) (hr : 0 < r)
    (hk : l*r*(1+K.rOut) < 1/2) (hξ : ‖ξ‖ = 1)
    (hu : SmoothSlice u) (hum : (∫ t, u t ∂dx) = 0) (hud : divergenceX u = 0)
    (hF : ∀ t, ‖u t‖ ≤ F) (hA : |A| * r^3 ≤ P * τ b) (x : Torus) :
    |∫ t, ⟪u t, (A • profile l r K ξ x) t⟫ ∂boxVolume l| ≤
      2*π * P * F * b^(-(3/2:ℝ)) := by
  have hF₀ := (norm_nonneg _).trans (hF 0)
  refine (local_pair_bound hl hr hk hξ hu hum hud (fun t _ => hF t) A).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA
    (by positivity : 0 ≤ 2*π)) hF₀).trans_eq ?_
  rw [τ_rpow hb]
  ring

end CriticalNS.Pulse
