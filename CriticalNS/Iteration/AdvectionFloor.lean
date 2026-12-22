module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.AdvectionScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 用共同下界 h 分别控制两处对数。这样价格的尺度代入不要求最低波长 ℓ 小于活动半径 R。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

variable (pace : Pace)

open Scale Bogovskii Radial
open scoped Real

variable {D h R ℓ P A : ℝ} {N n : ℕ}

theorem lerayDepth_antitone (hD : 0 < D) (hh : 0 < h) (hr : h ≤ R) :
    lerayDepth D R ≤ lerayDepth D h :=
  add_le_add le_rfl (div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos hD (hh.trans_le hr)) (div_le_div_of_nonneg_left hD.le hh hr))
    (Real.log_nonneg (by norm_num)))

theorem localVelocityCost_antitone (hD : 0 < D) (hh : 0 < h) (hr : h ≤ R) :
    localVelocityCost D R ≤ localVelocityCost D h :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (lerayDepth_antitone hD hh hr)
    (greenTaylorCost_nonneg []))

theorem loczPeakCost_antitone {K : ℕ → ℝ} (hD : 0 < D) (hh : 0 < h) (hℓ : h ≤ ℓ)
    (hP : 0 ≤ P) (hK : ∀ k, 0 ≤ K k) : loczPeakCost D ℓ P K ≤ loczPeakCost D h P K :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rawPeakCost_antitone hD hh hℓ)
    (rawJetMax_nonneg hK curlTopFactor_nonneg)) hP

theorem advLargeCost_floor (hN : 2 ≤ N) (hh : 0 < h) (hℓ : h ≤ ℓ) (hD : ℓ ≤ D)
    (hr : h ≤ R) (hA : lerayDepth D h ≤ A * m N n ^ 4) (hP : 0 ≤ P) :
    advLargeCost n D R P (loczPeakCost D ℓ P (layerCutCost n 13 17)) ≤
      advLargeScale A * m N n ^ 14 * P := by
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hD' := (hh.trans_le hℓ).trans_le hD
  have hV := localVelocityCost_antitone hD' hh hr
  have hv := localVelocityCost_nonneg hh (hℓ.trans hD)
  have hJ := loczPeakCost_antitone hD' hh hℓ hP hK
  have hj := loczPeakCost_nonneg (hh.trans_le hℓ) hD hP hK
  refine le_trans ?_ (advLargeCost_scale hN hh (hℓ.trans hD) hh le_rfl hA hP)
  exact max_le_max
    (mul_le_mul (mul_le_mul_of_nonneg_left hV zero_le_two) (add_le_add hJ le_rfl)
      (add_nonneg hj (mul_nonneg (activeStress_pos n).le hP)) (mul_nonneg zero_le_two hv))
    (mul_le_mul (add_le_add hV le_rfl) (add_le_add hJ le_rfl)
      (add_nonneg hj (mul_nonneg (activeForce_pos n).le hP))
      (add_nonneg hv velocityGradientCost_nonneg))

theorem energyLongCost_floor (hN : 2 ≤ N) (hh : 0 < h) (hℓ : h ≤ ℓ) (hD : ℓ ≤ D)
    (hr : h ≤ R) (hA : lerayDepth D h ≤ A * m N n ^ 4) (hP : 0 ≤ P) :
    energyLongCost D R P (loczPeakCost D ℓ P (layerCutCost n 13 17)) ≤
      energyLongScale A * m N n ^ 14 * P := by
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hD' := (hh.trans_le hℓ).trans_le hD
  refine le_trans ?_ (energyLongCost_scale hN hh (hℓ.trans hD) hh le_rfl hA hP)
  exact mul_le_mul (localVelocityCost_antitone hD' hh hr)
    (add_le_add (loczPeakCost_antitone hD' hh hℓ hP hK) le_rfl)
    (add_nonneg (loczPeakCost_nonneg (hh.trans_le hℓ) hD hP hK) hP)
    (localVelocityCost_nonneg hh (hℓ.trans hD))

theorem lerayDepth_eta {d g q : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q)
    (hm : 1 ≤ m N n) :
    lerayDepth (1/pace.L d g N n) (η (pace.B N n) q) ≤ depthCost d g q * m N n ^ 4 := by
  have hp : Scale.P (m N n) - Scale.P N ≤ m N n ^ 4 :=
    (sub_le_self _ (sq_nonneg _)).trans (P_bound hm)
  have h3 : m N n ^ 3 ≤ m N n ^ 4 := pow_le_pow_right₀ hm (by decide)
  have h1 : (1:ℝ) ≤ m N n ^ 4 := one_le_pow₀ hm
  have hz : -Real.log d ≤ |Real.log d| * m N n ^ 4 :=
    (neg_le_abs _).trans (le_mul_of_one_le_right (abs_nonneg _) h1)
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he := Real.log_le_log (div_pos (one_div_pos.mpr (pace.L_pos hd g N n))
    (η_pos (pace.B_pos N n) q)) (div_le_div₀ (one_div_pos.mpr (Scale.L_pos hd g N n)).le
      (one_div_le_one_div_of_le (Scale.L_pos hd g N n) (pace.L_ge hd hg N n))
      (η_pos (Scale.B_pos N n) q)
      (Real.rpow_le_rpow_of_nonpos (pace.B_pos N n) (pace.B_le N n) (neg_nonpos.mpr hq)))
  rw [depth_log hd] at he
  rw [depthCost, add_mul, one_mul, div_mul_eq_mul_div, lerayDepth]
  refine add_le_add h1 ?_
  rw [div_le_div_iff_of_pos_right h2]
  linarith [mul_le_mul_of_nonneg_left hp hg,
    mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1+q)]

end CriticalNS.Fourier
