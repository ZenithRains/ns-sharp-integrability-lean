module

public import CriticalNS.Iteration.AdvectionBand
public import CriticalNS.Correction.LayerCost
public import CriticalNS.Iteration.LocalizedBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 对流项中的几何与场常数。保留每个 m 次数和由频带深度带来的对数。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Radial HarmonicMean Scale
open scoped Real

variable {D R ℓ : ℝ} {N n : ℕ}

theorem adv_m_ge_one (hN : 2 ≤ N) (n : ℕ) : 1 ≤ m N n := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hN
  exact le_add_of_le_of_nonneg (by linarith) (Nat.cast_nonneg n)

theorem inv_zeta_scale (hN : 2 ≤ N) (n : ℕ) : (zeta n)⁻¹ ≤ 80 * m N n ^ 2 := by
  have h := layerFactor_ref_scale hN n
  rw [layerFactor,mul_inv] at h
  norm_num at h
  linarith

def advVelocityBase := innerVelocityFactor jetLeading * 80^3
def advGradientBase := innerGradientFactor jetLeading * 80^4

theorem advVelocityBase_nonneg : 0 ≤ advVelocityBase :=
  mul_nonneg (innerVelocityFactor_nonneg jetLeading_nonneg) (by norm_num)

theorem advGradientBase_nonneg : 0 ≤ advGradientBase :=
  mul_nonneg (innerGradientFactor_nonneg jetLeading_nonneg) (by norm_num)

theorem advVelocity_scale (hN : 2 ≤ N) (n : ℕ) :
    advVelocity n ≤ advVelocityBase * m N n ^ 6 := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (zeta_pos n).le)
    (inv_zeta_scale hN n) 3) (innerVelocityFactor_nonneg jetLeading_nonneg)).trans_eq ?_
  unfold advVelocityBase
  ring

theorem advGradient_scale (hN : 2 ≤ N) (n : ℕ) :
    advGradient n ≤ advGradientBase * m N n ^ 8 := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (zeta_pos n).le)
    (inv_zeta_scale hN n) 4) (innerGradientFactor_nonneg jetLeading_nonneg)).trans_eq ?_
  unfold advGradientBase
  ring

def advOutsideBase (C : ℝ) :=
  (profileL2 weight * √80 ^ 3 + gradL2 weight * √80 ^ 5) * √C

theorem advOutsideBase_nonneg (C : ℝ) : 0 ≤ advOutsideBase C := by
  have ha := profileL2_nonneg weight
  have hb := gradL2_nonneg weight
  unfold advOutsideBase
  positivity

theorem outerConstant_scale (hN : 2 ≤ N) (n : ℕ) :
    outerConstant n ≤ profileL2 weight * √80 ^ 3 * m N n ^ 3 +
      gradL2 weight * √80 ^ 5 * m N n ^ 5 := by
  have hm := m_nonneg N n
  have hz := zeta_pos n
  have hc := profileL2_nonneg weight
  have hh := gradL2_nonneg weight
  have h := inv_zeta_scale hN n
  have hs : (√((zeta n)^3))⁻¹ ≤ (√80 * m N n)^3 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [inv_pow,Real.sq_sqrt (by positivity),← inv_pow,pow_right_comm,
      mul_pow,Real.sq_sqrt (by norm_num)]
    exact pow_le_pow_left₀ (by positivity) h 3
  rw [outerConstant,div_eq_mul_inv]
  refine (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_right h hh)) hs
    (by positivity) (by positivity)).trans_eq ?_
  have he : √80 ^ 5 = 80 * √80 ^ 3 := by
    rw [show (5:ℕ) = 2 + 3 by decide,pow_add,Real.sq_sqrt (by norm_num)]
  rw [he]
  ring

theorem outerOldCost_scale (hN : 2 ≤ N) (n : ℕ) (C : ℝ) :
    outerOldCost n C ≤ advOutsideBase C * m N n ^ 5 := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (adv_m_ge_one hN n) (by decide : 3 ≤ 5))
    (mul_nonneg (profileL2_nonneg weight) (by positivity : 0 ≤ √80 ^ 3))
  refine (mul_le_mul_of_nonneg_right ((outerConstant_scale hN n).trans
    (add_le_add h le_rfl)) (Real.sqrt_nonneg C)).trans_eq ?_
  unfold advOutsideBase
  ring

def advGlobalBase :=
  4/3 * kernelMoment (greenProfile bandProfile) 0 + greenTaylorCost [] + velocityGradientCost

theorem advGlobalBase_nonneg : 0 ≤ advGlobalBase :=
  add_nonneg (add_nonneg (mul_nonneg (by norm_num) (kernelMoment_nonneg _ _))
    (greenTaylorCost_nonneg _)) velocityGradientCost_nonneg

theorem localVelocityCost_depth (hR : 0 < R) (hRD : R ≤ D) (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) :
    localVelocityCost D R + velocityGradientCost ≤ advGlobalBase * lerayDepth D ℓ := by
  have hD := hR.trans_le hRD
  have hl := lerayDepth_ge_one hℓ (hℓR.trans hRD)
  have he := Real.log_le_log (div_pos hD hR) (div_le_div_of_nonneg_left hD.le hℓ hℓR)
  have hd : lerayDepth D R ≤ lerayDepth D ℓ :=
    add_le_add_right (div_le_div_of_nonneg_right he (Real.log_nonneg (by norm_num))) _
  rw [advGlobalBase,add_mul,add_mul]
  exact add_le_add (add_le_add
    (le_mul_of_one_le_right (mul_nonneg (by norm_num) (kernelMoment_nonneg _ _)) hl)
    (mul_le_mul_of_nonneg_left hd (greenTaylorCost_nonneg _)))
    (le_mul_of_one_le_right velocityGradientCost_nonneg hl)

def activeForceBase := layerForceConstant * 20
def activeStressBase := layerStressConstant * 20^2
def activeCutBase := cost 1 * 20

theorem activeForceBase_nonneg : 0 ≤ activeForceBase := by
  have h := cost_nonneg 1
  unfold activeForceBase layerForceConstant
  positivity

theorem activeStressBase_nonneg : 0 ≤ activeStressBase := by
  have h := cost_nonneg 1
  have h' := cost_nonneg 2
  unfold activeStressBase layerStressConstant
  positivity

theorem activeCutBase_nonneg : 0 ≤ activeCutBase :=
  mul_nonneg (cost_nonneg 1) (by norm_num)

theorem activeForce_scale (hN : 2 ≤ N) (n : ℕ) :
    layerForceCost n 13 17 ≤ activeForceBase * m N n ^ 2 := by
  have h := cost_nonneg 1
  have hc : 0 ≤ layerForceConstant := by unfold layerForceConstant; positivity
  refine (layerForceCost_le n (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 17)
    (by norm_num)).trans ?_
  rw [activeForceBase,mul_assoc]
  exact mul_le_mul_of_nonneg_left (layerFactor_ref_scale hN n) hc

theorem activeStress_scale (hN : 2 ≤ N) (n : ℕ) :
    layerStressCost n 13 17 ≤ activeStressBase * m N n ^ 4 := by
  have h := cost_nonneg 1
  have h' := cost_nonneg 2
  have hc : 0 ≤ layerStressConstant := by unfold layerStressConstant; positivity
  refine (layerStressCost_le n (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 17)
    (by norm_num)).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (layerFactor_pos n (by norm_num : (13:ℝ) < 17)).le (layerFactor_ref_scale hN n) 2) hc).trans_eq ?_
  unfold activeStressBase
  ring

theorem activeCut_scale (hN : 2 ≤ N) (n : ℕ) :
    layerCutCost n 3 7 1 ≤ activeCutBase * m N n ^ 2 := by
  have he : layerFactor n 3 7 = layerFactor n 13 17 := by norm_num [layerFactor]
  rw [layerCutCost,pow_one,he,activeCutBase,mul_assoc]
  exact mul_le_mul_of_nonneg_left (layerFactor_ref_scale hN n) (cost_nonneg _)

end CriticalNS.Fourier
