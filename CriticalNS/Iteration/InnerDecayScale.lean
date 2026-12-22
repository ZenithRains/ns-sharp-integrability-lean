module

public import CriticalNS.Iteration.InnerDecay
public import CriticalNS.Correction.RadiusWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 第 11 层取值时的两项精细常数及统一的四次逆宽界。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set Metric MeasureTheory Hill Bogovskii Chart Radial HarmonicMean
open scoped ContDiff Real

def innerSpan (n : ℕ) := 1/16 + layerRatio n 17

def jetLeading : ℝ := Radial.cost 1 / 2 * ((13/32)^4/4) *
    ((13/16)*densityTop 2 + 2*densityTop 1)

theorem innerSpan_bounds (n : ℕ) : innerSpan n ∈ Ico (0:ℝ) (13/16) := by
  have h := layerRatio_mem n (by norm_num : (0:ℝ) ≤ 17) (by norm_num)
  unfold innerSpan
  constructor <;> linarith [h.1,h.2]

theorem innerGap_eleven (n : ℕ) : innerGap n 11 = 2*zeta n / innerSpan n := by
  rw [innerGap,innerSpan]
  norm_num

theorem innerWidth_eleven (n : ℕ) : innerWidth n 11 = 3*zeta n := by
  rw [innerWidth]
  norm_num

theorem innerCutCost_one (n : ℕ) :
    layerCutCost n 13 17 1 = Radial.cost 1 / (4*zeta n) := by
  rw [layerCutCost,layerFactor,pow_one,← div_eq_mul_inv]
  norm_num

theorem gapMoment_eleven (n : ℕ) :
    (zeta n)^4 * gapMoment id (innerGap n 11) 2 =
      (innerSpan n/2)^4 / 4 - zeta n * (innerSpan n/2)^3 / 3 + (zeta n)^4 / 12 := by
  obtain ⟨hδ,h₁⟩ := innerGap_mem n (by norm_num : (0:ℝ) ≤ 11) (by norm_num)
  have hz := zeta_pos n
  have hs := (innerSpan_bounds n).1
  rw [gapMoment_id hδ h₁,innerGap_eleven,inverseMoment,inverseMoment]
  norm_num
  field_simp
  ring

theorem gapMoment_eleven_le (n : ℕ) :
    (zeta n)^4 * gapMoment id (innerGap n 11) 2 ≤ (13/32)^4 / 4 := by
  obtain ⟨hδ,h₁⟩ := innerGap_mem n (by norm_num : (0:ℝ) ≤ 11) (by norm_num)
  obtain ⟨hs,hs'⟩ := innerSpan_bounds n
  have hz := zeta_pos n
  have hw (t : ℝ) (ht : t ∈ Icc 0 1) : ‖id t‖ ≤ 1 := by
    rw [id_eq,Real.norm_of_nonneg ht.1]
    exact ht.2
  refine (mul_le_mul_of_nonneg_left (gapMoment_le continuous_id hw hδ h₁ 2)
    (pow_nonneg hz.le _)).trans ?_
  rw [innerGap_eleven]
  norm_num
  calc
    _ = (innerSpan n/2)^4 / 4 - (zeta n)^4 / 4 := by field_simp
    _ ≤ (innerSpan n/2)^4 / 4 := sub_le_self _ (by positivity)
    _ ≤ _ := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ innerSpan n/2)
        (by linarith : innerSpan n/2 ≤ (13:ℝ)/32) 4
      linarith

theorem jetLeading_nonneg : 0 ≤ jetLeading := by
  have hc := Radial.cost_nonneg 1
  have h₁ := densityTop_nonneg 1
  have h₂ := densityTop_nonneg 2
  unfold jetLeading
  positivity

theorem innerJet_scaled (n : ℕ) :
    (zeta n)^5 * innerJetCost n 11 2 = Radial.cost 1 / 2 *
      ((zeta n)^4 * gapMoment id (innerGap n 11) 2) *
      (innerSpan n * densityTop 2 + 2*densityTop 1) := by
  have hz := zeta_pos n
  rw [innerJetCost,innerCutCost_one,gapCost,innerSpan]
  norm_num
  field_simp
  ring

theorem innerJet_scaled_le (n : ℕ) : (zeta n)^5 * innerJetCost n 11 2 ≤ jetLeading := by
  obtain ⟨hs,hs'⟩ := innerSpan_bounds n
  have hc := Radial.cost_nonneg 1
  have h₁ := densityTop_nonneg 1
  have h₂ := densityTop_nonneg 2
  rw [innerJet_scaled,jetLeading]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (gapMoment_eleven_le n) (by positivity))
    (add_le_add (mul_le_mul_of_nonneg_right hs'.le h₂) le_rfl) (by positivity) (by positivity)

def innerRayLeading (s : ℝ) :=
  s * rayCost (innerSlope 11) weight / 27 + ‖meanColumn (rayCost (innerSlope 11))‖ / 81

def innerNearFactor (s : ℝ) :=
  4*√3 * ((9/2)*s*mass potential + 3*‖remainderColumn‖)

def innerDecayLeading : ℝ := innerRayLeading (1/160) + innerNearFactor (1/160) * jetLeading

theorem innerRayLeading_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ innerRayLeading s := by
  have hr := rayCost_nonneg weight_smooth weight_tsupport.subset
    (innerSlope_nonneg (by norm_num : (8:ℝ) < 11))
  unfold innerRayLeading
  positivity

theorem innerNearFactor_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ innerNearFactor s := by
  have hm := mass_nonneg potential
  unfold innerNearFactor
  positivity

theorem innerDecayLeading_nonneg : 0 ≤ innerDecayLeading :=
  add_nonneg (innerRayLeading_nonneg (by norm_num))
    (mul_nonneg (innerNearFactor_nonneg (by norm_num)) jetLeading_nonneg)

theorem innerRay_scaled (n : ℕ) :
    (zeta n)^4 * innerRayCost n 11 = innerRayLeading (zeta n) := by
  have hz := zeta_pos n
  rw [innerRayCost,innerWidth_eleven,meanScale,innerRayLeading]
  field_simp
  ring

theorem innerNear_scaled (n : ℕ) :
    (zeta n)^4 * innerNearCost n 11 = innerNearFactor (zeta n) * ((zeta n)^5 * innerJetCost n 11 2) := by
  have hz := zeta_pos n
  rw [innerNearCost,innerWidth_eleven,remainderScale,innerNearFactor]
  field_simp
  ring

theorem innerDecay_scaled (n : ℕ) :
    (zeta n)^4 * innerDecayCost n 11 =
      innerRayLeading (zeta n) + innerNearFactor (zeta n) * ((zeta n)^5 * innerJetCost n 11 2) := by
  rw [innerDecayCost,mul_add,innerRay_scaled,innerNear_scaled]

theorem innerDecay_scaled_le (n : ℕ) : (zeta n)^4 * innerDecayCost n 11 ≤ innerDecayLeading := by
  have hs := Scale.zeta_small n
  have hz := zeta_pos n
  have hm := mass_nonneg potential
  have hr := rayCost_nonneg weight_smooth weight_tsupport.subset
    (innerSlope_nonneg (by norm_num : (8:ℝ) < 11))
  have hJ := innerJetCost_nonneg n (by norm_num : (0:ℝ) ≤ 11) (by norm_num) 2
  rw [innerDecay_scaled,innerDecayLeading]
  refine add_le_add ?_ (mul_le_mul ?_ (innerJet_scaled_le n) (by positivity)
    (innerNearFactor_nonneg (by norm_num)))
  · unfold innerRayLeading
    exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hr) (by norm_num)) le_rfl
  · unfold innerNearFactor
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by norm_num)) hm) le_rfl) (by positivity)

theorem innerDecayCost_le (n : ℕ) : innerDecayCost n 11 ≤ innerDecayLeading * (zeta n)⁻¹^4 := by
  have hz := zeta_pos n
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀' (by positivity)]
  exact innerDecay_scaled_le n

theorem innerDecayCost_le_m {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    innerDecayCost n 11 ≤ innerDecayLeading * 160^4 * Scale.m N n ^ 8 := by
  have hz := zeta_pos n
  refine ((innerDecayCost_le n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Scale.inv_zeta_le hN n) 4) innerDecayLeading_nonneg)).trans_eq ?_
  ring
end CriticalNS.Fourier
