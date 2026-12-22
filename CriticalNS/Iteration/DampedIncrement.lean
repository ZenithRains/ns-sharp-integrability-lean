module

public import CriticalNS.Iteration.DampedIncrementScale
public import CriticalNS.Iteration.DampedIncrementBounds
public import CriticalNS.Iteration.DampedPulseEndpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 真实脉冲和局域修正组成的增量

逐项保留梯度的插值幂次，最后才用 p ≤ 3/2 合并。恢复后的速度
L² 与逐点上界只用 Q，不含来自旧速度的常数与多项式。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open CriticalNS.Fourier Damped Chart Pulse Scale MeasureTheory
open scoped Real ENNReal

variable {b l Q A M p : ℝ} {w : SavedWave} {z : Slice}

namespace SavedWave

def slopeLp (Q p : ℝ) :=
  (48*gridGradientCost Q)^(1/p) * (slopeCost Q)^(1-1/p)

def slopeMax (Q : ℝ) := max (48*gridGradientCost Q) (slopeCost Q)

theorem slopeLp_pos (Q p : ℝ) : 0 < slopeLp Q p :=
  mul_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) (gridGradientCost_pos Q)) _)
    (Real.rpow_pos_of_pos (slopeCost_pos Q) _)

theorem slopeMax_pos (Q : ℝ) : 0 < slopeMax Q := (slopeCost_pos Q).trans_le (le_max_right _ _)

theorem slopeLp_le (Q : ℝ) (hp : 1 ≤ p) : slopeLp Q p ≤ slopeMax Q := by
  have hp₀ := zero_lt_one.trans_le hp
  have h₀ : 0 < 48*gridGradientCost Q := mul_pos (by norm_num) (gridGradientCost_pos Q)
  have h₁ : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hp₀).mpr hp)
  have h₂ : 48*gridGradientCost Q ≤ slopeMax Q := le_max_left _ _
  have h₃ : slopeCost Q ≤ slopeMax Q := le_max_right _ _
  refine (mul_le_mul (Real.rpow_le_rpow h₀.le h₂ (one_div_pos.mpr hp₀).le)
    (Real.rpow_le_rpow (slopeCost_pos Q).le h₃ h₁)
    (Real.rpow_nonneg (slopeCost_pos Q).le _) (Real.rpow_nonneg (slopeMax_pos Q).le _)).trans_eq ?_
  rw [← Real.rpow_add (slopeMax_pos Q),add_sub_cancel,Real.rpow_one]

theorem Valid.gradient_lp (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l) (hp : 1 ≤ p) (t : ℝ) :
    (eLpNorm (spatialGradient l⁻¹ (w.wave Q b l t)) (ENNReal.ofReal p) (boxVolume l)).toReal ≤
      slopeLp Q p * b^(5/2-3/p) := by
  have he : -(1/2:ℝ)*(1/p) + 5/2*(1-1/p) = 5/2-3/p := by ring
  exact (normalized_interpolation (continuous_spatialGradient _ (h.smooth hb hl t)) hb hp
    (mul_nonneg (by norm_num) (gridGradientCost_pos Q).le) (slopeCost_pos Q).le
    (h.derivatives hb hl t).1 (fun x => (h.top hb hl t x).2)).trans_eq (by rw [he]; rfl)

theorem Valid.increment_two (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l)
    (hz : SmoothSlice z) (he : physicalEnergy l⁻¹ z ≤ 1) (t : ℝ) :
    (eLpNorm (U b l • (z+w.wave Q b l t)) 2 dx).toReal ≤ (1+48*√(energyCost Q)) * √(b*l) := by
  have hw := h.smooth hb hl t
  have hu := lp_add_real (hz.smul (U b l)).continuous (hw.smul (U b l)).continuous
    (show (1:ℝ) ≤ 2 by norm_num) dx
  rw [ENNReal.ofReal_ofNat,restored_two hb hl hz,restored_two hb hl hw] at hu
  rw [smul_add,add_mul]
  exact hu.trans (add_le_add
    (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt he).trans_eq Real.sqrt_one) (by positivity))
    (mul_le_mul_of_nonneg_right (h.energy_bound hb hl t) (by positivity)))

theorem Valid.increment_top (h : w.Valid Q b l) (hb : 1 ≤ b) (hl : 0 < l)
    (hz : ∀ x, ‖z x‖ ≤ 1) (t : ℝ) (x : Torus) :
    ‖(U b l • (z+w.wave Q b l t)) x‖ ≤ (1+peakCost Q) * (b^2/l) := by
  apply restored_velocity_top (zero_lt_one.trans_le hb) hl
  rw [Pi.add_apply,add_mul,one_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((hz x).trans (Real.one_le_rpow hb (by norm_num))) (h.top (zero_lt_one.trans_le hb) hl t x).1)

end SavedWave

open SavedWave

theorem normalized_correction_gradient (hb : 0 < b) (hz : SmoothSlice z)
    (hp : 1 ≤ p) (hA : 0 ≤ A)
    (h₁ : (∫ x, ‖spatialGradient l⁻¹ z x‖ ∂boxVolume l) ≤ A * √b)
    (h₂ : ∀ x, ‖spatialGradient l⁻¹ z x‖ ≤ 1) :
    (eLpNorm (spatialGradient l⁻¹ z) (ENNReal.ofReal p) (boxVolume l)).toReal ≤
      A^(1/p) * b^(1/(2*p)) := by
  rw [Real.sqrt_eq_rpow] at h₁
  have hh : ∀ x, ‖spatialGradient l⁻¹ z x‖ ≤ 1 * b^(0:ℝ) := by simpa using h₂
  refine (normalized_interpolation (continuous_spatialGradient _ hz) hb hp hA zero_le_one h₁ hh).trans_eq ?_
  rw [Real.one_rpow,mul_one,zero_mul,add_zero,div_mul_eq_div_div,← div_eq_mul_one_div]

theorem SavedWave.Valid.increment_gradient (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l)
    (hz : SmoothSlice z) (hA : 0 ≤ A)
    (h₁ : (∫ x, ‖spatialGradient l⁻¹ z x‖ ∂boxVolume l) ≤ A * √b)
    (h₂ : ∀ x, ‖spatialGradient l⁻¹ z x‖ ≤ 1) (hp : 1 ≤ p) (t : ℝ) :
    (eLpNorm (spatialGradient 1 (U b l • (z+w.wave Q b l t))) (ENNReal.ofReal p) dx).toReal ≤
      (A^(1/p) * b^(1/2+1/(2*p)) + slopeLp Q p * b^(3-3/p)) * l^(3/p-2) := by
  have h₀ := h.smooth hb hl t
  exact (restored_gradient_split hb hl hp hz h₀
    (normalized_correction_gradient hb hz hp hA h₁ h₂) (h.gradient_lp hb hl hp t)).trans_eq
    (by rw [show (1:ℝ)/2+(5/2-3/p) = 3-3/p by ring])

def incrementCost (Q A : ℝ) :=
  max (max (1+48*√(energyCost Q)) (1+peakCost Q)) (max 1 A + slopeMax Q)

theorem incrementCost_pos (Q A : ℝ) : 0 < incrementCost Q A :=
  (add_pos zero_lt_one (peakCost_pos Q)).trans_le ((le_max_right _ _).trans (le_max_left _ _))

theorem increment_powers (hp : 1 ≤ p) (hp' : p ≤ 3/2) :
    1/2+1/(2*p) ≤ 1 ∧ 3-3/p ≤ 1 := by
  have hp₀ := zero_lt_one.trans_le hp
  constructor <;> field_simp <;> linarith

theorem increment_unify (hb : 1 ≤ b) (hM : 1 ≤ M) (hA : 0 ≤ A)
    (hp : 1 ≤ p) (hp' : p ≤ 3/2) (Q : ℝ) :
    (A*M^14)^(1/p) * b^(1/2+1/(2*p)) + slopeLp Q p * b^(3-3/p) ≤
      incrementCost Q A * M^14 * b := by
  obtain ⟨hc,hw⟩ := increment_powers hp hp'
  have h₀ := zero_lt_one.trans_le hp
  have hm : 1 ≤ M^14 := one_le_pow₀ hM
  have h₁ : (A*M^14)^(1/p) ≤ max 1 A * M^14 := by
    refine (Real.rpow_le_rpow (mul_nonneg hA (zero_le_one.trans hm))
      (mul_le_mul_of_nonneg_right (le_max_right 1 A) (zero_le_one.trans hm))
      (one_div_pos.mpr h₀).le).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hm)
      ((div_le_one h₀).mpr hp)).trans_eq (Real.rpow_one _)
  have h₂ := (slopeLp_le Q hp).trans (le_mul_of_one_le_right (slopeMax_pos Q).le hm)
  have h₃ (a : ℝ) (ha : a ≤ 1) : b^a ≤ b :=
    (Real.rpow_le_rpow_of_exponent_le hb ha).trans_eq (Real.rpow_one _)
  have hb₀ := zero_le_one.trans hb
  have hx := zero_le_one.trans hm
  have ht := zero_le_one.trans (le_max_left (1:ℝ) A)
  refine (add_le_add (mul_le_mul h₁ (h₃ _ hc) (by positivity) (mul_nonneg ht hx))
    (mul_le_mul h₂ (h₃ _ hw) (by positivity) (mul_nonneg (slopeMax_pos Q).le hx))).trans ?_
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hx) hb₀

theorem SavedWave.Valid.increment (h : w.Valid Q b l) (hb : 1 ≤ b) (hl : 0 < l)
    (hM : 1 ≤ M) {Z W : Velocity} (htrace : GlobalTrace (Z+w.wave Q b l) W)
    (h₀ : ∀ t, SmoothSlice (Z t))
    (he : ∀ t, physicalEnergy l⁻¹ (Z t) ≤ 1)
    (h₁ : ∀ t, (∫ x, ‖spatialGradient l⁻¹ (Z t) x‖ ∂boxVolume l) ≤ A * M^14 * √b)
    (h₂ : ∀ t x, ‖Z t x‖ + ‖spatialGradient l⁻¹ (Z t) x‖ ≤ 1) :
    IncrementBounds (incrementCost Q A) b l M (restoreVelocity b l (Z+w.wave Q b l)) := by
  have hb₀ := zero_lt_one.trans_le hb
  have hM₀ := zero_lt_one.trans_le hM
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left
    ((integral_nonneg fun _ => norm_nonneg _).trans (h₁ 0)) (Real.sqrt_pos.mpr hb₀)) (by positivity)
  refine ⟨⟨_,trace_restored htrace hb₀ hl⟩,?_,?_,?_⟩
  · intro t
    let s := (timeUnit b l)⁻¹*t
    exact (h.increment_two hb₀ hl (h₀ s) (he s) s).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
  · intro t x
    let s := (timeUnit b l)⁻¹*t
    exact (h.increment_top hb hl (z := Z s)
      (fun y => (le_add_of_nonneg_right (norm_nonneg _)).trans (h₂ s y)) s x).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
  · intro p hp hp' t
    let s := (timeUnit b l)⁻¹*t
    have hg := h.increment_gradient hb₀ hl (h₀ s) (by positivity : 0 ≤ A * M^14)
      (h₁ s) (fun x => (le_add_of_nonneg_left (norm_nonneg _)).trans (h₂ s x)) hp s
    rw [← mul_assoc]
    exact hg.trans (mul_le_mul_of_nonneg_right (increment_unify hb hM hA hp hp' Q) (by positivity))

end CriticalNS.Scheme
