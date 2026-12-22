module

public import CriticalNS.Iteration.RateDepth
public import CriticalNS.Correction.LocalizedCut
public import CriticalNS.Scales.BandDepth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 对数与逆层宽分开计算。第 13 至 17 层的逆相对宽度正好是 20(n+1)(n+2)。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

variable (pace : Pace)

open Scale Bogovskii Radial
open scoped Real

variable {D ℓ i j P Q : ℝ} {N n : ℕ}

theorem layerFactor_ref (n : ℕ) :
    layerFactor n 13 17 = 20 * (n+1:ℝ) * (n+2:ℝ) := by
  rw [layerFactor,mul_inv,zeta_inv]
  ring

theorem layerFactor_ref_scale (hN : 2 ≤ N) (n : ℕ) :
    layerFactor n 13 17 ≤ 20 * m N n ^ 2 := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hN
  rw [layerFactor_ref,m,sq,← mul_assoc]
  gcongr 20 * ?_ * ?_ <;> linarith

def lerayDepth (D ℓ : ℝ) := 1 + Real.log (D/ℓ) / Real.log 2

theorem lerayDepth_ge_one (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D) : 1 ≤ lerayDepth D ℓ :=
  le_add_of_nonneg_right (div_nonneg (Real.log_nonneg ((one_le_div hℓ).mpr hℓD))
    (Real.log_nonneg (by norm_num)))

theorem lerayDepth_dyadic (hD : 0 < D) (k : ℕ) :
    lerayDepth D (D/2^k) = (k:ℝ)+1 := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [lerayDepth,show D/(D/2^k) = 2^k by field_simp,Real.log_pow,
    mul_div_cancel_right₀ _ h.ne',add_comm]

def lerayJetBase (c : ℝ) := lerayBandCost + 2*c*curlBandCost

theorem lerayJetBase_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ lerayJetBase c :=
  add_nonneg lerayBandCost_nonneg (mul_nonneg (by positivity) curlBandCost_nonneg)

theorem lerayJetLog_depth (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D) {c : ℝ} (hc : 0 ≤ c) :
    lerayJetLog D ℓ c ≤ lerayJetBase c * lerayDepth D ℓ := by
  rw [lerayJetBase,add_mul,mul_comm lerayBandCost]
  exact add_le_add le_rfl (le_mul_of_one_le_right (mul_nonneg (by positivity) curlBandCost_nonneg)
    (lerayDepth_ge_one hℓ hℓD))

def loczPeakBase := √3 * lerayJetBase (√6) * rawJetMax Radial.cost curlTopFactor

def loczMassBase := max 9 (3 * lerayJetBase 3) * rawJetMax Radial.cost curlMassFactor

theorem loczPeakBase_nonneg : 0 ≤ loczPeakBase :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (lerayJetBase_nonneg (Real.sqrt_nonneg _)))
    (rawJetMax_nonneg cost_nonneg curlTopFactor_nonneg)

theorem loczMassBase_nonneg : 0 ≤ loczMassBase :=
  mul_nonneg (le_max_of_le_left (by norm_num)) (rawJetMax_nonneg cost_nonneg curlMassFactor_nonneg)

theorem rawPeakCost_depth (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D) :
    rawPeakCost D ℓ ≤ √3 * lerayJetBase (√6) * lerayDepth D ℓ := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (lerayJetLog_depth hℓ hℓD (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

theorem rawMassCost_depth (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D) :
    rawMassCost D ℓ ≤ max 9 (3 * lerayJetBase 3) * lerayDepth D ℓ := by
  have h := lerayDepth_ge_one hℓ hℓD
  rw [max_mul_of_nonneg _ _ (zero_le_one.trans h),mul_assoc]
  exact max_le_max (le_mul_of_one_le_right (by norm_num) h)
    (mul_le_mul_of_nonneg_left (lerayJetLog_depth hℓ hℓD (by norm_num)) (by norm_num))

theorem loczPeakCost_layer (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D) (hP : 0 ≤ P) :
    loczPeakCost D ℓ P (layerCutCost n i j) ≤
      loczPeakBase * lerayDepth D ℓ * layerFactor n i j ^ 3 * P := by
  have hl := rawPeakCost_depth hℓ hℓD
  have hr := rawJetMax_layer n hi hij hj curlTopFactor_nonneg
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hl hr
    (rawJetMax_nonneg (layerCutCost_nonneg n hij) curlTopFactor_nonneg)
    ((rawPeakCost_nonneg hℓ hℓD).trans hl)) hP).trans_eq ?_
  unfold loczPeakBase
  ring

theorem loczMassCost_layer (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D) (P : ℝ) (hQ : 0 ≤ Q) :
    loczMassCost D ℓ P Q (layerCutCost n i j) ≤
      loczMassBase * lerayDepth D ℓ * layerFactor n i j ^ 3 * max Q (π*4/3*P) := by
  have hl := rawMassCost_depth hℓ hℓD
  have hr := rawJetMax_layer n hi hij hj curlMassFactor_nonneg
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hl hr
    (rawJetMax_nonneg (layerCutCost_nonneg n hij) curlMassFactor_nonneg)
    ((rawMassCost_nonneg _ _).trans hl)) (le_max_of_le_left hQ)).trans_eq ?_
  unfold loczMassBase
  ring

theorem lerayDepth_step {d g q : ℝ} {k : ℕ} (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q)
    (hm : 1 ≤ m N n) (hlo : η (pace.B N n) q ≤ (1/pace.L d g N n)/2^k) :
    lerayDepth (1/pace.L d g N n) ((1/pace.L d g N n)/2^k) ≤ depthCost d g q * m N n ^ 4 := by
  rw [lerayDepth_dyadic (one_div_pos.mpr (pace.L_pos hd _ _ _))]
  exact pace.depth_le hd hg hq hm hlo

theorem loczPeakCost_scale {A : ℝ} (hN : 2 ≤ N) (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (hA : lerayDepth D ℓ ≤ A * m N n ^ 4) (hP : 0 ≤ P) :
    loczPeakCost D ℓ P (layerCutCost n 13 17) ≤ loczPeakBase * A * 20^3 * m N n ^ 10 * P := by
  have hm := (zero_le_one.trans (lerayDepth_ge_one hℓ hℓD)).trans hA
  have hf := layerFactor_pos n (by norm_num : (13:ℝ) < 17)
  have hb := loczPeakBase_nonneg
  have hlo := layerFactor_ref_scale hN n
  refine (loczPeakCost_layer n (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num) hℓ hℓD hP).trans ?_
  calc
    _ ≤ loczPeakBase * (A * m N n ^ 4) * (20 * m N n ^ 2)^3 * P := by gcongr
    _ = _ := by ring

theorem loczMassCost_scale {A : ℝ} (hN : 2 ≤ N) (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (hA : lerayDepth D ℓ ≤ A * m N n ^ 4) (P : ℝ) (hQ : 0 ≤ Q) :
    loczMassCost D ℓ P Q (layerCutCost n 13 17) ≤
      loczMassBase * A * 20^3 * m N n ^ 10 * max Q (π*4/3*P) := by
  have hm := (zero_le_one.trans (lerayDepth_ge_one hℓ hℓD)).trans hA
  have hf := layerFactor_pos n (by norm_num : (13:ℝ) < 17)
  have hb := loczMassBase_nonneg
  have hlo := layerFactor_ref_scale hN n
  have hp : 0 ≤ max Q (π*4/3*P) := le_max_of_le_left hQ
  refine (loczMassCost_layer n (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num) hℓ hℓD P hQ).trans ?_
  calc
    _ ≤ loczMassBase * (A * m N n ^ 4) * (20 * m N n ^ 2)^3 * max Q (π*4/3*P) := by gcongr
    _ = _ := by ring

end CriticalNS.Fourier
