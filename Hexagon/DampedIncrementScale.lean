module

public import Hexagon.GridEnergyBudget
public import Hexagon.GridViscosity
public import Hexagon.CorrectionInterpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# 增量的物理单位换算

盒子测度为 l⁻³ dx。分开记录振幅、测度、空间导数三项缩放，
故归一化梯度的任意幂次余量都能原样传到长度因子之前。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open Hexagon.Fourier Damped Chart Pulse Scale MeasureTheory
open scoped Real ENNReal

variable {b l p A H a h : ℝ} {u v : Slice}

theorem box_lp_scale {E : Type*} [NormedAddCommGroup E] (hl : 0 < l) (hp : 0 ≤ p)
    (f : Torus → E) : (eLpNorm f (ENNReal.ofReal p) dx).toReal =
      l^(3/p) * (eLpNorm f (ENNReal.ofReal p) (boxVolume l)).toReal := by
  have h₀ := (ENNReal.ofReal_pos.mpr (by positivity : 0 < (l^3)⁻¹)).ne'
  rw [boxVolume,eLpNorm_smul_measure_of_ne_zero h₀,smul_eq_mul,ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (by positivity),Real.inv_rpow (by positivity),
    ← Real.rpow_natCast_mul hl.le]
  push_cast
  rw [show (3:ℝ)*(1/p) = 3/p by ring,mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hl _).ne']

theorem restored_velocity_lp (hb : 0 < b) (hl : 0 < l) (hp : 0 ≤ p) (u : Slice) :
    (eLpNorm (U b l • u) (ENNReal.ofReal p) dx).toReal =
      √b * l^(3/p-1) * (eLpNorm u (ENNReal.ofReal p) (boxVolume l)).toReal := by
  rw [eLpNorm_const_smul,ENNReal.toReal_mul,toReal_eNorm,Real.norm_of_nonneg (U_pos hb hl).le,
    box_lp_scale hl hp,Real.rpow_sub hl,Real.rpow_one,U]
  ring

theorem restored_two (hb : 0 < b) (hl : 0 < l) (hu : SmoothSlice u) :
    (eLpNorm (U b l • u) 2 dx).toReal = √(physicalEnergy l⁻¹ u) * √(b*l) := by
  have hm : MemLp (U b l • u) 2 dx :=
    (hu.smul _).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [← Real.sqrt_mul (physicalEnergy_nonneg _ _),
    ← (div_eq_iff (mul_pos hb hl).ne').mp (restored_energy_slice hb hl u),
    integral_sq_eq_norm_sq hm,Real.sqrt_sq (norm_nonneg _),Lp.norm_toLp]

theorem restored_gradient (hl : 0 < l) (hu : SmoothSlice u) (c : ℝ) :
    spatialGradient 1 (c • u) = (c/l) • spatialGradient l⁻¹ u := by
  funext x
  rw [spatialGradient_smul hu,Pi.smul_apply,spatialGradient,spatialGradient,
    inv_one,one_smul,inv_inv,smul_smul,div_mul_cancel₀ _ hl.ne']

theorem restored_gradient_lp (hb : 0 < b) (hl : 0 < l) (hp : 0 ≤ p) (hu : SmoothSlice u) :
    (eLpNorm (spatialGradient 1 (U b l • u)) (ENNReal.ofReal p) dx).toReal =
      √b * l^(3/p-2) * (eLpNorm (spatialGradient l⁻¹ u) (ENNReal.ofReal p) (boxVolume l)).toReal := by
  rw [restored_gradient hl hu,eLpNorm_const_smul,ENNReal.toReal_mul,toReal_eNorm,
    Real.norm_of_nonneg (div_pos (U_pos hb hl) hl).le,box_lp_scale hl hp,
    Real.rpow_sub hl,Real.rpow_two,U]
  ring

theorem gradient_add (hu : SmoothSlice u) (hv : SmoothSlice v) (D : ℝ) :
    spatialGradient D (u+v) = spatialGradient D u + spatialGradient D v := by
  funext x
  apply PiLp.ext
  intro i
  simp only [spatialGradient_apply,partialSlice_add hu hv,PiLp.add_apply,Pi.add_apply,smul_add]

theorem lp_add_real {E : Type*} [NormedAddCommGroup E] {f g : Torus → E}
    (hf : Continuous f) (hg : Continuous g) (hp : 1 ≤ p) (μ : Measure Torus)
    [IsFiniteMeasure μ] :
    (eLpNorm (f + g) (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm f (ENNReal.ofReal p) μ).toReal + (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
  have h₁ : MemLp f (ENNReal.ofReal p) μ := hf.memLp_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : MemLp g (ENNReal.ofReal p) μ := hg.memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [← ENNReal.toReal_add h₁.eLpNorm_ne_top h₂.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁.eLpNorm_ne_top,h₂.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal hp))

theorem normalized_interpolation {E : Type*} [NormedAddCommGroup E] {f : Torus → E}
    (hf : Continuous f) (hb : 0 < b) (hp : 1 ≤ p) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (h₁ : (∫ x, ‖f x‖ ∂boxVolume l) ≤ A * b^a) (h₂ : ∀ x, ‖f x‖ ≤ H * b^h) :
    (eLpNorm f (ENNReal.ofReal p) (boxVolume l)).toReal ≤
      A^(1/p) * H^(1-1/p) * b^(a*(1/p)+h*(1-1/p)) := by
  have hm (q) : MemLp f q (boxVolume l) := hf.memLp_of_hasCompactSupport (.of_compactSpace _)
  have ha : (eLpNorm f (ENNReal.ofReal 1) (boxVolume l)).toReal ≤ A*b^a := by
    rw [ENNReal.ofReal_one,eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]
    exact h₁
  refine (lp_interpolate zero_lt_one hp (hm _) (by positivity) (by positivity) ha
    (ae_of_all _ h₂) (hm _)).trans_eq ?_
  rw [Real.mul_rpow hA (by positivity),Real.mul_rpow hH (by positivity),
    ← Real.rpow_mul hb.le,← Real.rpow_mul hb.le,Real.rpow_add hb]
  ring

theorem restored_velocity_top (hb : 0 < b) (hl : 0 < l) {x : Torus}
    (htop : ‖u x‖ ≤ H * b^(3/2:ℝ)) : ‖(U b l • u) x‖ ≤ H * (b^2/l) := by
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (U_pos hb hl).le]
  refine (mul_le_mul_of_nonneg_left htop (U_pos hb hl).le).trans_eq ?_
  rw [mul_left_comm,← U_peak hb,τ_rpow hb,Real.rpow_neg hb.le,inv_inv]

theorem restored_gradient_split (hb : 0 < b) (hl : 0 < l) (hp : 1 ≤ p)
    (hu : SmoothSlice u) (hv : SmoothSlice v)
    (h₁ : (eLpNorm (spatialGradient l⁻¹ u) (ENNReal.ofReal p) (boxVolume l)).toReal ≤ A * b^a)
    (h₂ : (eLpNorm (spatialGradient l⁻¹ v) (ENNReal.ofReal p) (boxVolume l)).toReal ≤ H * b^h) :
    (eLpNorm (spatialGradient 1 (U b l • (u+v))) (ENNReal.ofReal p) dx).toReal ≤
      (A*b^(1/2+a) + H*b^(1/2+h)) * l^(3/p-2) := by
  rw [restored_gradient_lp hb hl (zero_le_one.trans hp) (hu.add hv),gradient_add hu hv]
  have hs := lp_add_real (continuous_spatialGradient l⁻¹ hu)
    (continuous_spatialGradient l⁻¹ hv) hp (boxVolume l)
  refine (mul_le_mul_of_nonneg_left (hs.trans (add_le_add h₁ h₂)) (by positivity :
    0 ≤ √b*l^(3/p-2))).trans_eq ?_
  rw [Real.rpow_add hb,Real.rpow_add hb,Real.sqrt_eq_rpow]
  ring

theorem correction_gradient_energy {F : Type*} [NormedAddCommGroup F]
    {f : Torus → F} {γ : ℝ} (hf : Continuous f)
    (hb : 0 < b) (hA : 0 ≤ A) (hH : 0 ≤ H) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (h₁ : (∫ x, ‖f x‖ ∂boxVolume l) ≤ A * √b)
    (h₂ : physicalEnergy l⁻¹ f ≤ H^2 * b^(3*γ-1)) :
    let r := 2/p-1
    (eLpNorm f (ENNReal.ofReal p) (boxVolume l)).toReal ≤
      A^r * H^(1-r) * b^(correctionExponent p γ) := by
  have hm : MemLp f (ENNReal.ofReal p) (boxVolume l) :=
    hf.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hpow : (∫ x, ‖f x‖^2 ∂boxVolume l) ≤ (H*b^((3*γ-1)/2))^2 := by
    rw [mul_pow,← Real.rpow_mul_natCast hb.le]
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    simpa only [physicalEnergy,inv_inv] using h₂
  have hpos := zero_lt_one.trans_le hp
  have he := congrArg (fun x : ℝ => x^(1/p)) (lp_rpow_eq_integral hpos hm)
  rw [one_div,Real.rpow_rpow_inv ENNReal.toReal_nonneg hpos.ne',← one_div] at he
  rw [he]
  exact correction_gradient hb hA hH hp hp' (ae_of_all _ fun _ => norm_nonneg _)
    (hf.norm.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hf.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) h₁ hpow

end Hexagon.Positive
