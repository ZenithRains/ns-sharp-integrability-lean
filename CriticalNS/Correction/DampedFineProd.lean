module

public import CriticalNS.Correction.DampedPoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# 补漂移与速度修正的乘积

保留补漂移零阶和首阶两项常数及不同的 B 幂。
以两项原始物理质量估计，无频带个数乘子。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

variable {L d P Q B C : ℝ} {u f : Slice}

theorem inner_le_top (hL : 0 < L) (hu : SmoothSlice u)
    (hf : ∀ x, ‖f x‖ ≤ C) :
    |∫ x, ⟪u x,f x⟫ ∂boxVolume L⁻¹| ≤ physicalL1 L u * C := by
  rw [← Real.norm_eq_abs,physicalL1_boxVolume hL,← integral_mul_const]
  exact norm_integral_le_of_norm_le ((smooth_integrable_finite hu).norm.mul_const _)
    (Eventually.of_forall fun x => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _)))

theorem advectiveStress_mass (hL : 0 < L) (hu : SmoothSlice u)
    (hf : ∀ x, ‖f x‖ ≤ C) :
    tensorMass (boxVolume L⁻¹) (advectiveStress u f) ≤ 2 * (physicalL1 L u * C) := by
  rw [tensorMass,physicalL1_boxVolume hL,← integral_mul_const,← integral_const_mul 2]
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (((smooth_integrable_finite hu).norm.mul_const C).const_mul 2) (.of_forall fun x => ?_)
  exact (norm_advectiveStress u f x).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _)) zero_le_two)

theorem advectiveStress_div (hL : 0 < L) (hd : 0 < d) (hu : SmoothSlice u)
    (hf : SmoothSlice f) (hu₀ : divergenceX u = 0) (hf₀ : divergenceX f = 0)
    (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ + d * ‖spatialGradient L f x‖ ≤ C) :
    d * physicalL1 L (physicalDiv L (advectiveStress u f)) ≤
      (physicalL1 L u + d * directionalMass L u) * C := by
  have hi : Integrable (physicalDiv L (advectiveStress u f)) (boxVolume L⁻¹) :=
    smooth_integrable_finite ((smooth_advectiveStress hu hf).div.smul _)
  have hj : Integrable (jetMass (d/L) 1 (fun j => partialsSlice j u)) (boxVolume L⁻¹) :=
    (continuous_jetMass hu _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_jetMass_one hL hd.le hu,physicalL1_boxVolume hL,
    ← integral_const_mul d,← integral_mul_const]
  refine integral_mono (hi.norm.const_mul d) (hj.mul_const C) (fun x => ?_)
  rw [physicalDiv_advectiveStress hu hf hu₀ hf₀,Pi.add_apply,jetMass_physical _ hd.le]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    (norm_advection L u f x) (norm_advection L f u x))) hd.le).trans ?_
  have hv := (le_add_of_nonneg_right (mul_nonneg hd.le (norm_nonneg _))).trans (hb x)
  have hg := (le_add_of_nonneg_left (norm_nonneg _)).trans (hb x)
  rw [mul_add,add_mul,mul_left_comm d,mul_comm (d * _),mul_left_comm d ‖f x‖]
  exact add_le_add (mul_le_mul_of_nonneg_left hg (norm_nonneg _))
    (mul_le_mul hv (mul_le_mul_of_nonneg_left (norm_gradient_le_sum L u x) hd.le)
      (by positivity) hC)

def fineValue := 4/3 * kernelMoment (greenProfile bandProfile) 0
def fineSlope := ∑ i : Axis, 2 * kernelMoment (derivsProfile [i] (greenProfile bandProfile)) 0
def fineRate (B : ℝ) :=
  fineValue * B ^ (1 - 2 * Scale.α) + fineSlope * B ^ (-Scale.α)

theorem fineValue_nonneg : 0 ≤ fineValue :=
  mul_nonneg (by norm_num) (kernelMoment_nonneg _ _)
theorem fineSlope_nonneg : 0 ≤ fineSlope :=
  Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_two (kernelMoment_nonneg _ _)
theorem fineRate_nonneg (hB : 0 < B) : 0 ≤ fineRate B := by
  have h₀ := fineValue_nonneg
  have h₁ := fineSlope_nonneg
  unfold fineRate
  positivity

theorem fineRate_le (hB : 1 ≤ B) :
    fineRate B ≤ fineConstant * B ^ (1 - 2 * Scale.α) := by
  change _ ≤ (fineValue + fineSlope) * _
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hB (by linarith [Scale.α_le_two_thirds])) fineSlope_nonneg)

theorem fine_directionalMass (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hu : SmoothSlice u)
    (hz : (∫ x,u x ∂dx) = 0) (hΔ : L * (∫ x, ‖laplacianSlice u x‖ ∂dx) ≤ √B) :
    directionalMass L (fineVelocity L r u) ≤ fineSlope * √B * r := by
  rw [directionalMass,fineSlope,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [← physicalPartial_singleton]
    exact fine_gradient_L1 hL hr hu hz hΔ j

theorem fineValue_scale (hB : 0 < B) (hd : 0 < d) (P : ℝ) :
    fineValue * √B * (coarseRadius B d) ^ 2 * (P * Scale.τ B * (d ^ 3)⁻¹) =
    fineValue * P * B ^ (1 - 2 * Scale.α) * d⁻¹ := by
  have h : B ^ (1 - 2 * Scale.α) = (B ^ (1 - Scale.α)) ^ 2 / B := by
    rw [← Real.rpow_mul_natCast hB.le, show 1 - 2 * Scale.α = (1 - Scale.α) * (2 : ℕ) - 1 by
      push_cast; ring, Real.rpow_sub hB, Real.rpow_one]
  rw [h, coarseRadius, Scale.τ]
  have hs := Real.sqrt_pos.mpr hB
  field_simp

theorem fineSlope_scale (hB : 0 < B) (hd : 0 < d) (P : ℝ) :
    d * (fineSlope * √B * coarseRadius B d) * (P * Scale.τ B * (d ^ 3)⁻¹) =
    fineSlope * P * B ^ (-Scale.α) * d⁻¹ := by
  have h : B ^ (-Scale.α) = B ^ (1 - Scale.α) / B := by
    rw [show -Scale.α = (1 - Scale.α) - 1 by ring, Real.rpow_sub hB, Real.rpow_one]
  rw [h, coarseRadius, Scale.τ]
  have hs := Real.sqrt_pos.mpr hB
  field_simp

theorem VelocityBounds.fine_prod (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hd : 0 < d) (hB : 1 ≤ B) (hP : 0 ≤ P) (hu : SmoothSlice u)
    (hz : (∫ x,u x ∂dx) = 0) (hdiv : divergenceX u = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice u x‖ ∂dx) ≤ √B) :
    let g := fineVelocity L (coarseRadius B d) u
    let S := advectiveStress g f
    |∫ x, ⟪g x, f x⟫ ∂boxVolume L⁻¹| ≤ fineValue * P * B ^ (1 - 2 * Scale.α) * d⁻¹ ∧
    tensorMass (boxVolume L⁻¹) S ≤ 2 * (fineValue * P * B ^ (1 - 2 * Scale.α) * d⁻¹) ∧
    physicalL1 L (physicalDiv L S) ≤ P * fineRate B * (d^2)⁻¹ := by
  have hb := zero_lt_one.trans_le hB
  have hr := hd.trans_le (coarseRadius_ge hB hd)
  have hτ := Scale.τ_pos hb
  have hc : 0 ≤ P * Scale.τ B * (d^3)⁻¹ := by positivity
  have hf := smooth_fine hL (coarseRadius B d) hu
  have h₀ := fine_L1 hL hr hu hz hΔ
  have h₁ := fine_directionalMass hL hr hu hz hΔ
  have he := (mul_le_mul_of_nonneg_right h₀ hc).trans_eq (fineValue_scale hb hd P)
  have ht := h.value hL hd hb hP
  refine ⟨(inner_le_top hL hf ht).trans he,
    (advectiveStress_mass hL hf ht).trans (mul_le_mul_of_nonneg_left he zero_le_two),?_⟩
  have hV := advectiveStress_div hL hd hf h.smooth (divergenceX_fine hL hu hdiv _)
    h.solenoidal hc (h.top_point hL hd hb hP)
  apply le_of_mul_le_mul_left _ hd
  refine hV.trans ((mul_le_mul_of_nonneg_right
    (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ hd.le)) hc).trans_eq ?_)
  rw [add_mul,fineSlope_scale hb hd,fineRate]
  change fineValue * _ * _ * _ + _ = _
  rw [fineValue_scale hb hd]
  field_simp

theorem fine_value_public (hB : 0 < B) (hd : B ^ (-Scale.γ₂) ≤ d) (hP : 0 ≤ P) :
    fineValue * P * B ^ (1 - 2 * Scale.α) * d⁻¹ ≤ fineValue * P * B ^ (-Scale.stressDecay) := by
  have h := fineValue_nonneg
  refine (mul_le_mul_of_nonneg_left (inv_le_of_cutoff hB hd) (by positivity)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hB]
  rw [show (1 - 2 * Scale.α) + Scale.γ₂ = -Scale.stressDecay by unfold Scale.stressDecay; ring]

theorem fine_div_public (hB : 0 < B) (hd : B ^ (-Scale.γ₂) ≤ d) (hP : 0 ≤ P) :
    P * fineRate B * (d ^ 2)⁻¹ ≤
      P * (fineValue * B ^ (-Scale.forceDecay) + fineSlope * B ^ (-Scale.fineSlopeDecay)) := by
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have hh := fineRate_nonneg hB
  rw [← inv_pow]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_pos.mpr hd').le (inv_le_of_cutoff hB hd) 2) (by positivity)).trans_eq ?_
  rw [fineRate, mul_assoc P, add_mul, ← Real.rpow_mul_natCast hB.le, mul_assoc fineValue,
    mul_assoc fineSlope, ← Real.rpow_add hB, ← Real.rpow_add hB,
    show (1 - 2 * Scale.α) + Scale.γ₂ * ↑(2 : ℕ) = -Scale.forceDecay by
      unfold Scale.forceDecay; push_cast; ring,
    show -Scale.α + Scale.γ₂ * ↑(2 : ℕ) = -Scale.fineSlopeDecay by
      unfold Scale.fineSlopeDecay; push_cast; ring]

end CriticalNS.Damped
