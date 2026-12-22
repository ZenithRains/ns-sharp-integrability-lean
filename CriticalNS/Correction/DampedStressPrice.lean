module

public import CriticalNS.Correction.DampedFineProd
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 压力投影前后的两种应力代价

质量与物理散度的质量分别估计。第一种控制应力范数，第二种控制力范数。
反对称项只在第一种中损失 √2。补漂移的两项幂次分别保留。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {L B d z P Q K A C : ℝ} {f e u : Slice} {R S : TensorField}

structure StressPrice (L : ℝ) (R : TensorField) (A C : ℝ) : Prop where
  smooth : SmoothTensor R
  mass : tensorMass (boxVolume L⁻¹) R ≤ A
  div : physicalL1 L (physicalDiv L R) ≤ C

theorem StressPrice.add {A' C' : ℝ} (hL : 0 < L) (h : StressPrice L R A C)
    (g : StressPrice L S A' C') : StressPrice L (R+S) (A+A') (C+C') := by
  refine ⟨smoothTensor_add h.smooth g.smooth,?_,?_⟩
  · refine le_trans ?_ (add_le_add h.mass g.mass)
    exact integral_norm_add_le (continuous_tensorValue h.smooth) (continuous_tensorValue g.smooth) _
  refine le_trans ?_ (add_le_add h.div g.div)
  simp only [physicalDiv_add h.smooth g.smooth,physicalL1_boxVolume hL,Pi.add_apply]
  exact integral_norm_add_le (h.smooth.div.smul _).continuous (g.smooth.div.smul _).continuous _

theorem StressPrice.sum {ι : Type} [Fintype ι] {V : ι → TensorField}
    (hL : 0 < L) (h : ∀ i, StressPrice L (V i) A C) :
    StressPrice L (∑ i, V i) (Fintype.card ι * A) (Fintype.card ι * C) := by
  have hs (i) := (h i).smooth
  refine ⟨smoothTensor_sum hs,(tensorMass_sum_le L hs).trans
    ((Finset.sum_le_sum fun i _ => (h i).mass).trans_eq (by simp)),?_⟩
  rw [physicalDiv_sum hs]
  exact (Fourier.physicalL1_sum_le hL (fun i => ((hs i).div.smul L⁻¹).integrable)).trans
    ((Finset.sum_le_sum fun i _ => (h i).div).trans_eq (by simp))

theorem StressPrice.project (hL : 0 < L) (h : StressPrice L R A C) :
    stressNorm L (stressResidual L h.smooth) ≤ ENNReal.ofReal A ∧
    forceNorm (stressResidual L h.smooth) ≤ ENNReal.ofReal C := by
  refine ⟨(stressResidual_stressNorm hL h.smooth).trans (ENNReal.ofReal_le_ofReal h.mass),
    (stressResidual_forceNorm L h.smooth).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have he := h.div
  rwa [physicalL1_boxVolume hL] at he

theorem skewMatrix_price (hL : 0 < L) (hd : 0 < d) (he : SmoothSlice e)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hm : sliceNorm L d 1 1 e ≤ ENNReal.ofReal A)
    (hdv : ENNReal.ofReal d⁻¹ * sliceNorm L d 1 1 e ≤ ENNReal.ofReal C) :
    StressPrice L (skewMatrix e) (√2 * A) C := by
  refine ⟨smooth_skewMatrix he,?_,?_⟩
  · simp only [tensorMass,skewMatrix_norm,integral_const_mul]
    rw [← physicalL1_boxVolume hL]
    exact mul_le_mul_of_nonneg_left (physicalL1_of_norm hL hd.le he hA hm) (Real.sqrt_nonneg _)
  rw [physicalDiv_skewMatrix he]
  exact physicalL1_of_norm hL hd.le (smooth_physicalCurl he L) hC
    ((sliceNorm_curl he hd L 0 le_rfl).trans hdv)

theorem curlStress_price (h : PotentialBounds L d B P Q f)
    (hL : 0 < L) (hB : 0 < B) (hd : B ^ (-Scale.γ₂) ≤ d)
    (hz : 0 < z) (hP : 0 ≤ P) (hQ : 0 ≤ Q) {r : ℝ} (hr : 0 < r)
    (hu : SmoothSlice u) (hdiv : divergenceX u = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice u x‖ ∂dx) ≤ √B) :
    StressPrice L (curlStress L (coarseVelocity L r u) f)
      (2 * curlPrice z P Q * B ^ (-Scale.commutatorDecay))
      (2 * curlPrice z P Q * B ^ (-Scale.commutatorForceDecay)) := by
  have h₀ := (Real.rpow_pos_of_pos hB _).trans_le hd
  have hc := curlPrice_nonneg hz.le hP hQ
  have he := h.curl_stress (v := fun _ => u) (t := 0) hL hr hB h₀ hz hP hQ hu hdiv hΔ
  obtain ⟨ha, hb⟩ := balanced_public hB hd
  refine ⟨smooth_curlStress (smooth_coarse hL r u) h.smooth _, ?_, ?_⟩
  · exact ((le_add_of_nonneg_right (mul_nonneg h₀.le (physicalL1_nonneg hL _))).trans he).trans
      (mul_le_mul_of_nonneg_left ha (by positivity))
  have hg := (le_add_of_nonneg_left (tensorMass_nonneg _ _)).trans he
  have hv := mul_le_mul_of_nonneg_left hg (inv_pos.mpr h₀).le
  rw [inv_mul_cancel_left₀ h₀.ne', mul_left_comm] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left hb (by positivity))

def fineMassPrice (B P : ℝ) := fineValue * P * B ^ (-Scale.stressDecay)

def fineDivPrice (B P : ℝ) :=
  P * (fineValue * B ^ (-Scale.forceDecay) + fineSlope * B ^ (-Scale.fineSlopeDecay))

theorem VelocityBounds.fine_price (h : VelocityBounds L d B P Q f)
    (hL : 0 < L) (hB : 1 ≤ B) (hd : B ^ (-Scale.γ₂) ≤ d) (hP : 0 ≤ P)
    (hu : SmoothSlice u) (hm : (∫ x, u x ∂dx) = 0) (hdiv : divergenceX u = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice u x‖ ∂dx) ≤ √B) :
    let g := fineVelocity L (coarseRadius B d) u
    |∫ x, ⟪g x, f x⟫ ∂boxVolume L⁻¹| ≤ fineMassPrice B P ∧
    StressPrice L (advectiveStress g f) (2 * fineMassPrice B P) (fineDivPrice B P) := by
  have hb := zero_lt_one.trans_le hB
  have h₀ := (Real.rpow_pos_of_pos hb _).trans_le hd
  obtain ⟨ha, hc, hf⟩ := h.fine_prod hL h₀ hB hP hu hm hdiv hΔ
  have he := fine_value_public hb hd hP
  exact ⟨ha.trans he, smooth_advectiveStress (smooth_fine hL _ hu) h.smooth,
    hc.trans (mul_le_mul_of_nonneg_left he zero_le_two), hf.trans (fine_div_public hb hd hP)⟩


def bandStressPrice (B z P Q K : ℝ) :=
  (√2 * K + 2 * curlPrice z P Q) * B ^ (-Scale.commutatorDecay) + 2 * fineMassPrice B P

def bandForcePrice (B z P Q K : ℝ) :=
  (K + 2 * curlPrice z P Q) * B ^ (-Scale.commutatorForceDecay) + fineDivPrice B P

def bandPairPrice (B z P Q : ℝ) :=
  √2 * curlPrice z P Q * B ^ (-Scale.commutatorDecay) + fineMassPrice B P

theorem PotentialBounds.stress (h : PotentialBounds L d B P Q f)
    (hL : 0 < L) (hB : 1 ≤ B) (hd : B ^ (-Scale.γ₂) ≤ d)
    (hz : 0 < z) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hu : SmoothSlice u) (hm : (∫ x, u x ∂dx) = 0) (hdiv : divergenceX u = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice u x‖ ∂dx) ≤ √B)
    (he : SmoothSlice e)
    (he₀ : sliceNorm L d 1 1 e ≤ ENNReal.ofReal (K * B ^ (-Scale.commutatorDecay)))
    (he₁ : ENNReal.ofReal d⁻¹ * sliceNorm L d 1 1 e ≤ ENNReal.ofReal (K * B ^ (-Scale.commutatorForceDecay))) :
    StressPrice L (correctionStress L (coarseRadius B d) u f e)
      (bandStressPrice B z P Q K) (bandForcePrice B z P Q K) := by
  have hb := zero_lt_one.trans_le hB
  have h₀ := (Real.rpow_pos_of_pos hb _).trans_le hd
  have h₁ := skewMatrix_price hL h₀ he (by positivity) (by positivity) he₀ he₁
  have h₂ := curlStress_price h hL hb hd hz hP hQ (h₀.trans_le (coarseRadius_ge hB h₀))
    hu hdiv hΔ
  have h₃ := ((h.curl h₀).fine_price hL hB hd hP hu hm hdiv hΔ).2
  rw [bandStressPrice,bandForcePrice,add_mul,add_mul, mul_assoc (√2) K]
  exact StressPrice.add hL (StressPrice.add hL h₁ h₂) h₃

theorem PotentialBounds.energy_pair (h : PotentialBounds L d B P Q f)
    (hL : 0 < L) (hB : 1 ≤ B) (hd : B ^ (-Scale.γ₂) ≤ d)
    (hz : 0 < z) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : SmoothSlice u) (hm : (∫ x, u x ∂dx) = 0) (hdiv : divergenceX u = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice u x‖ ∂dx) ≤ √B) :
    |∫ x, ⟪u x,physicalCurl L f x⟫ ∂boxVolume L⁻¹| ≤ bandPairPrice B z P Q := by
  let r := coarseRadius B d
  let c := coarseVelocity L r u
  let g := fineVelocity L r u
  have hb := zero_lt_one.trans_le hB
  have h₀ := (Real.rpow_pos_of_pos hb _).trans_le hd
  have h₁ := h.curl_pair (v := fun _ => u) (t := 0) hL
    (h₀.trans_le (coarseRadius_ge hB h₀)) hb h₀ hz hP hQ hu hΔ
  have h₂ := ((h.curl h₀).fine_price hL hB hd hP hu hm hdiv hΔ).1
  have h₃ := curlPrice_nonneg hz.le hP hQ
  have hi : Integrable (physicalCurl L f) (boxVolume L⁻¹) :=
    smooth_integrable_finite (smooth_physicalCurl h.smooth L)
  have he : u = c + g := (add_sub_cancel _ _).symm
  rw [he]
  simp only [Pi.add_apply,inner_add_left]
  rw [integral_add (integrable_inner_continuous (smooth_coarse hL r u).continuous hi)
    (integrable_inner_continuous (smooth_fine hL r hu).continuous hi)]
  exact (abs_add_le _ _).trans (add_le_add (h₁.trans
    (mul_le_mul_of_nonneg_left (balanced_public hb hd).1 (by positivity))) h₂)

end CriticalNS.Damped
