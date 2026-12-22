module

public import CriticalNS.Correction.DampedAppliedCorrection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# 时间修正的公开幂次及余量

质量、散度、配对和能量仍可分别使用精确估计。这里为迭代合并各项。
平方项先保留 −99/100 与 −49/50；最坏指数 −2/25 来自补漂移零阶项与修正梯度相乘。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

variable {L ℓ B ρ P Q K a b : ℝ}

theorem squareMass_margin (hB : 0 < B) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    squareMass B ℓ P Q ≤ P * Q * (sqrtBandFactor 0) ^ 2 * B ^ (-Scale.squareMassDecay) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [one_div, mul_inv, ← Real.rpow_neg_one B]
  exact (mul_le_mul_of_nonneg_left (inv_le_of_cutoff hB hℓ) (by positivity)).trans_eq (by
    rw [← Real.rpow_add hB,
      show -(1 : ℝ) + Scale.γ₂ = -Scale.squareMassDecay by unfold Scale.squareMassDecay; ring])

theorem squareForce_margin (hB : 0 < B) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    squareForce B ℓ P Q ≤ P * Q * sqrtBandFactor 0 * sqrtBandFactor 1 * B ^ (-Scale.squareForceDecay) := by
  have h₀ := sqrtBandFactor_pos 0
  have h₁ := sqrtBandFactor_pos 1
  have hℓ' := (Real.rpow_pos_of_pos hB _).trans_le hℓ
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [one_div, mul_inv, ← inv_pow, ← Real.rpow_neg_one B]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_pos.mpr hℓ').le (inv_le_of_cutoff hB hℓ) 2) (by positivity)).trans_eq
      (by
        rw [← Real.rpow_mul_natCast hB.le, ← Real.rpow_add hB,
          show -(1 : ℝ) + Scale.γ₂ * ↑(2 : ℕ) = -Scale.squareForceDecay by
            unfold Scale.squareForceDecay; push_cast; ring])

def publicBandConstant (ρ P Q K : ℝ) :=
  (1 + √2) * K + (4 + √2) * curlPrice ρ P Q + (4 * fineValue + fineSlope) * P

def publicErrorConstant (L ℓ ρ P Q K : ℝ) :=
  P * Q * (sqrtBandFactor 0 * sqrtBandFactor 1 + 2 * (sqrtBandFactor 0) ^ 2) +
    Fintype.card (Bands L ℓ) * publicBandConstant ρ P Q K

theorem bandPrice_public (hB : 1 ≤ B) (hρ : 0 ≤ ρ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K) :
    bandForcePrice B ρ P Q K + bandStressPrice B ρ P Q K + bandPairPrice B ρ P Q ≤
      publicBandConstant ρ P Q K * B ^ (-Scale.forceDecay) := by
  have hc := curlPrice_nonneg hρ hP hQ
  have hv := fineValue_nonneg
  have hs := fineSlope_nonneg
  have h₁ : B ^ (-Scale.commutatorForceDecay) ≤ B ^ (-Scale.forceDecay) :=
    Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg Scale.forceDecay_lt_commutatorForceDecay.le)
  have h₂ : B ^ (-Scale.commutatorDecay) ≤ B ^ (-Scale.forceDecay) :=
    Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg Scale.forceDecay_lt_commutatorDecay.le)
  have h₃ : B ^ (-Scale.fineSlopeDecay) ≤ B ^ (-Scale.forceDecay) :=
    Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg Scale.forceDecay_lt_fineSlopeDecay.le)
  have h₄ : B ^ (-Scale.stressDecay) ≤ B ^ (-Scale.forceDecay) :=
    Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg Scale.forceDecay_lt_stressDecay.le)
  have hf := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ fineValue * P)
  have hd := mul_le_mul_of_nonneg_left h₃ hs
  unfold bandForcePrice bandStressPrice bandPairPrice fineDivPrice fineMassPrice
  refine (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) hP))
    (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity))
      (mul_le_mul_of_nonneg_left hf zero_le_two)))
    (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity)) hf)).trans_eq ?_
  unfold publicBandConstant
  ring

theorem totalErrorPrice_public (hB : 1 ≤ B) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hρ : 0 ≤ ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K) (L : ℝ) :
    totalErrorPrice L ℓ B ρ P Q K ≤ publicErrorConstant L ℓ ρ P Q K * B ^ (-Scale.forceDecay) := by
  have hb := zero_lt_one.trans_le hB
  have h₀ := sqrtBandFactor_pos 0
  have h₁ := sqrtBandFactor_pos 1
  have hf := (squareForce_margin hb hℓ hP hQ).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB
      (neg_le_neg Scale.forceDecay_lt_squareForceDecay.le)) (by positivity))
  have hm := (squareMass_margin hb hℓ hP hQ).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB
      (neg_le_neg Scale.forceDecay_lt_squareMassDecay.le)) (by positivity))
  have hp := mul_le_mul_of_nonneg_left (bandPrice_public hB hρ hP hQ hK)
    (Nat.cast_nonneg (Fintype.card (Bands L ℓ)))
  refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add hf (add_le_add hm hm)) hp).trans_eq ?_)
  · unfold totalErrorPrice totalForcePrice totalMassPrice totalPairPrice
    ring
  unfold publicErrorConstant
  ring

theorem totalErrorPrice_margin {C e : ℝ} (hB : 1 ≤ B) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hρ : 0 ≤ ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hc : publicErrorConstant L ℓ ρ P Q K ≤ C * B ^ e) :
    totalErrorPrice L ℓ B ρ P Q K ≤ C * B ^ (e - Scale.forceDecay) := by
  have hb := zero_lt_one.trans_le hB
  refine (totalErrorPrice_public hB hℓ hρ hP hQ hK L).trans
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_)
  rw [mul_assoc, ← Real.rpow_add hb, sub_eq_add_neg]

theorem TimeCorrection.zerr_public
    {v : Velocity} {F G : ℝ → Residual} {n : ℕ} {hL : 0 < L}
    {V H E : Bands L (wavelength L n) → Velocity}
    (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    (hB : 1 ≤ B) (hℓ : B ^ (-Scale.γ₂) ≤ wavelength L n)
    (hρ : 0 ≤ ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    {C : ℝ} (hc : publicErrorConstant L (wavelength L n) ρ P Q K ≤ C * B ^ Scale.publicErrorDecay)
    {t : ℝ} (ht : t ∈ Icc a b) :
    let z := totalVelocity L V
    forceNorm (h.residual t) + stressNorm L (h.residual t) +
      ENNReal.ofReal |∫ x, ⟪v t x, z t x⟫ ∂boxVolume L⁻¹| + ENNReal.ofReal (physicalEnergy L (z t)) ≤
      ENNReal.ofReal (C * B ^ (-Scale.publicErrorDecay)) := by
  refine (h.zerr ht).trans (ENNReal.ofReal_le_ofReal ?_)
  have h₀ := totalErrorPrice_margin hB hℓ hρ hP hQ hK hc
  rwa [show Scale.publicErrorDecay - Scale.forceDecay = -Scale.publicErrorDecay by
    unfold Scale.publicErrorDecay; ring] at h₀

end CriticalNS.Damped
