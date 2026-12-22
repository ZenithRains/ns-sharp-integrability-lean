module

public import CriticalNS.Iteration.DampedDefectMargin
public import CriticalNS.Iteration.AdvectionFactors
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 局域化误差的多项式损失

每次截断并投影对峰值和总质量的多项式次数各增加十。
门函数作用在测试上时，力增加二次，应力增加四次。
原平方、逐带余项、新平方三者分别记录。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Damped CriticalNS.Fourier Radial
open scoped Real

variable {N n i j r : ℕ} {D ℓ b ρ P Q J A X Y C : ℝ}

theorem square_polynomial {x : ℝ} (hb : 0 < b) (hℓ : b^(-γ₂) ≤ ℓ)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hc : P*Q ≤ C * x^j) :
    squareForce b ℓ P Q ≤ C * sqrtBandFactor 0 * sqrtBandFactor 1 * x ^ j * b ^ (-squareForceDecay) ∧
    squareMass b ℓ P Q ≤ C * (sqrtBandFactor 0) ^ 2 * x ^ j * b ^ (-squareMassDecay) := by
  have hf := sqrtBandFactor_pos 0
  have hs := sqrtBandFactor_pos 1
  constructor
  · refine (squareForce_margin hb hℓ hp hq).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc hf.le) hs.le) (by positivity)).trans_eq (by ring)
  refine (squareMass_margin hb hℓ hp hq).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
    (by positivity)).trans_eq (by ring)

theorem gated_polynomial {F S B₀ B₁ θ η₀ : ℝ} (hN : 2 ≤ N)
    (hf : 0 ≤ F) (hs : 0 ≤ S)
    (hF : F ≤ B₀ * m N n ^ j * b^θ) (hS : S ≤ B₁ * m N n ^ j * b^η₀) :
    layerForceCost n 13 17 * F ≤ activeForceBase * B₀ * m N n ^ (j+2) * b^θ ∧
    layerStressCost n 13 17 * S ≤ activeStressBase * B₁ * m N n ^ (j+4) * b^η₀ := by
  have h₀ := activeForceBase_nonneg
  have h₁ := activeStressBase_nonneg
  constructor
  · refine (mul_le_mul (activeForce_scale hN n) hF hf (by positivity)).trans_eq ?_
    rw [pow_add]
    ring
  refine (mul_le_mul (activeStress_scale hN n) hS hs (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

theorem gated_square_polynomial (hN : 2 ≤ N)
    (hb : 0 < b) (hℓ : b^(-γ₂) ≤ ℓ) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hc : P*Q ≤ C * m N n ^ j) :
    layerForceCost n 13 17 * squareForce b ℓ P Q ≤
      activeForceBase * (C * sqrtBandFactor 0 * sqrtBandFactor 1) * m N n ^ (j + 2) * b ^ (-squareForceDecay) ∧
    layerStressCost n 13 17 * squareMass b ℓ P Q ≤
      activeStressBase * (C * (sqrtBandFactor 0) ^ 2) * m N n ^ (j + 4) * b ^ (-squareMassDecay) := by
  obtain ⟨hf,hs⟩ := squarePrices_nonneg hb ((Real.rpow_pos_of_pos hb _).trans_le hℓ) hp hq
  obtain ⟨hF,hS⟩ := square_polynomial hb hℓ hp hq hc
  exact gated_polynomial hN hf hs hF hS

theorem gated_band_polynomial (hN : 2 ≤ N)
    (hb : 1 ≤ b) (hρ : 0 ≤ ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J)
    (hc : Fintype.card (Bands D ℓ) * publicBandConstant ρ P Q J ≤ C * m N n ^ j) :
    let I := (Fintype.card (Bands D ℓ) : ℝ)
    layerForceCost n 13 17 * (I * bandForcePrice b ρ P Q J) ≤
      activeForceBase * C * m N n ^ (j + 2) * b ^ (-forceDecay) ∧
    layerStressCost n 13 17 * (I * bandStressPrice b ρ P Q J) ≤
      activeStressBase * C * m N n ^ (j + 4) * b ^ (-stressDecay) := by
  intro I
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨hf,hs,_⟩ := bandPrices_nonneg hb' hρ hp hq hj
  have hI : 0 ≤ I := Nat.cast_nonneg _
  apply gated_polynomial hN (mul_nonneg hI hf) (mul_nonneg hI hs)
  · refine (mul_le_mul_of_nonneg_left (bandForce_margin hb hρ hp hq hj) hI).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  refine (mul_le_mul_of_nonneg_left (bandStress_margin hb hρ hp hq hj) hI).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem gated_total_polynomial (hN : 2 ≤ N)
    (hb : 1 ≤ b) (hℓ : b^(-γ₂) ≤ ℓ) (hρ : 0 ≤ ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J)
    (ha : P*Q ≤ A * m N n ^ i)
    (hc : Fintype.card (Bands D ℓ) * publicBandConstant ρ P Q J ≤ C * m N n ^ j) :
    layerForceCost n 13 17 * totalForcePrice D ℓ b ρ P Q J ≤
      activeForceBase * (A * sqrtBandFactor 0 * sqrtBandFactor 1) * m N n ^ (i + 2) * b ^ (-squareForceDecay) +
      activeForceBase * C * m N n ^ (j + 2) * b ^ (-forceDecay) ∧
    layerStressCost n 13 17 * totalMassPrice D ℓ b ρ P Q J ≤
      activeStressBase * (A * (sqrtBandFactor 0) ^ 2) * m N n ^ (i + 4) * b ^ (-squareMassDecay) +
      activeStressBase * C * m N n ^ (j + 4) * b ^ (-stressDecay) := by
  obtain ⟨hf,hs⟩ := gated_square_polynomial hN (zero_lt_one.trans_le hb) hℓ hp hq ha
  obtain ⟨hF,hS⟩ := gated_band_polynomial hN hb hρ hp hq hj hc
  simp only [totalForcePrice,totalMassPrice,mul_add]
  exact ⟨add_le_add hf hF,add_le_add hs hS⟩

def projectedProduct (A X Y : ℝ) :=
  (loczPeakBase * A * 20^3 * X) * (loczMassBase * A * 20^3 * Y)

theorem projectedProduct_nonneg (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ projectedProduct A X Y := by
  have ht := loczPeakBase_nonneg
  have hm := loczMassBase_nonneg
  unfold projectedProduct
  positivity

theorem projected_product_polynomial (hN : 2 ≤ N) (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (hA : 0 ≤ A) (hdepth : lerayDepth D ℓ ≤ A * m N n ^ 4)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hX : 0 ≤ X)
    (hP : P ≤ X * m N n ^ i) (hQ : max Q (π*4/3*P) ≤ Y * m N n ^ j) :
    loczPeakCost D ℓ P (layerCutCost n 13 17) * loczMassCost D ℓ P Q (layerCutCost n 13 17) ≤
      projectedProduct A X Y * m N n ^ (i+j+20) := by
  have h₀ := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have ht := loczPeakBase_nonneg
  have hm := loczMassBase_nonneg
  have hx := m_nonneg N n
  have hh := (loczPeakCost_scale hN hℓ hℓD hdepth hp).trans
    (mul_le_mul_of_nonneg_left hP (by positivity))
  have hi := (loczMassCost_scale hN hℓ hℓD hdepth P hq).trans
    (mul_le_mul_of_nonneg_left hQ (by positivity))
  refine (mul_le_mul hh hi (loczMassCost_nonneg D ℓ P hq h₀) (by positivity)).trans_eq ?_
  rw [projectedProduct,pow_add,pow_add]
  ring

theorem projected_square_polynomial (hN : 2 ≤ N) (hb : 0 < b)
    (hℓ : b^(-γ₂) ≤ ℓ) (hℓD : ℓ ≤ D)
    (hA : 0 ≤ A) (hdepth : lerayDepth D ℓ ≤ A * m N n ^ 4)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hX : 0 ≤ X)
    (hP : P ≤ X * m N n ^ i) (hQ : max Q (π*4/3*P) ≤ Y * m N n ^ j) :
    let p := loczPeakCost D ℓ P (layerCutCost n 13 17)
    let q := loczMassCost D ℓ P Q (layerCutCost n 13 17)
    let Z := projectedProduct A X Y
    squareForce b ℓ p q ≤ Z * sqrtBandFactor 0 * sqrtBandFactor 1 * m N n ^ (i + j + 20) * b ^ (-squareForceDecay) ∧
    squareMass b ℓ p q ≤ Z * (sqrtBandFactor 0) ^ 2 * m N n ^ (i + j + 20) * b ^ (-squareMassDecay) := by
  have h₀ := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hl := (Real.rpow_pos_of_pos hb _).trans_le hℓ
  exact square_polynomial hb hℓ (loczPeakCost_nonneg hl hℓD hp h₀)
    (loczMassCost_nonneg D ℓ P hq h₀)
    (projected_product_polynomial hN hl hℓD hA hdepth hp hq hX hP hQ)
theorem defect_polynomial (hN : 2 ≤ N) (hb : 1 ≤ b)
    (hℓ : b^(-γ₂) ≤ ℓ) (hℓD : ℓ ≤ D)
    (hA : 0 ≤ A) (hdepth : lerayDepth D ℓ ≤ A * m N n ^ 4)
    (hρ : 0 ≤ ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J) (hX : 0 ≤ X)
    (hP : P ≤ X * m N n ^ (j+44)) (hQ : Q ≤ Y * m N n ^ j)
    (hc : Fintype.card (Bands D ℓ) * publicBandConstant ρ P Q J ≤ C * m N n ^ (r+j+48)) :
    let Z := projectedProduct A X (max Y (π*4/3*X))
    defectForce D ℓ b ρ P Q J n ≤
      activeForceBase * C * m N n ^ (r + j + 50) * b ^ (-forceDecay) +
      Z * sqrtBandFactor 0 * sqrtBandFactor 1 * m N n ^ (2 * j + 108) * b ^ (-squareForceDecay) ∧
    defectStress D ℓ b ρ P Q J n ≤
      activeStressBase * C * m N n ^ (r + j + 52) * b ^ (-stressDecay) +
      Z * (sqrtBandFactor 0) ^ 2 * m N n ^ (2 * j + 108) * b ^ (-squareMassDecay) := by
  have hm := adv_m_ge_one hN n
  have hx := zero_le_one.trans hm
  obtain ⟨h₀,h₁⟩ := gated_band_polynomial hN hb hρ hp hq hj hc
  have hq' : max Q (π*4/3*P) ≤ max Y (π*4/3*X) * m N n ^ (j+44) := by
    have h₃ : 0 ≤ max Y (π*4/3*X) := le_max_of_le_right (by positivity)
    refine max_le (hQ.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hm
      (Nat.le_add_right _ _)) (by positivity) h₃)) ?_
    exact (mul_le_mul_of_nonneg_left hP (by positivity : (0:ℝ) ≤ π*4/3)).trans
      ((mul_assoc _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  obtain ⟨h₂,h₃⟩ := projected_square_polynomial hN (zero_lt_one.trans_le hb)
    hℓ hℓD hA hdepth hp hq hX hP hq'
  rw [show j+44+(j+44)+20 = 2*j+108 by omega] at h₂ h₃
  exact ⟨add_le_add h₀ h₂,add_le_add h₁ h₃⟩

end CriticalNS.Scale
