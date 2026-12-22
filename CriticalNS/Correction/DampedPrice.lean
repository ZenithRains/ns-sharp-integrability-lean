module

public import CriticalNS.Correction.DampedTotal
public import CriticalNS.Correction.DampedStressPrice
import Mathlib.Tactic.Positivity

/-!
# 时间修正的逐时估计

单带的势和误差可由任意构造给出。速度与梯度的平方和沿波长作几何求和。
不对演化后的带作正交假设。配对估计只使用旧速度的 Laplace 质量。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {L ℓ B ρ P Q K t : ℝ} {v : Velocity} {V E : Bands L ℓ → Velocity}

def squareMass (B ℓ P Q : ℝ) := P * Q * (sqrtBandFactor 0)^2 * (1/(B*ℓ))

def squareForce (B ℓ P Q : ℝ) :=
  P * Q * sqrtBandFactor 0 * sqrtBandFactor 1 * (1/(B*ℓ^2))

def totalMassPrice (L ℓ B ρ P Q K : ℝ) :=
  squareMass B ℓ P Q + Fintype.card (Bands L ℓ) * bandStressPrice B ρ P Q K

def totalForcePrice (L ℓ B ρ P Q K : ℝ) :=
  squareForce B ℓ P Q + Fintype.card (Bands L ℓ) * bandForcePrice B ρ P Q K

def totalPairPrice (L ℓ B ρ P Q : ℝ) :=
  Fintype.card (Bands L ℓ) * bandPairPrice B ρ P Q

structure TotalBounds (L ℓ B ρ P Q K : ℝ) (u z : Slice) (R : TensorField) : Prop where
  smooth : SmoothSlice z
  mean : (∫ x, z x ∂dx) = 0
  solenoidal : divergenceX z = 0
  stress : StressPrice L R (totalMassPrice L ℓ B ρ P Q K) (totalForcePrice L ℓ B ρ P Q K)
  pair : |∫ x, ⟪u x,z x⟫ ∂boxVolume L⁻¹| ≤ totalPairPrice L ℓ B ρ P Q
  energy : physicalEnergy L z ≤ squareMass B ℓ P Q
  gradient : physicalEnergy L (spatialGradient L z) ≤
    P * Q * (sqrtBandFactor 1)^2 * (1/(B*ℓ^3))
  top : ∀ x, ‖z x‖ + ℓ * ‖spatialGradient L z x‖ ≤
    P * Scale.τ B * (inverseBandFactor 3 * (ℓ^3)⁻¹)
  slope : ∀ x, ‖spatialGradient L z x‖ ≤ P * Scale.τ B * (inverseBandFactor 4 * (ℓ^4)⁻¹)
  derivative : directionalMass L z + physicalL1 L (physicalLaplace L z) ≤
    Fintype.card (Bands L ℓ) * (Q * √B)

theorem totalVelocity_pair (hL : 0 < L) (hB : 1 ≤ B) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hρ : 0 < ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : SmoothSlice (v t)) (hm : (∫ x, v t x ∂dx) = 0) (hdiv : divergenceX (v t) = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B)
    (hV : ∀ w : Bands L ℓ, PotentialBounds L (wavelength L w) B P Q (V w t)) :
    |∫ x, ⟪v t x,totalVelocity L V t x⟫ ∂boxVolume L⁻¹| ≤ totalPairPrice L ℓ B ρ P Q := by
  have hℓ' := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hB) _).trans_le hℓ
  have hi (w) : Integrable (fun x => ⟪v t x,physicalCurl L (V w t) x⟫) (boxVolume L⁻¹) :=
    integrable_inner_continuous hu.continuous
      (smooth_integrable_finite (smooth_physicalCurl (hV w).smooth L))
  simp only [totalVelocity,Finset.sum_apply,inner_sum]
  rw [integral_finsetSum _ (fun w _ => hi w)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum fun w _ =>
    (hV w).energy_pair hL hB (hℓ.trans ((mem_retained hℓ').mp w.property)) hρ hP hQ
      hu hm hdiv hΔ).trans_eq (by simp [totalPairPrice])

def radii (L ℓ B : ℝ) (w : Bands L ℓ) := coarseRadius B (wavelength L w)

structure BandPrices (L ℓ B P Q K : ℝ) (V E : Bands L ℓ → Velocity) (t : ℝ) : Prop where
  potential : ∀ w : Bands L ℓ, PotentialBounds L (wavelength L w) B P Q (V w t)
  smooth : ∀ w, SmoothSlice (E w t)
  error : ∀ w : Bands L ℓ,
    let d := wavelength L w
    sliceNorm L d 1 1 (E w t) ≤ ENNReal.ofReal (K * B ^ (-Scale.commutatorDecay)) ∧
    ENNReal.ofReal d⁻¹ * sliceNorm L d 1 1 (E w t) ≤ ENNReal.ofReal (K * B ^ (-Scale.commutatorForceDecay))

theorem BandPrices.velocity (h : BandPrices L ℓ B P Q K V E t) (hL : 0 < L)
    (w : Bands L ℓ) :
    VelocityBounds L (wavelength L w) B P Q (physicalCurl L (V w t)) :=
  (h.potential w).curl (wavelength_pos hL w)

theorem BandPrices.total (h : BandPrices L ℓ B P Q K V E t)
    (hL : 0 < L) (hB : 1 ≤ B) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hρ : 0 < ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hu : SmoothSlice (v t)) (hm : (∫ x, v t x ∂dx) = 0) (hdiv : divergenceX (v t) = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B) :
    TotalBounds L ℓ B ρ P Q K (v t) (totalVelocity L V t)
      (totalStress L (radii L ℓ B) v V E t) := by
  have hb := zero_lt_one.trans_le hB
  have hℓ' := (Real.rpow_pos_of_pos hb _).trans_le hℓ
  have hv := h.velocity hL
  have hs (w) := (h.potential w).smooth
  have ht := smooth_totalVelocity L hs
  obtain ⟨he,hg⟩ := VelocityBounds.sum_energy hL hℓ' hb hP hQ hv
  refine ⟨ht,totalVelocity_mean L hs,totalVelocity_solenoidal L hs,?_,
    totalVelocity_pair hL hB hℓ hρ hP hQ hu hm hdiv hΔ h.potential,he,hg,
    VelocityBounds.sum_top hL hℓ' hb hP hv,VelocityBounds.sum_gradient hL hℓ' hb hP hv,
    VelocityBounds.derivatives_mass hL hQ hv⟩
  have hq := VelocityBounds.quadratic hL hℓ' hb hP hQ hv
  have hR (w : Bands L ℓ) := (h.potential w).stress hL hB
    (hℓ.trans ((mem_retained hℓ').mp w.property)) hρ hP hQ hK hu hm hdiv hΔ
    (h.smooth w) (h.error w).1 (h.error w).2
  exact StressPrice.add hL ⟨smooth_outerTensor ht ht,hq.1,hq.2⟩ (StressPrice.sum hL hR)

def totalErrorPrice (L ℓ B ρ P Q K : ℝ) :=
  totalForcePrice L ℓ B ρ P Q K + totalMassPrice L ℓ B ρ P Q K +
    totalPairPrice L ℓ B ρ P Q + squareMass B ℓ P Q

variable {u f : Slice} {R : TensorField}

theorem TotalBounds.zerr (h : TotalBounds L ℓ B ρ P Q K u f R) (hL : 0 < L) :
    let F := stressResidual L h.stress.smooth
    forceNorm F + stressNorm L F + ENNReal.ofReal |∫ x, ⟪u x,f x⟫ ∂boxVolume L⁻¹| +
      ENNReal.ofReal (physicalEnergy L f) ≤ ENNReal.ofReal (totalErrorPrice L ℓ B ρ P Q K) := by
  have h₁ := h.stress.project hL
  have ha := (tensorMass_nonneg _ _).trans h.stress.mass
  have hb := (physicalL1_nonneg hL _).trans h.stress.div
  have hc := (abs_nonneg _).trans h.pair
  have hd := (physicalEnergy_nonneg _ _).trans h.energy
  rw [totalErrorPrice,ENNReal.ofReal_add (add_nonneg (add_nonneg hb ha) hc) hd,
    ENNReal.ofReal_add (add_nonneg hb ha) hc,ENNReal.ofReal_add hb ha]
  exact add_le_add (add_le_add (add_le_add h₁.2 h₁.1) (ENNReal.ofReal_le_ofReal h.pair))
    (ENNReal.ofReal_le_ofReal h.energy)

theorem TotalBounds.zder (h : TotalBounds L ℓ B ρ P Q K u f R)
    (hL : 0 < L) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hB : 0 < B) (hP : 0 ≤ P) :
    (∀ x y, ‖f x‖ + ‖spatialGradient L f y‖ ≤
      (8/7+16/15) * P * Scale.τ B * (ℓ^4)⁻¹) ∧
    (∫ x, ‖spatialGradient L f x‖ ∂boxVolume L⁻¹) + physicalL1 L (physicalLaplace L f) ≤
      Fintype.card (Bands L ℓ) * (Q * √B) := by
  refine ⟨?_,(add_le_add (integral_gradient_le L hL h.smooth) le_rfl).trans h.derivative⟩
  intro x y
  have hτ := Scale.τ_pos hB
  have ha := (le_add_of_nonneg_right (mul_nonneg hℓ.le (norm_nonneg _))).trans (h.top x)
  have hi : (ℓ^3)⁻¹ ≤ (ℓ^4)⁻¹ :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one hℓ.le hℓ₁ (by decide : 3 ≤ 4))
      |>.trans_eq (one_div _) |>.trans' (one_div _).symm.le
  refine (add_le_add (ha.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hi (inverseBandFactor_pos (by decide : 0 < 3)).le)
    (by positivity))) (h.slope y)).trans_eq ?_
  norm_num [inverseBandFactor]
  ring

end CriticalNS.Damped
