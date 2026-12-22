module

public import CriticalNS.Correction.DampedPrice
import Mathlib.Tactic.Positivity

/-!
# 时间修正的方程与估计

F 已经是待抵消的源，G 是投影后各格理想脉冲的和。V、H、E 分别为
各带的势、时间导数代表和误差。时间导数与方程在闭区间上按积分理解。
逐时估计包含两个端点。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

variable {L ℓ B ρ P Q K a b : ℝ} {v : Velocity} {F G : ℝ → Residual} {n : ℕ}
  {V H E : Bands L (wavelength L n) → Velocity}

structure TimeCorrection (hL : 0 < L) (n : ℕ) (B ρ P Q K a b : ℝ)
    (v : Velocity) (F G : ℝ → Residual)
    (V H E : Bands L (wavelength L n) → Velocity) : Prop where
  evolution : ∀ w, BandEvolution L (√B)⁻¹ (radii L (wavelength L n) B w) a b v
    (V w) (H w) (E w) (velocitySource hL F G (wavelength L n) w)
  bands : ∀ t ∈ Icc a b, BandPrices L (wavelength L n) B P Q K V E t
  total : ∀ t ∈ Icc a b, TotalBounds L (wavelength L n) B ρ P Q K (v t) (totalVelocity L V t)
    (totalStress L (radii L (wavelength L n) B) v V E t)
  primitive : ∀ l x, TimePrimitive (fun t => partialsSlice l (totalVelocity L V t) x)
    (fun t => partialsSlice l (totalVelocity L H t) x) a b
  equation :
    let R := totalStress L (radii L (wavelength L n) B) v V E
    let hℓ := div_pos (wavelength_pos hL n) hL
    ∀ᵐ t ∂volume.restrict (Icc a b),
      ∃ hR : SmoothTensor (R t), ∀ φ : SpatialTest,
        boxPair L φ (rawMomentum L (√B)⁻¹ (v t) (totalVelocity L V t) (totalVelocity L H t)) =
          -lowResidual hℓ (F t) φ - lowResidual hℓ (G t) φ + stressResidual L hR φ

theorem TimeCorrection.of_prices (hv : TransportOn v a b) (hL : 0 < L) (hB : 1 ≤ B)
    (hℓ : B ^ (-Scale.γ₂) ≤ wavelength L n) (hρ : 0 < ρ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hm : ∀ t ∈ Icc a b, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t ∈ Icc a b, L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B)
    (hF : ∀ᵐ t, forceNorm (F t) ≠ ∞) (hG : ∀ᵐ t, forceNorm (G t) ≠ ∞)
    (he : ∀ w, BandEvolution L (√B)⁻¹ (radii L (wavelength L n) B w) a b v
      (V w) (H w) (E w) (velocitySource hL F G (wavelength L n) w))
    (h : ∀ t ∈ Icc a b, BandPrices L (wavelength L n) B P Q K V E t) :
    TimeCorrection hL n B ρ P Q K a b v F G V H E := by
  obtain ⟨_,hp,hq⟩ := BandEvolution.projected hL hv.smooth hF hG he
  exact ⟨he,h,fun t ht => (h t ht).total hL hB hℓ hρ hP hQ hK
    (hv.smooth t ht) (hm t ht) (hv.div t ht) (hΔ t ht),hp,hq⟩

theorem TimeCorrection.zall {hL : 0 < L}
    (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    (w : Bands L (wavelength L n)) {t : ℝ} (ht : t ∈ Icc a b) :
    let d := wavelength L w
    PotentialBounds L d B P Q (V w t) ∧ VelocityBounds L d B P Q (physicalCurl L (V w t)) :=
  ⟨(h.bands t ht).potential w,(h.bands t ht).velocity hL w⟩

variable {hL : 0 < L}

def TimeCorrection.residual (h : TimeCorrection hL n B ρ P Q K a b v F G V H E) (t : ℝ) :
    Residual :=
  if ht : t ∈ Icc a b then stressResidual L (h.total t ht).stress.smooth else 0

theorem TimeCorrection.residual_eq (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    {t : ℝ} (ht : t ∈ Icc a b) :
    h.residual t = stressResidual L (h.total t ht).stress.smooth := dite_eq_left ht

theorem TimeCorrection.zeq (h : TimeCorrection hL n B ρ P Q K a b v F G V H E) :
    let hℓ := div_pos (wavelength_pos hL n) hL
    let z := totalVelocity L V
    let X := totalVelocity L H
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ φ : SpatialTest,
      boxPair L φ (rawMomentum L (√B)⁻¹ (v t) (z t) (X t)) =
        -lowResidual hℓ (F t) φ - lowResidual hℓ (G t) φ + h.residual t φ := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,h.equation] with t ht he
  obtain ⟨_,he⟩ := he
  rw [h.residual_eq ht]
  exact he

theorem TimeCorrection.zerr (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    {t : ℝ} (ht : t ∈ Icc a b) :
    let z := totalVelocity L V
    forceNorm (h.residual t) + stressNorm L (h.residual t) +
      ENNReal.ofReal |∫ x, ⟪v t x,z t x⟫ ∂boxVolume L⁻¹| + ENNReal.ofReal (physicalEnergy L (z t)) ≤
      ENNReal.ofReal (totalErrorPrice L (wavelength L n) B ρ P Q K) := by
  rw [h.residual_eq ht]
  exact (h.total t ht).zerr hL

theorem TimeCorrection.zder (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    (hℓ : wavelength L n ≤ 1) (hB : 0 < B) (hP : 0 ≤ P) {t : ℝ} (ht : t ∈ Icc a b) :
    let z := totalVelocity L V t
    (∀ x y, ‖z x‖ + ‖spatialGradient L z y‖ ≤
      (8/7+16/15) * P * Scale.τ B * ((wavelength L n)^4)⁻¹) ∧
    (∫ x, ‖spatialGradient L z x‖ ∂boxVolume L⁻¹) + physicalL1 L (physicalLaplace L z) ≤
      (n+1 : ℝ) * (Q * √B) := by
  have he := (h.total t ht).zder hL (wavelength_pos hL n) hℓ hB hP
  rwa [bands_card hL,Nat.cast_add,Nat.cast_one] at he

end CriticalNS.Damped
