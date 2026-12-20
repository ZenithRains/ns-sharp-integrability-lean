module

public import Hexagon.DampedSinglePressure
public import Hexagon.DampedCorrectedStep
public import Hexagon.DampedDefectMargin
public import Hexagon.SingleMisfit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# 全环面的修正方程

门函数乘在总速度上。二次项的系数差 g²−g 由原有预算中的平方项支付。
若旧残差与理想点力在 g ≠ 1 处静默，无需校正后的格源在该处消失。
-/

@[expose] public section
noncomputable section
namespace Hexagon

open Hexagon.Fourier Hexagon.Positive Damped Chart MeasureTheory Set Pulse
open scoped ENNReal Real RealInnerProductSpace

variable {D ν r g c A B P Q M S : ℝ} {F G T R : Residual} {v z X Z : Slice}

namespace Fourier

theorem stressResidual_eq_smul {U V : TensorField} (D : ℝ)
    (hu : SmoothTensor U) (hv : SmoothTensor V) (he : V = g • U) :
    stressResidual D hv = g • stressResidual D hu := by
  subst V
  exact stressResidual_smul D hu g

theorem gate_momentum (D ν g c : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hZ : SmoothSlice Z) (φ : SpatialTest) :
    boxPair D φ (rawMomentum D ν v (g • z) (g • Z + c • z)) =
      g * boxPair D φ (rawMomentum D ν v z Z) +
      (g^2-g) * stressResidual D (smooth_outerTensor hz hz) φ + c * sliceResidual D hz φ := by
  have hs := hz.smul g
  have h₀ : g • Z + c • z - ν • physicalLaplace D (g • z) =
      g • (Z - ν • physicalLaplace D z) + c • z := by
    have hl : physicalLaplace D (g • z) = g • physicalLaplace D z := by
      rw [physicalLaplace,laplacianSlice_smul hz,physicalLaplace,smul_comm]
    rw [hl,smul_sub,smul_comm g ν]
    abel
  have h₁ : advectiveStress v (g • z) = g • advectiveStress v z := by
    ext i j x
    simp only [advectiveStress,outerTensor,Pi.add_apply,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  have h₂ : outerTensor (g • z) (g • z) = g^2 • outerTensor z z := by
    ext i j x
    simp only [outerTensor,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [rawMomentum_box D ν hv hs ((hZ.smul _).add (hz.smul _)),rawMomentum_box D ν hv hz hZ,
    h₀,boxPair_add D φ ((hZ.sub ((smooth_physicalLaplace hz D).smul _)).smul _) (hz.smul _),
    boxPair_smul,boxPair_smul,stressResidual_eq_smul D (smooth_advectiveStress hv hz)
      (smooth_advectiveStress hv hs) h₁,stressResidual_eq_smul D (smooth_outerTensor hz hz)
      (smooth_outerTensor hs hs) h₂,LinearMap.smul_apply,LinearMap.smul_apply,sliceResidual_apply]
  simp only [smul_eq_mul]
  ring

theorem gate_square_cost (hg : g ∈ Icc (0:ℝ) 1) (hP : 0 ≤ P) (hA : P ≤ A) :
    |g| * A + |g^2-g| * P ≤ A := by
  have hh : g^2 ≤ g := by nlinarith [mul_le_mul_of_nonneg_left hg.2 hg.1]
  rw [abs_of_nonneg hg.1,abs_of_nonpos (sub_nonpos.mpr hh)]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hA (by linarith : 0 ≤ -(g^2-g)))).trans ?_
  nlinarith [mul_nonneg (sq_nonneg (g-1)) (hP.trans hA)]

theorem DualPrice.gate_square (h : DualPrice D T A B) (hs : DualPrice D R P Q)
    (hg : g ∈ Icc (0:ℝ) 1) (hP : P ≤ A) (hQ : Q ≤ B) :
    DualPrice D (g • T + (g^2-g) • R) A B :=
  ((h.smul g).add (hs.smul (g^2-g))).mono
    (gate_square_cost hg hs.force_nonneg hP) (gate_square_cost hg hs.stress_nonneg hQ)

theorem DualPrice.gate (h : DualPrice D T A B) (hg : g ∈ Icc (0:ℝ) 1) :
    DualPrice D (g • T) A B :=
  (h.smul g).mono (mul_le_of_le_one_left h.force_nonneg ((abs_of_nonneg hg.1).trans_le hg.2))
    (mul_le_of_le_one_left h.stress_nonneg ((abs_of_nonneg hg.1).trans_le hg.2))

theorem single_filtered_price (hD : 0 < D) (hr : 0 < r) (hM : 0 ≤ M)
    (hf : forceNorm F ≤ ENNReal.ofReal M) (hR : DualPrice D (R-F) P Q) :
    DualPrice D (R - lowResidual (div_pos hr hD) F)
      (P + (1+lowMass)*M) (Q + lowMoment*M*r) := by
  have hm := lowMass_pos
  have hp := lowMoment_pos
  have hh := (single_source_bound hr hD hf).2
  have he : R - lowResidual (div_pos hr hD) F = R-F + highResidual (div_pos hr hD) F := by
    rw [highResidual_eq]
    abel
  rw [he]
  exact hR.add ⟨hh.1,hh.2,by positivity,by positivity⟩

end Fourier

theorem Positive.StepEquation.gate (hr : 0 < r) (h : StepEquation D ν v X R)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hX : SmoothSlice X) (hZ : SmoothSlice Z)
    (hraw : ∀ φ : SpatialTest, boxPair D φ (rawMomentum D ν v z Z) =
      -lowResidual hr F φ - lowResidual hr G φ + T φ)
    (hq : g = 1 ∨ R = 0 ∧ G = 0) (c : ℝ) :
    let H := g • (R - lowResidual hr F) +
      (g • T + (g^2-g) • stressResidual D (smooth_outerTensor hz hz)) + c • sliceResidual D hz
    StepEquation D ν (v+g • z) (X+(g • Z + c • z)) (H - lowResidual hr G) := by
  intro H
  have hr' : R = g • R := by rcases hq with hq | ⟨hq,_⟩ <;> simp [hq]
  have hg' : lowResidual hr G = g • lowResidual hr G := by
    rcases hq with hq | ⟨_,hq⟩
    · simp [hq]
    rw [hq,show lowResidual hr 0 = 0 from rfl,smul_zero]
  have h' : StepEquation D ν (v+g • z) (X+(g • Z + c • z))
      (R + ((g • (-lowResidual hr F - lowResidual hr G + T)) +
        (g^2-g) • stressResidual D (smooth_outerTensor hz hz) + c • sliceResidual D hz)) := by
    refine h.add_raw hv (hz.smul _) hX ((hZ.smul _).add (hz.smul _)) fun φ => ?_
    rw [gate_momentum D ν g c hv hz hZ,hraw]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.neg_apply,
      smul_eq_mul]
  unfold H
  rw [show g • (R-lowResidual hr F) +
      (g • T + (g^2-g) • stressResidual D (smooth_outerTensor hz hz)) +
      c • sliceResidual D hz - lowResidual hr G =
      R + (g • (-lowResidual hr F - lowResidual hr G + T) +
        (g^2-g) • stressResidual D (smooth_outerTensor hz hz) + c • sliceResidual D hz) by
    rw [smul_sub,smul_add,smul_sub,smul_neg,← hr',← hg']
    abel]
  exact h'

namespace Damped.TimeCorrection

variable {ρ K a b t : ℝ} {hD : 0 < D} {n : ℕ} {u u' : Velocity} {F₀ F₁ G₀ : ℝ → Residual}
  {V H E : Bands D (wavelength D n) → Velocity}

theorem single_defect (h : TimeCorrection hD n B ρ P Q K a b u F₁ G₀ V H E)
    (hB : 0 < B) (hρ : 0 ≤ ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (ht : t ∈ Icc a b) (hg : g ∈ Icc (0:ℝ) 1) :
    let hz := (h.total t ht).smooth
    DualPrice D (g • h.residual t + (g^2-g) • stressResidual D (smooth_outerTensor hz hz))
      (totalForcePrice D (wavelength D n) B ρ P Q K)
      (totalMassPrice D (wavelength D n) B ρ P Q K) := by
  intro hz
  rw [h.residual_eq ht]
  have h₀ := h.total t ht
  have hp := DualPrice.of_stress hD h₀.stress
  have hs := DualPrice.square hD hB (wavelength_pos hD n) hP hQ hz h₀.solenoidal
    h₀.energy h₀.gradient
  obtain ⟨hf,hm,_⟩ := bandPrices_nonneg hB hρ hP hQ hK
  exact hp.gate_square hs hg (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))

variable {C : ℝ} {θ : ℝ → ℝ}

theorem single_step (h : TimeCorrection hD n B ρ P Q K a b u F₁ G₀ V H E)
    (hH : ∀ w, BoundedPartialsOn (H w) a b)
    (hB : 0 < B) (hρ : 0 ≤ ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hv : ∀ t ∈ Icc a b, SmoothSlice (u t))
    (hX : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (u' t))
    (he : ∀ᵐ t ∂volume.restrict (Icc a b), StepEquation D (√B)⁻¹ (u t) (u' t) (F₀ t))
    (hg : ∀ t ∈ Icc a b, θ t ∈ Icc (0:ℝ) 1)
    (hq : ∀ᵐ t ∂volume.restrict (Icc a b), θ t = 1 ∨ F₀ t = 0 ∧ G₀ t = 0)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), √(D^3) * |deriv θ t| ≤ C)
    (hf : ∀ᵐ t ∂volume.restrict (Icc a b),
      DualPrice D (F₀ t - lowResidual (div_pos (wavelength_pos hD n) hD) (F₁ t)) A S) :
    let z := totalVelocity D V
    let Z := totalVelocity D H
    let ℓ := wavelength D n
    let hh := div_pos (wavelength_pos hD n) hD
    ∀ᵐ t ∂volume.restrict (Icc a b),
      CorrectedStep D (√B)⁻¹ hh (u t) (θ t • z t) (u' t + (θ t • Z t + deriv θ t • z t))
        (G₀ t) (A + totalForcePrice D ℓ B ρ P Q K + C * √(squareMass B ℓ P Q))
        (S + totalMassPrice D ℓ B ρ P Q K + C * (√2 * (n+1:ℝ) * √(P*Q/B))) := by
  intro z Z ℓ hh
  filter_upwards [ae_restrict_mem measurableSet_Icc,(h.trace_total hH).slope,hX,he,hq,hd,hf,h.zeq]
    with t ht hZ h₀ h₁ h₂ h₃ h₄ h₅
  have hz := (h.total t ht).smooth
  have hg' := hg t ht
  have hstep := h₁.gate hh (hv t ht) hz h₀ hZ h₅ h₂ (deriv θ t)
  refine ⟨hv t ht,hz.smul _,h₀.add ((hZ.smul _).add (hz.smul _)),_,hstep,?_⟩
  rw [sub_add_cancel]
  exact ((h₄.gate hg').add (h.single_defect hB hρ hP hQ hK ht hg')).add
    (h.gate_price hB hP hQ ht h₃)

end Damped.TimeCorrection
end Hexagon
