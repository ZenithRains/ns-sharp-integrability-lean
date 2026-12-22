module

public import CriticalNS.Iteration.DampedLocalPrice
public import CriticalNS.Vortex.TensorSums
import Mathlib.Tactic.Abel

/-!
# 局域化时消去旧的总场平方

投影误差内的旧平方与局域化公式中减去的旧平方完全相同。
余下的应力在每个保留带上单独估计，只有这些项付出频带个数。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Radial Rotations Set MeasureTheory
open scoped Real

variable {D R b ℓ g P Q ρ J t : ℝ} {w z : Slice} {v : Velocity}

namespace Fourier

theorem EquivariantResidual.sub {F G : Residual}
    (hf : EquivariantResidual F) (hg : EquivariantResidual G) :
    EquivariantResidual (F-G) := by
  intro γ
  rw [map_sub,hf γ,hg γ]

theorem localDefect_sub (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40) (g : ℝ)
    (T : Residual) (hz : SmoothSlice z) (hw : SmoothSlice w) :
    localDefect n hR hr g T hz hw =
      gatedLayer n hR hr g (T - stressResidual D (smooth_outerTensor hz hz)) +
        stressResidual D (smooth_outerTensor hw hw) := by
  simp only [localDefect,map_sub]
  abel

end Fourier

namespace Damped

theorem BandPrices.correction_sum {U Y : Bands D ℓ → Velocity}
    (h : BandPrices D ℓ b P Q J U Y t)
    (hD : 0 < D) (hb : 1 ≤ b) (hℓ : b^(-Scale.γ₂) ≤ ℓ)
    (hρ : 0 < ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J)
    (hv : SmoothSlice (v t)) (hm : (∫ x, v t x ∂dx) = 0) (hd : divergenceX (v t) = 0)
    (hΔ : D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b) :
    StressPrice D (∑ i, correctionStress D (radii D ℓ b i) (v t) (U i t) (Y i t))
      (Fintype.card (Bands D ℓ) * bandStressPrice b ρ P Q J)
      (Fintype.card (Bands D ℓ) * bandForcePrice b ρ P Q J) := by
  have h₀ := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hb) _).trans_le hℓ
  exact StressPrice.sum hD fun i => (h.potential i).stress hD hb
    (hℓ.trans ((mem_retained h₀).mp i.property)) hρ hp hq hj hv hm hd hΔ
    (h.smooth i) (h.error i).1 (h.error i).2

namespace TimeCorrection

variable {α β : ℝ} {k : ℕ} {hD : 0 < D} {F G : ℝ → Residual}
  {U X Y : Bands D (wavelength D k) → Velocity}

theorem residual_sub_square (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (ht : t ∈ Icc α β)
    (hc : SmoothTensor (∑ i, correctionStress D (radii D (wavelength D k) b i)
      (v t) (U i t) (Y i t))) :
    let hz := (h.total t ht).smooth
    h.residual t - stressResidual D (smooth_outerTensor hz hz) = stressResidual D hc := by
  intro hz
  rw [h.residual_eq ht]
  exact sub_eq_of_eq_add'
    (stressResidual_add D (smooth_outerTensor hz hz) hc)

theorem residual_sub_price (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (ht : t ∈ Icc α β) (hb : 1 ≤ b) (hℓ : b^(-Scale.γ₂) ≤ wavelength D k)
    (hρ : 0 < ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J)
    (hv : SmoothSlice (v t)) (hm : (∫ x, v t x ∂dx) = 0) (hd : divergenceX (v t) = 0)
    (hΔ : D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b) :
    let hz := (h.total t ht).smooth
    let N := (Fintype.card (Bands D (wavelength D k)) : ℝ)
    DualPrice D (h.residual t - stressResidual D (smooth_outerTensor hz hz))
      (N * bandForcePrice b ρ P Q J) (N * bandStressPrice b ρ P Q J) := by
  intro hz N
  have hc := (h.bands t ht).correction_sum hD hb hℓ hρ hp hq hj hv hm hd hΔ
  rw [h.residual_sub_square ht hc.smooth]
  exact DualPrice.of_stress hD hc

theorem local_defect_cancel (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (ht : t ∈ Icc α β) (n : ℕ) (hb : 1 ≤ b) (hℓ : b^(-Scale.γ₂) ≤ wavelength D k)
    (hR : 1 ≤ R) (hr : R ≤ D/40) (hℓR : wavelength D k ≤ R)
    (hρ : 0 < ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J)
    (hv : SmoothSlice (v t)) (hm : (∫ x, v t x ∂dx) = 0) (hd : divergenceX (v t) = 0)
    (hΔ : D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b)
    (he : EquivariantResidual (h.residual t)) (hz : Equivariant (totalVelocity D U t))
    (hw : SmoothSlice w)
    (hw' : w = g • leray (unitLocal (div_pos (zero_lt_one.trans_le hR) hD)
      (layerCut n D R 13 17) (totalVelocity D U t))) :
    let ℓ := wavelength D k
    let N := (Fintype.card (Bands D ℓ) : ℝ)
    let p := loczPeakCost D ℓ P (layerCutCost n 13 17)
    let q := loczMassCost D ℓ P Q (layerCutCost n 13 17)
    let f := layerForceCost n 13 17
    let s := layerStressCost n 13 17
    DualPrice D (localDefect n (zero_lt_one.trans_le hR) hr g (h.residual t) (h.total t ht).smooth hw)
      (|g| * (f * (N * bandForcePrice b ρ P Q J)) + g^2 * squareForce b ℓ p q)
      (|g| * (s * (N * bandStressPrice b ρ P Q J)) + g^2 * squareMass b ℓ p q) := by
  intro ℓ N p q f s
  have ha := h.residual_sub_price ht hb hℓ hρ hp hq hj hv hm hd hΔ
  have hZ := (h.total t ht).smooth
  have he' := he.sub ((equivariant_square hz).residual hD (smooth_outerTensor hZ hZ))
  rw [localDefect_sub]
  exact (ha.gated n (zero_lt_one.trans_le hR) hr he' g).add
    (DualPrice.projected_square n hD (wavelength_pos hD k) hb hR hr hℓR hp hq
      (fun i => (h.zall i ht).2) hw hw')

end TimeCorrection
end Damped
end CriticalNS
