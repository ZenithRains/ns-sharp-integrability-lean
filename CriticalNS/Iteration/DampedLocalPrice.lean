module

public import CriticalNS.Iteration.DampedGatePrice
public import CriticalNS.Correction.LocalizedCut
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 局域化方程的投影误差和两份张量平方

截断后先对所有带求和，再取张量平方。无需局域化后仍然频带正交。
时间开关在新平方上精确贡献二次幂，在旧平方和投影误差上贡献一次幂。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Radial Rotations Set Pulse
open scoped Real

variable {D R b ℓ g P Q : ℝ} {w z : Slice}

namespace Fourier

theorem projected_active_sum {ι : Type} [Fintype ι] {Z : ι → Slice}
    (n : ℕ) (hD : 0 < D) (hR : 0 < R) (hr : R ≤ D/40)
    (hZ : ∀ i, SmoothSlice (Z i)) (g : ℝ) :
    g • leray (unitLocal (div_pos hR hD) (layerCut n D R 13 17) (∑ i, Z i)) =
      ∑ i, g • leray (unitLocal (div_pos hR hD) (layerCut n D R 13 17) (Z i)) := by
  have h₀ := (layer_bounds n hR hD (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
  have hb := layer_small n hR hr (by norm_num : (0:ℝ) ≤ 17) (by norm_num)
  have hχ := layerCut_smooth n hR hr (i := 13) (j := 17) (by norm_num) (by norm_num) (by norm_num)
  have hc := layerCut_outside n hR hD (by norm_num : (13:ℝ) < 17)
  have hi (i) := unitLocal_smooth (div_pos hR hD) h₀ hb hχ hc (hZ i)
  rw [unitLocal_sum _ h₀ hb hχ hc _ (fun i _ => hZ i),leray_sum _ (fun i _ => hi i),
    Finset.smul_sum]

theorem DualPrice.localized_square {W : Bands D ℓ → Slice}
    (hD : 0 < D) (hℓ : 0 < ℓ) (hb : 1 ≤ b) (hR : 1 ≤ R)
    (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (h : ∀ i : Bands D ℓ, LocalizedBand D R b (wavelength D i) P Q (W i))
    (hw : SmoothSlice w) (he : w = ∑ i, W i) :
    DualPrice D (stressResidual D (smooth_outerTensor hw hw))
      (squareForce b ℓ P Q) (squareMass b ℓ P Q) := by
  subst w
  obtain ⟨he,hg⟩ := local_energy_sum hD hℓ hb hR hp hq h
  have hd : divergenceX (∑ i, W i) = 0 := by
    rw [divergenceX_sum (fun i => (h i).smooth)]
    exact Finset.sum_eq_zero fun i _ => (h i).solenoidal
  exact DualPrice.square hD (zero_lt_one.trans_le hb) hℓ hp hq hw hd he hg

theorem DualPrice.projected_square {Z : Bands D ℓ → Slice}
    (n : ℕ) (hD : 0 < D) (hℓ : 0 < ℓ) (hb : 1 ≤ b) (hR : 1 ≤ R)
    (hr : R ≤ D/40) (hℓR : ℓ ≤ R) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (h : ∀ i : Bands D ℓ, VelocityBounds D (wavelength D i) b P Q (Z i))
    (hw : SmoothSlice w)
    (he : w = g • leray (unitLocal (div_pos (zero_lt_one.trans_le hR) hD)
      (layerCut n D R 13 17) (∑ i, Z i))) :
    let p := loczPeakCost D ℓ P (layerCutCost n 13 17)
    let q := loczMassCost D ℓ P Q (layerCutCost n 13 17)
    DualPrice D (stressResidual D (smooth_outerTensor hw hw))
      (g^2 * squareForce b ℓ p q) (g^2 * squareMass b ℓ p q) := by
  intro p q
  have hR₀ := zero_lt_one.trans_le hR
  have h₀ := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hp' : 0 ≤ p := loczPeakCost_nonneg hℓ (by linarith) hp h₀
  have hq' : 0 ≤ q := loczMassCost_nonneg D ℓ P hq h₀
  let W i := leray (unitLocal (div_pos hR₀ hD) (layerCut n D R 13 17) (Z i))
  have hu (i : Bands D ℓ) : LocalizedBand D R b (wavelength D i) p q (W i) := by
    simpa only [one_smul] using loczd_bands n (by norm_num : (0:ℝ) ≤ 13)
      (by norm_num : (13:ℝ) < 17) (by norm_num) hR₀ hr hℓ hℓR (zero_lt_one.trans_le hb)
      hp hq h (by norm_num : |(1:ℝ)| ≤ 1) i
  have hv (i : Bands D ℓ) :
      LocalizedBand D R b (wavelength D i) (|g| * p) (|g| * q) (g • W i) := by
    simpa only [LocalizedBand,mul_assoc] using (hu i).smul_scaled g
  rw [projected_active_sum n hD hR₀ hr (fun i => (h i).smooth)] at he
  have hc := DualPrice.localized_square hD hℓ hb hR
    (mul_nonneg (abs_nonneg g) hp') (mul_nonneg (abs_nonneg g) hq') hv hw he
  have hf : squareForce b ℓ (|g| * p) (|g| * q) = g^2 * squareForce b ℓ p q := by
    unfold squareForce
    rw [← sq_abs g]
    ring
  have hm : squareMass b ℓ (|g| * p) (|g| * q) = g^2 * squareMass b ℓ p q := by
    unfold squareMass
    rw [← sq_abs g]
    ring
  rwa [hf,hm] at hc

variable {v y : Slice} {F G T : Residual}

def localDefect (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40) (g : ℝ)
    (T : Residual) (hz : SmoothSlice z) (hw : SmoothSlice w) : Residual :=
  let C := gatedLayer n hR hr g
  C T + stressResidual D (smooth_outerTensor hw hw) -
    C (stressResidual D (smooth_outerTensor hz hz))

theorem localResidual_defect (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40) (hℓ : 0 < ℓ) (g : ℝ)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) (hy : SmoothSlice y)
    (F G T : Residual) :
    let C := gatedLayer n hR hr g
    localResidual n hR hr hℓ g hv hz hw hy F G T =
      -C (lowResidual hℓ F) - C (lowResidual hℓ G) +
        sliceResidual D hy + advectionCommutator n hR hr hv hz hw +
          localDefect n hR hr g T hz hw := by
  simp only [localResidual,localDefect]
  abel

end Fourier
namespace Damped.TimeCorrection

variable {α β ρ J t : ℝ} {k : ℕ} {hD : 0 < D} {v : Velocity} {F G : ℝ → Residual}
  {U X Y : Bands D (wavelength D k) → Velocity}

theorem residual_price (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (ht : t ∈ Icc α β) :
    DualPrice D (h.residual t) (totalForcePrice D (wavelength D k) b ρ P Q J)
      (totalMassPrice D (wavelength D k) b ρ P Q J) := by
  rw [h.residual_eq ht]
  exact DualPrice.of_stress hD (h.total t ht).stress

theorem local_prices (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (ht : t ∈ Icc α β) (n : ℕ) (hb : 1 ≤ b) (hR : 1 ≤ R) (hr : R ≤ D/40)
    (hℓR : wavelength D k ≤ R) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (he : EquivariantResidual (h.residual t)) (hz : Equivariant (totalVelocity D U t))
    (hw : SmoothSlice w)
    (hw' : w = g • leray (unitLocal (div_pos (zero_lt_one.trans_le hR) hD)
      (layerCut n D R 13 17) (totalVelocity D U t))) :
    let C := gatedLayer n (zero_lt_one.trans_le hR) hr g
    let ℓ := wavelength D k
    let p := loczPeakCost D ℓ P (layerCutCost n 13 17)
    let q := loczMassCost D ℓ P Q (layerCutCost n 13 17)
    let f := layerForceCost n 13 17
    let s := layerStressCost n 13 17
    let hZ := (h.total t ht).smooth
    DualPrice D (C (h.residual t)) (|g| * (f * totalForcePrice D ℓ b ρ P Q J))
      (|g| * (s * totalMassPrice D ℓ b ρ P Q J)) ∧
    DualPrice D (C (stressResidual D (smooth_outerTensor hZ hZ)))
      (|g| * (f * squareForce b ℓ P Q)) (|g| * (s * squareMass b ℓ P Q)) ∧
    DualPrice D (stressResidual D (smooth_outerTensor hw hw))
      (g^2 * squareForce b ℓ p q) (g^2 * squareMass b ℓ p q) := by
  intro C ℓ p q f s hZ
  have hR₀ := zero_lt_one.trans_le hR
  have hB := zero_lt_one.trans_le hb
  have hℓ := wavelength_pos hD k
  have ht' := h.total t ht
  have hs := DualPrice.square hD hB hℓ hp hq hZ ht'.solenoidal ht'.energy ht'.gradient
  exact ⟨(h.residual_price ht).gated n hR₀ hr he g,
    hs.gated n hR₀ hr ((equivariant_square hz).residual hD _) g,
    DualPrice.projected_square n hD hℓ hb hR hr hℓR hp hq
      (fun i => (h.zall i ht).2) hw hw'⟩

theorem local_defect_price (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (ht : t ∈ Icc α β) (n : ℕ) (hb : 1 ≤ b) (hR : 1 ≤ R) (hr : R ≤ D/40)
    (hℓR : wavelength D k ≤ R) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (he : EquivariantResidual (h.residual t)) (hz : Equivariant (totalVelocity D U t))
    (hw : SmoothSlice w)
    (hw' : w = g • leray (unitLocal (div_pos (zero_lt_one.trans_le hR) hD)
      (layerCut n D R 13 17) (totalVelocity D U t))) :
    let ℓ := wavelength D k
    let p := loczPeakCost D ℓ P (layerCutCost n 13 17)
    let q := loczMassCost D ℓ P Q (layerCutCost n 13 17)
    let f := layerForceCost n 13 17
    let s := layerStressCost n 13 17
    DualPrice D (localDefect n (zero_lt_one.trans_le hR) hr g (h.residual t) (h.total t ht).smooth hw)
      (|g| * (f * totalForcePrice D ℓ b ρ P Q J) + g^2 * squareForce b ℓ p q +
        |g| * (f * squareForce b ℓ P Q))
      (|g| * (s * totalMassPrice D ℓ b ρ P Q J) + g^2 * squareMass b ℓ p q +
        |g| * (s * squareMass b ℓ P Q)) := by
  obtain ⟨hT,hz',hw₂⟩ := h.local_prices ht n hb hR hr hℓR hp hq he hz hw hw'
  exact (hT.add hw₂).sub hz'

end Damped.TimeCorrection
end CriticalNS
