module

public import CriticalNS.Iteration.DampedLocalSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# 局域化后方程余项的逐时界

非零旧速度只可能出现在归一能量超过二时。此时门函数等于一，
延拓半径等于实际半径。其余时刻的对流项严格为零，
线性项仍保留门函数导数。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Radial Rotations Scale MeasureTheory Set
open scoped Real

variable {D b a c q P Q K ρ J α β t : ℝ} {E : ℝ → ℝ} {n k : ℕ}

namespace Scale

def localAdvPrice (n : ℕ) (E : ℝ → ℝ) (c b a D ℓ P Q t : ℝ) :=
  if 2 < energyTime E b a t then
    activeAdvPrice n D ℓ b (shellRadius E c b a t) (√(supEnergy E)/c) P Q
  else 0

def remainderForce (n k : ℕ) (E : ℝ → ℝ) (c b a D q K ρ P Q J t : ℝ) :=
  let R := extendedRadius E c b a q t
  let ℓ := wavelength D k
  linearForceFactor n c K P Q * linearForceSeries b R k +
    localAdvPrice n E c b a D ℓ P Q t + defectForce D ℓ b ρ P Q J n

def remainderStress (n k : ℕ) (E : ℝ → ℝ) (c b a D q K ρ P Q J t : ℝ) :=
  let R := extendedRadius E c b a q t
  let ℓ := wavelength D k
  linearStressFactor n c K P Q * linearStressSeries b R +
    localAdvPrice n E c b a D ℓ P Q t + defectStress D ℓ b ρ P Q J n

theorem active_gate_radius (ha : 0 < a) (hq : 0 < q) (h₀ : 5*q ≤ 2)
    (ht : 2 ≤ energyTime E b a t) (c : ℝ) :
    gateTime E b a q t = 1 ∧ extendedRadius E c b a q t = shellRadius E c b a t := by
  have hg : gateTime E b a q t = 1 := switch_one hq (h₀.trans ht)
  exact ⟨hg,(gateTime_on ha hq (hg.trans_ne one_ne_zero) c).2⟩

end Scale

namespace Damped.TimeCorrection

variable {v : Velocity} {w y : Slice}
  {hD : 0 < D} {F G : ℝ → Residual} {U X Y : Bands D (wavelength D k) → Velocity}

theorem advection_price (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (ht : t ∈ Icc α β) (n : ℕ) (hE : LipEnergy E) (hc : 0 < c)
    (hb : 1 ≤ b) (ha : 0 < a) (hq : 0 < q) (h₀ : 5*q ≤ 2)
    (hR : 0 < extendedRadius E c b a q t) (hr : extendedRadius E c b a q t ≤ D/40)
    (hℓR : wavelength D k ≤ extendedRadius E c b a q t)
    (hx : 2 ≤ energyTime E b a t → 2*√b ≤ shellRadius E c b a t)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hv : SmoothSlice (v t)) (hm : (∫ x, v t x ∂dx) = 0) (hd : divergenceX (v t) = 0)
    (hΔ : D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b)
    (hω : ∀ x, beta n * shellRadius E c b a t / D < flatDist x 0 → curlX (v t) x = 0)
    (he : physicalEnergy D (v t) ≤ energyTime E b a t)
    (hquiet : energyTime E b a t ≤ 2 → v t = 0)
    (hev : Equivariant (v t)) (hez : ∀ i, Equivariant (physicalCurl D (U i t)))
    (hw : SmoothSlice w)
    (hw' : w = gateTime E b a q t • leray (unitLocal (div_pos hR hD)
      (layerCut n D (extendedRadius E c b a q t) 13 17) (totalVelocity D U t))) :
    let A := localAdvPrice n E c b a D (wavelength D k) P Q t
    DualPrice D (advectionCommutator n hR hr hv (h.total t ht).smooth hw) A A := by
  dsimp only [localAdvPrice]
  by_cases ht' : 2 < energyTime E b a t
  · obtain ⟨hg,hs⟩ := active_gate_radius ha hq h₀ ht'.le c
    have V := advectionBase_of_shell n hR hr (zero_lt_one.trans_le hb) hE hc hv hm hd
      (by rw [hs]; exact hω) ((physicalL1_laplace hD _).trans_le hΔ) he hs
    rw [hg,one_smul] at hw'
    rw [ite_eq_left ht',← hs]
    exact V.total hb ((hx ht'.le).trans_eq hs.symm) hR hr (wavelength_pos hD k)
      hℓR hP hQ (fun i => (h.zall i ht).2) hev hez (h.total t ht).smooth hw hw'
  rw [ite_eq_right ht',advectionCommutator_quiet n hR hr hv _ hw (hquiet (le_of_not_gt ht'))]
  exact DualPrice.zero D

theorem local_remainder_price (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (ht : t ∈ Icc α β) (n : ℕ) (hE : LipEnergy E) (hc : 0 < c)
    (hb : 1 ≤ b) (ha : 0 < a) (hq : 0 < q) (h₀ : 5*q ≤ 2)
    (hℓ : η b γ₂ ≤ wavelength D k)
    (hR : 1 ≤ extendedRadius E c b a q t) (hr : extendedRadius E c b a q t ≤ D/40)
    (hℓR : wavelength D k ≤ extendedRadius E c b a q t)
    (hx : 2 ≤ energyTime E b a t → 2*√b ≤ shellRadius E c b a t)
    (hK : 0 ≤ K) (hρ : 0 < ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hJ : 0 ≤ J)
    (hv : SmoothSlice (v t)) (hm : (∫ x, v t x ∂dx) = 0) (hd : divergenceX (v t) = 0)
    (hΔ : D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b)
    (hω : ∀ x, beta n * shellRadius E c b a t / D < flatDist x 0 → curlX (v t) x = 0)
    (he : physicalEnergy D (v t) ≤ energyTime E b a t)
    (hquiet : energyTime E b a t ≤ 2 → v t = 0)
    (hev : Equivariant (v t)) (hez : ∀ i, Equivariant (physicalCurl D (U i t)))
    (heT : EquivariantResidual (h.residual t))
    (hw : SmoothSlice w)
    (hw' : w = gateTime E b a q t • leray (unitLocal (div_pos (zero_lt_one.trans_le hR) hD)
      (layerCut n D (extendedRadius E c b a q t) 13 17) (totalVelocity D U t)))
    {s : ℝ} (hy : LinearBounds D s
      (linearForceFactor n c K P Q * linearForceSeries b (extendedRadius E c b a q t) k)
      (linearStressFactor n c K P Q * linearStressSeries b (extendedRadius E c b a q t)) y) :
    DualPrice D (localRemainder n (zero_lt_one.trans_le hR) hr (gateTime E b a q t)
      hv (h.total t ht).smooth hw hy.smooth (h.residual t))
      (remainderForce n k E c b a D q K ρ P Q J t)
      (remainderStress n k E c b a D q K ρ P Q J t) := by
  have hR₀ := zero_lt_one.trans_le hR
  have hc₀ := h.advection_price ht n hE hc hb ha hq h₀ hR₀ hr hℓR hx hP hQ
    hv hm hd hΔ hω he hquiet hev hez hw hw'
  have hc₁ := h.local_defect_bound ht n hb hℓ hR hr hℓR hρ hP hQ hJ hv hm hd hΔ heT
    (equivariant_sum hez) hw hw' (gateTime_abs E b a q t)
  have hc₂ := hy.dual hD (mul_nonneg (linearStressFactor_nonneg n c P hK hQ)
    (linearStressSeries_nonneg (zero_lt_one.trans_le hb) hR₀))
  exact (hc₂.add hc₀).add hc₁

end Damped.TimeCorrection
end CriticalNS
