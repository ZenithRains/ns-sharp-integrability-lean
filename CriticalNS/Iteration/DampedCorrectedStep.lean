module

public import CriticalNS.Iteration.DampedInputResidual
public import CriticalNS.Iteration.GridSourceScale
import Mathlib.Tactic.Positivity

/-!
# 加入新脉冲前的动量方程

H 是局域化修正后真实的动量残差。两种对偶范数作用于 H 加低通理想点力，
其余点力由脉冲调制项补回。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open Damped CriticalNS.Fourier Chart Radial Pulse Rotations Scale MeasureTheory Set Filter
open scoped Real NNReal

variable {D l b a c q α β r ν A₀ S₀ A₁ S₁ : ℝ} {n k : ℕ} {E : ℝ → ℝ}

def CorrectedStep (D ν : ℝ) {r : ℝ} (hh : 0 < r) (v y U : Slice) (G : Residual)
    (A S : ℝ) : Prop :=
  SmoothSlice v ∧ SmoothSlice y ∧ SmoothSlice U ∧
    ∃ H : Residual, StepEquation D ν (v+y) U H ∧ DualPrice D (H + lowResidual hh G) A S

theorem CorrectedStep.mono {v y U : Slice} {G : Residual} {hh : 0 < r}
    (h : CorrectedStep D ν hh v y U G A₀ S₀) (ha : A₀ ≤ A₁) (hs : S₀ ≤ S₁) :
    CorrectedStep D ν hh v y U G A₁ S₁ := by
  obtain ⟨hv,hy,hu,H,hH,hp⟩ := h
  exact ⟨hv,hy,hu,H,hH,hp.mono ha hs⟩

theorem CorrectedStep.inv {v y U : Slice} {G : Residual} {ℓ : ℝ}
    (hl : 0 < l) (hℓ : 0 < ℓ)
    (h : CorrectedStep (1/l) ν (div_pos hℓ (one_div_pos.mpr hl)) v y U G A₀ S₀) :
    CorrectedStep l⁻¹ ν (div_pos hℓ (inv_pos.mpr hl)) v y U G A₀ S₀ := by
  simpa only [one_div] using h

variable {W H : Velocity} {A F G : ℝ → Residual} {K : ℝ≥0} {ρ P Q J : ℝ}
  {U X Y : Bands (1/l) (wavelength (1/l) k) → Velocity}

theorem LocatedInput.corrected_price (h : LocatedInput n E c a W H)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A)
    (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hb : 1 ≤ b) (hl : 0 < l) (heq : b*l = a) (ha : 0 < a)
    (hq : 0 < q) (h₀ : 5*q ≤ 2) (hδ : a*q ≤ 1+supEnergy E)
    (hℓ : η b γ₂ ≤ wavelength (1/l) k)
    (hR : ∀ t, 1 ≤ extendedRadius E c b a q t)
    (hℓR : ∀ t, wavelength (1/l) k ≤ extendedRadius E c b a q t)
    (hx : ∀ t, 2 ≤ energyTime E b a t → 2*√b ≤ shellRadius E c b a t)
    (hρ : 0 < ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hJ : 0 ≤ J)
    (z : TimeCorrection (one_div_pos.mpr hl) k b ρ P Q J α β
      (rescaledVelocity b l (projectVelocity W)) F G U X Y)
    (hX : ∀ i, BoundedPartialsOn (X i) α β) (hab : α ≤ β)
    (he : ∀ t ∈ Icc α β, ∀ i, Equivariant (physicalCurl (1/l) (U i t)))
    (heT : ∀ t, EquivariantResidual (z.residual t))
    (hf : ∀ᵐ t, ∀ (hR : 0 < extendedRadius E c b a q t)
        (hr : extendedRadius E c b a q t ≤ (1/l)/40),
      let C := gatedLayer n hR hr (gateTime E b a q t)
      let hD := one_div_pos.mpr hl
      let hh := div_pos (wavelength_pos hD k) hD
      DualPrice (1/l)
        (rescaledResidual b l A t - C (lowResidual hh (F t)) +
          (lowResidual hh (G t) - C (lowResidual hh (G t)))) A₀ S₀) :
    let D := 1/l
    let v := rescaledVelocity b l (projectVelocity W)
    let v' := rescaledSlope b l (projectVelocity H)
    let m := moving_cut n hE hc hsmall (zero_lt_one.trans_le hb) ha hq hδ α β
    let Z := totalVelocity D U
    let T := totalVelocity D X
    let hD := one_div_pos.mpr hl
    let hh := div_pos (wavelength_pos hD k) hD
    ∀ᵐ t ∂volume.restrict (Icc α β),
      CorrectedStep D (√b)⁻¹ hh (v t) (m.projected Z t) (v' t + m.projectedSlope Z T t) (G t)
        (A₀ + remainderForce n k E c b a D q K ρ P Q J t)
        (S₀ + remainderStress n k E c b a D q K ρ P Q J t) := by
  intro D v v' m Z T hD hh
  have hL := h.localres g hE hK hc hsmall hb hl heq ha hq h₀ hδ hℓ hR hℓR hx
    hρ hP hQ hJ z hX hab he heT
  have hs := (h.trace.leray.rescale (zero_lt_one.trans_le hb) hl).slope
  filter_upwards [hL,ae_restrict_of_ae hf,ae_restrict_of_ae hs] with t ht hf₀ hs₀
  obtain ⟨hR₀,hr,hv,hz,hu,hu',hy,heq',_,hp,_⟩ := ht
  exact ⟨hv,hu,hs₀.add hu',_,heq',
    filtered_and_local hR₀ hr hh hv hz hu hy.smooth (hf₀ hR₀ hr) hp⟩

end CriticalNS.Scheme
