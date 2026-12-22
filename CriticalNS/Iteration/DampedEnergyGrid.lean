module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.DampedPairScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 局域修正对能量的总影响

逐时给出旧速度配对和修正自身能量的统一控制。余量可取任意正数，
指数可取任意严格小于 9/100 的实数。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

variable (pace : Pace)

open Damped CriticalNS.Fourier CriticalNS.Scheme Chart Pulse Radial Scale MeasureTheory Set Filter
open scoped Real

variable {E : ℝ → ℝ} {T U c p κ ρ₀ θ ε : ℝ}

theorem Scale.eventually_real_power_decay {C r : ℝ} (hθ : θ < r)
    (hC : 0 ≤ C) (hε : 0 < ε) (j : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ j * pace.B N n^(-r) < ε * pace.B N n^(-θ) := by
  filter_upwards [pace.polynomial_rpow_lt (sub_pos.mpr hθ) hC j hε] with N h
  intro n
  have hb := pace.B_pos N n
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right (h n) (Real.rpow_pos_of_pos hb (-θ)))
  rw [mul_assoc _ (pace.B N n ^ (-(r-θ))),← Real.rpow_add hb,show -(r-θ) + -θ = -r by ring]

namespace Scheme

theorem eventual_projected_pair (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hU : 0 ≤ U) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (hρ : 0 < ρ₀) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ α β : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let l := pace.L d γ₁ N n
      let D := 1/l
      let hD := one_div_pos.mpr (pace.L_pos (start_pos hE) γ₁ N n)
      let ℓ := wavelength D k
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      let R := gridEnd b (T/spacing b a)
      let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
      let C := originalPairScale T d U p hκ ρ₀
      let S := localPairScale E c T U p hκ
      η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ → Icc (-R) R ⊆ Icc α β →
      ∀ {r J : ℝ} {W H : Velocity} {A F G : ℝ → Residual} {V X Y : Bands D ℓ → Velocity},
        let v := rescaledVelocity b l (projectVelocity W)
        let u := M.projected (totalVelocity D V)
        LocatedInput n E c a W H →
        PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A →
        TimeCorrection hD k b ρ₀ P₀ Q₀ J α β v F G V X Y →
        ∀ t, 2 * |energyPair l (v t) (u t)| ≤
          C * m N n ^ 48 * b ^ (-stressDecay) + 2 * S * m N n ^ ((235 : ℝ) / 4) * b ^ (-(1 / 2 : ℝ)) := by
  have hd := start_pos hE
  filter_upwards [eventual_projected_prices (pace := pace) hT hd hU hp hκ₀ hκ,
    eventual_remainder_geometry (pace := pace) hE hc,eventual_original_pair (pace := pace) hT hd hU hp hκ₀ hκ hρ,
    eventual_active_pair (pace := pace) hE hc hsmall hT hU hp hκ₀ hκ] with N hpr hgeo h₀ h₁
  intro n k α β d b a l D hD ℓ P₀ Q₀ R M C S hℓ hℓ' hwin r J W H A F G V X Y v u h g Z t
  obtain ⟨hP,hQ,_⟩ := hpr n k hℓ
  obtain ⟨hq,hδ,_,hℓR,_⟩ := hgeo n
  have hb : 0 < b := pace.B_pos N n
  have ha := pace.δ_pos hd γ₁ N n
  have hl := pace.L_pos hd γ₁ N n
  have hi := h.projected_pair g hE hc hsmall hb hl (pace.B_mul_L d γ₁ N n) ha (η_pos hb γ₁)
    hq hδ hbound hwin hP hQ Z t (hℓR ℓ hℓ' t)
  rcases hi with hi|⟨ht,_,hi⟩
  · have hC : 0 ≤ C := originalPairScale_nonneg T d hU hp hκ₀ hκ hρ.le
    have hS : 0 ≤ S := localPairScale_nonneg hE hc T hU p hκ
    have hm := m_nonneg N n
    rw [show energyPair l (v t) (u t) = 0 from hi,abs_zero,mul_zero]
    positivity
  refine (mul_le_mul_of_nonneg_left hi zero_le_two).trans ?_
  rw [mul_add]
  refine add_le_add (h₀ n k hℓ) ?_
  exact (mul_le_mul_of_nonneg_left (h₁ n k t hℓ hℓ' ht.le) zero_le_two).trans_eq
    (by rw [mul_assoc,mul_assoc,mul_assoc])

theorem eventual_correction_energy (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hU : 0 ≤ U) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (hρ : 0 < ρ₀)
    (hθ : θ < stressDecay) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ α β : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let l := pace.L d γ₁ N n
      let D := 1/l
      let hD := one_div_pos.mpr (pace.L_pos (start_pos hE) γ₁ N n)
      let ℓ := wavelength D k
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      let R := gridEnd b (T/spacing b a)
      let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
      η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ → Icc (-R) R ⊆ Icc α β →
      ∀ {r J : ℝ} {W H : Velocity} {A F G : ℝ → Residual} {V X Y : Bands D ℓ → Velocity},
        let v := rescaledVelocity b l (projectVelocity W)
        let u := M.projected (totalVelocity D V)
        LocatedInput n E c a W H →
        PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A →
        TimeCorrection hD k b ρ₀ P₀ Q₀ J α β v F G V X Y →
        ∀ t, 2 * |energyPair l (v t) (u t)| + physicalEnergy l⁻¹ (u t) ≤ ε * b^(-θ) := by
  let d := 1+supEnergy E
  have hC := originalPairScale_nonneg T d hU hp hκ₀ hκ hρ.le
  have hS := mul_nonneg zero_le_two (localPairScale_nonneg hE hc T hU p hκ)
  have hA := mul_nonneg (projectedEnergyScale_nonneg T d hU p hκ) (sq_nonneg (sqrtBandFactor 0))
  have hε' := half_pos hε
  have hθ' : θ < 1 / 2 := hθ.trans stressDecay_lt_half
  have hθ'' : θ < squareMassDecay := hθ.trans stressDecay_lt_squareMassDecay
  filter_upwards [eventual_projected_pair (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ hρ,
    eventual_projected_energy (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ,
    eventually_polynomial_decay (pace := pace) hθ hC (half_pos hε') 48,
    eventually_real_power_decay (pace := pace) hθ' hS (half_pos hε') (235/4),
    eventually_polynomial_decay (pace := pace) hθ'' hA hε' 108] with N hpair hnorm h₀ h₁ h₂
  intro n k α β _ b a l D hD ℓ P₀ Q₀ R M hℓ hℓ' hwin r J W H A F G V X Y v u h g Z t
  have hh := hpair n k α β hℓ hℓ' hwin h g Z t
  have hn := (hnorm n k α β hℓ hℓ' hwin Z t).1
  have hf := add_lt_add (add_lt_add (h₀ n) (h₁ n)) (h₂ n)
  rw [← add_mul,← add_mul,add_halves,add_halves] at hf
  rw [← one_div l]
  exact ((add_le_add hh hn).trans_lt hf).le

end Scheme
end CriticalNS
