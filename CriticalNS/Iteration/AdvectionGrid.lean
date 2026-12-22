module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.ActiveRadius
public import CriticalNS.Iteration.AdvectionPolynomial

/-! 时间选择的网格参数代入活动区对流项。
相对原来的 1/10，当前估计在扣除多项式损失前多出 2/5。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Damped CriticalNS.Fourier CriticalNS.Scheme Filter
open scoped Real

variable {E : ℝ → ℝ} {c W p θ ε : ℝ}

theorem advection_margin : (1/2:ℝ) - 1/10 = 2/5 := by norm_num

theorem eventual_advection (hE : LipEnergy E) (hc : 0 < c) (hW : 0 ≤ W) (j : ℕ)
    (hθ : θ < 1/2) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ P Q t : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1/pace.L d γ₁ N n
      let R := shellRadius E c b a t
      let C := √(supEnergy E) / c
      let K := layerCutCost n 13 17
      let P' := loczPeakCost D ℓ P K
      let Q' := loczMassCost D ℓ P Q K
      2 ≤ energyTime E b a t → η b γ₂ ≤ ℓ → ℓ ≤ D → 0 ≤ P → 0 ≤ Q →
      max Q (π*4/3*P) ≤ W*m N n^j →
      advCost b R (advInnerCost n C Q) (advOuterCost n C Q Q') (advLargeCost n D R P P') <
        ε * b^(-θ) := by
  let d := 1+supEnergy E
  let C := √(supEnergy E) / c
  have hd := start_pos hE
  have hq := (γ₁_pos.trans γ₁_lt_γ₂).le
  have hA := (depthCost_pos d γ₁_pos.le hq).le
  have hκ := activeSlope_pos hE hc
  have hF := advectionBudget_nonneg hA C hW hκ
  filter_upwards [eventual_active_radius (pace := pace) hE hc, eventually_ge_atTop (2:ℕ),
    eventually_polynomial_decay (pace := pace) hθ hF hε (j+15)] with N hr hN hprice
  intro n ℓ P Q t _ b _ _ _ _ _ _ _ ht hℓ hD hP hQ hPQ
  obtain ⟨hR,_,h₀⟩ := hr n t ht
  have hb := pace.B_pos N n
  have hdepth := lerayDepth_eta (pace := pace) hd γ₁_pos.le hq (adv_m_ge_one hN n)
  exact (advection_polynomial hN hb hκ hR (η_pos hb _) hℓ hD h₀ hdepth hA C hP hQ hPQ).trans_lt
    (hprice n)

theorem eventual_advection_grid {T U₀ M₀ κ : ℝ} (hE : LipEnergy E) (hc : 0 < c)
    (hT : 0 ≤ T) (hu : 0 ≤ U₀) (hm : 0 ≤ M₀)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (i j : ℕ)
    (hθ : θ < 1/2) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ U M t : ℝ, ∀ H : Option ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1/pace.L d γ₁ N n
      let ℓ := D/2^k
      let R := shellRadius E c b a t
      let C := √(supEnergy E) / c
      let S := gridSelection pace T d γ₁ N n ℓ
      let P₀ := potentialTop S (2*orbitBudget U) p hκ H (M+rawBudget U)
      let Q₀ := potentialOne b γ₂ (2*orbitBudget U) hκ (M+rawBudget U)
      let K := layerCutCost n 13 17
      let P' := loczPeakCost D ℓ P₀ K
      let Q' := loczMassCost D ℓ P₀ Q₀ K
      2 ≤ energyTime E b a t → η b γ₂ ≤ ℓ → 0 ≤ U → 0 ≤ M →
      U ≤ U₀ * m N n ^ i → M ≤ M₀ * m N n ^ j →
      advCost b R (advInnerCost n C Q₀) (advOuterCost n C Q₀ Q') (advLargeCost n D R P₀ P') <
        ε * b^(-θ) := by
  let d := 1+supEnergy E
  have hd := start_pos hE
  have hW := gridPairScale_nonneg T d γ₁ (timeInputCost_nonneg hu hm) p hκ
  filter_upwards [eventual_advection (pace := pace) hE hc hW (max i j + 44) hθ hε,
    eventual_grid_pair (pace := pace) hT hd γ₁_pos.le hu hm hp hκ₀ hκ i j] with N hcost hgrid
  intro n k U M t H _ _ _ D ℓ _ _ _ P₀ Q₀ _ _ _ ht hℓ hU hM h₁ h₂
  have hD : 0 < D := one_div_pos.mpr (pace.L_pos hd _ _ _)
  have hℓD : ℓ ≤ D := div_le_self hD.le (one_le_pow₀ (by norm_num))
  obtain ⟨hP,hQ,hPQ,_⟩ := hgrid n ℓ U M H hℓ hU hM h₁ h₂
  exact hcost n ℓ P₀ Q₀ t ht hℓ hℓD hP hQ hPQ

end CriticalNS.Scale
