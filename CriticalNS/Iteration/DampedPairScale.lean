module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.DampedProjectedPair
public import CriticalNS.Iteration.DampedProjectedEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 旧速度配对的两个不同余量

未局域化配对只有一次逐带求和。局域化新增部分先按三比一配平
近场与远场代价，保留四分之一次的分数指数。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Damped CriticalNS.Fourier CriticalNS.Scheme Chart Pulse Radial Filter
open scoped Real

variable {N n : ℕ} {b D R ℓ C A P Q X Y c T d U p κ ρ₀ : ℝ}

def pairScale (A C X Y c : ℝ) :=
  22/7 * (((energyShortScale A C * Y)^3 * (energyLongScale A * X) / c)^((1:ℝ)/4))

theorem pairScale_nonneg (ha : 0 ≤ A) (C : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hc : 0 < c) :
    0 ≤ pairScale A C X Y c := by
  have hs := energyShortScale_nonneg ha C
  have hl := energyLongScale_nonneg ha
  unfold pairScale
  positivity

theorem active_pair_polynomial (hN : 2 ≤ N) (hb : 0 < b) (hc : 0 < c)
    (hr : c*b ≤ R) (hRD : R ≤ D) (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R)
    (ha : 0 ≤ A) (hA : lerayDepth D ℓ ≤ A * m N n^4)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hX : P ≤ X * m N n^44) (hY : max Q (π*4/3*P) ≤ Y * m N n^44) (C : ℝ) :
    activePairPrice n D ℓ b R C P Q ≤ pairScale A C X Y c * m N n^((235:ℝ)/4) * b^(-(1/2:ℝ)) := by
  have hm := zero_lt_one.trans_le (adv_m_ge_one hN n)
  have hR := (mul_pos hc hb).trans_le hr
  have hd := hℓR.trans hRD
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hi := energyShortCost_nonneg n C hq (loczMassCost_nonneg D ℓ P hq hK)
  have hg := energyLongCost_nonneg hR hRD hp (loczPeakCost_nonneg hℓ hd hp hK)
  have hs := energyShortScale_nonneg ha C
  have hl := energyLongScale_nonneg ha
  have h₀ := (energyShortCost_scale hN hℓ hd hA C P hq).trans
    (mul_le_mul_of_nonneg_left hY (by positivity))
  have h₁ := (energyLongCost_scale hN hR hRD hℓ hℓR hA hp).trans
    (mul_le_mul_of_nonneg_left hX (by positivity))
  have h₂ := energy_cost_scaled (p := 59) (q := 58) hb hc hr hm hi hg
    (mul_nonneg hs hy) (mul_nonneg hl hx) (h₀.trans_eq (by ring)) (h₁.trans_eq (by ring))
  rw [show ((3:ℝ)*↑(59:ℕ)+↑(58:ℕ))/4 = 235/4 by norm_num] at h₂
  refine (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 22/7)).trans_eq ?_
  rw [pairScale,Real.rpow_neg hb.le,← Real.sqrt_eq_rpow]
  ring

def originalPairScale (T d U p : ℝ) (hκ : κ < 1/4) (ρ : ℝ) :=
  linearFactor (selectionScale T d γ₁) (timeInputCost U 2) p hκ ρ 0 0

theorem originalPairScale_nonneg (T d : ℝ) (hU : 0 ≤ U)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (hρ : 0 ≤ ρ₀) :
    0 ≤ originalPairScale T d U p hκ ρ₀ :=
  linearFactor_nonneg _ (timeInputCost_nonneg hU zero_le_two) hp hκ₀ hκ hρ le_rfl 0

theorem eventual_original_pair (hT : 0 ≤ T) (hd : 0 < d) (hU : 0 ≤ U)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (hρ : 0 < ρ₀) :
    ∀ᶠ N in atTop, ∀ n k : ℕ,
      let b := pace.B N n
      let D := 1/pace.L d γ₁ N n
      let ℓ := wavelength D k
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      η b γ₂ ≤ ℓ →
      2 * totalPairPrice D ℓ b ρ₀ P₀ Q₀ ≤
        originalPairScale T d U p hκ ρ₀ * m N n ^ 48 * b ^ (-stressDecay) := by
  filter_upwards [eventual_projected_prices (pace := pace) hT hd hU hp hκ₀ hκ,
    eventually_log_selection (pace := pace) hT hd γ₁_pos.le,pace.eventually_cellPrice_small d zero_lt_one,
    eventually_ge_atTop (2:ℕ)] with N hpr hlog hc hN
  intro n k b D ℓ P₀ Q₀ hℓ
  have hD := one_div_pos.mpr (pace.L_pos hd γ₁ N n)
  have hb := pace.B_pos N n
  have hm := adv_m_ge_one hN n
  have h₀ := wavelength_pos hD k
  have h₁ := pace.B_ge_one N n
  have h₂ := selectionP_bounds hb.le hD h₀ (timeCells (T / spacing b (pace.δ d γ₁ N n))).card
  let I := gridSelection pace T d γ₁ N n ℓ
  let M := pace.ρ N n + pace.cellPrice d N n
  have hM : 0 ≤ M := add_nonneg (pace.ρ_pos N n).le (pace.cellPrice_nonneg d N n)
  have hM' : M ≤ 2 := by unfold M; linarith [pace.ρ_le_one N n,hc n]
  have hA := mul_nonneg zero_le_two (orbitBudget_nonneg hU)
  have hB := add_nonneg hM (rawBudget_nonneg hU)
  have hW := timeInputCost_nonneg hU zero_le_two
  have h₃ := timeInput_polynomial (i := 0) (j := 0) hm hU hU zero_le_two
    (by simp) (show M ≤ 2*m N n^0 by simpa only [pow_zero,mul_one] using hM')
  have h₄ := band_count_polynomial (r := 0) (M := 0) (N := 0)
    h₀ h₂.2.2 h₂.1 hm h₁ hρ.le hA hB hW hp hκ₀ hκ le_rfl le_rfl
    (hlog n ℓ hℓ) h₃ (by simp) (by simp) none
  have hJ := errorConstant_nonneg hB (le_refl 0)
    (longConstant_nonneg h₁ hA hp hκ₀ hκ hρ I none) 0
  obtain ⟨hP,hQ,_⟩ := hpr n k hℓ
  rw [totalPairPrice,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (pairPrice_public h₁ hρ.le hP hQ hJ)
    (Nat.cast_nonneg (Fintype.card (Bands D ℓ)))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₄ (by positivity)
variable {E : ℝ → ℝ}

def localPairScale (E : ℝ → ℝ) (c T U p : ℝ) (hκ : κ < 1/4) :=
  let d := 1+supEnergy E
  let W := timeInputCost U 2
  let A := depthCost d γ₁ γ₂
  let C := √(supEnergy E)/c
  let X := topScale T d γ₁ W p hκ
  let Y := gridPairScale T d γ₁ W p hκ
  pairScale A C X Y (activeSlope E c)

theorem localPairScale_nonneg (hE : LipEnergy E) (hc : 0 < c) (T : ℝ)
    (hU : 0 ≤ U) (p : ℝ) (hκ : κ < 1/4) :
    0 ≤ localPairScale E c T U p hκ := by
  let d := 1+supEnergy E
  have hA := (depthCost_pos d γ₁_pos.le (γ₁_pos.trans γ₁_lt_γ₂).le).le
  have hW := timeInputCost_nonneg hU zero_le_two
  have hX := mul_nonneg (mul_nonneg (topFactor_nonneg p hκ) hW)
    (pow_nonneg (selectionScale_pos T d γ₁_pos.le).le 11)
  exact pairScale_nonneg hA _ hX (gridPairScale_nonneg T d γ₁ hW p hκ) (activeSlope_pos hE hc)

theorem eventual_active_pair (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ t : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1/pace.L d γ₁ N n
      let ℓ := wavelength D k
      let R := extendedRadius E c b a (η b γ₁) t
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ → 2 ≤ energyTime E b a t →
      activePairPrice n D ℓ b R (√(supEnergy E)/c) P₀ Q₀ ≤
        localPairScale E c T U p hκ * m N n^((235:ℝ)/4) * b^(-(1/2:ℝ)) := by
  let d := 1+supEnergy E
  have hd := start_pos hE
  have hγ := (γ₁_pos.trans γ₁_lt_γ₂).le
  have hA := (depthCost_pos d γ₁_pos.le hγ).le
  have hW := timeInputCost_nonneg hU zero_le_two
  have hx := mul_nonneg (mul_nonneg (topFactor_nonneg p hκ) hW)
    (pow_nonneg (selectionScale_pos T d γ₁_pos.le).le 11)
  have hy := gridPairScale_nonneg T d γ₁ hW p hκ
  filter_upwards [eventual_projected_prices (pace := pace) hT hd hU hp hκ₀ hκ,
    eventual_remainder_geometry (pace := pace) hE hc,eventually_ge_atTop (2:ℕ)] with N hpr hgeo hN
  intro n k t _ b a D ℓ R P₀ Q₀ hℓ hℓ' ht
  obtain ⟨hp₀,hq₀,hX,_,hY,_⟩ := hpr n k hℓ
  have hb := pace.B_pos N n
  have ha := pace.δ_pos hd γ₁ N n
  have hl := wavelength_pos (one_div_pos.mpr (pace.L_pos hd γ₁ N n)) k
  obtain ⟨hq,_,_,hℓR,_⟩ := hgeo n
  have hs := (active_gate_radius ha (η_pos hb γ₁) hq ht c).2
  have hr := (active_radius_step (pace := pace) hE hc N n t ht).trans_eq hs.symm
  have hdepth := lerayDepth_step (pace := pace) hd γ₁_pos.le hγ (adv_m_ge_one hN n) hℓ
  exact active_pair_polynomial hN hb (activeSlope_pos hE hc) hr
    (extendedRadius_box (pace := pace) hE hc hsmall N n t).2.2 hl (hℓR _ hℓ' t)
    hA hdepth hp₀ hq₀ hx hy hX hY _

end CriticalNS.Scale
