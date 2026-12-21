module

public import Hexagon.RateUnits
public import Hexagon.DampedRemainder
public import Hexagon.DampedDefectGrid
public import Hexagon.AdvectionGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# 局域化余项在全部网格上的联合估计

保证延拓半径覆盖末波长，静止区也成立。
两个交换子之和可取任意小于 1/2 的指数。合入逐带投影误差及局域平方后，
力与应力分别可取任意小于 2/25 与 9/100 的指数。
-/

@[expose] public section
noncomputable section
namespace Hexagon

variable (pace : Pace)

open Damped Hexagon.Fourier Hexagon.Positive Scale Filter
open scoped Real

variable {E : ℝ → ℝ} {c K T U₀ M₀ p κ ρ θ η₀ ε : ℝ}

namespace Scale

theorem eventual_remainder_geometry (hE : LipEnergy E) (hc : 0 < c) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let q := η b γ₁
      let R := extendedRadius E c b a q
      5*q ≤ 2 ∧ a*q ≤ d ∧ (∀ t, 1 ≤ R t) ∧
        (∀ ℓ, ℓ ≤ 2*η b γ₂ → ∀ t, ℓ ≤ R t) ∧
        (∀ t, 2 ≤ energyTime E b a t → 2*√b ≤ shellRadius E c b a t) := by
  let d := 1+supEnergy E
  have hd : 0 < d := start_pos hE
  have h₀ : 0 < c / √d := by positivity
  have h₁ := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1999/2000)
  filter_upwards [pace.eventually_η_small γ₁_pos,eventual_active_radius (pace := pace) hE hc,
    pace.eventually_B (h₁.eventually (eventually_ge_atTop (2/(c/√d))))] with N hq hr hw
  intro n _ b a q R
  have hR (t) : 2 ≤ R t := ((div_le_iff₀' h₀).mp (hw n)).trans
    (extended_power_step (pace := pace) hE hc N n t)
  refine ⟨by linarith [show q ≤ 1/16 from hq n],?_,fun t => one_le_two.trans (hR t),?_,
    fun t ht => (hr n t ht).2.1⟩
  · exact (pace.δ_succ d γ₁ N n).symm.trans_le (pace.δ_le_start hd γ₁_pos.le N (n+1))
  intro ℓ hℓ t
  exact hℓ.trans ((mul_le_of_le_one_right zero_le_two
    (η_le_one (pace.B_ge_one N n) (γ₁_pos.trans γ₁_lt_γ₂).le)).trans (hR t))

theorem eventual_commutator_grid (hE : LipEnergy E) (hc : 0 < c) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hu : 0 ≤ U₀) (hm : 0 ≤ M₀)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (i j : ℕ)
    (hθ : θ < 1/2) (hη : η₀ < 1/2) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ U M t : ℝ, ∀ H : Option ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1/pace.L d γ₁ N n
      let ℓ := D/2^k
      let R := extendedRadius E c b a (η b γ₁) t
      let S := gridSelection pace T d γ₁ N n ℓ
      let P₀ := potentialTop S (2*orbitBudget U) p hκ H (M+rawBudget U)
      let Q₀ := potentialOne b γ₂ (2*orbitBudget U) hκ (M+rawBudget U)
      let V := localAdvPrice n E c b a D ℓ P₀ Q₀ t
      η b γ₂ ≤ ℓ → 0 ≤ U → 0 ≤ M → U ≤ U₀ * m N n ^ i → M ≤ M₀ * m N n ^ j →
      linearForceFactor n c K P₀ Q₀ * linearForceSeries b R k + V < ε * b^(-θ) ∧
      linearStressFactor n c K P₀ Q₀ * linearStressSeries b R + V < ε * b^(-η₀) := by
  have hL := eventual_linear_grid (pace := pace) hE hc hK hT hu hm hp hκ₀ hκ i j
    (hθ.trans (by norm_num)) (hη.trans (by norm_num)) (half_pos hε)
  have hV := eventual_advection_grid (pace := pace) hE hc hT hu hm hp hκ₀ hκ i j
    (max_lt hθ hη) (half_pos hε)
  filter_upwards [hL,hV] with N hl hv
  intro n k U M t H d b a D ℓ R S P₀ Q₀ V hℓ hU hM h₁ h₂
  have hb : 0 < b := pace.B_pos N n
  have hb₁ : 1 ≤ b := pace.B_ge_one N n
  have hV' : V < ε/2 * b^(-max θ η₀) := by
    unfold V localAdvPrice
    split
    next h => exact hv n k U M t H h.le hℓ hU hM h₁ h₂
    next => positivity
  have hj {x : ℝ} (hx : x ≤ max θ η₀) : V < ε/2 * b^(-x) :=
    hV'.trans_le (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb₁
      (neg_le_neg hx)) (half_pos hε).le)
  obtain ⟨hF,hS⟩ := hl n k U M t H hℓ hU hM h₁ h₂
  have h₃ := add_lt_add hF (hj (le_max_left _ _))
  have h₄ := add_lt_add hS (hj (le_max_right _ _))
  rw [← add_mul,add_halves] at h₃ h₄
  exact ⟨h₃,h₄⟩

end Scale
namespace Positive

theorem eventual_remainder_uncut (hE : LipEnergy E) (hc : 0 < c) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hu : 0 ≤ U₀) (hm : 0 ≤ M₀)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (hρ : 0 < ρ) (i j : ℕ)
    (hθ : θ < 2/25) (hη : η₀ < 9/100) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ U M t : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1/pace.L d γ₁ N n
      let ℓ := D/2^k
      let S := gridSelection pace T d γ₁ N n ℓ
      let A := 2*orbitBudget U
      let Z := M+rawBudget U
      let P₀ := potentialTop S A p hκ none Z
      let Q₀ := potentialOne b γ₂ A hκ Z
      let J := errorConstant Z 0 0 (longConstant b S A p hκ none ρ)
      η b γ₂ ≤ ℓ → 0 ≤ U → 0 ≤ M → U ≤ U₀ * m N n ^ i → M ≤ M₀ * m N n ^ j →
      remainderForce n k E c b a D (η b γ₁) K ρ P₀ Q₀ J t < ε * b^(-θ) ∧
      remainderStress n k E c b a D (η b γ₁) K ρ P₀ Q₀ J t < ε * b^(-η₀) := by
  filter_upwards [eventual_commutator_grid (pace := pace) hE hc hK hT hu hm hp hκ₀ hκ i j
      (hθ.trans (by norm_num)) (hη.trans (by norm_num)) (half_pos hε),
    eventual_defect_uncut (pace := pace) hT (start_pos hE) γ₁_pos.le hθ hη (half_pos hε) hρ hu hm
      hp hκ₀ hκ i j] with N h₀ h₁
  intro n k U M t d b a D ℓ S A Z P₀ Q₀ J hℓ hU hM h₂ h₃
  obtain ⟨hF,hS⟩ := h₀ n k U M t none hℓ hU hM h₂ h₃
  obtain ⟨hf,hs⟩ := h₁ n k U M hℓ hU hM h₂ h₃
  have h₄ := add_lt_add hF hf
  have h₅ := add_lt_add hS hs
  rw [← add_mul,add_halves] at h₄ h₅
  exact ⟨h₄,h₅⟩

theorem eventual_remainder_capped {C : ℝ} (hE : LipEnergy E) (hc : 0 < c) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hu : 0 ≤ U₀) (hm : 0 ≤ M₀)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (hρ : 0 < ρ)
    (hC : 0 ≤ C) (cE : ℝ) (i j : ℕ)
    (hθ : θ < 2/25) (hη : η₀ < 9/100) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ U M t : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1/pace.L d γ₁ N n
      let ℓ := D/2^k
      let S := gridSelection pace T d γ₁ N n ℓ
      let A := 2*orbitBudget U
      let Z := M+rawBudget U
      let P₀ := potentialTop S A p hκ (some 1) Z
      let Q₀ := potentialOne b γ₂ A hκ Z
      let H := prefixOneConstant b γ₂ A (cutoffVariation/2) hκ 3
      let V := cutoffHigh b S A p hκ C cE
      let J := errorConstant Z H V (longConstant b S A p hκ (some 1) ρ)
      η b γ₂ ≤ ℓ → 0 ≤ U → 0 ≤ M → U ≤ U₀ * m N n ^ i → M ≤ M₀ * m N n ^ j →
      remainderForce n k E c b a D (η b γ₁) K ρ P₀ Q₀ J t < ε * b^(-θ) ∧
      remainderStress n k E c b a D (η b γ₁) K ρ P₀ Q₀ J t < ε * b^(-η₀) := by
  filter_upwards [eventual_commutator_grid (pace := pace) hE hc hK hT hu hm hp hκ₀ hκ i j
      (hθ.trans (by norm_num)) (hη.trans (by norm_num)) (half_pos hε),
    eventual_defect_capped (pace := pace) hT (start_pos hE) γ₁_pos.le hθ hη (half_pos hε) hρ hu hm
      hp hκ₀ hκ hC cE i j] with N h₀ h₁
  intro n k U M t d b a D ℓ S A Z P₀ Q₀ H V J hℓ hU hM h₂ h₃
  obtain ⟨hF,hS⟩ := h₀ n k U M t (some 1) hℓ hU hM h₂ h₃
  obtain ⟨hf,hs⟩ := h₁ n k U M hℓ hU hM h₂ h₃
  have h₄ := add_lt_add hF hf
  have h₅ := add_lt_add hS hs
  rw [← add_mul,add_halves] at h₄ h₅
  exact ⟨h₄,h₅⟩

end Positive
end Hexagon
