module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.DampedPriceBudget
public import CriticalNS.Iteration.DampedGridBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 时间修正的多项式损失

若格输入 A+U 的次数为 k，二次项损失 2k+44 次，单带求和损失 k+48 次。
截时的附加 log B 只在后一项增加 3 次。偏移量同时适用于全部步数和全部末波长。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

variable (pace : Pace)

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter
open scoped ENNReal Real

variable {D B ρ A U W S H J J₀ M N x p c : ℝ} {k r : ℕ}

theorem bandFactor_grow (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (hρ : 0 ≤ ρ)
    (hH : 0 ≤ H) (hx : 1 ≤ x) (hJ : J ≤ J₀*x) :
    bandFactor p hc ρ H J ≤ bandFactor p hc ρ H J₀ * x := by
  have h₁ := longFactor_nonneg hp hc₀ hc hρ
  have h₂ := shortErrorFactor_nonneg
  have h₃ := topFactor_nonneg p hc
  have h₄ := curlPrice_nonneg hρ h₃ (oneFactor_nonneg hc)
  have h₅ := fineValue_nonneg
  have h₆ := fineSlope_nonneg
  have hm : max H J ≤ max H J₀ * x := by
    rw [max_mul_of_nonneg _ _ (zero_le_one.trans hx)]
    exact max_le_max (le_mul_of_one_le_right hH hx) hJ
  have he : errorFactor p hc ρ H J ≤ errorFactor p hc ρ H J₀ * x := by
    rw [errorFactor,errorFactor,add_mul,add_mul]
    exact add_le_add (add_le_add hm (le_mul_of_one_le_right h₁ hx)) (le_mul_of_one_le_right h₂ hx)
  unfold bandFactor publicBandConstant
  rw [add_mul (a := _ + _),add_mul (a := (1+√2)*_)]
  refine add_le_add (add_le_add ?_ (le_mul_of_one_le_right (by positivity) hx))
    (le_mul_of_one_le_right (by positivity) hx)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

def quadraticFactor (S W p : ℝ) (hc : c < 1/4) :=
  squareFactor p hc * W^2 * S^11

def linearFactor (S W p : ℝ) (hc : c < 1/4) (ρ H J : ℝ) :=
  (4/Real.log 2 * bandFactor p hc ρ H J) * W * S^12

theorem quadraticFactor_nonneg (hS : 0 ≤ S) (W p : ℝ) (hc : c < 1/4) :
    0 ≤ quadraticFactor S W p hc :=
  mul_nonneg (mul_nonneg (squareFactor_nonneg p hc) (sq_nonneg W)) (pow_nonneg hS 11)

theorem linearFactor_nonneg (S : ℝ) (hW : 0 ≤ W) (hp : 0 < p) (hc₀ : 0 < c)
    (hc : c < 1/4) (hρ : 0 ≤ ρ) (hH : 0 ≤ H) (J : ℝ) : 0 ≤ linearFactor S W p hc ρ H J := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hf := bandFactor_nonneg hp hc₀ hc hρ hH J
  unfold linearFactor
  positivity

theorem errorBudget_polynomial (hD : 4 ≤ D) (hx : 1 ≤ x)
    (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (hH : 0 ≤ H)
    (hlog : Real.log D ≤ S * x^4) (hWU : A + U ≤ W * x^k) (hJ : J ≤ J₀*x^r) :
    errorBudget D A U p hc ρ H J ≤ quadraticFactor S W p hc * x^(2*k+44) +
      linearFactor S W p hc ρ H J₀ * x^(r+k+48) := by
  have h := zero_le_one.trans hx
  have hL := zero_le_one.trans (log_ge_one hD)
  have he := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hf := bandFactor_nonneg hp hc₀ hc hρ hH J₀
  refine add_le_add ?_ ?_
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg hA hU) hWU 2) (squareFactor_nonneg p hc))
      (pow_le_pow_left₀ hL hlog 11) (by positivity)
      (mul_nonneg (squareFactor_nonneg _ _) (sq_nonneg _))).trans_eq ?_
    unfold quadraticFactor
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
    ring
  · have hb := bandFactor_grow hp hc₀ hc hρ hH (one_le_pow₀ hx) hJ
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hb
      (by positivity : 0 ≤ 4/Real.log 2)) hWU (by positivity) (by positivity))
      (pow_le_pow_left₀ hL hlog 12) (by positivity) (by positivity)).trans_eq ?_
    unfold linearFactor
    rw [mul_pow,← pow_mul]
    ring

theorem publicError_polynomial {L ℓ : ℝ} (hℓ : 0 < ℓ) (hr : L / ℓ ≤ D^2) (hD : 4 ≤ D)
    (hx : 1 ≤ x) (hB : 1 ≤ B) (hρ : 0 ≤ ρ)
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hlog : Real.log D ≤ S * x^4) (hWU : A+U ≤ W * x^k)
    (hM : M ≤ H*A) (hN : N ≤ J * x^r * A * Real.log D ^ 11) (T : Option ℝ) :
    let P := potentialTop D A p hc T U
    let Q := potentialOne B Scale.γ₂ A hc U
    let K := errorConstant U M N (longConstant B D A p hc T ρ)
    publicErrorConstant L ℓ ρ P Q K ≤ quadraticFactor S W p hc * x^(2*k+44) +
      linearFactor S W p hc ρ H J * x^(r+k+48) := by
  have h := zero_le_one.trans hx
  exact (publicErrorConstant_log hℓ hr hD hB hρ hA hU hp hc₀ hc hH
    (by positivity : 0 ≤ J * x^r) hM hN T).trans
      (errorBudget_polynomial hD hx hρ hA hU hW hp hc₀ hc hH hlog hWU le_rfl)

theorem two_polynomials_small {θ ε C₁ C₂ : ℝ} (hθ : 0 < θ) (hε : 0 < ε) (h₁ : 0 ≤ C₁)
    (h₂ : 0 ≤ C₂) (i j : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      C₁ * Scale.m N n ^ i + C₂ * Scale.m N n ^ j ≤ ε * pace.B N n ^ θ := by
  filter_upwards [pace.polynomial_rpow_lt hθ h₁ (i : ℝ) (half_pos hε),
    pace.polynomial_rpow_lt hθ h₂ (j : ℝ) (half_pos hε)] with N hi hj
  intro n
  have hb := pace.B_pos N n
  have he := add_lt_add (hi n) (hj n)
  rw [Real.rpow_natCast,Real.rpow_natCast,← add_mul,add_halves,Real.rpow_neg hb.le,
    ← div_eq_mul_inv,div_lt_iff₀ (Real.rpow_pos_of_pos hb θ)] at he
  exact he.le

end CriticalNS.Damped

namespace CriticalNS.Scale

open CriticalNS.Damped CriticalNS.Scheme Set Filter

variable {d g T θ ε ρ₀ W H J p c : ℝ}

theorem eventual_publicError (hT : 0 ≤ T) (hd : 0 < d) (hg : 0 ≤ g)
    (hθ : 0 < θ) (hε : 0 < ε) (hρ : 0 ≤ ρ₀) (hW : 0 ≤ W)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (hH : 0 ≤ H) (hJ : 0 ≤ J) (k r : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ A U M₀ N₀ : ℝ, ∀ T₀ : Option ℝ,
      let b := pace.B N n
      let D := gridSelection pace T d g N n ℓ
      let P₀ := potentialTop D A p hc T₀ U
      let Q₀ := potentialOne b γ₂ A hc U
      let K := errorConstant U M₀ N₀ (longConstant b D A p hc T₀ ρ₀)
      b ^ (-γ₂) ≤ ℓ → 0 ≤ A → 0 ≤ U → A+U ≤ W * m N n ^ k →
      M₀ ≤ H*A → N₀ ≤ J * m N n ^ r * A * Real.log D ^ 11 →
      publicErrorConstant (1/pace.L d g N n) ℓ ρ₀ P₀ Q₀ K ≤ ε * b^θ := by
  have hS := selectionScale_pos T d hg
  have h₁ := quadraticFactor_nonneg hS.le W p hc
  have h₂ := linearFactor_nonneg (selectionScale T d g) hW hp hc₀ hc hρ hH J
  filter_upwards [eventually_log_selection (pace := pace) hT hd hg,eventually_m (eventually_ge_atTop (1:ℝ)),
    two_polynomials_small (pace := pace) hθ hε h₁ h₂ (2*k+44) (r+k+48)] with N hlog hm hsmall
  intro n ℓ A U M₀ N₀ T₀ b D P₀ Q₀ K hℓ hA hU hWU hM hN
  have hb := pace.B_pos N n
  have hL := pace.L_pos hd g N n
  have hℓ' := (Real.rpow_pos_of_pos hb _).trans_le hℓ
  have hD := selectionP_bounds hb.le (one_div_pos.mpr hL) hℓ'
    (timeCells (T/spacing (pace.B N n) (pace.δ d g N n))).card
  exact (publicError_polynomial hℓ' hD.2.2 hD.1 (hm n) (pace.B_ge_one N n) hρ hA hU hW hp hc₀ hc hH
    hJ (hlog n ℓ hℓ) hWU hM hN T₀).trans (hsmall n)

end CriticalNS.Scale
