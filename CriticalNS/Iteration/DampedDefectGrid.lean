module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.DampedDefectScale
public import CriticalNS.Iteration.DampedLinearScale
public import CriticalNS.Iteration.DampedOrbitBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 真实时间网格上的局域误差

可以任意指定两个严格指数余量和任意小的前系数。
无截时额外次数为零，截时在逐带求和中多付 log B。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open CriticalNS.Fourier Damped CriticalNS.Scheme Set Filter
open scoped Real

variable {A X Y C θ η₀ ε : ℝ}

theorem eventually_defect_bound (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (hθ : θ < forceDecay) (hη : η₀ < stressDecay) (hε : 0 < ε) (j r : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ D ℓ ρ P₀ Q₀ J : ℝ,
      let b := pace.B N n
      η b γ₂ ≤ ℓ → ℓ ≤ D → lerayDepth D ℓ ≤ A * m N n ^ 4 →
      0 ≤ ρ → 0 ≤ P₀ → 0 ≤ Q₀ → 0 ≤ J →
      P₀ ≤ X * m N n ^ (j+44) → Q₀ ≤ Y * m N n ^ j →
      Fintype.card (Bands D ℓ) * publicBandConstant ρ P₀ Q₀ J ≤ C * m N n ^ (r+j+48) →
      defectForce D ℓ b ρ P₀ Q₀ J n < ε * b^(-θ) ∧
      defectStress D ℓ b ρ P₀ Q₀ J n < ε * b^(-η₀) := by
  let Z := projectedProduct A X (max Y (π*4/3*X))
  have hZ : 0 ≤ Z := projectedProduct_nonneg hA hX (le_max_of_le_left hY)
  have hf := mul_nonneg activeForceBase_nonneg hC
  have hs := mul_nonneg activeStressBase_nonneg hC
  have hw := mul_nonneg (mul_nonneg hZ (sqrtBandFactor_pos 0).le) (sqrtBandFactor_pos 1).le
  have hm := mul_nonneg hZ (sq_nonneg (sqrtBandFactor 0))
  have hθ' : θ < squareForceDecay := hθ.trans forceDecay_lt_squareForceDecay
  have hη' : η₀ < squareMassDecay := hη.trans stressDecay_lt_squareMassDecay
  filter_upwards [eventually_ge_atTop (2:ℕ),
    eventually_polynomial_decay (pace := pace) hθ hf (half_pos hε) (r+j+50),
    eventually_polynomial_decay (pace := pace) hη hs (half_pos hε) (r+j+52),
    eventually_polynomial_decay (pace := pace) hθ' hw (half_pos hε) (2*j+108),
    eventually_polynomial_decay (pace := pace) hη' hm (half_pos hε) (2*j+108)] with N hN h₀ h₁ h₂ h₃
  intro n D ℓ ρ P₀ Q₀ J b hℓ hℓD hdepth hρ hp hq hj hP hQ hc
  obtain ⟨hF,hS⟩ := defect_polynomial hN (pace.B_ge_one N n) hℓ hℓD hA hdepth hρ hp hq hj hX hP hQ hc
  have h₄ := add_lt_add (h₀ n) (h₂ n)
  have h₅ := add_lt_add (h₁ n) (h₃ n)
  rw [← add_mul,add_halves] at h₄ h₅
  exact ⟨hF.trans_lt h₄,hS.trans_lt h₅⟩

variable {T d g W p c ρ H K : ℝ}

theorem eventual_defect (hT : 0 ≤ T) (hd : 0 < d) (hg : 0 ≤ g)
    (hθ : θ < forceDecay) (hη : η₀ < stressDecay) (hε : 0 < ε)
    (hρ : 0 < ρ) (hW : 0 ≤ W) (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (j r : ℕ) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ A U M V : ℝ, ∀ T₀ : Option ℝ,
      let b := pace.B N n
      let D := 1/pace.L d g N n
      let ℓ := D/2^k
      let S := gridSelection pace T d g N n ℓ
      let P₀ := potentialTop S A p hc T₀ U
      let Q₀ := potentialOne b γ₂ A hc U
      let J := errorConstant U M V (longConstant b S A p hc T₀ ρ)
      η b γ₂ ≤ ℓ → 0 ≤ A → 0 ≤ U → A+U ≤ W * m N n ^ j →
      0 ≤ M → M ≤ H*A → V ≤ K * m N n ^ r * A * Real.log S ^ 11 →
      defectForce D ℓ b ρ P₀ Q₀ J n < ε * b^(-θ) ∧
      defectStress D ℓ b ρ P₀ Q₀ J n < ε * b^(-η₀) := by
  have hγ := (γ₁_pos.trans γ₁_lt_γ₂).le
  have ha := (depthCost_pos d hg hγ).le
  have hx : 0 ≤ topScale T d g W p hc := mul_nonneg (mul_nonneg (topFactor_nonneg p hc) hW)
    (pow_nonneg (selectionScale_pos T d hg).le _)
  have hy : 0 ≤ oneScale W hc := mul_nonneg (oneFactor_nonneg hc) hW
  have hz := linearFactor_nonneg (selectionScale T d g) hW hp hc₀ hc hρ.le hH K
  filter_upwards [eventually_defect_bound (pace := pace) ha hx hy hz hθ hη hε j r,
    eventual_time_coefficients (pace := pace) hT hd hg hW hp hc₀ hc j,
    eventually_log_selection (pace := pace) hT hd hg,eventually_ge_atTop (2:ℕ)] with N h hu hl hN
  intro n k A U M V T₀ b D ℓ S P₀ Q₀ J hℓ hA hU hWU hm hM hV
  have hb := pace.B_pos N n
  have hm₁ := adv_m_ge_one hN n
  have hD : 0 < D := one_div_pos.mpr (pace.L_pos hd _ _ _)
  have hℓ' := (η_pos hb γ₂).trans_le hℓ
  have hS : 4 ≤ S ∧ _ := selectionP_bounds hb.le hD hℓ'
    (timeCells (T/spacing b (pace.δ d g N n))).card
  have hB := pace.B_ge_one N n
  have hj : 0 ≤ J := errorConstant_nonneg hU hm (longConstant_nonneg hB hA hp hc₀ hc hρ S T₀) V
  have hpq := hu n ℓ A U T₀ hℓ hA hU hWU
  exact h n D ℓ ρ P₀ Q₀ J hℓ (wavelength_le hD.le k)
    (lerayDepth_step (pace := pace) hd hg hγ hm₁ hℓ) hρ.le (potentialTop_nonneg S hA hp hc T₀ hU)
    (potentialOne_nonneg hb γ₂ hA hc₀ hc hU) hj hpq.1 hpq.2.1
    (band_count_polynomial hℓ' hS.2.2 hS.1 hm₁ hB hρ.le hA hU hW hp hc₀ hc hH hK
      (hl n ℓ hℓ) hWU hM hV T₀)

end CriticalNS.Scale
namespace CriticalNS.Scheme

open CriticalNS.Fourier Damped Scale Set Filter
open scoped Real

variable {T d g U₀ M₀ p c ρ C θ η₀ ε : ℝ}

theorem eventual_defect_uncut (hT : 0 ≤ T) (hd : 0 < d) (hg : 0 ≤ g)
    (hθ : θ < forceDecay) (hη : η₀ < stressDecay) (hε : 0 < ε)
    (hρ : 0 < ρ) (hu : 0 ≤ U₀) (hm : 0 ≤ M₀)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (i j : ℕ) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ U M : ℝ,
      let b := pace.B N n
      let D := 1/pace.L d g N n
      let ℓ := D/2^k
      let S := gridSelection pace T d g N n ℓ
      let A := 2*orbitBudget U
      let Z := M+rawBudget U
      let P₀ := potentialTop S A p hc none Z
      let Q₀ := potentialOne b γ₂ A hc Z
      let J := errorConstant Z 0 0 (longConstant b S A p hc none ρ)
      η b γ₂ ≤ ℓ → 0 ≤ U → 0 ≤ M → U ≤ U₀ * m N n ^ i → M ≤ M₀ * m N n ^ j →
      defectForce D ℓ b ρ P₀ Q₀ J n < ε * b^(-θ) ∧
      defectStress D ℓ b ρ P₀ Q₀ J n < ε * b^(-η₀) := by
  filter_upwards [eventual_defect (pace := pace) hT hd hg hθ hη hε hρ (timeInputCost_nonneg hu hm)
    hp hc₀ hc le_rfl le_rfl (max i j) 0,eventually_ge_atTop (2:ℕ)] with N h hN
  intro n k U M b D ℓ S A Z P₀ Q₀ J hℓ hU hM h₁ h₂
  exact h n k A Z 0 0 none hℓ (mul_nonneg zero_le_two (orbitBudget_nonneg hU))
    (add_nonneg hM (rawBudget_nonneg hU))
    (timeInput_polynomial (adv_m_ge_one hN n) hU hu hm h₁ h₂) le_rfl (by simp) (by simp)

end CriticalNS.Scheme
