module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.DampedRemainderGrid
public import CriticalNS.Iteration.GridSourceScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# 两个主源与局域余项的实际合并

输入为每步构造实际给出的振幅控制和单元误差。
先保留两种余项各自的指数与前系数，最后代入一步的价格目标。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open Damped CriticalNS.Fourier Chart Scale Filter
open scoped Real

variable {E : ℝ → ℝ} {c K T C p κ ρ₀ θ η₀ ε : ℝ}

theorem eventual_source_prices (hE : LipEnergy E) (hc : 0 < c) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4)
    (hρ : 0 < ρ₀) (hθ : θ < forceDecay) (hη : η₀ < stressDecay) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ t : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1/pace.L d γ₁ N n
      let ℓ := wavelength D k
      let I := gridSelection pace T d γ₁ N n ℓ
      let U := amplitudePrice C
      let r := pace.ρ N n
      let P := pace.cellPrice d N n
      let A := 2*orbitBudget U
      let Z := r+P+rawBudget U
      let P₀ := potentialTop I A p hκ none Z
      let Q₀ := potentialOne b γ₂ A hκ Z
      let J := errorConstant Z 0 0 (longConstant b I A p hκ none ρ₀)
      η b γ₂ ≤ ℓ → ℓ < 2*η b γ₂ →
      filteredForce n r P (switchBudget U) + remainderForce n k E c b a D (η b γ₁) K ρ₀ P₀ Q₀ J t <
        switchForceBase U * m N n ^ 2 + ε * b^(-θ) ∧
      filteredStress n r P (switchBudget U) * ℓ +
          remainderStress n k E c b a D (η b γ₁) K ρ₀ P₀ Q₀ J t <
        switchStressBase U * m N n ^ 4 * η b γ₂ + ε * b^(-η₀) := by
  let d := 1+supEnergy E
  have hu := amplitudePrice_nonneg hC
  filter_upwards [eventual_remainder_uncut (pace := pace) hE hc hK hT hu (by norm_num : (0:ℝ) ≤ 2)
      hp hκ₀ hκ hρ 0 0 hθ hη hε,
    pace.eventually_cellPrice_small d zero_lt_one,eventual_filtered_grid (pace := pace) d hu] with N h hP hf
  intro n k t _ b a D ℓ I U r P A Z P₀ Q₀ J hℓ hℓ'
  have h₀ : 0 ≤ r + P := add_nonneg (pace.ρ_pos N n).le (pace.cellPrice_nonneg d N n)
  have h₁ : r+P ≤ 2 := by linarith [show r ≤ 1 from pace.ρ_le_one N n,show P < 1 from hP n]
  obtain ⟨hf₀,hs₀⟩ := hf n ((η_pos (pace.B_pos N n) _).trans_le hℓ) hℓ'
  obtain ⟨hf₁,hs₁⟩ := h n k U (r+P) t hℓ hu h₀ (by simp [U]) (by simpa only [pow_zero,mul_one] using h₁)
  exact ⟨add_lt_add_of_le_of_lt hf₀ hf₁,add_lt_add_of_le_of_lt hs₀ hs₁⟩

theorem eventual_step_prices (hE : LipEnergy E) (hc : 0 < c) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (hρ : 0 < ρ₀) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ t : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1/pace.L d γ₁ N n
      let ℓ := wavelength D k
      let I := gridSelection pace T d γ₁ N n ℓ
      let U := amplitudePrice C
      let r := pace.ρ N n
      let P := pace.cellPrice d N n
      let A := 2*orbitBudget U
      let Z := r+P+rawBudget U
      let P₀ := potentialTop I A p hκ none Z
      let Q₀ := potentialOne b γ₂ A hκ Z
      let J := errorConstant Z 0 0 (longConstant b I A p hκ none ρ₀)
      η b γ₂ ≤ ℓ → ℓ < 2*η b γ₂ →
      filteredForce n r P (switchBudget U) + remainderForce n k E c b a D (η b γ₁) K ρ₀ P₀ Q₀ J t ≤
        (switchForceBase U + 1) * m N n ^ 2 ∧
      filteredStress n r P (switchBudget U) * ℓ +
          remainderStress n k E c b a D (η b γ₁) K ρ₀ P₀ Q₀ J t ≤
        (switchStressBase U + 1) * m N n ^ 4 * η b γ₂ := by
  filter_upwards [eventual_source_prices (pace := pace) hE hc hK hT hC hp hκ₀ hκ hρ
    forceDecay_pos γ₂_lt_stressDecay zero_lt_one,
    eventually_ge_atTop (2:ℕ)] with N h hN
  intro n k t _ b a D ℓ I U r P A Z P₀ Q₀ J hℓ hℓ'
  have hx := adv_m_ge_one hN n
  obtain ⟨hf,hs⟩ := h n k t hℓ hℓ'
  refine ⟨hf.le.trans ?_,hs.le.trans ?_⟩
  · rw [add_mul,one_mul,neg_zero,Real.rpow_zero,one_mul]
    exact add_le_add le_rfl (one_le_pow₀ hx)
  rw [add_mul,add_mul,one_mul,one_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_left (η_pos (pace.B_pos N n) γ₂).le (one_le_pow₀ hx))

end CriticalNS.Scheme
