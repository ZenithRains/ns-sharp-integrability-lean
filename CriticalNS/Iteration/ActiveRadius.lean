module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.DampedLinearScale
public import CriticalNS.Iteration.LocalAdvection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 把活动条件换成统一的半径比较。波长和半径的直接比较只用于有上截断的最低波长。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Set Filter
open scoped Real

variable {E : ℝ → ℝ} {N n : ℕ} {c b R κ ℓ : ℝ}

def activeSlope (E : ℝ → ℝ) (c : ℝ) := √(2*c^2 / (1+supEnergy E))

theorem activeSlope_pos (hE : LipEnergy E) (hc : 0 < c) : 0 < activeSlope E c :=
  Real.sqrt_pos.mpr (div_pos (by positivity) (start_pos hE))

theorem active_radius_step (hE : LipEnergy E) (hc : 0 < c) (N n : ℕ) (t : ℝ) :
    let d := 1+supEnergy E
    let b := pace.B N n
    let a := pace.δ d γ₁ N n
    2 ≤ energyTime E b a t → activeSlope E c * b ≤ shellRadius E c b a t := by
  intro d b a ht
  have hd := start_pos hE
  have hb := pace.B_pos N n
  have ha := pace.δ_pos hd γ₁ N n
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ 2*c^2) ha (pace.δ_le_start hd γ₁_pos.le N n))) hb.le).trans
    (radius_active hE.nonneg hc hb ha ht)

theorem two_sqrt_le_active (hb : 0 < b) (hκ : 0 < κ) (hk : (2/κ)^2 ≤ b)
    (hr : κ*b ≤ R) : 2*√b ≤ R := by
  have h : 2 ≤ κ * √b := by
    rw [mul_comm]
    exact (div_le_iff₀ hκ).mp (Real.le_sqrt_of_sq_le hk)
  exact ((mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg b)).trans_eq
    (by rw [mul_assoc,Real.mul_self_sqrt hb.le])).trans hr

theorem eta_le_sqrt (hb : 1 ≤ b) : η b γ₂ ≤ √b :=
  (η_le_one hb (γ₁_pos.trans γ₁_lt_γ₂).le).trans (Real.one_le_sqrt.mpr hb)

theorem wavelength_le_active (hb : 1 ≤ b) (hℓ : ℓ ≤ 2*η b γ₂)
    (hr : 2*√b ≤ R) : ℓ ≤ R :=
  hℓ.trans ((mul_le_mul_of_nonneg_left (eta_le_sqrt hb) zero_le_two).trans hr)

theorem eventual_active_radius (hE : LipEnergy E) (hc : 0 < c) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ t : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let R := shellRadius E c b a t
      2 ≤ energyTime E b a t → activeSlope E c*b ≤ R ∧ 2*√b ≤ R ∧ η b γ₂ ≤ R := by
  have hk := activeSlope_pos hE hc
  filter_upwards [pace.eventually_B (eventually_ge_atTop ((2 / activeSlope E c)^2))]
    with N hN
  intro n t _ b _ R ht
  have h := active_radius_step (pace := pace) hE hc N n t ht
  have hr := two_sqrt_le_active (pace.B_pos N n) hk (hN n) h
  exact ⟨h,hr,(eta_le_sqrt (pace.B_ge_one N n)).trans ((le_mul_of_one_le_left
    (Real.sqrt_nonneg b) (by norm_num : (1:ℝ) ≤ 2)).trans hr)⟩

end CriticalNS.Scale
