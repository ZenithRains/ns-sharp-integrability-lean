module

public import CriticalNS.Iteration.RateDepth
public import CriticalNS.Iteration.DampedLogBudget
public import CriticalNS.Correction.CellGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# 实际网格的联合尺度

在原坐标的时间半长度 T 上选格，两端各加两格。格数和空间覆盖
共同受 1/spacing 控制，不把格数本身放到误差系数中。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open CriticalNS.Damped CriticalNS.Scheme Set Filter

variable {b l ℓ T d g : ℝ} {N n : ℕ}

theorem spacing_inverse (hb : 0 < b) (hl : 0 < l) :
    (spacing b (b*l))⁻¹ = (b * (1/l))^2 := by
  unfold spacing
  field_simp

theorem grid_selection_le (hb : 1 ≤ b) (hl : 0 < l) (hl₁ : l ≤ 1) (hT : 0 ≤ T)
    (hℓ : b ^ (-γ₂) ≤ ℓ) :
    selectionP (timeCells (T / spacing b (b*l))).card b (1/l) ℓ ≤
      (20+2*T) / spacing b (b*l) := by
  have hb' := zero_lt_one.trans_le hb
  have ha := spacing_pos hb' (mul_pos hb' hl)
  have hD := (one_le_div hl).mpr hl₁
  have h₀ := one_le_mul_of_one_le_of_one_le hb hD
  have h₁ : b*(1/l) ≤ (spacing b (b*l))⁻¹ :=
    (le_self_pow₀ h₀ (by decide : (2:ℕ) ≠ 0)).trans_eq (spacing_inverse hb' hl).symm
  have h₂ := (le_mul_of_one_le_right hb'.le hD).trans h₁
  have h₃ := (le_mul_of_one_le_left (zero_le_one.trans hD) hb).trans h₁
  have h₄ : ℓ⁻¹ ≤ b := (inv_le_of_cutoff hb' hℓ).trans
    ((Real.rpow_le_rpow_of_exponent_le hb (by linarith [γ₂_lt_one_fifteenth] : γ₂ ≤ 1)).trans_eq (Real.rpow_one b))
  have hc := timeCells_card (div_nonneg hT ha.le)
  rw [selectionP,add_div,mul_div_assoc,div_eq_mul_inv 20]
  linarith

def selectionScale (T d g : ℝ) :=
  |Real.log (20+2*T)| + 2*|Real.log d| + 2*g + 4

theorem selectionScale_pos (T d : ℝ) (hg : 0 ≤ g) : 0 < selectionScale T d g := by
  unfold selectionScale
  positivity

def gridSelection (T d g : ℝ) (N n : ℕ) (ℓ : ℝ) :=
  selectionP (timeCells (T / spacing (pace.B N n) (pace.δ d g N n))).card
    (pace.B N n) (1/pace.L d g N n) ℓ

theorem log_selection (hT : 0 ≤ T) (hd : 0 < d) (hg : 0 ≤ g)
    (hm : 1 ≤ m N n) (hl : pace.L d g N n ≤ 1)
    (hℓ : (pace.B N n) ^ (-γ₂) ≤ ℓ) :
    Real.log (gridSelection pace T d g N n ℓ) ≤ selectionScale T d g * m N n ^ 4 := by
  have hb := pace.B_pos N n
  have ha := spacing_pos hb (pace.δ_pos hd g N n)
  have hl' := pace.L_pos hd g N n
  have hℓ' := (Real.rpow_pos_of_pos hb _).trans_le hℓ
  have hi := grid_selection_le (pace.B_ge_one N n) hl' hl hT hℓ
  rw [pace.B_mul_L] at hi
  have hp : 0 < gridSelection pace T d g N n ℓ := by
    unfold gridSelection selectionP
    positivity
  have he := Real.log_le_log hp hi
  rw [Real.log_div (by positivity) ha.ne'] at he
  replace he := he.trans (sub_le_sub_left (pace.log_spacing_lower hd hg N n) _)
  have h1 := one_le_pow₀ hm (n := 4)
  have h3 : m N n ^ 3 ≤ m N n ^ 4 := pow_le_pow_right₀ hm (by decide)
  have hP : P (m N n) - P N ≤ m N n ^ 4 :=
    (sub_le_self _ (sq_nonneg _)).trans (P_bound hm)
  have hC : 0 ≤ |Real.log (20+2*T)| + 2 * |Real.log d| := by positivity
  unfold selectionScale
  linarith [le_abs_self (Real.log (20+2*T)),neg_le_abs (Real.log d),
    mul_le_mul_of_nonneg_left hP hg,mul_le_mul_of_nonneg_left h1 hC]

theorem eventually_log_selection (hT : 0 ≤ T) (hd : 0 < d) (hg : 0 ≤ g) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ : ℝ, (pace.B N n) ^ (-γ₂) ≤ ℓ →
      Real.log (gridSelection pace T d g N n ℓ) ≤ selectionScale T d g * m N n ^ 4 := by
  filter_upwards [eventually_m (eventually_ge_atTop (1:ℝ)),pace.eventually_B (eventually_ge_atTop d)]
    with N hm hb
  intro n ℓ hℓ
  have hl : pace.L d g N n ≤ 1 := (div_le_one (pace.B_pos N n)).mpr ((pace.δ_le_start hd hg N n).trans (hb n))
  exact log_selection (pace := pace) hT hd hg (hm n) hl hℓ

end CriticalNS.Scale
