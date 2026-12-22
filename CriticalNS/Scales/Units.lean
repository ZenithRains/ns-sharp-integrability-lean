module

public import CriticalNS.Scales.Budget
public import CriticalNS.Scales.Grid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 归一化速度、时间及物理格长。E 的变化率以一个格长为单位。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


def U (b l : ℝ) : ℝ := √b / l
def timeUnit (b l : ℝ) : ℝ := l / U b l
def τ (b : ℝ) : ℝ := (b * √b)⁻¹
def spacing (b a : ℝ) : ℝ := a^2 / b^4
def η (b g : ℝ) : ℝ := b ^ (-g)
def energyAt (E : ℝ → ℝ) (b a s : ℝ) : ℝ := E (spacing b a * s) / a

variable {d g b l a : ℝ} {N n : ℕ}

theorem U_pos (hb : 0 < b) (hl : 0 < l) : 0 < U b l := by unfold U; positivity
theorem timeUnit_pos (hb : 0 < b) (hl : 0 < l) : 0 < timeUnit b l :=
  div_pos hl (U_pos hb hl)
theorem τ_pos (hb : 0 < b) : 0 < τ b := by unfold τ; positivity
theorem spacing_pos (hb : 0 < b) (ha : 0 < a) : 0 < spacing b a := by unfold spacing; positivity
theorem η_pos (hb : 0 < b) (g : ℝ) : 0 < η b g := Real.rpow_pos_of_pos hb _

theorem U_energy (hb : 0 < b) (hl : 0 < l) :
    U b l ^ 2 * l^3 = b*l := by
  rw [U, div_pow, Real.sq_sqrt hb.le]
  field_simp

theorem U_peak (hb : 0 < b) (l : ℝ) : U b l * (τ b)⁻¹ = b^2/l := by
  rw [U, τ, inv_inv, div_mul_eq_mul_div, ← mul_assoc, mul_comm (√b) b, mul_assoc,
    Real.mul_self_sqrt hb.le, sq]

theorem τ_rpow (hb : 0 < b) : τ b = b ^ (-(3/2:ℝ)) := by
  rw [τ, Real.rpow_neg hb.le, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hb,
    Real.rpow_one, Real.sqrt_eq_rpow]

theorem τ_sq (hb : 0 < b) : b⁻¹ ^ 3 = τ b ^ 2 := by
  rw [τ, inv_pow, inv_pow, mul_pow, Real.sq_sqrt hb.le]
  ring

theorem time_viscosity (hb : 0 < b) (hl : 0 < l) :
    timeUnit b l / l^2 = b ^ (-(1/2:ℝ)) := by
  rw [timeUnit, U, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow]
  field_simp

theorem time_spacing (hb : 0 < b) (hl : 0 < l) :
    τ b * timeUnit b l = spacing b (b*l) := by
  rw [τ, timeUnit, U, spacing]
  have hs := Real.sqrt_pos.mpr hb
  field_simp
  rw [Real.sq_sqrt hb.le]

theorem time_spacing_step (hd : 0 < d) (g : ℝ) (N n : ℕ) :
    τ (B N n) * timeUnit (B N n) (L d g N n) = spacing (B N n) (δ d g N n) := by
  rw [time_spacing (B_pos _ _) (L_pos hd _ _ _), B_mul_L]

theorem energyAt_time (E : ℝ → ℝ) (hb : 0 < b) (ha : 0 < a) (t : ℝ) :
    energyAt E b a (t / spacing b a) = E t / a := by
  rw [energyAt, mul_div_cancel₀ _ (spacing_pos hb ha).ne']

theorem scaled_lipschitz {E : ℝ → ℝ} {K : ℝ≥0} (he : LipschitzWith K E)
    (hb : 0 < b) (ha : 0 < a) (s t : ℝ) :
    |energyAt E b a s - energyAt E b a t| ≤ K * a / b^4 * |s-t| := by
  have h := he.dist_le_mul (spacing b a*s) (spacing b a*t)
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (spacing_pos hb ha)] at h
  rw [energyAt, energyAt, ← sub_div, abs_div, abs_of_pos ha]
  refine (div_le_div_of_nonneg_right h ha.le).trans (le_of_eq ?_)
  rw [spacing]
  field_simp

theorem η_le_one (hb : 1 ≤ b) (hg : 0 ≤ g) : η b g ≤ 1 :=
  (Real.rpow_le_rpow_of_exponent_le hb (neg_nonpos.mpr hg)).trans (Real.rpow_zero b).le

theorem δ_le_start (hd : 0 < d) (hg : 0 ≤ g) (N n : ℕ) : δ d g N n ≤ d := by
  induction n with
  | zero => exact (δ_zero d g N).le
  | succ n ih =>
    rw [δ_succ]
    exact (mul_le_of_le_one_right (δ_pos hd g N n).le (η_le_one (B_ge_one N n) hg)).trans ih

theorem η_tendsto (hg : 0 < g) (N : ℕ) : Tendsto (fun n => η (B N n) g) atTop (𝓝 0) := by
  simp_rw [η, B, ← Real.exp_mul, mul_neg, mul_comm _ g]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop hg ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (m_tendsto N)))

theorem δ_tendsto (hd : 0 < d) (hg : 0 < g) (N : ℕ) :
    Tendsto (δ d g N) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => δ d g N (n+1)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (δ_pos hd _ _ _).le) (fun n => ?_)
      (show Tendsto (fun n => d * η (B N n) g) atTop (𝓝 0) by
        simpa using (η_tendsto hg N).const_mul d)
    rw [δ_succ]
    exact mul_le_mul_of_nonneg_right (δ_le_start hd hg.le N n) (η_pos (B_pos N n) g).le
  exact (tendsto_add_atTop_iff_nat 1).mp ht


theorem eventually_B {Q : ℝ → Prop} (h : ∀ᶠ b in atTop, Q b) :
    ∀ᶠ N in atTop, ∀ n : ℕ, Q (B N n) :=
  eventually_m ((Real.tendsto_exp_atTop.comp (tendsto_pow_atTop (by decide : 3 ≠ 0))).eventually h)

theorem eventually_η_small (hg : 0 < g) :
    ∀ᶠ N in atTop, ∀ n : ℕ, η (B N n) g ≤ 1/16 := by
  have h : Tendsto (fun b : ℝ => η b g) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hg
  exact eventually_B (h.eventually_le_const (by norm_num : (0:ℝ) < 1/16))

theorem scaled_rate {K : ℝ} (hK : 0 ≤ K) (hb : 1 ≤ b)
    (ha : a ≤ d) (hbig : K * d ≤ b^3) (hg : g ≤ 2) :
    K * a / b^4 ≤ √(η b g) := by
  have hbp : 0 < b := by linarith
  have h₁ := (mul_le_mul_of_nonneg_left ha hK).trans hbig
  refine (div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ b^4)).trans ?_
  rw [show b^3 / b^4 = b⁻¹ by field_simp, ← Real.rpow_neg_one, η, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hbp.le]
  exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)

theorem eventually_scaled_lip {E : ℝ → ℝ} {K : ℝ≥0} (he : LipschitzWith K E)
    (hd : 0 < d) (hg : 0 ≤ g) (hg' : g ≤ 2) :
    ∀ᶠ N in atTop, ∀ (n : ℕ) (s t : ℝ),
      |energyAt E (B N n) (δ d g N n) s - energyAt E (B N n) (δ d g N n) t| ≤
        √(η (B N n) g) * |s-t| := by
  have hB : ∀ᶠ b : ℝ in atTop, K * d ≤ b^3 :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_B hB] with N hN
  intro n s t
  exact (scaled_lipschitz he (B_pos N n) (δ_pos hd g N n) s t).trans
    (mul_le_mul_of_nonneg_right
      (scaled_rate K.coe_nonneg (B_ge_one N n) (δ_le_start hd hg N n) (hN n) hg') (abs_nonneg _))

theorem eventually_high {E : ℝ} (he : 0 < E) (hd : 0 < d) (hg : 0 < g) (N : ℕ) :
    ∀ᶠ n in atTop, 2 ≤ E / δ d g N n := by
  filter_upwards [(δ_tendsto hd hg N).eventually_le_const (by positivity : 0 < E/2)] with n hn
  exact (le_div_iff₀ (δ_pos hd g N n)).mpr (by linarith)

theorem eventually_spacing_small (hd : 0 < d) (hg : 0 ≤ g) :
    ∀ᶠ N in atTop, ∀ n : ℕ, spacing (B N n) (δ d g N n) ≤ 1 := by
  have hB : ∀ᶠ b : ℝ in atTop, d^2 ≤ b^4 :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_B hB] with N hN
  intro n
  have hb := B_pos N n
  rw [spacing, div_le_iff₀ (by positivity), one_mul]
  exact (pow_le_pow_left₀ (δ_pos hd g N n).le (δ_le_start hd hg N n) 2).trans (hN n)

theorem P_bound {x : ℝ} (hx : 1 ≤ x) : P x ≤ x^4 := by
  unfold P
  have h : 0 ≤ x * (x-1)/2 := by
    have h₁ : 0 ≤ x-1 := by linarith
    have h₂ : 0 ≤ x := by linarith
    positivity
  exact (pow_le_pow_left₀ h (show x * (x - 1) / 2 ≤ x^2 by nlinarith) 2).trans
    (le_of_eq (by ring))

theorem log_spacing (hd : 0 < d) (g : ℝ) (N n : ℕ) :
    Real.log (spacing (B N n) (δ d g N n)) =
      2 * Real.log d - 2*g*(P (m N n)-P N) - 4 * m N n ^ 3 := by
  rw [spacing, Real.log_div (pow_pos (δ_pos hd g N n) _).ne'
    (pow_pos (B_pos N n) _).ne', Real.log_pow, Real.log_pow, δ,
    Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp, B, Real.log_exp]
  push_cast
  ring


theorem log_grid_bound {T : ℝ} (hT : 0 ≤ T) (hd : 0 < d) (hg : 0 ≤ g)
    (hm : 1 ≤ m N n) (hs : spacing (B N n) (δ d g N n) ≤ 1) :
    Real.log (2 + ((Pulse.grid (T / spacing (B N n) (δ d g N n))).card : ℝ)) ≤
      (|Real.log (9+2*T)| + 2*|Real.log d| + 2*g + 4) * m N n ^ 4 := by
  let a := spacing (B N n) (δ d g N n)
  have ha : 0 < a := spacing_pos (B_pos _ _) (δ_pos hd _ _ _)
  have hg' := Pulse.grid_card (div_nonneg hT ha.le)
  have hi : 2 + ((Pulse.grid (T/a)).card : ℝ) ≤ (9+2*T)/a := by
    refine (add_le_add le_rfl hg').trans ?_
    rw [le_div_iff₀ ha, add_mul, add_mul, mul_assoc, div_mul_cancel₀ _ ha.ne']
    change a ≤ 1 at hs
    linarith
  have hlog := Real.log_le_log (by positivity) hi
  rw [Real.log_div (by positivity) ha.ne'] at hlog
  unfold a at hlog
  rw [log_spacing hd] at hlog
  have h1 := one_le_pow₀ hm (n := 4)
  have h3 : m N n ^ 3 ≤ m N n ^ 4 := pow_le_pow_right₀ hm (by decide)
  have hP : P (m N n) - P N ≤ m N n ^ 4 :=
    (sub_le_self _ (sq_nonneg _)).trans (P_bound hm)
  have hC : 0 ≤ |Real.log (9+2*T)| + 2 * |Real.log d| := by positivity
  linarith [le_abs_self (Real.log (9+2*T)), neg_le_abs (Real.log d),
    mul_le_mul_of_nonneg_left hP hg, mul_le_mul_of_nonneg_left h1 hC]


end CriticalNS.Scale
