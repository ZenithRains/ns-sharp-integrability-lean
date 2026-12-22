module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 迭代的物理尺度。先保留能量递推指数 g，再代入公开版的数值。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scale

open Filter
open scoped Topology

/-- Admissible step-exponent triple `(α, γ₁, γ₂)` over the sharp damped-transport and
convex-integration cone `1/2 < α ≤ 2/3`, `0 < γ₁ < γ₂`, `3 γ₂ < 1/5`, and
`γ₁ + 2 γ₂ < 2 α - 1`. At the balanced coarse-cutoff exponent `α = 2/3`, `2 α - 1 = 1/3` and
`γ₁` ranges over the full open interval `(0, 1/15)`. -/
class Exponents where
  α : ℝ
  γ₁ : ℝ
  γ₂ : ℝ
  half_lt_α : 1 / 2 < α
  α_le_two_thirds : α ≤ 2 / 3
  γ₁_pos : 0 < γ₁
  γ₁_lt_γ₂ : γ₁ < γ₂
  three_γ₂_lt : 3 * γ₂ < 1 / 5
  cone_lt : γ₁ + 2 * γ₂ < 2 * α - 1

def α [e : Exponents] : ℝ := e.α
def γ₁ [e : Exponents] : ℝ := e.γ₁
def γ₂ [e : Exponents] : ℝ := e.γ₂

/-- Canonical concrete witness `(α, γ₁, γ₂) = (2/3, 1/1000, 1/100)` inside the admissible cone. -/
@[instance_reducible]
def Exponents.canonical : Exponents where
  α := 2 / 3
  γ₁ := 1 / 1000
  γ₂ := 1 / 100
  half_lt_α := by norm_num
  α_le_two_thirds := by norm_num
  γ₁_pos := by norm_num
  γ₁_lt_γ₂ := by norm_num
  three_γ₂_lt := by norm_num
  cone_lt := by norm_num

section SymbolicExponents
variable [Exponents]

theorem half_lt_α : 1 / 2 < α := Exponents.half_lt_α
theorem α_le_two_thirds : α ≤ 2 / 3 := Exponents.α_le_two_thirds
theorem γ₁_pos : 0 < γ₁ := Exponents.γ₁_pos
theorem γ₁_lt_γ₂ : γ₁ < γ₂ := Exponents.γ₁_lt_γ₂
theorem three_γ₂_lt : 3 * γ₂ < 1 / 5 := Exponents.three_γ₂_lt
theorem cone_lt : γ₁ + 2 * γ₂ < 2 * α - 1 := Exponents.cone_lt
theorem γ₂_pos : 0 < γ₂ := lt_trans γ₁_pos γ₁_lt_γ₂
theorem γ₁_nonneg : 0 ≤ γ₁ := γ₁_pos.le
theorem γ₂_nonneg : 0 ≤ γ₂ := γ₂_pos.le

theorem γ₁_lt_one_fifteenth : γ₁ < 1 / 15 := by
  linarith [γ₁_lt_γ₂, three_γ₂_lt]

theorem γ₂_lt_one_fifteenth : γ₂ < 1 / 15 := by
  linarith [three_γ₂_lt]

/-- Symbolic decay rates derived linearly from `(α, γ₁, γ₂)` across the damped-transport and grid layers. -/
def stressDecay : ℝ := (2 * α - 1) - γ₂
def forceDecay : ℝ := (2 * α - 1) - 2 * γ₂
def placementStressDecay : ℝ := 1 / 10 - γ₂
def placementForceDecay : ℝ := 1 / 10 - 2 * γ₂
def commutatorDecay : ℝ := 1 / 3 - γ₂ / 3
def commutatorForceDecay : ℝ := 1 / 3 - 4 * γ₂ / 3
def fineSlopeDecay : ℝ := α - 2 * γ₂
def squareMassDecay : ℝ := 1 - γ₂
def squareForceDecay : ℝ := 1 - 2 * γ₂
def gradEnergyDecay : ℝ := 1 - 3 * γ₂
def shortRatioDecay : ℝ := 2 - 2 * γ₂
def peakTopDecay : ℝ := 3 / 2 - 3 * γ₂
def peakGradDecay : ℝ := 3 / 2 - 4 * γ₂
def selfForceDecay : ℝ := 5 - γ₂
def selfStressDecay : ℝ := 6 - γ₂
def radiusExp : ℝ := 1 - γ₁ / 2
def linearStressDecay : ℝ := 1 / 2 + radiusExp / 4
def pairExclusionDecay : ℝ := 2 / 10 - 3 * γ₂
def tripleExclusionDecay : ℝ := 3 / 10 - 3 * γ₂
def publicErrorDecay : ℝ := forceDecay / 2

theorem forceDecay_pos : 0 < forceDecay := by
  unfold forceDecay; linarith [γ₁_pos, cone_lt]

theorem stressDecay_pos : 0 < stressDecay := by
  unfold stressDecay; linarith [γ₁_pos, γ₂_pos, cone_lt]

theorem placementStressDecay_pos : 0 < placementStressDecay := by
  unfold placementStressDecay; linarith [three_γ₂_lt]

theorem publicErrorDecay_pos : 0 < publicErrorDecay := by
  unfold publicErrorDecay; linarith [forceDecay_pos]

theorem γ₁_lt_forceDecay : γ₁ < forceDecay := by
  unfold forceDecay; linarith [cone_lt]

theorem forceDecay_lt_stressDecay : forceDecay < stressDecay := by
  unfold forceDecay stressDecay; linarith [γ₂_pos]

theorem γ₂_lt_stressDecay : γ₂ < stressDecay := by
  unfold stressDecay; linarith [γ₁_pos, cone_lt]

theorem stressDecay_lt_commutatorDecay : stressDecay < commutatorDecay := by
  unfold stressDecay commutatorDecay; linarith [α_le_two_thirds, γ₂_pos]

theorem forceDecay_lt_commutatorForceDecay : forceDecay < commutatorForceDecay := by
  unfold forceDecay commutatorForceDecay; linarith [α_le_two_thirds, γ₂_pos]

theorem forceDecay_lt_commutatorDecay : forceDecay < commutatorDecay :=
  lt_trans forceDecay_lt_stressDecay stressDecay_lt_commutatorDecay

theorem forceDecay_lt_fineSlopeDecay : forceDecay < fineSlopeDecay := by
  unfold forceDecay fineSlopeDecay; linarith [α_le_two_thirds]

theorem forceDecay_lt_squareForceDecay : forceDecay < squareForceDecay := by
  unfold forceDecay squareForceDecay; linarith [α_le_two_thirds]

theorem forceDecay_lt_squareMassDecay : forceDecay < squareMassDecay := by
  unfold forceDecay squareMassDecay; linarith [α_le_two_thirds, γ₂_pos]

theorem stressDecay_lt_squareMassDecay : stressDecay < squareMassDecay := by
  unfold stressDecay squareMassDecay; linarith [α_le_two_thirds]

theorem stressDecay_lt_half : stressDecay < 1 / 2 := by
  unfold stressDecay; linarith [α_le_two_thirds, γ₂_pos]

theorem squareMassDecay_pos : 0 < squareMassDecay := by
  unfold squareMassDecay; linarith [γ₂_lt_one_fifteenth]

theorem peakTopDecay_pos : 0 < peakTopDecay := by
  unfold peakTopDecay; linarith [γ₂_lt_one_fifteenth]

theorem peakGradDecay_pos : 0 < peakGradDecay := by
  unfold peakGradDecay; linarith [γ₂_lt_one_fifteenth]

theorem selfForceDecay_pos : 0 < selfForceDecay := by
  unfold selfForceDecay; linarith [γ₂_lt_one_fifteenth]

theorem γ₂_lt_selfStressDecay : γ₂ < selfStressDecay := by
  unfold selfStressDecay; linarith [γ₂_lt_one_fifteenth]

theorem selfStressDecay_le_eight : selfStressDecay ≤ 8 := by
  unfold selfStressDecay; linarith [γ₂_pos]

theorem radiusExp_pos : 0 < radiusExp := by
  unfold radiusExp; linarith [γ₁_lt_one_fifteenth]

theorem nineteen_twentieths_lt_radiusExp : 19 / 20 < radiusExp := by
  unfold radiusExp; linarith [γ₁_lt_one_fifteenth]

theorem half_lt_radiusExp : 1 / 2 < radiusExp := by
  unfold radiusExp; linarith [γ₁_lt_one_fifteenth]

theorem half_lt_linearStressDecay : 1 / 2 < linearStressDecay := by
  unfold linearStressDecay; linarith [radiusExp_pos]

theorem pairExclusionDecay_pos : 0 < pairExclusionDecay := by
  unfold pairExclusionDecay; linarith [three_γ₂_lt]

theorem tripleExclusionDecay_pos : 0 < tripleExclusionDecay := by
  unfold tripleExclusionDecay; linarith [three_γ₂_lt]

end SymbolicExponents

def m (N n : ℕ) : ℝ := (N : ℝ) + n
def B (N n : ℕ) : ℝ := Real.exp (m N n ^ 3)
def ρ (N n : ℕ) : ℝ := Real.exp (-m N n)

/-- 整数 m 以前所有非负整数的立方和。用差分恒等式避免逐项求和。 -/
def P (x : ℝ) : ℝ := (x * (x - 1) / 2) ^ 2

def δ (d g : ℝ) (N n : ℕ) : ℝ :=
  d * Real.exp (-g * (P (m N n) - P N))

def L (d g : ℝ) (N n : ℕ) : ℝ := δ d g N n / B N n

def step (x : ℝ) : ℝ := 3 * x ^ 2 + 3 * x + 1

variable {d g : ℝ} {N n : ℕ}

theorem m_nonneg (N n : ℕ) : 0 ≤ m N n := by unfold m; positivity
theorem m_succ (N n : ℕ) : m N (n + 1) = m N n + 1 := by simp [m, add_assoc]
theorem m_tendsto (N : ℕ) : Tendsto (m N) atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro n
  exact le_add_of_nonneg_left (Nat.cast_nonneg N)

theorem B_pos (N n : ℕ) : 0 < B N n := Real.exp_pos _
theorem B_ge_one (N n : ℕ) : 1 ≤ B N n := Real.one_le_exp (pow_nonneg (m_nonneg N n) 3)

theorem B_tendsto (N : ℕ) : Tendsto (B N) atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (m_tendsto N))

theorem ρ_pos (N n : ℕ) : 0 < ρ N n := Real.exp_pos _
theorem ρ_le_one (N n : ℕ) : ρ N n ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (m_nonneg N n))

theorem P_succ (x : ℝ) : P (x + 1) - P x = x ^ 3 := by unfold P; ring

theorem δ_pos (hd : 0 < d) (g : ℝ) (N n : ℕ) : 0 < δ d g N n :=
  mul_pos hd (Real.exp_pos _)

theorem L_pos (hd : 0 < d) (g : ℝ) (N n : ℕ) : 0 < L d g N n :=
  div_pos (δ_pos hd g N n) (B_pos _ _)

theorem B_mul_L (d g : ℝ) (N n : ℕ) : B N n * L d g N n = δ d g N n :=
  mul_div_cancel₀ _ (B_pos N n).ne'

theorem δ_zero (d g : ℝ) (N : ℕ) : δ d g N 0 = d := by simp [δ, m]

theorem δ_succ (d g : ℝ) (N n : ℕ) :
    δ d g N (n + 1) = δ d g N n * B N n ^ (-g) := by
  unfold δ B
  rw [m_succ, ← Real.exp_mul, mul_assoc, ← Real.exp_add]
  congr 2
  linear_combination -g * P_succ (m N n)

theorem step_eq (x : ℝ) : (x + 1) ^ 3 - x ^ 3 = step x := by unfold step; ring

theorem B_ratio (N n : ℕ) :
    B N (n + 1) / B N n = Real.exp (step (m N n)) := by
  rw [B, B, m_succ, ← Real.exp_sub, step_eq]

theorem δ_ratio (hd : 0 < d) (g : ℝ) (N n : ℕ) :
    δ d g N (n + 1) / δ d g N n = Real.exp (-(g * m N n ^ 3)) := by
  rw [δ_succ, mul_div_cancel_left₀ _ (δ_pos hd g N n).ne', B, ← Real.exp_mul]
  congr 1
  ring

theorem δ_ratio_zero (hd : 0 < d) (hg : 0 < g) (N : ℕ) :
    Tendsto (fun n => B N (n + 1) * L d g N (n + 1) / (B N n * L d g N n))
      atTop (𝓝 0) := by
  simp_rw [B_mul_L, δ_ratio hd]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop hg ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (m_tendsto N)))

theorem log_domain (hd : 0 < d) (g : ℝ) (N n : ℕ) :
    Real.log (1 / L d g N n) = m N n ^ 3 - Real.log d + g * (P (m N n) - P N) := by
  rw [one_div, Real.log_inv, L, Real.log_div (δ_pos hd _ _ _).ne' (B_pos _ _).ne',
    δ, Real.log_mul hd.ne' (Real.exp_pos _).ne', B, Real.log_exp, Real.log_exp]
  ring

/-- 对任意实数 a，允许用 B 的任意固定次幂吸收多项式损失。 -/
def gain (d g a θ : ℝ) (N n : ℕ) : ℝ := B N n ^ a * L d g N n ^ θ

theorem gain_pos (hd : 0 < d) (g a θ : ℝ) (N n : ℕ) : 0 < gain d g a θ N n :=
  mul_pos (Real.rpow_pos_of_pos (B_pos N n) a) (Real.rpow_pos_of_pos (L_pos hd g N n) θ)

theorem gain_log (hd : 0 < d) (g a θ : ℝ) (N n : ℕ) :
    Real.log (gain d g a θ N n) =
    (a - θ) * m N n ^ 3 + θ * Real.log d - (g * θ) * (P (m N n) - P N) := by
  have hlog := log_domain hd g N n
  rw [one_div, Real.log_inv] at hlog
  rw [gain, Real.log_mul (Real.rpow_pos_of_pos (B_pos N n) a).ne'
    (Real.rpow_pos_of_pos (L_pos hd g N n) θ).ne',
    Real.log_rpow (B_pos N n), Real.log_rpow (L_pos hd g N n), B, Real.log_exp]
  linear_combination -θ * hlog

theorem gain_ratio (hd : 0 < d) (g a θ : ℝ) (N n : ℕ) :
    gain d g a θ N (n + 1) / gain d g a θ N n =
      Real.exp ((a - θ) * step (m N n) - (g * θ) * m N n ^ 3) := by
  rw [← Real.log_injOn_pos.eq_iff (div_pos (gain_pos hd _ _ _ _ _) (gain_pos hd _ _ _ _ _))
    (Real.exp_pos _), Real.log_div (gain_pos hd _ _ _ _ _).ne' (gain_pos hd _ _ _ _ _).ne',
    Real.log_exp, gain_log hd, gain_log hd, m_succ]
  linear_combination (a - θ) * step_eq (m N n) - (g * θ) * P_succ (m N n)

theorem step_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ step x := by
  unfold step
  positivity

theorem step_bound {x : ℝ} (hx : 1 ≤ x) : step x ≤ 7 * x ^ 2 := by
  unfold step
  nlinarith

/-- 三次衰减压过二次损失的显式门槛，余量保留为 m。 -/
theorem decay {x a b : ℝ} (hb : 0 < b) (hx : 1 ≤ x)
    (hl : (7 * |a| + 1) / b ≤ x) :
    a * step x - b * x ^ 3 ≤ -x := by
  have h1 := mul_le_mul (le_abs_self a) (step_bound hx) (step_nonneg (by linarith)) (abs_nonneg a)
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hl) (sq_nonneg x)
  nlinarith

theorem gain_ratio_zero (hd : 0 < d) (hg : 0 < g) (a : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (N : ℕ) :
    Tendsto (fun n => gain d g a θ N (n + 1) / gain d g a θ N n) atTop (𝓝 0) := by
  simp_rw [gain_ratio hd]
  refine squeeze_zero' (Eventually.of_forall fun _ => (Real.exp_pos _).le) ?_
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (m_tendsto N))
  filter_upwards [(m_tendsto N).eventually (eventually_ge_atTop 1),
    (m_tendsto N).eventually (eventually_ge_atTop ((7 * |a - θ| + 1) / (g * θ)))]
    with n hn hl
  exact Real.exp_le_exp.mpr (decay (mul_pos hg hθ) hn hl)

theorem gain_summable (hd : 0 < d) (hg : 0 < g) (a : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (N : ℕ) : Summable (gain d g a θ N) := by
  apply summable_of_ratio_test_tendsto_lt_one (l := (0 : ℝ)) zero_lt_one
    (Eventually.of_forall fun _ => (gain_pos hd _ _ _ _ _).ne')
  simp_rw [fun n => Real.norm_of_nonneg (gain_pos hd g a θ N n).le]
  exact gain_ratio_zero hd hg a hθ N


theorem m_le_B (N n : ℕ) : m N n ≤ B N n := by
  rcases le_total (m N n) 1 with h | h
  · exact h.trans (B_ge_one N n)
  have h2 : 1 ≤ m N n ^ 2 := one_le_pow₀ h
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left h2 (m_nonneg N n)])
    (Real.add_one_le_exp (m N n ^ 3))

/-- 任意固定的多项式损失都可吸收，不改变长度的正幂。 -/
theorem polynomial_gain_summable (hd : 0 < d) (hg : 0 < g) (a : ℝ)
    {θ k : ℝ} (hθ : 0 < θ) (hk : 0 ≤ k) (N : ℕ) :
    Summable (fun n => m N n ^ k * gain d g a θ N n) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg
    (Real.rpow_nonneg (m_nonneg N n) _) (gain_pos hd g a θ N n).le)
    (fun n => ?_) (gain_summable hd hg (k + a) hθ N)
  have hb := Real.rpow_le_rpow (m_nonneg N n) (m_le_B N n) hk
  rw [gain, gain, Real.rpow_add (B_pos N n), mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (gain_pos hd g a θ N n).le

theorem θ_velocity {q : ℝ} (h2 : 2 ≤ q) (h3 : q < 3) : 0 < 3 / q - 1 := by
  rw [sub_pos, lt_div_iff₀ (by linarith : 0 < q)]
  linarith

theorem θ_gradient {p : ℝ} (h1 : 1 ≤ p) (h3 : p < 3 / 2) : 0 < 3 / p - 2 := by
  rw [sub_pos, lt_div_iff₀ (by linarith : 0 < p)]
  linarith

theorem velocity_summable (hd : 0 < d) (hg : 0 < g) (N : ℕ) {q : ℝ}
    (h2 : 2 ≤ q) (h3 : q < 3) :
    Summable (fun n => B N n ^ (2 - 3 / q) * L d g N n ^ (3 / q - 1)) :=
  gain_summable hd hg _ (θ_velocity h2 h3) N

theorem gradient_summable (hd : 0 < d) (hg : 0 < g) (N : ℕ) {k p : ℝ}
    (hk : 0 ≤ k) (h1 : 1 ≤ p) (h3 : p < 3 / 2) :
    Summable (fun n => m N n ^ k * (B N n * L d g N n ^ (3 / p - 2))) := by
  simpa only [gain, Real.rpow_one] using
    polynomial_gain_summable hd hg 1 (θ_gradient h1 h3) hk N

theorem gain_two (hd : 0 < d) (g : ℝ) (N n : ℕ) :
    gain d g (2 - 3 / 2) (3 / 2 - 1) N n = Real.sqrt (δ d g N n) := by
  rw [gain, show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num, show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num,
    ← Real.mul_rpow (B_pos N n).le (L_pos hd g N n).le, B_mul_L, Real.sqrt_eq_rpow]


end CriticalNS.Scale
