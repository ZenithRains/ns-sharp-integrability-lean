module

public import CriticalNS.Vortex.DampedPairing
public import CriticalNS.Scales.Units
public import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 阻尼配对的原始幂次

分界波长取 B^α d，时间窗长度取 B^(−β)。两项分别保留包络与数据的常数，
再代入公开版的 α = 11/20、β = 3/2、最小波长指数 γ₂ = 1/100。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.Fourier MeasureTheory

variable {B d L r₀ t : ℝ} {v : Velocity}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Torus → E}

/-- 单个带的长波增益。 -/
def sigma (d : ℝ) : ℝ := min 1 d⁻¹

theorem sigma_pos (hd : 0 < d) : 0 < sigma d := lt_min zero_lt_one (inv_pos.mpr hd)
theorem sigma_le_one (d : ℝ) : sigma d ≤ 1 := min_le_left _ _
theorem mul_sigma_le_one (hd : 0 < d) : d * sigma d ≤ 1 :=
  (mul_le_mul_of_nonneg_left (min_le_right _ _) hd.le).trans_eq (mul_inv_cancel₀ hd.ne')

/-- Two-term damped-pairing cost parameterized by the coarse-cutoff exponent `α ∈ (1/2, 2/3]`. -/
def bCost (α B d : ℝ) : ℝ :=
  B ^ (α - 1) * d⁻¹ + B ^ (1 - 2 * α) * (d * sigma d)

theorem mid_scale (hB : 0 < B) (hd : 0 < d) (α β P : ℝ) :
    midConstant * Real.sqrt B * (B ^ α * d) * (P * B ^ (-β) * (d ^ 2)⁻¹) =
      midConstant * P * (B ^ (1/2 + α - β) * d⁻¹) := by
  rw [Real.sqrt_eq_rpow, sub_eq_add_neg, Real.rpow_add hB, Real.rpow_add hB]
  field_simp

theorem far_scale (hB : 0 < B) (hd : 0 < d) (α Q s : ℝ) :
    farConstant * Real.sqrt B * ((B ^ α * d) ^ 2)⁻¹ * (Q * Real.sqrt B * d ^ 3 * s) =
      farConstant * Q * (B ^ (1 - 2 * α) * (d * s)) := by
  have hr : B ^ (1 - 2 * α) = B / (B ^ α) ^ 2 := by
    rw [Real.rpow_sub hB, Real.rpow_one, ← Real.rpow_mul_natCast hB.le]
    norm_num
    ring_nf
  rw [hr]
  have hb := Real.rpow_pos_of_pos hB α
  calc
    _ = farConstant * Q * ((Real.sqrt B)^2 / (B ^ α)^2 * (d * s)) := by
      field_simp
    _ = _ := by rw [Real.sq_sqrt hB.le]

/-- 数据两端的常数 P、Q 可以分别带有步骤损失。 -/
theorem pairing_at_scales {α β P Q s : ℝ} (hL : 0 < L) (h₀ : 0 < r₀)
    (hB : 0 < B) (hd : 0 < d) (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B)
    (hY : Integrable Y dx) (hU : ∀ᵐ x ∂dx, ‖Y x‖ ≤ P * B ^ (-β) * (d ^ 2)⁻¹)
    (hA : L ^ 3 * (∫ x, ‖Y x‖ ∂dx) ≤ Q * Real.sqrt B * d ^ 3 * s) :
    L ^ 3 * (∫ x, ‖majorant L r₀ v t x • Y x‖ ∂dx) ≤
      midConstant * P * (B ^ (1/2 + α - β) * d⁻¹) +
        farConstant * Q * (B ^ (1 - 2 * α) * (d * s)) := by
  rw [← mid_scale hB hd, ← far_scale hB hd]
  exact pairing_bound hL h₀ (mul_pos (Real.rpow_pos_of_pos hB _) hd) hv hΔ hY hU hA


theorem pairing_bCost {α P Q : ℝ} (hL : 0 < L) (h₀ : 0 < r₀)
    (hB : 0 < B) (hd : 0 < d) (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B)
    (hY : Integrable Y dx) (hU : ∀ᵐ x ∂dx, ‖Y x‖ ≤ P * Scale.τ B * (d ^ 2)⁻¹)
    (hA : L ^ 3 * (∫ x, ‖Y x‖ ∂dx) ≤ Q * Real.sqrt B * d ^ 3 * sigma d) :
    L ^ 3 * (∫ x, ‖majorant L r₀ v t x • Y x‖ ∂dx) ≤
      max (midConstant * P) (farConstant * Q) * bCost α B d := by
  rw [Scale.τ_rpow hB] at hU
  have hb := pairing_at_scales (α := α) (β := 3/2) hL h₀ hB hd hv hΔ hY hU hA
  rw [show (1 / 2 + α - 3 / 2 : ℝ) = α - 1 by ring] at hb
  rw [bCost, mul_add]
  have hs := sigma_pos hd
  exact hb.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

theorem inv_le_of_cutoff {γ : ℝ} (hB : 0 < B) (hd : B ^ (-γ) ≤ d) :
    d⁻¹ ≤ B ^ γ := by
  rw [Real.rpow_neg hB.le] at hd
  exact (inv_anti₀ (inv_pos.mpr (Real.rpow_pos_of_pos hB _)) hd).trans_eq (inv_inv _)

theorem bCost_uniform {α γ : ℝ} (hB : 0 < B) (hd : B ^ (-γ) ≤ d) :
    bCost α B d ≤ B ^ ((α - 1) + γ) + B ^ (1 - 2 * α) ∧
    d⁻¹ * bCost α B d ≤ B ^ ((α - 1) + 2 * γ) + B ^ (1 - 2 * α) := by
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have hinv := inv_le_of_cutoff hB hd
  unfold bCost
  constructor
  · rw [Real.rpow_add hB]
    exact add_le_add (mul_le_mul_of_nonneg_left hinv (by positivity))
      (mul_le_of_le_one_right (by positivity) (mul_sigma_le_one hd'))
  · rw [mul_add, mul_left_comm d⁻¹, mul_left_comm d⁻¹ _ (d * sigma d), inv_mul_cancel_left₀ hd'.ne',
      Real.rpow_add hB, two_mul γ, Real.rpow_add hB γ]
    exact add_le_add (mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by positivity) hinv)
      (by positivity)) (mul_le_of_le_one_right (by positivity) (sigma_le_one d))

/-- 对多损失 j 次空间导数的估计，远段可用长波增益抵消第一次损失。 -/
theorem free_scale_uniform {γ : ℝ} (hB : 0 < B) (hd : B ^ (-γ) ≤ d)
    (α β : ℝ) (j : ℕ) :
    (d⁻¹) ^ j * (B ^ (1/2 + α - β) * d⁻¹) ≤
      B ^ (1/2 + α - β + (1 + (j : ℝ)) * γ) ∧
    (d⁻¹) ^ j * (B ^ (1 - 2*α) * (d * sigma d)) ≤
      B ^ (1 - 2*α + ((j-1 : ℕ) : ℝ) * γ) := by
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have hinv := inv_le_of_cutoff hB hd
  have hpow (n : ℕ) : (d⁻¹)^n ≤ B ^ ((n : ℝ) * γ) := by
    rw [mul_comm, Real.rpow_mul_natCast hB.le]
    exact pow_le_pow_left₀ (inv_pos.mpr hd').le hinv n
  constructor
  · rw [mul_left_comm, ← pow_succ, Real.rpow_add hB,
      show (1 + (j : ℝ)) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    exact mul_le_mul_of_nonneg_left (hpow _) (by positivity)
  · rw [mul_left_comm, Real.rpow_add hB]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    cases j with
    | zero => simpa using mul_sigma_le_one hd'
    | succ j =>
      rw [pow_succ, mul_assoc, inv_mul_cancel_left₀ hd'.ne', Nat.succ_sub_one]
      exact (mul_le_of_le_one_right (by positivity) (sigma_le_one d)).trans (hpow _)

/-- γ 为最小波长指数，j 为额外空间导数次数。要求中远两项均有至少 η 的衰减，
下式给出可行约束及精确边界。 -/
theorem pairing_constraints (α β γ η : ℝ) (j : ℕ) :
    (1/2 + α - β + (1 + (j : ℝ))*γ ≤ -η ∧ 1 - 2*α + ((j-1 : ℕ) : ℝ)*γ ≤ -η) ↔
      (1/2 + α + (1 + (j : ℝ))*γ + η ≤ β ∧ 1 + ((j-1 : ℕ) : ℝ)*γ + η ≤ 2*α) := by
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

end CriticalNS.Damped

namespace Mathlib.Meta.Positivity

open Lean Qq CriticalNS

/-- `positivity` extension: `Damped.sigma d > 0` when `d > 0`. -/
@[positivity CriticalNS.Damped.sigma _]
meta def evalDampedSigma : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.Damped.sigma $d) =>
    assertInstancesCommute
    let rd ← core q(inferInstance) (some q(inferInstance)) d
    match rd with
    | .positive pd => pure (.positive q(CriticalNS.Damped.sigma_pos $pd))
    | _ => failure
  | _, _, _ => throwError "not Damped.sigma"

end Mathlib.Meta.Positivity
