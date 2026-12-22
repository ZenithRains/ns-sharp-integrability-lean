module

public import CriticalNS.Correction.PrefixBound
public import CriticalNS.Correction.DampedGain
public import CriticalNS.Vortex.DampedResidual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 第三节。双时间前缀的两个端点均含 σ(d)，故整个因子穿过插值。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set MeasureTheory Chart CriticalNS.Fourier
open scoped ENNReal

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {a b t L r₀ d z B P Q p q γ A W : ℝ}
  {v : Velocity} {Y : ι → ℝ → Slice} {ω : ι → ℝ → ℝ} {k : ℕ}

def commutatorScale (B d β : ℝ) : ℝ :=
  B ^ ((2 - 2*β)/3) * d ^ (-(1/3 : ℝ)) * sigma d

theorem commutatorScale_eq (hd : 0 < d) (B β : ℝ) :
    commutatorScale B d β = balancedCost B d β (sigma d) * sigma d ^ (2/3 : ℝ) := by
  rw [commutatorScale, balancedCost, mul_assoc (_ * _), ← Real.rpow_add (sigma_pos hd)]
  norm_num

theorem commutatorScale_le (hB : 0 < B) (hd : 0 < d) (β : ℝ) :
    commutatorScale B d β ≤ balancedCost B d β (sigma d) := by
  rw [commutatorScale_eq hd]
  have hs := sigma_pos hd
  exact mul_le_of_le_one_right (by unfold balancedCost; positivity)
    (Real.rpow_le_one hs.le (sigma_le_one d) (by norm_num))

theorem commutatorScale_long (hd : 1 ≤ d) (B β : ℝ) :
    commutatorScale B d β = B ^ ((2-2*β)/3) * d ^ (-(4/3 : ℝ)) := by
  have hd' := zero_lt_one.trans_le hd
  rw [commutatorScale, sigma, min_eq_right (inv_le_one_of_one_le₀ hd), mul_assoc,
    ← Real.rpow_neg_one, ← Real.rpow_add hd']
  norm_num

theorem commutatorScale_public (hB : 0 < B) (hd : B ^ (-Scale.γ₂) ≤ d) :
    commutatorScale B d (3/2) ≤ B ^ (-(33/100 : ℝ)) ∧
    d⁻¹ * commutatorScale B d (3/2) ≤ B ^ (-(8/25 : ℝ)) := by
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have h := commutatorScale_le hB hd' (3/2)
  obtain ⟨hu, hu'⟩ := balanced_public hB hd
  exact ⟨h.trans hu, (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hd'.le)).trans hu'⟩

/-- 相对稿件统一 B^(-1/10) 的指数余量，只涉及本交换项。 -/
theorem commutatorScale_margin :
    (33/100 : ℝ) - 1/10 = 23/100 ∧ (8/25 : ℝ) - 1/10 = 11/50 := by norm_num

theorem commutatorScale_interpolation (hB : 0 < B) (hd : 0 < d)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (β : ℝ) :
    Real.sqrt B * ((P * B ^ (-β) * (d ^ 2)⁻¹ * sigma d) ^ (2/3 : ℝ) *
      (Q * Real.sqrt B * d ^ 3 * sigma d) ^ (1/3 : ℝ)) =
    (P ^ (2/3 : ℝ) * Q ^ (1/3 : ℝ)) * commutatorScale B d β := by
  have hs := sigma_pos hd
  have h := balanced_scale hB hd hP hQ (zero_le_one : (0 : ℝ) ≤ 1) β
  rw [mul_one, balancedCost, Real.one_rpow, mul_one] at h
  rw [Real.mul_rpow (by positivity) hs.le, Real.mul_rpow (by positivity) hs.le,
    mul_mul_mul_comm, ← Real.rpow_add hs, show (2/3 : ℝ)+1/3 = 1 by norm_num,
    Real.rpow_one, ← mul_assoc, h, commutatorScale, mul_assoc]

/-- 端点 L¹ 的前因子，保留采样误差 B^(2γ−2)。 -/
def prefixOneConstant (B γ A W : ℝ) (hq : q < 1/4) (k : ℕ) : ℝ :=
  (normCost k).toReal * impulseConstant hq k * A * W * (B ^ (2*γ-2) + q⁻¹)

theorem prefixOneConstant_nonneg (hB : 0 < B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hq : 0 < q) (hq' : q < 1/4) (γ : ℝ) (k : ℕ) :
    0 ≤ prefixOneConstant B γ A W hq' k := by
  unfold prefixOneConstant
  have hc := impulseConstant_pos hq' k
  positivity

/-- 代入有间距的热脉冲和 L¹ 求和。唯一保留的前缀假设是带符号 L∞ 界。
这里不对单个原子先取 L∞ 绝对值。 -/
theorem TransportOn.commutator_heat_impulses (hv : TransportOn v a b)
    (hL : 0 < L) (hB : 0 < B) (hd : B ^ (-γ) ≤ d) (h₀ : d ≤ r₀)
    (hz : 0 < z) (hk : 2 + k ≤ 6) (ht : t ∈ Icc a b) (hs : ∀ j ∈ I, s j ≤ t → a ≤ s j)
    (hsp : Spaced I s (Scale.τ B))
    (hΔ : ∀ r ∈ Icc a t, L * (∫ x, ‖laplacianSlice (v r) x‖ ∂dx) ≤ Real.sqrt B)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hP : 0 ≤ P) (hq : 0 < q) (hq' : q < 1/4)
    (hpq : 0 < (2*p+q)/3) (hw : ∀ j ∈ I, s j ≤ t → |ω j t| ≤ W)
    (hY : ∀ j ∈ I, s j ≤ t → HeatImpulse L d (√B)⁻¹ (s j) (A * Scale.τ B) (Y j))
    (htop : ∀ r ∈ Icc a t, sliceNorm L d (2+k) ∞ (prefixSolution L r₀ v a b I s ω Y r t) ≤
      ENNReal.ofReal (P * Scale.τ B * (d ^ 2)⁻¹ * sigma d *
        Real.exp (-(p / bandTime d (√B)⁻¹ * (t-r))))) :
    sliceNorm L d k 1 (commutatorError (√B)⁻¹ L r₀ v a b I s ω Y t) ≤
      ENNReal.ofReal (commutatorConstant k z *
        (P ^ (2/3 : ℝ) * prefixOneConstant B γ A W hq' (2+k) ^ (1/3 : ℝ)) *
        commutatorScale B d (3/2) * heatWindow d (√B)⁻¹ ((2*p+q)/3) a t) := by
  let Q := prefixOneConstant B γ A W hq' (2+k)
  have hQ : 0 ≤ Q := prefixOneConstant_nonneg hB hA hW hq hq' γ (2+k)
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have hν : 0 < (√B)⁻¹ := by positivity
  have hσ := sigma_pos hd'
  have hτ := Scale.τ_pos hB
  have hone (r : ℝ) (hr : r ∈ Icc a t) :
      sliceNorm L d (2+k) 1 (prefixSolution L r₀ v a b I s ω Y r t) ≤
        ENNReal.ofReal (Q * (√B * d^3 * sigma d) * Real.exp (-(q / bandTime d (√B)⁻¹ * (t-r)))) :=
    (hv.prefix_Aone hL hB hd h₀ hk ⟨hr.1, hr.2.trans ht.2⟩ hr.2
      (fun j hj h => ⟨hs j hj (h.trans hr.2), h.trans (hr.2.trans ht.2)⟩)
      hsp hq hq' hA hW (fun j hj h => hw j hj (h.trans hr.2))
      (fun j hj h => hY j hj (h.trans hr.2))).2
  have hU : 0 ≤ P * Scale.τ B * (d ^ 2)⁻¹ * sigma d := by positivity
  have h₁ : 0 ≤ Q * (√B * d^3 * sigma d) := by positivity
  refine (hv.commutator_heat_bound hL hd' h₀ hz (by omega : k ≤ 6) ht hs
    (fun j hj h => (hY j hj h).smooth hd' hL t) hΔ hU h₁ hpq hν htop hone).trans_eq ?_
  rw [Scale.τ_rpow hB, show Q * (√B * d^3 * sigma d) = Q * √B * d^3 * sigma d by ring,
    mul_assoc (commutatorConstant k z) (√B),
    commutatorScale_interpolation hB hd' hP hQ (3/2), ← mul_assoc]

/-- 对总带权误差和除去一个 d 的量分别给统一幂次。C 可含实际的
选择损失、权重变差、离散采样项以及低频核常数。 -/
theorem commutator_public_bound {Z : ℝ≥0∞} {C c ν : ℝ}
    (hB : 0 < B) (hd : B ^ (-Scale.γ₂) ≤ d) (hc : 0 < c) (hC : 0 ≤ C)
    (hZ : Z ≤ ENNReal.ofReal (C * commutatorScale B d (3/2) * heatWindow d ν c a t)) :
    Z ≤ ENNReal.ofReal (C * B ^ (-(33/100 : ℝ)) * c⁻¹) ∧
    ENNReal.ofReal d⁻¹ * Z ≤ ENNReal.ofReal (C * B ^ (-(8/25 : ℝ)) * c⁻¹) := by
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  have hs := sigma_pos hd'
  have hm : 0 ≤ commutatorScale B d (3/2) := by unfold commutatorScale; positivity
  obtain ⟨h₀, h₁⟩ := commutatorScale_public hB hd
  have h := hZ.trans <| ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
    (heatWindow_le_inv hc d ν a t) (mul_nonneg hC hm)
  refine ⟨h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₀ hC) (inv_nonneg.mpr hc.le))),
    (mul_le_mul_right h (ENNReal.ofReal d⁻¹)).trans ?_⟩
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hd'.le), ← mul_assoc, mul_left_comm d⁻¹ C]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ hC) (inv_nonneg.mpr hc.le))

end CriticalNS.Damped
