module

public import Hexagon.DampedDefectMargin
public import Hexagon.DampedSingleGate
public import Hexagon.DampedProjectedScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# 全环面时间门的两个精确余量

单格输入一致有界时，势的 L∞ 系数有 m⁴⁴，L¹ 系数无需对数。
开关项在力端只付 m²²，在应力端因带数多付 m⁴。速度与梯度的逐点
上界分别保留三次与四次逆末波长。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open Hexagon.Fourier Damped Scale MeasureTheory Set Filter
open scoped Real

variable {b ℓ g X Y Z W P Q A : ℝ} {k : ℕ}

theorem gate_power (hb : 0 < b) (W g : ℝ) :
    W / (b * √(η b g)) = W * b^(-1+g/2) := by
  rw [div_eq_mul_inv,mul_inv,← Real.rpow_neg_one b,η,Real.sqrt_eq_rpow,← Real.rpow_mul hb.le,
    ← Real.rpow_neg hb.le,← Real.rpow_add hb]
  congr 2
  ring

theorem sqrt_weighted_power (hb : 0 < b) (hX : 0 ≤ X) (r : ℝ) :
    √(X * Z^44 * b^r) = √X * Z^22 * b^(r/2) := by
  rw [Real.sqrt_mul (by positivity : 0 ≤ X * Z^44),Real.sqrt_mul hX,
    show Z^44 = (Z^22)^2 by ring,Real.sqrt_sq (by positivity),
    Real.sqrt_eq_rpow (x := b^r),← Real.rpow_mul hb.le]
  ring_nf

def gateForceFactor (K X Y : ℝ) := gateConstant K * (√(X*Y) * sqrtBandFactor 0)

def gateStressFactor (K A X Y : ℝ) := gateConstant K * (√2 * A * √(X*Y))

theorem gateForceFactor_nonneg (K X Y : ℝ) : 0 ≤ gateForceFactor K X Y :=
  mul_nonneg (gateConstant_nonneg K)
    (mul_nonneg (Real.sqrt_nonneg _) (sqrtBandFactor_pos 0).le)

theorem gateStressFactor_nonneg (hA : 0 ≤ A) (K X Y : ℝ) : 0 ≤ gateStressFactor K A X Y :=
  mul_nonneg (gateConstant_nonneg K) (by positivity)

theorem gate_force_margin (hb : 0 < b) (hℓ : η b γ₂ ≤ ℓ) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : P ≤ X * Z^44) (h' : Q ≤ Y)
    (K : ℝ) :
    gateConstant K / (b * √(η b γ₁)) * √(squareMass b ℓ P Q) ≤
      gateForceFactor K X Y * Z^22 * b^(-(2989/2000:ℝ)) := by
  have hs := sqrtBandFactor_pos 0
  have hv := gateConstant_nonneg K
  have he : squareMass b ℓ P Q ≤ (X*Y*(sqrtBandFactor 0)^2)*Z^44*b^(-(99/100:ℝ)) :=
    (squareMass_margin hb hℓ hp hq).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul h h' hq
        (by positivity)) (sq_nonneg _)) (by positivity : 0 ≤ b^(-(99/100:ℝ)))).trans_eq (by ring))
  rw [gate_power hb]
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (by positivity)).trans_eq ?_
  rw [sqrt_weighted_power hb (by positivity),Real.sqrt_mul (by positivity : 0 ≤ X*Y),
    Real.sqrt_sq hs.le,gateForceFactor]
  have hv : b^(-1+γ₁/2) * b^(-(99/100:ℝ)/2) = b^(-(2989/2000:ℝ)) := by
    rw [← Real.rpow_add hb]
    norm_num [γ₁]
  rw [← hv]
  ring

theorem gate_stress_margin (hb : 0 < b) (hq : 0 ≤ Q)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : P ≤ X * Z^44) (h' : Q ≤ Y)
    (hk : (k:ℝ)+1 ≤ A * Z^4) (K : ℝ) :
    gateConstant K / (b * √(η b γ₁)) * (√2 * (k+1:ℝ) * √(P*Q/b)) ≤
      gateStressFactor K A X Y * Z^26 * b^(-(2999/2000:ℝ)) := by
  have hv := gateConstant_nonneg K
  have ha := (by positivity : 0 ≤ (k:ℝ)+1).trans hk
  have he : P*Q/b ≤ (X*Y)*Z^44*b^(-(1:ℝ)) := by
    rw [Real.rpow_neg_one]
    exact (div_le_div_of_nonneg_right (mul_le_mul h h' hq (by positivity)) hb.le).trans_eq (by ring)
  rw [gate_power hb]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg 2))
      (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ha))
    (by positivity)).trans_eq ?_
  rw [sqrt_weighted_power hb (by positivity),gateStressFactor]
  have hv : b^(-1+γ₁/2) * b^(-(1:ℝ)/2) = b^(-(2999/2000:ℝ)) := by
    rw [← Real.rpow_add hb]
    norm_num [γ₁]
  rw [← hv]
  ring

theorem single_top_margin (hb : 0 < b) (hℓ : η b γ₂ ≤ ℓ) (hp : 0 ≤ P)
    (hc : P ≤ X * Z^44) :
    (8/7+16/15) * P * τ b * (ℓ^4)⁻¹ ≤
      ((8/7+16/15)*X) * Z^44 * b^(-(73/50:ℝ)) := by
  have he := projected_peak_power hb hℓ hp hc 4
  norm_num [inverseBandFactor,γ₂] at he
  linarith only [he]

theorem total_margins {D ρ J : ℝ} (hb : 0 < b) (hℓ : 0 < ℓ) (hρ : 0 ≤ ρ)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J) :
    totalForcePrice D ℓ b ρ P Q J ≤ totalErrorPrice D ℓ b ρ P Q J ∧
    totalMassPrice D ℓ b ρ P Q J ≤ totalErrorPrice D ℓ b ρ P Q J ∧
    2*totalPairPrice D ℓ b ρ P Q + squareMass b ℓ P Q ≤
      2 * totalErrorPrice D ℓ b ρ P Q J := by
  obtain ⟨hf,hs,hp'⟩ := bandPrices_nonneg hb hρ hp hq hj
  obtain ⟨ha,hb'⟩ := squarePrices_nonneg hb hℓ hp hq
  have h₀ : 0 ≤ totalForcePrice D ℓ b ρ P Q J :=
    add_nonneg ha (mul_nonneg (Nat.cast_nonneg _) hf)
  have h₁ : 0 ≤ totalMassPrice D ℓ b ρ P Q J :=
    add_nonneg hb' (mul_nonneg (Nat.cast_nonneg _) hs)
  have h₂ : 0 ≤ totalPairPrice D ℓ b ρ P Q := mul_nonneg (Nat.cast_nonneg _) hp'
  unfold totalErrorPrice
  constructor
  · linarith
  constructor <;> linarith

end Hexagon.Positive.Plain
