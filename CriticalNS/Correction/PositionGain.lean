module

public import CriticalNS.Correction.Misfit
public import CriticalNS.Correction.RadiusWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 位置尾项与目标尺度的比。第十一与第十二次幂来自两次不同的去尾，
分别保留球壳间距 ζ 的次数，不另付最小波长的代价。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Radial
variable {b d R c p q ℓ : ℝ} {N n : ℕ}

theorem position_gain {b Z c R d p q ℓ : ℝ} (hb : 0 < b) (hc : 0 < c) (hz : 0 < Z)
    (hd : 0 ≤ d) (hr : c * b ^ p ≤ R) (hl : b ^ (-q) ≤ ℓ) (k : ℕ) :
    (d / (Z * R))^k / ℓ ≤ (d / (Z*c))^k * b ^ (-(p*k-q)) := by
  have hcbp : 0 < c * b ^ p := by positivity
  have hR : 0 < R := by linarith
  have hbq : 0 < b ^ (-q) := by positivity
  have h1 : d / (Z * R) ≤ d / (Z * (c * b ^ p)) :=
    div_le_div_of_nonneg_left hd (by positivity) (mul_le_mul_of_nonneg_left hr hz.le)
  have h2 : (d / (Z * R)) ^ k ≤ (d / (Z * (c * b ^ p))) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  have h3 : (d / (Z * R)) ^ k / ℓ ≤ (d / (Z * (c * b ^ p))) ^ k / b ^ (-q) :=
    div_le_div₀ (by positivity) h2 hbq hl
  refine h3.trans_eq ?_
  have hpow : (b ^ p) ^ k = b ^ (p * (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
  have h4 : d / (Z * (c * b ^ p)) = (d / (Z * c)) / b ^ p := by
    rw [← mul_assoc, div_div]
  rw [h4, div_pow, hpow, div_div, ← Real.rpow_add hb, div_eq_mul_inv, ← Real.rpow_neg hb.le,
    ← sub_eq_add_neg]

def tailEleven := 54 * lowCost (2*π/2) * (1024/1023) *
  (upperMass * tailCost * positionMoment 0 [])
def tailTwelve := 54 * lowCost (2*π/2) * (1024/1023) *
  ((∫ z, positiveKernel z) * positionMoment 12 [])

theorem tailEleven_nonneg : 0 ≤ tailEleven := by
  have h := lowCost_nonneg (by positivity : 0 ≤ 2*π/2)
  have ha := upperMass_nonneg
  have hb := tailCost_nonneg
  have hc := positionMoment_nonneg 0 []
  unfold tailEleven
  positivity

theorem tailTwelve_nonneg : 0 ≤ tailTwelve := by
  have h := lowCost_nonneg (by positivity : 0 ≤ 2*π/2)
  have he := positionMoment_nonneg 12 []
  have hk : 0 ≤ ∫ z, positiveKernel z := integral_nonneg fun z => (kernel_pos z).le
  unfold tailTwelve
  positivity

theorem lossRate_eq (d R : ℝ) :
    lossRate d R = tailEleven * (d/R)^11 + tailTwelve * (d/R)^12 := by
  unfold lossRate positionCost tailEleven tailTwelve
  ring

theorem tail_power (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d) (hd' : d ≤ 2)
    (hr : c * b ^ p ≤ R) (hl : b ^ (-q) ≤ ℓ) (hN : 1 ≤ N) (n k : ℕ) :
    (d / (zeta n * R))^k / ℓ ≤ (320/c)^k * m N n ^ (2*k) * b ^ (-(p*k-q)) := by
  have hz := zeta_pos n
  have hs := Real.rpow_pos_of_pos hb (-(p*k-q))
  refine (position_gain hb hc hz hd hr hl k).trans ?_
  rw [pow_mul,← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hs.le
  rw [← div_div, div_eq_mul_inv d]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul hd' (inv_zeta_le hN n) (by positivity) (by norm_num)) hc.le).trans_eq ?_
  ring

theorem lossRate_scale (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d) (hd' : d ≤ 2)
    (hr : c * b ^ p ≤ R) (hl : b ^ (-q) ≤ ℓ) (hN : 1 ≤ N) (n : ℕ) :
    lossRate d (zeta n * R) / ℓ ≤
      tailEleven * (320/c)^11 * m N n ^ 22 * b ^ (-(11*p-q)) +
      tailTwelve * (320/c)^12 * m N n ^ 24 * b ^ (-(12*p-q)) := by
  rw [lossRate_eq,add_div,mul_div_assoc,mul_div_assoc tailTwelve]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (tail_power hb hc hd hd' hr hl hN n 11) tailEleven_nonneg)
    (mul_le_mul_of_nonneg_left (tail_power hb hc hd hd' hr hl hN n 12)
      tailTwelve_nonneg)).trans_eq ?_
  push_cast
  rw [mul_comm p 11,mul_comm p 12]
  simp only [mul_assoc]


theorem lossRate_margins :
    11*(1-γ₁/2) - γ₂ = (21969/2000:ℝ) ∧
    12*(1-γ₁/2) - γ₂ = (1498/125:ℝ) ∧
    11*(19/20:ℝ) - γ₂ = (261/25:ℝ) ∧
    12*(19/20:ℝ) - γ₂ = (1139/100:ℝ) := by
  norm_num [γ₁,γ₂]

theorem eventual_lossRate (hc : 0 < c) (h₁ : q < 11*p) (h₂ : q < 12*p) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ d R : ℝ, 0 ≤ d → d ≤ 2 → c * B N n ^ p ≤ R →
      lossRate d (zeta n * R) ≤ B N n ^ (-q) := by
  have he := tailEleven_nonneg
  have ht := tailTwelve_nonneg
  filter_upwards [eventually_ge_atTop 1,
    Pulse.polynomial_rpow_lt (sub_pos.mpr h₁)
      (show 0 ≤ tailEleven*(320/c)^11 by positivity) 22 (by norm_num : (0:ℝ) < 1/2),
    Pulse.polynomial_rpow_lt (sub_pos.mpr h₂)
      (show 0 ≤ tailTwelve*(320/c)^12 by positivity) 24 (by norm_num : (0:ℝ) < 1/2)]
    with N hN hA hB
  intro n d R hd hd' hr
  have hb := B_pos N n
  have hA' := hA n
  have hB' := hB n
  rw [show (22:ℝ) = (↑(22:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hA'
  rw [show (24:ℝ) = (↑(24:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hB'
  apply (div_le_one (Real.rpow_pos_of_pos hb (-q))).mp
  exact (lossRate_scale hb hc hd hd' hr (le_refl _) hN n).trans
    (by linarith only [hA',hB'])

theorem eventual_lossRate_cell :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ d R : ℝ, 0 ≤ d → d ≤ 2 → B N n ^ (19/20:ℝ) ≤ R →
      lossRate d (zeta n * R) ≤ η (B N n) γ₂ := by
  simpa only [one_mul,η] using eventual_lossRate zero_lt_one
    (by norm_num [γ₂] : γ₂ < 11*(19/20:ℝ)) (by norm_num [γ₂])


end CriticalNS.Scheme
