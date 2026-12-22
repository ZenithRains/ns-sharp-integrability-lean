module

public import CriticalNS.Correction.DampedJoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# 能量估计中奇次倒波长的平方根求和

任意有限子族可直接使用末波长作上界。保留精确几何因子，
空间导数每增加一阶，公比再乘二，不依赖保留带的个数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

variable {b L ℓ d : ℝ}

theorem sqrt_band_step {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (j : ℕ) :
    √(1 / (b * (d/2)^(2*j+1))) =
      (2^j * √2) * √(1 / (b * d^(2*j+1))) := by
  have h_eq : 1 / (b * (d / 2) ^ (2 * j + 1)) =
      (2 ^ j * √2) ^ 2 * (1 / (b * d ^ (2 * j + 1))) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have h2 : (2 : ℝ) ^ (2 * j + 1) = (2 ^ j) ^ 2 * 2 := by
      rw [two_mul, pow_add, pow_add, pow_one]
      ring
    rw [h2]
    field_simp
  rw [h_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

def sqrtBandFactor (j : ℕ) := 2^j * √2 / (2^j * √2 - 1)

theorem sqrt_band_ratio (j : ℕ) : 1 < 2^j * √2 := by
  have h₂ : 1 < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  exact h₂.trans_le (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (by norm_num)))

theorem sqrtBandFactor_pos (j : ℕ) : 0 < sqrtBandFactor j :=
  div_pos (zero_lt_one.trans (sqrt_band_ratio j)) (sub_pos.mpr (sqrt_band_ratio j))

theorem sqrt_band_square (hb : 0 < b) (hd : 0 < d) (j : ℕ) :
    (sqrtBandFactor j * √(1 / (b * d^(2*j+1)))) ^ 2 =
      (sqrtBandFactor j)^2 * (1 / (b * d^(2*j+1))) := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]

theorem sum_sqrt_subfamily (hb : 0 < b) (hL : 0 < L) (hℓ : 0 < ℓ) (j : ℕ)
    {J : Finset ℕ} (hJ : ∀ i ∈ J, ℓ ≤ wavelength L i) :
    ∑ i ∈ J, √(1/(b*(wavelength L i)^(2*j+1))) ≤
      sqrtBandFactor j * √(1/(b*ℓ^(2*j+1))) := by
  refine sum_geometric_rising (sqrt_band_ratio j) (fun _ => Real.sqrt_nonneg _)
    (fun i => ?_) (Real.sqrt_nonneg _) (fun i hi => ?_)
  · rw [wavelength_succ,sqrt_band_step hb (wavelength_pos hL i)]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ.le (hJ i hi) _) hb.le))

theorem sum_sqrt_bands (hb : 0 < b) (hL : 0 < L) (hℓ : 0 < ℓ) (j : ℕ) :
    ∑ w : Bands L ℓ, √(1/(b*(wavelength L w)^(2*j+1))) ≤
      sqrtBandFactor j * √(1/(b*ℓ^(2*j+1))) := by
  rw [Finset.sum_coe_sort (retained L ℓ)
    (fun i => √(1/(b*(wavelength L i)^(2*j+1))))]
  exact sum_sqrt_subfamily hb hL hℓ j fun _ hi => (mem_retained hℓ).mp hi

theorem sum_sqrt_bands_sq (hb : 0 < b) (hL : 0 < L) (hℓ : 0 < ℓ) (j : ℕ) :
    (∑ w : Bands L ℓ, √(1/(b*(wavelength L w)^(2*j+1))))^2 ≤
      (sqrtBandFactor j)^2 * (1/(b*ℓ^(2*j+1))) := by
  rw [← sqrt_band_square hb hℓ]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    (sum_sqrt_bands hb hL hℓ j) 2

def inverseBandFactor (n : ℕ) : ℝ := 2^n / (2^n - 1)

theorem inverseBandFactor_pos {n : ℕ} (hn : 0 < n) : 0 < inverseBandFactor n :=
  div_pos (by positivity) (sub_pos.mpr (one_lt_pow₀ (by norm_num) hn.ne'))

theorem sum_inv_bands (hL : 0 < L) (hℓ : 0 < ℓ) {n : ℕ} (hn : 0 < n) :
    ∑ w : Bands L ℓ, ((wavelength L w)^n)⁻¹ ≤ inverseBandFactor n * (ℓ^n)⁻¹ := by
  rw [Finset.sum_coe_sort (retained L ℓ) (fun i => ((wavelength L i)^n)⁻¹)]
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n => exact sum_retained_inv_pow hL hℓ n

end CriticalNS.Damped
