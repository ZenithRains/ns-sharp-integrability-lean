module

public import CriticalNS.Transport.PositiveKernel
public import CriticalNS.Transport.DampedApplication
public import CriticalNS.Transport.DampedDyadic
public import CriticalNS.Transport.TorusTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 公开版引理 3.1 的重构。旧速度在物理边长 L 的环面上，以单位坐标给出。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set MeasureTheory Chart CriticalNS.Scheme CriticalNS.Fourier
open scoped ENNReal NNReal

variable {ι : Type} {L d a b s t : ℝ} {k : ℕ}
  {v : Velocity} {J : Finset ι} {ρ : ι → ℝ}

/-- g l 是单位坐标有序弱导数。物理导数乘 L 的相应负幂，体积为 L³。 -/
def physicalNorm (L d : ℝ) (k : ℕ) (q : ℝ≥0∞) (g : List Axis → Slice) : ℝ≥0∞ :=
  ∑ l ∈ words k, ENNReal.ofReal d ^ l.length *
    eLpNorm ((L⁻¹)^l.length • g l) q (boxVolume L⁻¹)

theorem physicalNorm_eq (hL : 0 < L) (hd : 0 ≤ d) (k : ℕ) (q : ℝ≥0∞)
    (g : List Axis → Slice) :
    physicalNorm L d k q g =
      ENNReal.ofReal (L^3) ^ (1 / q).toReal * weightedNorm (d/L) k q g := by
  rw [physicalNorm, weightedNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [boxVolume, inv_pow L 3, inv_inv, eLpNorm_smul_measure_of_ne_zero
    (ENNReal.ofReal_pos.mpr (pow_pos hL 3)).ne', smul_eq_mul, eLpNorm_const_smul,
    ← ofReal_norm, Real.norm_of_nonneg (by positivity),
    div_eq_mul_inv d, ENNReal.ofReal_mul hd, mul_pow,
    ENNReal.ofReal_pow (inv_pos.mpr hL).le]
  ac_rfl

theorem physicalNorm_one (hL : 0 < L) (hd : 0 ≤ d) (k : ℕ) (g : List Axis → Slice) :
    physicalNorm L d k 1 g = ENNReal.ofReal (L^3) * weightedNorm (d/L) k 1 g := by
  simp [physicalNorm_eq hL hd]

theorem physicalNorm_top (hL : 0 < L) (hd : 0 ≤ d) (k : ℕ) (g : List Axis → Slice) :
    physicalNorm L d k ∞ g = weightedNorm (d/L) k ∞ g := by
  simp [physicalNorm_eq hL hd]

/-- 同一阻尼系数适用于所有步、波长、频带数、空间周期和时间区间。 -/
def fixedDamping : ℝ := dampingCoeff 36 lowerMass 4

theorem fixedDamping_reserve (hk : k ≤ 6) :
    fixedDamping / 2 ≤ fixedDamping -
      cost fixedDamping fixedDamping⁻¹ (envelopeCosts 36 4) (velocityCosts 36 lowerMass) k :=
  dampingCoeff_reserve 36 4 lowerMass_pos.le hk

def normCost (k : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k+1), (3 * ENNReal.ofReal fixedDamping) ^ j

theorem normCost_finite (k : ℕ) : normCost k ≠ ∞ :=
  ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.pow_ne_top
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top))

/-- 选定同一个正核。J 可取全部满足 ρ ≥ R₀ 的二进波长，允许空集。 -/
def solution (L : ℝ) (J : Finset ι) (ρ : ι → ℝ) (v : Velocity) (a b t s : ℝ) (f : Slice) :=
  evolve positiveKernel 36 lowerMass 4 L J ρ v a b t s f

theorem kept_ge_d {B β : ℝ} (hB : 1 ≤ B) (hd : 0 < d) (hβ : 0 ≤ β) (L : ℝ) :
    ∀ i ∈ retained L (B^β * d), d ≤ wavelength L i := by
  have h := le_mul_of_one_le_left hd.le (Real.one_le_rpow hB hβ)
  exact fun i hi => h.trans ((mem_retained (hd.trans_le h)).mp hi)

end CriticalNS.Damped
