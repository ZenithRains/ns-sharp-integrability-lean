module

public import CriticalNS.Vortex.DampedPairing
public import CriticalNS.Transport.DampedPhysical
import CriticalNS.Vortex.CommutatorNorm

/-! 第三节。在配对前对有序偏导的模长求和，共用一个空间分界。
总 L¹ 成本按等式传递，不重复乘偏导个数。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set MeasureTheory CriticalNS.Fourier
open scoped ENNReal NNReal

variable {g : List Axis → Slice} {L d r₀ r₁ z t U A B : ℝ} {k : ℕ} {v : Velocity}

def jetMass (d : ℝ) (k : ℕ) (g : List Axis → Slice) (x : Torus) : ℝ :=
  ∑ j ∈ words k, ‖d ^ j.length • g j x‖

theorem jetMass_nonneg (d : ℝ) (k : ℕ) (g : List Axis → Slice) (x : Torus) :
    0 ≤ jetMass d k g x := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem jetMass_integrable (d : ℝ) (hg : ∀ j ∈ words k, Integrable (g j) dx) :
    Integrable (jetMass d k g) dx :=
  integrable_finsetSum _ fun j hj => ((hg j hj).smul (d ^ j.length)).norm

theorem jetMass_smul (m : Torus → ℝ) (d : ℝ) (k : ℕ) (g : List Axis → Slice) (x : Torus) :
    jetMass d k (fun j y => m y • g j y) x = ‖m x • jetMass d k g x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (jetMass_nonneg _ _ _ _)]
  unfold jetMass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_comm, norm_smul (m x)]

theorem physicalNorm_one_jetMass (hL : 0 < L) (hd : 0 ≤ d)
    (hg : ∀ j ∈ words k, Integrable (g j) dx) :
    physicalNorm L d k 1 g =
      ENNReal.ofReal (L ^ 3 * ∫ x, jetMass (d / L) k g x ∂dx) := by
  have hi (j : List Axis) (hj : j ∈ words k) :
      Integrable (fun x => ‖(d / L) ^ j.length • g j x‖) dx :=
    ((hg j hj).smul ((d / L) ^ j.length)).norm
  rw [physicalNorm_one hL hd, ENNReal.ofReal_pow hL.le, weightedNorm, Finset.mul_sum]
  unfold jetMass
  rw [integral_finsetSum _ hi, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl fun j hj =>
      weighted_order_physical (hg j hj) hL.le (div_nonneg hd hL.le) j.length
  · exact fun _ _ => mul_nonneg (pow_nonneg hL.le _) (integral_nonneg fun _ => norm_nonneg _)

theorem jetMass_ae_le_top (hL : 0 < L) (hd : 0 ≤ d)
    (hg : ∀ j ∈ words k, Integrable (g j) dx) :
    ∀ᵐ x ∂dx, ENNReal.ofReal (jetMass (d / L) k g x) ≤ physicalNorm L d k ∞ g := by
  have ha : ∀ᵐ x ∂dx, ∀ j : List Axis, ‖g j x‖ₑ ≤ eLpNormEssSup (g j) dx :=
    ae_all_iff.mpr fun _ => ae_le_eLpNormEssSup
  filter_upwards [ha] with x hx
  rw [physicalNorm_top hL hd, weightedNorm, jetMass,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (div_nonneg hd hL.le) _),
    ENNReal.ofReal_mul (pow_nonneg (div_nonneg hd hL.le) _),
    ENNReal.ofReal_pow (div_nonneg hd hL.le), ofReal_norm,
    eLpNorm_exponent_top (hg j hj).aestronglyMeasurable]
  exact mul_le_mul_right (hx j) _

/-- 任意标量配对估计可作用于空间导数的模长和，无需逐阶改变分界。 -/
theorem physicalNorm_pair_of_estimate {m : Torus → ℝ} {Q : ℝ}
    (hL : 0 < L) (hd : 0 ≤ d) (hm : MemLp m ∞ dx)
    (hg : ∀ j ∈ words k, Integrable (g j) dx)
    (hU : 0 ≤ U) (hA : 0 ≤ A)
    (htop : physicalNorm L d k ∞ g ≤ ENNReal.ofReal U)
    (hone : physicalNorm L d k 1 g ≤ ENNReal.ofReal A)
    (hest : ∀ Y : Torus → ℝ, Integrable Y dx → (∀ᵐ x ∂dx, ‖Y x‖ ≤ U) →
      L ^ 3 * (∫ x, ‖Y x‖ ∂dx) ≤ A → L ^ 3 * (∫ x, ‖m x • Y x‖ ∂dx) ≤ Q) :
    physicalNorm L d k 1 (fun j x => m x • g j x) ≤ ENNReal.ofReal Q := by
  have hsup : ∀ᵐ x ∂dx, ‖jetMass (d / L) k g x‖ ≤ U := by
    filter_upwards [jetMass_ae_le_top hL hd hg] with x hx
    rw [Real.norm_of_nonneg (jetMass_nonneg _ _ _ _)]
    exact (ENNReal.ofReal_le_ofReal_iff hU).mp (hx.trans htop)
  have hmass : L ^ 3 * (∫ x, ‖jetMass (d / L) k g x‖ ∂dx) ≤ A := by
    simp_rw [Real.norm_of_nonneg (jetMass_nonneg (d / L) k g _)]
    rw [physicalNorm_one_jetMass hL hd hg] at hone
    exact (ENNReal.ofReal_le_ofReal_iff hA).mp hone
  rw [physicalNorm_one_jetMass (g := fun j x => m x • g j x) hL hd
    (fun j hj => (hg j hj).smul_of_top_right hm)]
  simp_rw [jetMass_smul]
  exact ENNReal.ofReal_le_ofReal (hest _ (jetMass_integrable _ hg) hsup hmass)

theorem physicalNorm_pairing (hL : 0 < L) (hd : 0 ≤ d) (h₀ : 0 < r₀) (h₁ : 0 < r₁)
    (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B)
    (hg : ∀ j ∈ words k, Integrable (g j) dx)
    (hU : 0 ≤ U) (hA : 0 ≤ A)
    (htop : physicalNorm L d k ∞ g ≤ ENNReal.ofReal U)
    (hone : physicalNorm L d k 1 g ≤ ENNReal.ofReal A) :
    physicalNorm L d k 1 (fun j x => majorant L r₀ v t x • g j x) ≤
      ENNReal.ofReal (midConstant * Real.sqrt B * r₁ * U +
        farConstant * Real.sqrt B * (r₁ ^ 2)⁻¹ * A) :=
  physicalNorm_pair_of_estimate hL hd ((majorant_smooth hL r₀ v t).memLp ∞)
    hg hU hA htop hone fun _ => pairing_bound hL h₀ h₁ hv hΔ

theorem physicalNorm_interpolation (hz : 0 < z) (hL : 0 < L) (hd : 0 ≤ d) (h₀ : 0 < r₀)
    (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B)
    (hg : ∀ j ∈ words k, Integrable (g j) dx)
    (hU : 0 ≤ U) (hA : 0 ≤ A)
    (htop : physicalNorm L d k ∞ g ≤ ENNReal.ofReal U)
    (hone : physicalNorm L d k 1 g ≤ ENNReal.ofReal A) :
    physicalNorm L d k 1 (fun j x => majorant L r₀ v t x • g j x) ≤
      ENNReal.ofReal ((midConstant * z + farConstant * (z ^ 2)⁻¹) * Real.sqrt B *
        (U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ))) :=
  physicalNorm_pair_of_estimate hL hd ((majorant_smooth hL r₀ v t).memLp ∞)
    hg hU hA htop hone fun _ => pairing_interpolation hz hL h₀ hv hΔ

end CriticalNS.Damped
