module

public import Hexagon.DampedSingleTrace
public import Hexagon.DampedProjectedBands
public import Hexagon.GridEnergyBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# 门函数作用后的逐时界

速度与物理梯度可以在不同空间点取值。保留修正的梯度和拉普拉斯的
联合质量，以及它与旧解之间有符号配对的绝对值。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open Hexagon.Fourier Hexagon.Positive Chart MeasureTheory Set Pulse Scale
open scoped ENNReal Real RealInnerProductSpace

variable {D b ρ P Q J α β t A C M g ℓ : ℝ} {u z : Slice}

theorem smul_gradient_laplace (D g : ℝ) (hz : SmoothSlice z) :
    (∫ x, ‖spatialGradient D (g • z) x‖ ∂boxVolume D⁻¹) +
        physicalL1 D (physicalLaplace D (g • z)) =
      |g| * ((∫ x, ‖spatialGradient D z x‖ ∂boxVolume D⁻¹) +
        physicalL1 D (physicalLaplace D z)) := by
  have he : physicalLaplace D (g • z) = g • physicalLaplace D z := by
    rw [physicalLaplace,laplacianSlice_smul hz,physicalLaplace,smul_comm]
  simp only [he,spatialGradient_smul hz,norm_smul,Real.norm_eq_abs,integral_const_mul,
    physicalL1_smul_eq,mul_add]

theorem smul_pair_energy (D g : ℝ) (u z : Slice) :
    2 * |energyPair D⁻¹ u (g • z)| + physicalEnergy D (g • z) =
      |g| * (2 * |energyPair D⁻¹ u z|) + |g|^2 * physicalEnergy D z := by
  simp only [energyPair,physicalEnergy,Pi.smul_apply,real_inner_smul_right,integral_const_mul,
    abs_mul,norm_smul,Real.norm_eq_abs,mul_pow,mul_left_comm]

theorem TotalBounds.smul_energy {S : TensorField}
    (h : TotalBounds D ℓ b ρ P Q J u z S) (hg : |g| ≤ 1) :
    2 * |energyPair D⁻¹ u (g • z)| + physicalEnergy D (g • z) ≤
      2 * totalPairPrice D ℓ b ρ P Q + squareMass b ℓ P Q := by
  rw [smul_pair_energy]
  refine add_le_add ((mul_le_of_le_one_left (by positivity) hg).trans
    (mul_le_mul_of_nonneg_left h.pair zero_le_two)) ?_
  exact (mul_le_of_le_one_left (physicalEnergy_nonneg _ _)
    (pow_le_one₀ (abs_nonneg _) hg)).trans h.energy

variable {hD : 0 < D} {k : ℕ} {v : Velocity} {F G : ℝ → Residual}
    {V H Y : Bands D (wavelength D k) → Velocity} {θ : ℝ → ℝ}

theorem TimeCorrection.product_bounds (h : TimeCorrection hD k b ρ P Q J α β v F G V H Y)
    (hb : 0 < b) (hℓ : wavelength D k ≤ 1) (hp : 0 ≤ P)
    (hg : ∀ s, |θ s| ≤ 1) (hz : ∀ s ∉ Icc α β, θ s = 0)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (ha : (8/7+16/15) * P * τ b * ((wavelength D k)^4)⁻¹ ≤ A)
    (hc : (k+1:ℝ) * Q ≤ C)
    (hm : 2*totalPairPrice D (wavelength D k) b ρ P Q + squareMass b (wavelength D k) P Q ≤ M)
    (t : ℝ) :
    let z := timeProduct θ (totalVelocity D V) t
    (∀ x y, ‖z x‖ + ‖spatialGradient D z y‖ ≤ A) ∧
    (∫ x, ‖spatialGradient D z x‖ ∂boxVolume D⁻¹) +
      physicalL1 D (physicalLaplace D z) ≤ C * √b ∧
    2 * |energyPair D⁻¹ (v t) z| + physicalEnergy D z ≤ M := by
  intro z
  by_cases ht : t ∈ Icc α β
  · obtain ⟨hu,hd⟩ := h.zder hℓ hb hp ht
    have hs := (h.total t ht).smooth
    refine ⟨fun x y => ?_,?_,((h.total t ht).smul_energy (hg t)).trans hm⟩
    · simp only [z,timeProduct,Pi.smul_apply,spatialGradient_smul hs,norm_smul,Real.norm_eq_abs,
        ← mul_add]
      exact (mul_le_of_le_one_left (by positivity) (hg t)).trans ((hu x y).trans ha)
    change (∫ x, ‖spatialGradient D (θ t • totalVelocity D V t) x‖ ∂boxVolume D⁻¹) +
      physicalL1 D (physicalLaplace D (θ t • totalVelocity D V t)) ≤ _
    rw [smul_gradient_laplace _ _ hs]
    refine (mul_le_of_le_one_left (add_nonneg (integral_nonneg fun _ => norm_nonneg _)
      (physicalL1_nonneg hD _)) (hg t)).trans (hd.trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
  have he : z = 0 := by rw [show z = θ t • totalVelocity D V t from rfl,hz _ ht,zero_smul]
  have hC' := mul_nonneg hC (Real.sqrt_nonneg b)
  simp [he,spatialGradient_null,physicalLaplace_zero,physicalL1,energyPair,physicalEnergy,hA,hC',hM]

end Hexagon.Damped
