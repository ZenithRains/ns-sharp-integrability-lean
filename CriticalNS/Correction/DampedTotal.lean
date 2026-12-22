module

public import CriticalNS.Correction.DampedEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# 全频带的速度及导数代价

梯度与速度先合用单带的一份上界，再用最小波长与几何级数。
一阶、二阶质量在同一个二阶导数和内只用一次。这里保留频带数。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory

variable {L ℓ B P Q : ℝ} {U : Bands L ℓ → Slice}

theorem VelocityBounds.sum_top (hL : 0 < L) (hℓ : 0 < ℓ) (hB : 0 < B) (hP : 0 ≤ P)
    (h : ∀ w : Bands L ℓ, VelocityBounds L (wavelength L w) B P Q (U w)) (x : Torus) :
    let z := ∑ w, U w
    ‖z x‖ + ℓ * ‖spatialGradient L z x‖ ≤ P * Scale.τ B * (inverseBandFactor 3 * (ℓ^3)⁻¹) := by
  have hτ := Scale.τ_pos hB
  dsimp only
  rw [spatialGradient_sum (fun w => (h w).smooth),Finset.sum_apply,Finset.sum_apply]
  refine (add_le_add (norm_sum_le _ _) (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hℓ.le)).trans ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_inv_bands hL hℓ (by decide : 0 < 3))
    (by positivity : 0 ≤ P * Scale.τ B))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right ((mem_retained hℓ).mp w.property)
    (norm_nonneg _))).trans ((h w).top_point hL (wavelength_pos hL w) hB hP x)

theorem VelocityBounds.sum_gradient (hL : 0 < L) (hℓ : 0 < ℓ) (hB : 0 < B) (hP : 0 ≤ P)
    (h : ∀ w : Bands L ℓ, VelocityBounds L (wavelength L w) B P Q (U w)) (x : Torus) :
    ‖spatialGradient L (∑ w, U w) x‖ ≤ P * Scale.τ B * (inverseBandFactor 4 * (ℓ^4)⁻¹) := by
  have hτ := Scale.τ_pos hB
  rw [spatialGradient_sum (fun w => (h w).smooth),Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_inv_bands hL hℓ (by decide : 0 < 4))
    (by positivity : 0 ≤ P * Scale.τ B))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => (h w).gradient hL (wavelength_pos hL w) hB hP x

theorem VelocityBounds.derivatives_top (hL : 0 < L) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (hB : 0 < B) (hP : 0 ≤ P)
    (h : ∀ w : Bands L ℓ, VelocityBounds L (wavelength L w) B P Q (U w)) (x : Torus) :
    let z := ∑ w, U w
    ‖z x‖ + ‖spatialGradient L z x‖ ≤ 8/7 * P * Scale.τ B * (ℓ^4)⁻¹ := by
  dsimp only
  apply (mul_le_mul_iff_right₀ hℓ).mp
  rw [mul_add]
  refine (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hℓ₁) le_rfl).trans
    ((VelocityBounds.sum_top hL hℓ hB hP h x).trans_eq ?_)
  norm_num [inverseBandFactor]
  field_simp

theorem directionalMass_sum {ι : Type} [Fintype ι] {Z : ι → Slice}
    (hL : 0 < L) (h : ∀ i, SmoothSlice (Z i)) :
    directionalMass L (∑ i, Z i) ≤ ∑ i, directionalMass L (Z i) := by
  simp only [directionalMass,physicalDiff,partialSlice_sum h,Finset.smul_sum]
  rw [Finset.sum_comm (f := fun (i : ι) j => physicalL1 L (L⁻¹ • partialSlice j (Z i)))]
  exact Finset.sum_le_sum fun j _ => Fourier.physicalL1_sum_le hL
    (fun i => (smooth_physicalDiff (h i) L j).integrable)

theorem VelocityBounds.derivatives_mass (hL : 0 < L) (hQ : 0 ≤ Q)
    (h : ∀ w : Bands L ℓ, VelocityBounds L (wavelength L w) B P Q (U w)) :
    let z := ∑ w, U w
    directionalMass L z + physicalL1 L (physicalLaplace L z) ≤
      Fintype.card (Bands L ℓ) * (Q * √B) := by
  dsimp only
  have hs (w) := (h w).smooth
  rw [physicalLaplace_sum hs]
  refine (add_le_add (directionalMass_sum hL hs) (Fourier.physicalL1_sum_le hL
    (fun i => (smooth_physicalLaplace (hs i) L).integrable))).trans ?_
  rw [← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum (fun w _ => (h w).derivative_mass hL (wavelength_pos hL w) hQ)).trans_eq
    (by simp)

end CriticalNS.Damped
