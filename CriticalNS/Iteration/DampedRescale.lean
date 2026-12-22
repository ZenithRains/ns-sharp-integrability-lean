module

public import CriticalNS.Correction.DampedEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# 物理旧速度在本步单位中的表示

l 是本步长度单位，物理盒边长 D = 1/l。环面仍用单位周期的坐标，
速度除以 U，时间乘以 timeUnit，每个物理空间导数再乘 l。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open CriticalNS.Damped CriticalNS.Fourier Chart MeasureTheory Set

def rescaledVelocity (B L : ℝ) (u : Velocity) (t : ℝ) : Slice :=
  (U B L)⁻¹ • u (timeUnit B L * t)

variable {B l a b α β t : ℝ} {u : Velocity}

theorem rescaledVelocity_transport (hu : TransportOn u α β)
    (ht : MapsTo (timeUnit B l * ·) (Icc a b) (Icc α β)) :
    TransportOn (rescaledVelocity B l u) a b := by
  refine ⟨?_,fun t h => (hu.smooth _ (ht h)).smul _,?_⟩
  · let f : ℝ × Torus → ℝ × Torus := fun p => (timeUnit B l * p.1,p.2)
    have hf : Continuous f := (continuous_const.mul continuous_fst).prodMk continuous_snd
    have hm : MapsTo f (Icc a b ×ˢ univ) (Icc α β ×ˢ univ) :=
      fun _ h => ⟨ht h.1,h.2⟩
    exact continuousOn_const.smul (hu.continuous.comp hf.continuousOn hm)
  intro s hs
  rw [rescaledVelocity,divergenceX_smul (hu.smooth _ (ht hs)),hu.div _ (ht hs)]
  ext
  simp

theorem rescaledVelocity_transport_on (hB : 0 < B) (hl : 0 < l)
    (hu : TransportOn u (timeUnit B l * a) (timeUnit B l * b)) :
    TransportOn (rescaledVelocity B l u) a b :=
  rescaledVelocity_transport hu fun _ hs =>
    ⟨mul_le_mul_of_nonneg_left hs.1 (timeUnit_pos hB hl).le,
      mul_le_mul_of_nonneg_left hs.2 (timeUnit_pos hB hl).le⟩

theorem rescaledVelocity_mean (hu : (∫ x, u (timeUnit B l * t) x ∂dx) = 0) :
    (∫ x, rescaledVelocity B l u t x ∂dx) = 0 := by
  simp only [rescaledVelocity,Pi.smul_apply,integral_smul,hu,smul_zero]

theorem rescaledVelocity_partial (hu : SmoothSlice (u (timeUnit B l * t))) (j : List Axis) :
    physicalPartial (1/l) j (rescaledVelocity B l u t) =
      (l^j.length / U B l) • partialsSlice j (u (timeUnit B l * t)) := by
  rw [physicalPartial,one_div,inv_pow,inv_inv,rescaledVelocity,partialsSlice_smul hu,smul_smul,
    div_eq_mul_inv]

theorem rescaledVelocity_laplace_eq (hB : 0 < B) (hl : 0 < l)
    (hu : SmoothSlice (u (timeUnit B l * t))) :
    (1/l) * (∫ x, ‖laplacianSlice (rescaledVelocity B l u t) x‖ ∂dx) =
      (∫ x, ‖laplacianSlice (u (timeUnit B l * t)) x‖ ∂dx) / √B := by
  simp only [rescaledVelocity,laplacianSlice_smul hu,Pi.smul_apply,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr (U_pos hB hl)).le,integral_const_mul]
  rw [U]
  field_simp

theorem rescaledVelocity_laplace (hB : 0 < B) (hl : 0 < l)
    (hu : SmoothSlice (u (timeUnit B l * t)))
    (hΔ : (∫ x, ‖laplacianSlice (u (timeUnit B l * t)) x‖ ∂dx) ≤ B) :
    (1/l) * (∫ x, ‖laplacianSlice (rescaledVelocity B l u t) x‖ ∂dx) ≤ √B := by
  rw [rescaledVelocity_laplace_eq hB hl hu,div_le_iff₀ (Real.sqrt_pos.mpr hB),
    Real.mul_self_sqrt hB.le]
  exact hΔ

theorem rescaledVelocity_energy (hB : 0 < B) (hl : 0 < l) (u : Velocity) (t : ℝ) :
    physicalEnergy (1/l) (rescaledVelocity B l u t) =
      (∫ x, ‖u (timeUnit B l * t) x‖^2 ∂dx) / (B*l) := by
  rw [physicalEnergy,one_div,inv_inv,integral_boxVolume hl]
  simp only [rescaledVelocity,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr
    (U_pos hB hl)).le,mul_pow,integral_const_mul,inv_pow]
  rw [← U_energy hB hl,div_eq_mul_inv,mul_inv,← mul_assoc]
  ac_rfl

end CriticalNS.Scale
