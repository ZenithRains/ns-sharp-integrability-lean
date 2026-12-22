module

public import CriticalNS.Transport.DampedApplication
public import CriticalNS.Transport.DampedDyadic
public import CriticalNS.Transport.PositiveKernel
public import CriticalNS.Vortex.PriorBands
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 包络的中段和远段

低频漂移使用物理波长不小于 r₀ 的全部频带。中段 [r₀,r₁) 取物理 L¹，
远段 [r₁,∞) 取逐点上界。代价只含固定核的质量和两个几何常数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Chart CriticalNS.Fourier Set MeasureTheory

variable {L r r₀ r₁ c R A D t : ℝ} {p : ℕ} {W : Vec → ℝ} {v : Velocity}
  {J : Finset ℕ}

/-- 单位环面上的实际包络，用整数下标选波长。 -/
def sumEnvelope (W : Vec → ℝ) (L : ℝ) (J : Finset ℕ) (v : Velocity) (t : ℝ)
    (x : Torus) : ℝ :=
  ∑ i ∈ J, physicalEnvelope W L (wavelength L i) v t x

theorem totalEnvelope_apply (W : Vec → ℝ) (L : ℝ) (J : Finset ℕ) (v : Velocity)
    (t : ℝ) (x : Vec) :
    totalEnvelope W L J (wavelength L) v t x = sumEnvelope W L J v t (wrap x) :=
  bandEnvelope_apply _ _ _ _

theorem split_sumEnvelope (W : Vec → ℝ) (L : ℝ) (h₀ : 0 < r₀) (h₁ : r₀ ≤ r₁)
    (v : Velocity) (t : ℝ) :
    sumEnvelope W L (retained L r₀) v t =
      sumEnvelope W L (middle L r₀ r₁) v t + sumEnvelope W L (retained L r₁) v t := by
  funext x
  exact split_retained L h₀ h₁ (fun i => physicalEnvelope W L (wavelength L i) v t x)

namespace EuclideanEnvelope

theorem mass_nonneg (hw : EuclideanEnvelope W p c R) : 0 ≤ ∫ z, W z :=
  integral_nonneg hw.nonneg

theorem sumEnvelope_nonneg (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (J : Finset ℕ)
    (v : Velocity) (t : ℝ) (x : Torus) : 0 ≤ sumEnvelope W L J v t x :=
  Finset.sum_nonneg fun i _ => hw.band_nonneg hL (wavelength_pos hL i) v t x

theorem sumEnvelope_smooth (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (J : Finset ℕ)
    (v : Velocity) (t : ℝ) : SmoothScalar (sumEnvelope W L J v t) :=
  ContDiff.sum fun i _ =>
    envelope_smooth (hw.finite (div_pos (wavelength_pos hL i) hL)) _ _

theorem sumEnvelope_integrable (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (J : Finset ℕ)
    (v : Velocity) (t : ℝ) : Integrable (sumEnvelope W L J v t) dx :=
  ((hw.sumEnvelope_smooth hL J v t).memLp 1).integrable le_rfl

theorem band_mass_le (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (hr : 0 < r)
    (hv : L ^ 3 * (∫ y, ‖velocityBand L r v t y‖ ∂dx) ≤ A * r ^ 2) :
    L ^ 3 * (∫ x, physicalEnvelope W L r v t x ∂dx) ≤ (∫ z, W z) * A * r := by
  rw [hw.mass hL hr]
  calc
    _ = (∫ z, W z) * (r⁻¹ * (L ^ 3 * ∫ y, ‖velocityBand L r v t y‖ ∂dx)) := by ring
    _ ≤ (∫ z, W z) * (r⁻¹ * (A * r ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (inv_pos.mpr hr).le) hw.mass_nonneg
    _ = _ := by field_simp

theorem band_sup_le (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (hr : 0 < r)
    (hv : ∀ᵐ y ∂dx, ‖velocityBand L r v t y‖ ≤ D / r) (x : Torus) :
    physicalEnvelope W L r v t x ≤ (∫ z, W z) * D * (r ^ 2)⁻¹ := by
  exact ((le_abs_self _).trans (hw.sup_le hL hr hv x)).trans_eq (by field_simp)

theorem middle_mass_le (hw : EuclideanEnvelope W p c R)
    (hL : 0 < L) (h₀ : 0 < r₀) (h₁ : 0 ≤ r₁) (hA : 0 ≤ A)
    (hv : ∀ i ∈ middle L r₀ r₁,
      L ^ 3 * (∫ y, ‖velocityBand L (wavelength L i) v t y‖ ∂dx) ≤ A * (wavelength L i) ^ 2) :
    L ^ 3 * (∫ x, sumEnvelope W L (middle L r₀ r₁) v t x ∂dx) ≤
      2 * (∫ z, W z) * A * r₁ := by
  have hi (i : ℕ) (_ : i ∈ middle L r₀ r₁) :
      Integrable (physicalEnvelope W L (wavelength L i) v t) dx :=
    ((envelope_smooth (hw.finite (div_pos (wavelength_pos hL i) hL)) _ _).memLp 1).integrable le_rfl
  unfold sumEnvelope
  rw [integral_finsetSum _ hi, Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i hi => hw.band_mass_le hL (wavelength_pos hL i)
    (hv i hi))).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_middle hL h₀ h₁)
    (mul_nonneg hw.mass_nonneg hA)).trans_eq (by ring)

theorem retained_sup_le (hw : EuclideanEnvelope W p c R)
    (hL : 0 < L) (hr : 0 < r) (hD : 0 ≤ D)
    (hv : ∀ i ∈ retained L r, ∀ᵐ y ∂dx,
      ‖velocityBand L (wavelength L i) v t y‖ ≤ D / wavelength L i) (x : Torus) :
    sumEnvelope W L (retained L r) v t x ≤ 4/3 * (∫ z, W z) * D * (r ^ 2)⁻¹ := by
  refine (Finset.sum_le_sum (fun i hi => hw.band_sup_le hL (wavelength_pos hL i)
    (hv i hi) x)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_retained_inv_sq hL hr)
    (mul_nonneg hw.mass_nonneg hD)).trans_eq (by ring)

end EuclideanEnvelope

open CriticalNS.Scheme
open scoped Real

/-- 固定核对应的中段质量常数。 -/
def midConstant : ℝ :=
  2 * (∫ z, positiveKernel z) * kernelMoment (greenProfile bandProfile) 0

/-- 固定核对应的远段逐点常数。 -/
def farConstant : ℝ :=
  4/3 * (∫ z, positiveKernel z) * (4 * (3/π)^3)

theorem midConstant_nonneg : 0 ≤ midConstant :=
  mul_nonneg (mul_nonneg (by norm_num) actual_kernel.mass_nonneg) (kernelMoment_nonneg _ _)

theorem farConstant_nonneg : 0 ≤ farConstant :=
  mul_nonneg (mul_nonneg (by norm_num) actual_kernel.mass_nonneg) (by positivity)

def majorant (L r : ℝ) (v : Velocity) (t : ℝ) : Torus → ℝ :=
  sumEnvelope positiveKernel L (retained L r) v t

theorem majorant_wrap (L r : ℝ) (v : Velocity) (t : ℝ) (x : Vec) :
    majorant L r v t (wrap x) =
      totalEnvelope positiveKernel L (retained L r) (wavelength L) v t x :=
  (totalEnvelope_apply _ _ _ _ _ _).symm

theorem majorant_nonneg (hL : 0 < L) (r : ℝ) (v : Velocity) (t : ℝ) (x : Torus) :
    0 ≤ majorant L r v t x :=
  actual_kernel.sumEnvelope_nonneg hL _ v t x

theorem majorant_smooth (hL : 0 < L) (r : ℝ) (v : Velocity) (t : ℝ) :
    SmoothScalar (majorant L r v t) :=
  actual_kernel.sumEnvelope_smooth hL _ v t

variable {B : ℝ}

theorem middle_bound (hL : 0 < L) (h₀ : 0 < r₀) (h₁ : 0 ≤ r₁)
    (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B) :
    L ^ 3 * (∫ x, sumEnvelope positiveKernel L (middle L r₀ r₁) v t x ∂dx) ≤
      midConstant * Real.sqrt B * r₁ := by
  refine (actual_kernel.middle_mass_le hL h₀ h₁
    (mul_nonneg (kernelMoment_nonneg _ _) (Real.sqrt_nonneg B))
    (v := v) (t := t) (fun i _ => priorBand_L1 (wavelength_pos hL i) hL hv hΔ)).trans_eq ?_
  unfold midConstant
  ring

/-- 取 r=r₁ 给远段界，取 r=r₀ 给全部包络的逐点界。 -/
theorem majorant_bound (hL : 0 < L) (hr : 0 < r)
    (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B) (x : Torus) :
    majorant L r v t x ≤ farConstant * Real.sqrt B * (r ^ 2)⁻¹ := by
  refine (actual_kernel.retained_sup_le hL hr
    (D := 4 * (3/π)^3 * Real.sqrt B) (v := v) (t := t) (by positivity)
    (fun i _ => .of_forall (priorBand_LInf (wavelength_pos hL i) hL hv hΔ)) x).trans_eq ?_
  unfold farConstant
  ring

end CriticalNS.Damped
