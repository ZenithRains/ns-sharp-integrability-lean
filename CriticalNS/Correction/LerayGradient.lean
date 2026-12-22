module

public import CriticalNS.Correction.LerayEndpoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Leray 的两端梯度界及二阶无对数估计。
物理旋度向 Frobenius 梯度的代价为 √2，向方向导数和的代价为 1。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open MeasureTheory Damped Chart
open scoped Real RealInnerProductSpace

variable {D r U W : ℝ} {v : Slice}

theorem norm_physicalCurl_gradient (D : ℝ) (v : Slice) (x : Torus) :
    ‖physicalCurl D v x‖ ≤ √2 * ‖spatialGradient D v x‖ := by
  rcases (norm_nonneg (physicalCurl D v x)).eq_or_lt with he | hp
  · rw [← he]
    positivity
  have h := curl_inner_le D v (physicalCurl D v) x
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at h
  exact (mul_le_mul_iff_left₀ hp).mp h

theorem mass_physicalCurl_gradient (hD : 0 < D) (hv : SmoothSlice v) :
    physicalL1 D (physicalCurl D v) ≤ √2 * ∫ x, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹ := by
  rw [physicalL1_boxVolume hD,← integral_const_mul]
  exact integral_mono (smooth_integrable_finite (smooth_physicalCurl hv D)).norm
    (((continuous_spatialGradient D hv).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _) (norm_physicalCurl_gradient D v)

theorem mass_physicalCurl_directional (hD : 0 < D) (hv : SmoothSlice v) :
    physicalL1 D (physicalCurl D v) ≤ directionalMass D v := by
  have hi (j : Axis) : Integrable (fun x => ‖physicalDiff D j v x‖) (boxVolume D⁻¹) :=
    (smooth_integrable_finite (smooth_physicalDiff hv D j)).norm
  simp only [directionalMass,physicalL1_boxVolume hD]
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  exact integral_mono (smooth_integrable_finite (smooth_physicalCurl hv D)).norm
    (integrable_finsetSum _ (fun j _ => hi j)) (norm_physicalCurl_le D v)

theorem Pcost_mass (hr : 0 < r) (hrD : r ≤ D) (hv : SmoothSlice v) :
    physicalL1 D (leray v) ≤ lerayLog D r (physicalL1 D v)
      (√2 * ∫ x, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹) :=
  leray_mass_log hr hrD hv le_rfl (mass_physicalCurl_gradient (hr.trans_le hrD) hv)

theorem Pcost_point (hr : 0 < r) (hrD : r ≤ D) (hv : SmoothSlice v)
    (hu : ∀ x, ‖v x‖ ≤ U) (hw : ∀ x, ‖spatialGradient D v x‖ ≤ W) (x : Torus) :
    ‖leray v x‖ ≤ lerayLog D r U (√2 * W) :=
  leray_point_log hr hrD hv hu (fun y =>
    (norm_physicalCurl_gradient D v y).trans
      (mul_le_mul_of_nonneg_left (hw y) (Real.sqrt_nonneg _))) x

theorem laplace_leray_eq_curl (D : ℝ) (hv : SmoothSlice v) :
    physicalLaplace D (leray v) = -physicalCurl D (physicalCurl D v) := by
  rw [physicalLaplace,← neg_curlX_curlX hv,physicalCurl,physicalCurl,
    curlX_smul (smooth_curlX hv),smul_smul,smul_neg,← inv_pow,sq]

theorem laplace_leray_point (D : ℝ) (hv : SmoothSlice v) (x : Torus) :
    ‖physicalLaplace D (leray v) x‖ ≤ √2 * ‖spatialGradient D (physicalCurl D v) x‖ := by
  rw [laplace_leray_eq_curl D hv,Pi.neg_apply,norm_neg]
  exact norm_physicalCurl_gradient _ _ _

theorem laplace_leray_mass (hD : 0 < D) (hv : SmoothSlice v) :
    physicalL1 D (physicalLaplace D (leray v)) ≤
      √2 * ∫ x, ‖spatialGradient D (physicalCurl D v) x‖ ∂boxVolume D⁻¹ := by
  rw [laplace_leray_eq_curl D hv]
  simpa only [physicalL1,Pi.neg_apply,norm_neg] using
    mass_physicalCurl_gradient hD (smooth_physicalCurl hv D)

theorem laplace_leray_directional (hD : 0 < D) (hv : SmoothSlice v) :
    physicalL1 D (physicalLaplace D (leray v)) ≤ directionalMass D (physicalCurl D v) := by
  rw [laplace_leray_eq_curl D hv]
  simpa only [physicalL1,Pi.neg_apply,norm_neg] using
    mass_physicalCurl_directional hD (smooth_physicalCurl hv D)

theorem laplace_leray_partial (hD : 0 < D) (hv : SmoothSlice v) :
    physicalL1 D (physicalLaplace D (leray v)) ≤
      ∑ i : Axis, ∑ j : Axis, physicalL1 D (physicalPartial D [i,j] v) := by
  refine (laplace_leray_directional hD hv).trans (Finset.sum_le_sum fun i _ => ?_)
  have he : physicalDiff D i (physicalCurl D v) = physicalCurl D (physicalDiff D i v) := by
    simpa only [physicalPartial_singleton] using physicalPartial_curl hv D [i]
  rw [he]
  refine (mass_physicalCurl_directional hD (smooth_physicalDiff hv D i)).trans_eq ?_
  exact Finset.sum_congr rfl fun j _ => by
    rw [← physicalPartial_singleton,physicalPartial_diff hv]
end CriticalNS.Fourier
