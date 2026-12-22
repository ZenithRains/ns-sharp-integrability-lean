module

public import CriticalNS.Iteration.RestoreTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 物理方程的逆伸缩与能量、拉普拉斯质量的精确换算。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial
open scoped ENNReal NNReal
variable {n : ℕ} {E : ℝ → ℝ} {b a c l D q r t k j : ℝ}
    {W Y Z H V : Velocity} {F : ℝ → Residual}

theorem restore_equation (h : GlobalTrace W Y) (hb : 0 < b) (hl : 0 < l)
    (he : ∀ᵐ t, StepEquation (1/l) (√b)⁻¹ (projectVelocity W t) (projectVelocity Y t) (F t)) :
    ∀ᵐ s, StepEquation 1 1 (projectVelocity (restoreVelocity b l W) s)
      (projectVelocity (restoreSlope b l Y) s) (restoreResidual b l F s) := by
  have ht := timeUnit_pos hb hl
  have hu := U_pos hb hl
  filter_upwards [ae_pull_time (inv_pos.mpr ht) he,restore_project_slope h hb hl] with s hs hy
  have hv := (trace_restored h hb hl).smooth s
  apply (StepEquation.rescale_iff hb hl (smooth_leray hv) (divergenceX_leray hv)).mp
  rw [show leray (restoreVelocity b l W s) = restoreVelocity b l (projectVelocity W) s from
    congrFun (restore_project h.smooth b l) s,hy,restoreVelocity,restoreSlope,pullVelocity,pullVelocity,
    restoreResidual,inv_smul_smul₀ hu.ne',inv_smul_smul₀ hb.ne',smul_smul,
    show (U b l)⁻¹ * timeUnit b l * (U b l * (timeUnit b l)⁻¹) = 1 by field_simp,one_smul]
  exact hs

theorem restore_laplace (h : ∀ t, SmoothSlice (V t)) (hb : 0 < b) (hl : 0 < l) (s : ℝ) :
    (∫ x, ‖laplacianSlice (restoreVelocity b l V s) x‖ ∂dx) =
      √b * ((1/l) * ∫ x, ‖laplacianSlice (V ((timeUnit b l)⁻¹ * s)) x‖ ∂dx) := by
  simp only [restoreVelocity,pullVelocity,laplacianSlice_smul (h _),Pi.smul_apply,norm_smul,
    Real.norm_of_nonneg (U_pos hb hl).le,integral_const_mul]
  rw [U,div_eq_mul_inv,one_div,mul_assoc]

theorem physical_grid_time (hb : 0 < b) (hl : 0 < l) (he : b*l = a) (s : ℝ) :
    spacing b a * s = timeUnit b l * (τ b * s) := by
  subst a
  rw [← time_spacing hb hl]
  ring

theorem restore_gap (hb : 0 < b) (hl : 0 < l) (he : b*l = a)
    (hg : ∀ s, gap (E (spacing b a * s)) r (∫ x, ‖(U b l • V (τ b*s)) x‖^2 ∂dx)) :
    ∀ s, gap (E s) r (energy (restoreVelocity b l V) s) := by
  intro s
  have h := hg (((timeUnit b l)⁻¹*s)/τ b)
  rwa [physical_grid_time hb hl he,mul_div_cancel₀ _ (τ_pos hb).ne',
    mul_inv_cancel_left₀ (timeUnit_pos hb hl).ne'] at h


end CriticalNS.Scheme
