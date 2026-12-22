module

public import CriticalNS.Iteration.RestoreBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 合并旧场、局域修正与真实脉冲。速度投影逐时相加，斜率投影只在共同满测集上使用。 -/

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

variable {α β T b' a' : ℝ}

theorem project_sum (hw : SmoothSlice (W t)) (hz : SmoothSlice (Z t)) (hv : SmoothSlice (V t)) :
    projectVelocity (W + Z + V) t = projectVelocity W t + projectVelocity Z t + projectVelocity V t := by
  simp only [projectVelocity,Pi.add_apply,leray_add (hw.add hz) hv,leray_add hw hz]

theorem project_new (h : GlobalTrace W Y) (hz : GlobalTrace Z H) {M : Velocity}
    (hv : GlobalTrace V M) (hb : 0 < b) (hl : 0 < l) :
    projectVelocity (rescaledVelocity b l W + Z + V) =
      rescaledVelocity b l (projectVelocity W) + projectVelocity Z + projectVelocity V := by
  funext t
  rw [project_sum ((h.rescale hb hl).smooth t) (hz.smooth t) (hv.smooth t),
    ← rescale_project h.smooth]
  rfl

theorem project_slope_new (h : GlobalTrace W Y) (hz : GlobalTrace Z H) {M : Velocity}
    (hv : GlobalTrace V M) (hb : 0 < b) (hl : 0 < l) :
    ∀ᵐ t, projectVelocity (rescaledSlope b l Y + H + M) t =
      rescaledSlope b l (projectVelocity Y) t + projectVelocity H t + projectVelocity M t := by
  filter_upwards [ae_pull_time (timeUnit_pos hb hl) h.slope,hz.slope,hv.slope] with t hy ht hm
  rw [project_sum (W := rescaledSlope b l Y) (hy.smul _) ht hm]
  exact congrArg (fun u => u + projectVelocity H t + projectVelocity M t) (leray_smul hy _)

theorem velocity_increment (h : GlobalTrace W Y) (hz : GlobalTrace Z H) {M : Velocity}
    (hv : GlobalTrace V M) (hb : 0 < b) (hl : 0 < l) :
    projectVelocity (restoreVelocity b l (rescaledVelocity b l W + Z + V)) =
      projectVelocity W + restoreVelocity b l (projectVelocity Z + projectVelocity V) := by
  rw [restore_project (((h.rescale hb hl).add hz).add hv).smooth,project_new h hz hv hb hl,
    add_assoc,restore_add,restore_rescale hb hl]

theorem LocatedInput.next_bounds {M : Velocity} (h : LocatedInput n E c a W Y)
    (hb : 0 < b) (hl : 0 < l) (he : b*l = a) (hc : 0 ≤ c) (hq : 0 < q) (hsmall : 2*q ≤ 2)
    (hb' : 0 ≤ b') (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (hz : LayerTrace n E c b a (1/l) 17 (2*q) Z H)
    (hv : LayerTrace n E c b a (1/l) 10 (6*q) V M)
    (heq : ∀ᵐ t ∂volume.restrict (Icc α β), ∃ R,
      StepEquation (1/l) (√b)⁻¹
        (rescaledVelocity b l (projectVelocity W) t + projectVelocity Z t + projectVelocity V t)
        (rescaledSlope b l (projectVelocity Y) t + projectVelocity H t + projectVelocity M t) R ∧
      residualBudget b' (a*q) (b • R) ≤ ENNReal.ofReal r)
    (hg : ∀ t ∈ Icc α β,
      let u := rescaledVelocity b l (projectVelocity W) t + projectVelocity Z t + projectVelocity V t
      √b * physicalL1 (1/l) (physicalLaplace (1/l) u) ≤ b' ∧
      gap (E (timeUnit b l * t)) (a*q) (∫ x, ‖(U b l • u) x‖^2 ∂dx)) :
    let I := rescaledVelocity b l W + Z + V
    let J := rescaledSlope b l Y + H + M
    let W' := restoreVelocity b l I
    let Y' := restoreSlope b l J
    let F' := restoreResidual b l (traceResidual (1/l) (√b)⁻¹ I J)
    LocatedInput (n+1) E c (a*q) W' Y' ∧
      PhysicalBounds E b' (a*q) r (projectVelocity W') (projectVelocity Y') F' ∧
      projectVelocity W' =
        projectVelocity W + restoreVelocity b l (projectVelocity Z + projectVelocity V) := by
  have ha : 0 < a := he ▸ mul_pos hb hl
  have h' := h.next_layer hb hl he hc hq hsmall hz hv
  refine ⟨h'.restore hc hb hl he,?_,velocity_increment h.trace hz.trace hv.trace hb hl⟩
  refine h'.bounds hb hl he (by positivity) (by positivity) hb' hT hwin ?_ ?_
  · filter_upwards [heq,ae_restrict_of_ae
      (project_slope_new h.trace hz.trace hv.trace hb hl)] with t ht hproj
    rw [hproj,project_new h.trace hz.trace hv.trace hb hl]
    exact ht
  intro t ht
  rw [project_new h.trace hz.trace hv.trace hb hl]
  exact hg t ht


end CriticalNS.Scheme
