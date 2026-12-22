module

public import CriticalNS.Iteration.RestoreEquation
public import CriticalNS.Iteration.DampedInputResidual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 只在选取区间估计动量、能量与拉普拉斯。区间外从支撑推出零场，并把满测集一并伸缩到物理时间。 -/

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

theorem restore_bounds (h : GlobalTrace W Y) (hb : 0 < b) (hl : 0 < l)
    (he : ∀ᵐ t, StepEquation (1/l) (√b)⁻¹ (projectVelocity W t) (projectVelocity Y t) (F t) ∧
      residualBudget b' a' (b • F t) ≤ ENNReal.ofReal r)
    (hΔ : ∀ t, √b * physicalL1 (1/l) (physicalLaplace (1/l) (projectVelocity W t)) ≤ b')
    (hg : ∀ t, gap (E (timeUnit b l * t)) a' (∫ x, ‖(U b l • projectVelocity W t) x‖^2 ∂dx)) :
    PhysicalBounds E b' a' r (projectVelocity (restoreVelocity b l W))
      (projectVelocity (restoreSlope b l Y)) (restoreResidual b l F) := by
  refine ⟨restore_equation h hb hl (he.mono fun _ ht => ht.1),?_,?_,?_⟩
  · exact ae_pull_time (inv_pos.mpr (timeUnit_pos hb hl)) (he.mono fun _ ht => ht.2)
  · intro s
    rw [restore_project h.smooth,restore_laplace (V := projectVelocity W) h.leray.smooth hb hl,
      ← physicalL1_laplace (one_div_pos.mpr hl)]
    exact hΔ _
  intro s
  rw [restore_project h.smooth]
  have hi := hg ((timeUnit b l)⁻¹*s)
  rwa [mul_inv_cancel_left₀ (timeUnit_pos hb hl).ne'] at hi

theorem LayerTrace.bounds (h : LayerTrace n E c b a (1/l) k q W Y)
    (hb : 0 < b) (hl : 0 < l) (he : b*l = a) (hq : 0 ≤ q) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (heq : ∀ᵐ t ∂volume.restrict (Icc α β), ∃ R,
      StepEquation (1/l) (√b)⁻¹ (projectVelocity W t) (projectVelocity Y t) R ∧
      residualBudget b' a' (b • R) ≤ ENNReal.ofReal r)
    (hg : ∀ t ∈ Icc α β,
      √b * physicalL1 (1/l) (physicalLaplace (1/l) (projectVelocity W t)) ≤ b' ∧
      gap (E (timeUnit b l * t)) a' (∫ x, ‖(U b l • projectVelocity W t) x‖^2 ∂dx)) :
    PhysicalBounds E b' a' r (projectVelocity (restoreVelocity b l W))
      (projectVelocity (restoreSlope b l Y))
      (restoreResidual b l (traceResidual (1/l) (√b)⁻¹ W Y)) := by
  subst a
  have ha := mul_pos hb hl
  have h₀ : residualBudget b' a' (b • (0:Residual)) ≤ ENNReal.ofReal r := by
    simp [residualBudget,forceNorm,stressNorm,dualSize]
  have hfull (t : ℝ) :
      √b * physicalL1 (1/l) (physicalLaplace (1/l) (projectVelocity W t)) ≤ b' ∧
      gap (E (timeUnit b l * t)) a' (∫ x, ‖(U b l • projectVelocity W t) x‖^2 ∂dx) := by
    by_cases ht : t ∈ Icc α β
    · exact hg t ht
    have hE := energyTime_external hb ha hT hwin (t := t)
      (fun h' => ht (Ioo_subset_Icc_self h'))
    have hz := (h.localAt t).1 (hE.trans_le hq)
    rw [energyTime,mul_div_cancel_left₀ _ hb.ne',div_eq_iff ha.ne',zero_mul] at hE
    rw [projectVelocity,hz,leray_null,hE]
    simp [physicalLaplace,laplacian_null,physicalL1,gap,hb',ha']
  exact restore_bounds h.trace hb hl
    (h.transfer hb ha hq (P := fun R => residualBudget b' a' (b • R) ≤ ENNReal.ofReal r)
      h₀ hT hwin heq) (fun t => (hfull t).1) (fun t => (hfull t).2)


end CriticalNS.Scheme
