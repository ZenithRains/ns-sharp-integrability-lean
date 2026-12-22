module

public import CriticalNS.Iteration.StepBudget
public import CriticalNS.Iteration.UniformGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 第 5 节的紧支撑原像。只记录物理坐标中的性质，投影后速度的归一化条件从这些性质导出。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Radial
open scoped ENNReal

def projectVelocity (W : Velocity) (t : ℝ) := leray (W t)

def rescaledResidual (b l : ℝ) (F : ℝ → Residual) (t : ℝ) :=
  b⁻¹ • F (timeUnit b l * t)

/-- 原像的时间、对称性和支撑性质。半径用单位环面的距离，未除以 L。 -/
structure LocatedInput (n : ℕ) (E : ℝ → ℝ) (c a : ℝ) (W Y : Velocity) : Prop where
  trace : GlobalTrace W Y
  equiv : ∀ t, Equivariant (W t)
  outside : ∀ t x, beta n * c * √(E t) < flatDist x 0 → W t x = 0
  quiet : ∀ t, E t ≤ 2*a → W t = 0

/-- 归纳中的方程、误差预算和能量。与原像的构造分开。 -/
structure PhysicalBounds (E : ℝ → ℝ) (b a r : ℝ)
    (V H : Velocity) (F : ℝ → Residual) : Prop where
  equation : ∀ᵐ t, StepEquation 1 1 (V t) (H t) (F t)
  residual : ∀ᵐ t, residualBudget b a (F t) ≤ ENNReal.ofReal r
  laplace : ∀ t, (∫ x, ‖laplacianSlice (V t) x‖ ∂dx) ≤ b
  energy_gap : ∀ t, gap (E t) a (energy V t)

variable {n : ℕ} {E : ℝ → ℝ} {b a c l r : ℝ} {W Y V H : Velocity} {F : ℝ → Residual}

theorem equivariant_scale {u : Slice} (h : Equivariant u) (c : ℝ) : Equivariant (c • u) := by
  apply (equivariant_iff_push _).mpr
  intro g
  rw [push_smul,(equivariant_iff_push _).mp h g]

theorem radius_physical (hb : 0 < b) (hl : 0 < l) (α : ℝ) (t : ℝ) (E : ℝ → ℝ) (c : ℝ) :
    α * shellRadius E c b (b*l) t / (1/l) = α*c*√(E (timeUnit b l * t)) := by
  rw [shellRadius,mul_div_cancel_left₀ _ hb.ne']
  field_simp

theorem quiet_physical (hb : 0 < b) (hl : 0 < l) (t : ℝ) (E : ℝ → ℝ) (q : ℝ) :
    energyTime E b (b*l) t ≤ q ↔ E (timeUnit b l * t) ≤ q*(b*l) := by
  rw [energyTime,mul_div_cancel_left₀ _ hb.ne',div_le_iff₀ (mul_pos hb hl)]

theorem LocatedInput.rescaled_eqn (h : LocatedInput n E c (b*l) W Y)
    (hb : 0 < b) (hl : 0 < l)
    (hf : ∀ᵐ t, StepEquation 1 1 (leray (W t)) (leray (Y t)) (F t)) :
    ∀ᵐ t, StepEquation (1/l) (√b)⁻¹ (leray (rescaledVelocity b l W t))
      (leray (rescaledSlope b l Y t)) (rescaledResidual b l F t) := by
  filter_upwards [ae_pull_time (timeUnit_pos hb hl) (hf.and h.trace.slope)] with t ht
  rw [rescaledVelocity,rescaledSlope,pullVelocity,rescaledResidual,
    leray_smul (h.trace.smooth _),leray_smul ht.2,
    StepEquation.rescale_iff hb hl (smooth_leray (h.trace.smooth _)) (divergenceX_leray (h.trace.smooth _))]
  exact ht.1

theorem LocatedInput.source (h : LocatedInput n E c (b*l) W Y)
    (hb : 0 < b) (hl : 0 < l) (hE : Continuous E)
    (g : PhysicalBounds E b (b*l) r (projectVelocity W) (projectVelocity Y) F) :
    LocalSource n E c b (b*l) (1/l) r (rescaledResidual b l F) := by
  refine LocalSource.of_trace hE (one_div_pos.mpr hl) (h.trace.rescale hb hl)
    (fun t => equivariant_scale (h.equiv _) _) ?_ ?_ (h.rescaled_eqn hb hl g.equation) ?_
  · intro t x hx
    rw [radius_physical hb hl] at hx
    rw [rescaledVelocity,Pi.smul_apply,h.outside _ _ hx,smul_zero]
  · intro t ht
    rw [rescaledVelocity,h.quiet _ ((quiet_physical hb hl _ _ _).mp ht),smul_zero]
  filter_upwards [ae_pull_time (timeUnit_pos hb hl) g.residual] with t ht
  rwa [rescaledResidual,budget_scaled hb hl]


theorem rescale_project (hw : ∀ t, SmoothSlice (W t)) (b l : ℝ) :
    rescaledVelocity b l (projectVelocity W) = projectVelocity (rescaledVelocity b l W) := by
  funext t
  exact (leray_smul (hw _) _).symm

theorem LocatedInput.project_eqn (h : LocatedInput n E c a W Y)
    (hb : 0 < b) (hl : 0 < l)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity Y) F) :
    ∀ᵐ t, StepEquation (1/l) (√b)⁻¹ (rescaledVelocity b l (projectVelocity W) t)
      (rescaledSlope b l (projectVelocity Y) t) (rescaledResidual b l F t) := by
  filter_upwards [ae_pull_time (timeUnit_pos hb hl) g.equation] with t ht
  exact (StepEquation.rescale_iff hb hl (smooth_leray (h.trace.smooth _))
    (divergenceX_leray (h.trace.smooth _))).mpr ht

theorem LocatedInput.source_eq (h : LocatedInput n E c a W Y)
    (hb : 0 < b) (hl : 0 < l) (ha : b*l = a) (hE : Continuous E)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity Y) F) :
    LocalSource n E c b a (1/l) r (rescaledResidual b l F) := by
  subst a
  exact h.source hb hl hE g

theorem LocatedInput.zero (n : ℕ) (E : ℝ → ℝ) (c a : ℝ) : LocatedInput n E c a 0 0 where
  trace := GlobalTrace.zero
  equiv := by intro t g x; simp
  outside _ _ _ := rfl
  quiet _ _ := rfl

theorem leray_null : leray 0 = 0 := by
  have h : SmoothSlice 0 := fun _ => contDiff_const
  simpa using leray_smul h 0

theorem laplacian_null : laplacianSlice 0 = 0 := by
  have h : SmoothSlice 0 := fun _ => contDiff_const
  simpa using laplacianSlice_smul h 0

theorem StepEquation.null (D ν : ℝ) : StepEquation D ν 0 0 0 := by
  have h : SmoothSlice 0 := fun _ => contDiff_const
  have hd : divergenceX 0 = 0 := by simpa [leray_null] using divergenceX_leray h
  intro φ
  rw [momentum,physicalDiv_outer h h hd,physicalLaplace,laplacian_null]
  simp [physicalAdvection,boxPair]

theorem PhysicalBounds.initial (hE : LipEnergy E) (hb : 0 < b) (r : ℝ) :
    PhysicalBounds E b (1 + supEnergy E) r (projectVelocity 0) (projectVelocity 0) 0 := by
  have h : projectVelocity 0 = 0 := funext fun _ => leray_null
  rw [h]
  refine ⟨ae_of_all _ fun _ => StepEquation.null 1 1,ae_of_all _ fun _ => ?_,
    fun t => ?_,fun t => ?_⟩
  · simp [residualBudget,forceNorm,stressNorm,dualSize]
  · simpa [laplacian_null] using hb.le
  · simpa [energy] using initial_gap hE t


end CriticalNS.Scheme
