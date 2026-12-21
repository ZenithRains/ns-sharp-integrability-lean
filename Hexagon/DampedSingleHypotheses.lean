module

public import Hexagon.DampedTemporalCoeff
public import Hexagon.SingleRestore

/-!
# 全环面单步的原始条件

先在旧速度上定义残差。逐点时间导数和光滑空间代表由全阶时间 Lipschitz 界
自动给出。任意其他导数或方程代表都给出同一组几乎处处预算。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Hexagon.Fourier Damped Scale
open scoped Real ENNReal

variable {E : ℝ → ℝ} {b a r D ν : ℝ} {v H : Velocity} {F : ℝ → Residual}

def canonicalResidual (D ν : ℝ) (v : Velocity) :=
  stepResidual D ν v (temporalSlope v)

theorem residual_unique (h : GlobalTrace v H)
    (he : ∀ᵐ t, StepEquation D ν (v t) (H t) (F t)) :
    canonicalResidual D ν v =ᵐ[volume] F := by
  have ht := globalTrace_of_lipschitz h.smooth h.lip
  filter_upwards [h.derivative,ht.derivative,h.slope,he] with t hd hd' hs heq
  have hu : temporalSlope v t = H t := funext fun x => (hd' x).unique (hd x)
  rw [canonicalResidual,stepResidual,hu,heq.residual_eq (h.smooth _) hs]

/-- 所有误差均在物理坐标中计量。 -/
structure StageConditions (E : ℝ → ℝ) (b a r : ℝ) (v : Velocity) : Prop where
  smooth : ∀ t, SmoothSlice (v t)
  lip : ∀ α β, TimeLipschitzOn v α β
  mean : ∀ t, (∫ x, v t x ∂dx) = 0
  div : ∀ t, divergenceX (v t) = 0
  quiet : ∀ t, E t ≤ 2*a → v t = 0
  gap : ∀ t, min (E t) a ≤ E t - energy v t ∧ E t - energy v t ≤ 10*a
  residual : ∀ᵐ t, residualBudget b a (canonicalResidual 1 1 v t) ≤ ENNReal.ofReal r
  laplace : ∀ t, (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ b

theorem StageConditions.input (h : StageConditions E b a r v) :
    Input E a v (temporalSlope v) :=
  ⟨globalTrace_of_lipschitz h.smooth h.lip,h.quiet,h.mean,h.div⟩

theorem StageConditions.physical (h : StageConditions E b a r v) :
    PhysicalBounds E b a r v (temporalSlope v) (canonicalResidual 1 1 v) := by
  refine ⟨stepResidual_equation h.input.trace 1 1,h.residual,h.laplace,fun t => ⟨?_,h.gap t⟩⟩
  intro ht
  simp [energy,h.quiet t ht]

theorem StageConditions.of_input (h : Input E a v H)
    (g : PhysicalBounds E b a r v H F) : StageConditions E b a r v := by
  refine ⟨h.trace.smooth,h.trace.lip,h.mean,h.div,h.quiet,fun t => (g.energy_gap t).2,?_,g.laplace⟩
  filter_upwards [residual_unique h.trace g.equation,g.residual] with t he hr
  rwa [he]

theorem stageConditions_iff :
    StageConditions E b a r v ↔ ∃ H F, Input E a v H ∧ PhysicalBounds E b a r v H F :=
  ⟨fun h => ⟨_,_,h.input,h.physical⟩,fun ⟨_,_,h,g⟩ => StageConditions.of_input h g⟩

theorem StageConditions.initial (hE : LipEnergy E) (hb : 0 < b) (r : ℝ) :
    StageConditions E b (1 + supEnergy E) r 0 := by
  have g := PhysicalBounds.initial hE hb r
  rw [show projectVelocity 0 = 0 from funext fun _ => leray_null] at g
  exact StageConditions.of_input ⟨GlobalTrace.zero,fun _ _ => rfl,fun _ => by simp,
    fun t => by simpa [leray_null] using divergenceX_leray (GlobalTrace.zero.smooth t)⟩ g

end Hexagon.Positive.Plain
