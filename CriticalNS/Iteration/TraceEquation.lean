module

public import CriticalNS.Iteration.LayerTrace
public import CriticalNS.Iteration.DampedLocalSource
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 选取区间内的方程给出全时间方程。在时间斜率的例外集上约定残差为零，满测时间用动量在无散测试上的实际作用。 -/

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

variable {ν α β T A S : ℝ} {u y : Slice} {R : Residual}

open Classical in
def momentumResidual (D ν : ℝ) (u y : Slice) : Residual :=
  if h : SmoothSlice (momentum D ν u y) then sliceResidual D h else 0

theorem StepEquation.residual_eq (h : StepEquation D ν u y R)
    (hu : SmoothSlice u) (hy : SmoothSlice y) : momentumResidual D ν u y = R := by
  rw [momentumResidual,dite_eq_left (momentum_smooth hu hy D ν)]
  ext φ
  exact (h φ).symm

def traceResidual (D ν : ℝ) (W Y : Velocity) (t : ℝ) :=
  momentumResidual D ν (projectVelocity W t) (projectVelocity Y t)

theorem projected_eqn (h : GlobalTrace W Y) (D ν : ℝ) :
    ∀ᵐ t, StepEquation D ν (projectVelocity W t) (projectVelocity Y t) (traceResidual D ν W Y t) := by
  filter_upwards [h.leray.slope] with t ht
  change SmoothSlice (projectVelocity Y t) at ht
  have hv : SmoothSlice (projectVelocity W t) := h.leray.smooth _
  intro φ
  rw [traceResidual,momentumResidual,dite_eq_left (momentum_smooth hv ht D ν)]
  rfl

theorem LayerTrace.slope_quiet (h : LayerTrace n E c b a D k q W Y) :
    ∀ᵐ t, energyTime E b a t ≤ q → Y t = 0 := by
  filter_upwards [h.trace.derivative,ae_zero_epochs (E := Vec)
    {t | energyTime E b a t ≤ q}] with t hd hz
  intro ht
  funext x
  exact hz ht _ _ (fun s hs => congrFun ((h.localAt s).1 hs) x) (hd x)

theorem LayerTrace.exterior (h : LayerTrace n E c b a D k q W Y) (ν : ℝ) :
    ∀ᵐ t, energyTime E b a t ≤ q → traceResidual D ν W Y t = 0 := by
  filter_upwards [h.slope_quiet,h.trace.leray.slope] with t hy hs
  intro ht
  have he : StepEquation D ν (projectVelocity W t) (projectVelocity Y t) 0 := by
    rw [projectVelocity,projectVelocity,(h.localAt t).1 ht,hy ht,leray_null]
    exact StepEquation.null D ν
  exact he.residual_eq (h.trace.leray.smooth t) hs

theorem LayerTrace.transfer (h : LayerTrace n E c b a D k q W Y)
    (hb : 0 < b) (ha : 0 < a) (hq : 0 ≤ q) {P : Residual → Prop} (h₀ : P 0)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (he : ∀ᵐ t ∂volume.restrict (Icc α β), ∃ R,
      StepEquation D ν (projectVelocity W t) (projectVelocity Y t) R ∧ P R) :
    ∀ᵐ t, StepEquation D ν (projectVelocity W t) (projectVelocity Y t) (traceResidual D ν W Y t) ∧
      P (traceResidual D ν W Y t) := by
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp he,
    h.trace.leray.slope,h.exterior ν,projected_eqn h.trace D ν] with t ht hy hx heq
  refine ⟨heq,?_⟩
  by_cases hm : t ∈ Icc α β
  · obtain ⟨R,hR,hp⟩ := ht hm
    rw [traceResidual,hR.residual_eq (h.trace.leray.smooth t) hy]
    exact hp
  rw [hx ((energyTime_external hb ha hT hwin
    (fun h' => hm (Ioo_subset_Icc_self h'))).trans_le hq)]
  exact h₀

theorem LayerTrace.equation (h : LayerTrace n E c b a D k q W Y)
    (hb : 0 < b) (ha : 0 < a) (hq : 0 ≤ q) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (he : ∀ᵐ t ∂volume.restrict (Icc α β), ∃ R,
      StepEquation D ν (projectVelocity W t) (projectVelocity Y t) R ∧ DualPrice D R A S) :
    ∀ᵐ t, StepEquation D ν (projectVelocity W t) (projectVelocity Y t) (traceResidual D ν W Y t) ∧
      DualPrice D (traceResidual D ν W Y t) A S :=
  h.transfer hb ha hq ((DualPrice.zero D).mono hA hS) hT hwin he


end CriticalNS.Scheme
