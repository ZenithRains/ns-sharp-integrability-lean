module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.WeakTimeTest
public import CriticalNS.Iteration.DampedStageTest
public import CriticalNS.Iteration.TestStress
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Evaluates the physical residual on zero-mean Leray projections of test slices to recover
the space-time weak momentum pairing against arbitrary solenoidal test fields. -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal RealInnerProductSpace
variable {V H φ : Velocity} {a b t M : ℝ} {ψ : ℝ → Torus → ℝ}
    {E : ℝ → ℝ} {c : ℝ} {N n : ℕ}

def weakTime (V φ : Velocity) (t : ℝ) := ∫ x, momentumPair V φ (t,x) ∂dx

theorem equation_at {F : Residual} (h : StepEquation 1 1 (V t) (H t) F)
    (hv : SmoothSlice (V t)) (hh : SmoothSlice (H t)) (hm : (∫ x, H t x ∂dx) = 0)
    (hφ : Test univ φ) (hd : SolenoidalTest φ)
    (hi : Integrable (fun x => momentumPair V φ (t,x)) dx) :
    (∫ x, pairRate V H φ t x ∂dx) - weakTime V φ t =
      F (projectTest (φ t) (hφ.smoothSlice t)) := by
  have hs := hφ.smoothSlice t
  have hr := (pairRate_cont hv hh hφ).integrable_of_hasCompactSupport
    (μ := dx) (.of_compactSpace _)
  have hi₀ := (pairValue_cont hh hφ).integrable_of_hasCompactSupport
    (μ := dx) (.of_compactSpace _)
  unfold pairValue at hi₀
  rw [h.solenoidal_test hv hh hm hs (hd.divergence t),weakTime,← integral_sub hr hi,
    ← integral_sub hi₀ (spatial_test_integrable hv hs)]
  refine integral_congr_ae (ae_of_all _ (fun x => ?_))
  dsimp only [pairRate,momentumPair]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

omit [Exponents] in
theorem weakTime_int (h : LocalL2 univ V) (hφ : Test univ φ) :
    Integrable (weakTime V φ) ∧
    (∫ z, momentumPair V φ z ∂timeSpace univ) = ∫ t, weakTime V φ t := by
  have hi := h.integrable_momentumPair hφ
  rw [timeSpace,Measure.restrict_univ] at hi ⊢
  exact ⟨hi.integral_prod_left,integral_prod _ hi⟩

theorem Stage.deriv_eq {pace : Pace} (s : Stage pace E c N n) (hE : LipEnergy E)
    (hφ : Test univ φ) (hd : SolenoidalTest φ) :
    ∀ᵐ t, deriv (timePair s.velocity φ) t - weakTime s.velocity φ t =
      s.A t (projectTest (φ t) (hφ.smoothSlice t)) := by
  have hi := s.localL2.integrable_momentumPair hφ
  rw [timeSpace,Measure.restrict_univ] at hi
  filter_upwards [timePair_deriv (V := s.velocity) (H := projectVelocity s.Y)
    s.located.trace.leray hφ (s.top hE),s.physical.equation,
    s.located.trace.slope,hi.prod_right_ae] with t hr he hy hi
  rw [hr]
  exact equation_at he (s.located.trace.leray.smooth t) (smooth_leray hy)
    (integral_leray hy) hφ hd hi
omit [Exponents] in
theorem timePair_zero {J : Set ℝ} (hz : ∀ r ∉ J, ∀ x, φ r x = 0)
    (V : Velocity) (t : ℝ) (ht : t ∉ J) : timePair V φ t = 0 := by
  simp [timePair,pairValue,hz t ht]

omit [Exponents] in
theorem weakTime_zero {J : Set ℝ} (hJ : IsCompact J)
    (hz : ∀ r ∉ J, ∀ x, φ r x = 0) (V : Velocity) (t : ℝ) (ht : t ∉ J) :
    weakTime V φ t = 0 := by
  have hder (x : Torus) (i : Axis) : deriv (fun s => φ s x i) t = 0 := by
    have he : (fun s => φ s x i) =ᶠ[𝓝 t] (fun _ => (0:ℝ)) :=
      (hJ.isClosed.isOpen_compl.eventually_mem ht).mono
        (fun r hr => by simp [hz r hr x])
    rw [he.deriv_eq,deriv_const]
  simp [weakTime,momentumPair,hder,hz t ht,laplacianX,partialX]

theorem stage_residual (hE : LipEnergy E) (hφ : Test univ φ) (hd : SolenoidalTest φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N n : ℕ) (s : Stage pace E c N n),
      let a := pace.δ (1+supEnergy E) γ₁ N n
      |∫ z, momentumPair s.velocity φ z ∂timeSpace univ| ≤ C * a * pace.ρ N n := by
  obtain ⟨J,hJ,_,hz⟩ := hφ.compact_time
  obtain ⟨C,hC,hr⟩ := hφ.residual_budget hd
  refine ⟨volume.real J*C,by positivity,?_⟩
  intro N n s a
  obtain ⟨hi,hf⟩ := weakTime_int s.localL2 hφ
  rw [hf,mul_assoc,mul_assoc]
  have hbd : ∀ᵐ t, |deriv (timePair s.velocity φ) t - weakTime s.velocity φ t| ≤
      C * (a * pace.ρ N n) := by
    filter_upwards [s.deriv_eq hE hφ hd,hr s.physical
      (pace.δ_pos (start_pos hE) γ₁ N n) (pace.ρ_pos N n).le] with t ht hrt
    rw [ht,← mul_assoc]
    exact hrt
  exact compact_derivative_error (timePair_ac s.located.trace.leray hφ (s.top hE))
    hi hJ (timePair_zero hz _) (weakTime_zero hJ hz _) hbd

end CriticalNS.Scheme
