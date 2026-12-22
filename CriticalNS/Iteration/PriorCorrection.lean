module

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.PriorSeparation
public import CriticalNS.Iteration.RestoreTrace
public import CriticalNS.Scales.PriorScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 旧代修正场回到当前单位。速度倍率为 α，一阶空间导数倍率为 α/Λ。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}

namespace Prior
variable {w : Fin n → SavedWave} {Z : Velocity} {D : ℝ} {j : ℕ}

structure GoodCorrection (D : ℝ) (Z : Velocity) : Prop where
  smooth : ∀ t, SmoothSlice (Z t)
  continuous : ∀ x, Continuous (fun t => Z t x)
  equivariant : ∀ t, Equivariant (Z t)
  div : ∀ t, divergenceX (Z t) = 0
  top : ∀ t x, ‖Z t x‖ ≤ 1
  grad : ∀ t x, ‖spatialGradient D (Z t) x‖ ≤ 1

def pullOld (d g : ℝ) (N n j : ℕ) :=
  pullVelocity (ratio pace d g N n j) (factor pace d g N n j)

theorem rescale_restore (d g : ℝ) (N n j : ℕ) (Z : Velocity) :
    rescaledVelocity (pace.B N n) (pace.L d g N n)
      (restoreVelocity (pace.B N j) (pace.L d g N j) Z) = pullOld pace d g N n j Z := by
  funext t
  simp only [rescaledVelocity,restoreVelocity,pullOld,pullVelocity,ratio,clockRatio,
    factor,div_eq_mul_inv,smul_smul]
  rw [mul_comm _ (U (pace.B N j) _),← mul_assoc,mul_comm _ (timeUnit (pace.B N n) _)]

theorem prior_gradient (h : SmoothSlice (Z (ratio pace d g N n j*t))) (hd : 0 < d)
    (x : Torus) :
    spatialGradient (1/pace.L d g N n) (pullOld pace d g N n j Z t) x =
      (factor pace d g N n j / (pace.L d g N j / pace.L d g N n)) •
        spatialGradient (1/pace.L d g N j) (Z (ratio pace d g N n j*t)) x := by
  rw [pullOld,pullVelocity,spatialGradient_smul h]
  simp only [spatialGradient,one_div,inv_inv,smul_smul]
  congr 1
  have hj := pace.L_pos hd g N j
  have hn := pace.L_pos hd g N n
  field_simp

end Prior
namespace Prior
variable {w : Fin n → SavedWave} {Z : Velocity} {D : ℝ} {j : ℕ}

theorem GoodCorrection.pull_bound {pace : Pace} (h : GoodCorrection (1/pace.L d g N j) Z)
    (hd : 0 < d) (n : ℕ) (t : ℝ) (x : Torus) :
    ‖pullOld pace d g N n j Z t x‖ ≤ factor pace d g N n j ∧
    ‖spatialGradient (1/pace.L d g N n) (pullOld pace d g N n j Z t) x‖ ≤
      factor pace d g N n j / (pace.L d g N j / pace.L d g N n) := by
  have hj := pace.L_pos hd g N j
  have hn := pace.L_pos hd g N n
  have ha : 0 < factor pace d g N n j :=
    div_pos (U_pos (pace.B_pos N j) hj) (U_pos (pace.B_pos N n) hn)
  constructor
  · rw [pullOld,pullVelocity,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le (h.top _ x)
  · rw [prior_gradient (pace := pace) (h.smooth _) hd,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos ha (div_pos hj hn))]
    exact mul_le_of_le_one_right (by positivity) (h.grad _ x)

theorem GoodCorrection.pull_ratio {pace : Pace} (h : GoodCorrection (1/pace.L d g N j) Z)
    (hd : 0 < d) (hg : 0 ≤ g) (hj : j ≤ n) (t : ℝ) (x : Torus) :
    ‖pullOld pace d g N n j Z t x‖ ≤ pace.B N j / pace.B N n ∧
    ‖spatialGradient (1/pace.L d g N n) (pullOld pace d g N n j Z t) x‖ ≤ pace.B N j / pace.B N n := by
  obtain ⟨h₀,h₁⟩ := h.pull_bound hd n t x
  have h₀' := pace.earlier_jet (N := N) hd hg hj 0
  have h₁' := pace.earlier_jet (N := N) hd hg hj 1
  refine ⟨h₀.trans ?_, h₁.trans ?_⟩
  · simpa only [factor,pow_zero,div_one] using h₀'.2.1.trans h₀'.2.2
  · simpa only [factor,pow_one] using h₁'.2.1.trans h₁'.2.2

end Prior

end CriticalNS.Scheme
