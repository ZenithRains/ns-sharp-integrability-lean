module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.GridAdvance
public import CriticalNS.Iteration.DampedCorrectedGrid
public import CriticalNS.Iteration.DampedDerivativeGrid
public import CriticalNS.Iteration.DampedKeep
import Mathlib.Tactic.Positivity

/-! 带限时间修正的实际原像与导数。把区间内的导数零延拓后用于全时间的更新。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill Directions ChoiceSpace Radial
open scoped Real Topology ENNReal NNReal

variable {N n k : ℕ} {E : ℝ → ℝ} {c T κ D α β ρ₀ P Q J U : ℝ}
    {hD : 0 < D} {v : Velocity} {F G : ℝ → Residual} {V X Y : Bands D (wavelength D k) → Velocity}

theorem correction_trace (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hwin : let b := pace.B N n
      let a := pace.δ (1+supEnergy E) γ₁ N n
      let u := gridEnd b (T/spacing b a)
      Icc (-u) u ⊆ Icc α β) (hab : α ≤ β)
    (h : TimeCorrection hD k (pace.B N n) ρ₀ P Q J α β v F G V X Y)
    (hX : ∀ i, BoundedPartialsOn (X i) α β)
    (he : ∀ t ∈ Icc α β, ∀ i, Equivariant (physicalCurl D (V i t))) :
    let d := 1+supEnergy E
    let b := pace.B N n
    let a := pace.δ d γ₁ N n
    let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
    let z := totalVelocity D V
    let z' := totalVelocity D X
    LayerTrace n E c b a (1/pace.L d γ₁ N n) 17 (2*η b γ₁)
      (M.localInput z) (extendZero α β (M.slope z z')) := by
  intro d b a M z z'
  have hb := pace.B_pos N n
  have ha := pace.δ_pos (start_pos hE) γ₁ N n
  have hq := η_pos hb γ₁
  obtain ⟨h₀,h₁⟩ := extendedRadius_step (pace := pace) hE hc hsmall γ₁_pos.le N n
  rw [step_domain (pace := pace)]
  exact localInput_trace (D := b/a) (n := n) M hb ha hq (fun t => h₀.trans_le (h₁ t).1)
    (fun t => (h₁ t).2.1.trans (h₁ t).2.2.le) hbound hwin hab (h.trace_total hX)
    (fun t ht => equivariant_sum (he t ht))

theorem project_extendZero_on {σ : ℝ} {R R' : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ}
    (M : MovingCut α β σ R R' χ ψ) (u u' : Velocity) {t : ℝ} (ht : t ∈ Icc α β) :
    projectVelocity (extendZero α β (M.slope u u')) t = M.projectedSlope u u' t := by
  rw [projectVelocity,extendZero_on ht]
  rfl

theorem correction_laplace_nonneg (hU : 0 ≤ U) (hκ : κ < 1/4) :
    0 ≤ laplaceMain (oneScale (timeInputCost U 2) hκ) + 1 := by
  have hm := massJetBase_nonneg
  have hY : 0 ≤ oneScale (timeInputCost U 2) hκ :=
    mul_nonneg (oneFactor_nonneg hκ) (timeInputCost_nonneg hU zero_le_two)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ := γ₁_pos.trans γ₁_lt_γ₂
  unfold laplaceMain
  positivity

end CriticalNS.Scheme
