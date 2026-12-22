module

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.StepInput
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 由物理归纳条件直接取得同一套时间格、截止频带、主补偿选取和等变修正。保留任意包含全部活动窗的有限区间。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Pulse
open scoped NNReal ENNReal
variable {E : ℝ → ℝ} {d c T p κ ρ₀ C : ℝ}

theorem eventual_input_grid (hE : LipEnergy E) (hd : 0 < d) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hC : 0 ≤ C) (hp : 0 < p) (hκ : 2*p ≤ κ) (hκ' : κ < 1/4) (hρ₀ : 0 < ρ₀) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let l := pace.L d γ₁ N n
      let D := 1/l
      let hD := one_div_pos.mpr (pace.L_pos hd γ₁ N n)
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let R := gridEnd b (T/spacing b a)
      ∃ k j : ℕ, j ≤ k ∧ (k:ℝ)+1 ≤ depthCost d γ₁ γ₂ * m N n ^ 4 ∧
        η b γ₂ ≤ wavelength D k ∧ wavelength D k < 2*η b γ₂ ∧
        1 ≤ wavelength D j ∧ wavelength D j < 2 ∧
        wavelength (wavelength D j) (k-j) = wavelength D k ∧
        ∀ {W Y : Velocity} {F : ℝ → Residual},
        let v := rescaledVelocity b l (projectVelocity W)
        LocatedInput n E c a W Y →
        PhysicalBounds E b a (pace.ρ N n) (projectVelocity W) (projectVelocity Y) F →
        (∀ t x, ‖projectVelocity W t x‖ ≤ C * pace.peakLevel d γ₁ N n) →
        ∀ α β, Icc (-R) R ⊆ Icc α β →
        HasLocalGrid n (k-j) E (gapAt E (projectVelocity W) b a) c b a D (wavelength D j) (pace.ρ N n)
          (pace.cellPrice d N n) (pace.cellPrice d N n * wavelength D k) hD k T
          (amplitudePrice C) p hκ' ρ₀ α β v (rescaledResidual b l F) := by
  obtain ⟨_,hK⟩ := hE.lipschitz
  filter_upwards [eventual_local_grid (pace := pace) hE hd hc hsmall hT hbound hC hp hκ hκ' hρ₀] with N hN
  intro n l D hD b a R
  obtain ⟨k,j,hj,hk,hℓ,hℓ',h₁,h₂,h₃,hgrid⟩ := hN n
  refine ⟨k,j,hj,hk,hℓ,hℓ',h₁,h₂,h₃,?_⟩
  intro W Y F v h g htop
  have hb : 0 < b := pace.B_pos N n
  have hl : 0 < l := pace.L_pos hd γ₁ N n
  have hv : GlobalTrace v (rescaledSlope b l (projectVelocity Y)) := h.trace.leray.rescale hb hl
  have hw := h.trace.rescale hb hl
  refine hgrid g.energy_gap htop hv.smooth ?_ ?_ ?_ hv.lip ?_
    (h.source_eq hb hl (pace.B_mul_L d γ₁ N n) hK.continuous g)
    (hv.grid_data (h.project_eqn hb hl g))
  · rw [rescale_project h.trace.smooth]
    exact fun t => divergenceX_leray (hw.smooth t)
  · rw [rescale_project h.trace.smooth]
    exact fun t => integral_leray (hw.smooth t)
  · rw [rescale_project h.trace.smooth]
    exact fun t => equivariant_leray (hw.smooth t) (equivariant_scale (h.equiv _) _)
  · exact fun t => rescaledVelocity_laplace hb hl (h.trace.leray.smooth _) (g.laplace _)


end CriticalNS.Scheme
