module

public import CriticalNS.Iteration.RateCell
public import CriticalNS.Correction.LocalSource
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 对给定能量一次选取 N，任一步先固定总频带深度与位置的第一条频带，再对所有格选择主概率。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Pulse Radial ChoiceSpace
open scoped ENNReal NNReal
variable {E : ℝ → ℝ} {d c : ℝ}

theorem eventual_actual_cells (hE : LipEnergy E) (hd : 0 < d) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let D := 1 / pace.L d γ₁ N n
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let q := η b γ₂
      ∃ k j : ℕ, j ≤ k ∧ (k:ℝ)+1 ≤ depthCost d γ₁ γ₂ * m N n ^ 4 ∧
        q ≤ wavelength D k ∧ wavelength D k < 2*q ∧
        1 ≤ wavelength D j ∧ wavelength D j < 2 ∧
        wavelength (wavelength D j) (k-j) = wavelength D k ∧
        ∀ {F : ℝ → Residual} (hF : LocalSource n E c b a D (pace.ρ N n) F) (i : ℤ),
          CellLaw n (k-j) D amplitudeFactor (wavelength D j)
            (shellRadius E c b a (midpoint b i))
            (cellMean (hF.integrable (pace.ρ_pos N n).le i))
            (pace.cellPrice d N n) (pace.cellPrice d N n * wavelength D k) := by
  obtain ⟨K,hK⟩ := hE.lipschitz
  filter_upwards [pace.eventual_cell_misfit hd γ₁_pos.le amplitudeFactor_pos,
    eventually_window_rate (pace := pace) K hd γ₁_pos.le (by linarith [γ₁_lt_one_thirtieth]),
    pace.eventually_η_small γ₁_pos,eventually_radius_min (pace := pace) hE.nonneg hc hd] with N hpos hw hη hr
  intro n
  obtain ⟨k,j,hj,hk,hl,hu,h₀,h₂,heq,hp⟩ := hpos n
  refine ⟨k,j,hj,hk,hl,hu,h₀,h₂,heq,?_⟩
  intro F hF i
  have hb := pace.B_pos N n
  have ha := pace.δ_pos hd γ₁ N n
  have hD := one_div_pos.mpr (pace.L_pos hd γ₁ N n)
  refine hF.cell_law (pace.ρ_pos N n).le hE.nonneg hK hc hb ha hD (g := γ₁)
    (by linarith [hη n]) (hw n) ?_ i
  intro t ht G hg hf hs hl
  have hR := shellRadius_upper hE hc hsmall hb ha t
  have hu : shellRadius E c (pace.B N n) (pace.δ d γ₁ N n) t ≤ 1 / pace.L d γ₁ N n / 40 := by
    rw [Pace.L,one_div,inv_div]
    exact hR.le
  exact hp _ (hr n t ht.le) hu G hg hf hs _ le_rfl hl


end CriticalNS.Scheme
