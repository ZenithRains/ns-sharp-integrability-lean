module

public import Hexagon.LocalSource
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 对给定能量一次选取 N，任一步先固定总频带深度与位置的第一条频带，再对所有格选择主概率。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Pulse Radial ChoiceSpace
open scoped ENNReal NNReal
variable {E : ℝ → ℝ} {d c : ℝ}

def cellPrice (d : ℝ) (N n : ℕ) :=
  cellScale (depthCost d γ₁ γ₂) * m N n ^ 20 * ρ N n

theorem cellPrice_nonneg (d : ℝ) (N n : ℕ) : 0 ≤ cellPrice d N n := by
  have h := cellScale_pos (depthCost_pos d γ₁_pos.le (γ₁_pos.trans γ₁_lt_γ₂).le).le
  have hr := ρ_pos N n
  unfold cellPrice
  positivity

theorem eventually_cellPrice_small (d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n, cellPrice d N n < ε :=
  polynomial_ρ_small _ _ hε

theorem eventual_actual_cells (hE : LipEnergy E) (hd : 0 < d) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let D := 1 / L d γ₁ N n
      let b := B N n
      let a := δ d γ₁ N n
      let q := η b γ₂
      ∃ k j : ℕ, j ≤ k ∧ (k:ℝ)+1 ≤ depthCost d γ₁ γ₂ * m N n ^ 4 ∧
        q ≤ wavelength D k ∧ wavelength D k < 2*q ∧
        1 ≤ wavelength D j ∧ wavelength D j < 2 ∧
        wavelength (wavelength D j) (k-j) = wavelength D k ∧
        ∀ {F : ℝ → Residual} (hF : LocalSource n E c b a D (ρ N n) F) (i : ℤ),
          CellLaw n (k-j) D amplitudeFactor (wavelength D j)
            (shellRadius E c b a (midpoint b i))
            (cellMean (hF.integrable (ρ_pos N n).le i))
            (cellPrice d N n) (cellPrice d N n * wavelength D k) := by
  obtain ⟨K,hK⟩ := hE.2.2
  filter_upwards [eventual_cell_misfit hd γ₁_pos.le amplitudeFactor_pos,
    eventually_window_rate K hd γ₁_pos.le (by norm_num [γ₁]),
    eventually_η_small γ₁_pos,eventually_radius_min hE.1 hc hd] with N hpos hw hη hr
  intro n
  obtain ⟨k,j,hj,hk,hl,hu,h₀,h₂,heq,hp⟩ := hpos n
  refine ⟨k,j,hj,hk,hl,hu,h₀,h₂,heq,?_⟩
  intro F hF i
  have hb := B_pos N n
  have ha := δ_pos hd γ₁ N n
  have hD := one_div_pos.mpr (L_pos hd γ₁ N n)
  refine hF.cell_law (ρ_pos N n).le hE.1 hK hc hb ha hD (g := γ₁)
    (by linarith [hη n]) (hw n) ?_ i
  intro t ht G hg hf hs hl
  have hR := shellRadius_upper hE hc hsmall hb ha t
  have hu : shellRadius E c (B N n) (δ d γ₁ N n) t ≤ 1 / L d γ₁ N n / 40 := by
    rw [L,one_div,inv_div]
    exact hR.le
  exact hp _ (hr n t ht.le) hu G hg hf hs _ le_rfl hl


end Hexagon.Positive
