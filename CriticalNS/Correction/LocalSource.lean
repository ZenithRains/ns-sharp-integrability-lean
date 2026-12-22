module

public import CriticalNS.Correction.ActualCellLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 局域化归纳步的旧残差接口。只使用真实半径、原文两种对偶范数的和与分布在无散测试上的作用。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Pulse Radial ChoiceSpace
open scoped ENNReal NNReal

structure LocalSource (n : ℕ) (E : ℝ → ℝ) (c B a D r : ℝ) (F : ℝ → Residual) : Prop where
  measurable : ∀ φ, AEStronglyMeasurable (fun t => F t φ) volume
  bound : ∀ᵐ t, forceNorm (F t) + stressNorm D (F t) ≤ ENNReal.ofReal r
  equiv : ∀ᵐ t, EquivariantResidual (F t)
  localAt : ∀ᵐ t, LocalResidualAt (beta n * shellRadius E c B a t / D) (F t)
  quiet : ∀ᵐ t, energyTime E B a t ≤ 2 → F t = 0

variable {b a c g D r T d₀ P S : ℝ} {E : ℝ → ℝ} {K : ℝ≥0} {n k : ℕ}
    {F : ℝ → Residual}

theorem LocalSource.force (h : LocalSource n E c b a D r F) :
    ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal r :=
  h.bound.mono fun _ ht => le_trans le_self_add ht

theorem LocalSource.stress (h : LocalSource n E c b a D r F) :
    ∀ᵐ t, stressNorm D (F t) ≤ ENNReal.ofReal r :=
  h.bound.mono fun _ ht => le_trans le_add_self ht

theorem LocalSource.integrable (h : LocalSource n E c b a D r F) (hr : 0 ≤ r) (j : ℤ) :
    CellIntegrable (τ b) (midpoint b j) F :=
  cell_integrable hr h.measurable h.force _ _

theorem LocalSource.off_grid (h : LocalSource n E c b a D r F)
    (hb : 0 < b) (ha : 0 < a) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) :
    ∀ᵐ t, (∀ j : ↥(timeCells (T/spacing b a)), t ∉ cell (τ b) (midpoint b j)) → F t = 0 := by
  filter_upwards [h.quiet] with t ht hout
  apply ht
  by_contra! hpos
  rw [energyTime_eq E hb ha,energyAt] at hpos
  have hn : E (spacing b a * (t / τ b)) ≠ 0 := fun he => by rw [he,zero_div] at hpos; linarith
  have hp := spacing_pos hb ha
  have hu := hT _ hn
  rw [abs_mul,abs_of_pos hp] at hu
  obtain ⟨j,hj⟩ := timeCells_cover hb (show |t / τ b| ≤ T / spacing b a from
    (le_div_iff₀ hp).mpr (by linarith))
  exact hout j hj

theorem LocalSource.cell_law (h : LocalSource n E c b a D r F) (hr : 0 ≤ r)
    (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hD : 0 < D)
    (hη : 6 * η b g ≤ 2) (hw : windowRate K b a g < zeta n/20)
    (hpos : ∀ s, 2 * η b g < energyTime E b a s →
      ∀ G : Residual, EquivariantResidual G → forceNorm G ≤ ENNReal.ofReal r →
        stressNorm D G ≤ ENNReal.ofReal r →
        LocalResidualAt (layer n (shellRadius E c b a s) 2 / D) G →
        CellLaw n k D amplitudeFactor d₀ (shellRadius E c b a s) G P S) (j : ℤ) :
    CellLaw n k D amplitudeFactor d₀ (shellRadius E c b a (midpoint b j))
      (cellMean (h.integrable hr j)) P S :=
  actual_cell_law he hK hc hb ha hD hη hw _ h.localAt h.quiet hr h.force h.stress h.equiv hpos


end CriticalNS.Scheme
