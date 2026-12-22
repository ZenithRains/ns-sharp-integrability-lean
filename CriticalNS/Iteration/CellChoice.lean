module

public import CriticalNS.Iteration.UniformCellLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 从各格平均独立构造原概率。所用轨道冲量、修正源和能量权重共用同一概率，空律依然保留补偿球面。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Scale Radial ChoiceSpace
open scoped ENNReal NNReal
variable {n k : ℕ} {D b a c d₀ r P S m₀ U : ℝ} {E g : ℝ → ℝ} {I : Finset ℤ}
    {F : ℝ → Residual}

theorem LocalSource.choose_law (h : LocalSource n E c b a D r F)
    (hr : 0 ≤ r) (hb : 0 < b) (ha : 0 < a)
    (hl : ∀ j : ℤ, CellLaw n k D amplitudeFactor d₀ (shellRadius E c b a (midpoint b j))
      (cellMean (h.integrable hr j)) P S) (I : Finset ℤ) :
    ∃ μ : ↥I → Measure (Primary (Fin (k+1))), ∃ _ : ∀ j, IsProbabilityMeasure (μ j),
    ∃ A : ↥I → Residual, ∀ j : ↥I,
      (∀ o ∈ (optionLaw (μ j)).support,
        D * flatDist (anchor o.1) 0 ≤ layer n (shellRadius E c b a (midpoint b j)) 7) ∧
      (¬activeCell (energyAt E b a) j → μ j = Measure.dirac blank) ∧
      A j = cellMisfit D amplitudeFactor d₀ (τ b) (cellMean (h.integrable hr j)) (μ j) ∧
      EquivariantResidual (A j) ∧ forceNorm (A j) ≤ ENNReal.ofReal P ∧
        stressNorm D (A j) ≤ ENNReal.ofReal S := by
  choose μ hμ hx hz hm using fun i : ↥I => (hl i : ∃ μ, _)
  let : ∀ i, IsProbabilityMeasure (μ i) := hμ
  refine ⟨μ,hμ,fun j => cellMisfit D amplitudeFactor d₀ (τ b)
    (cellMean (h.integrable hr j)) (μ j),fun i => ?_⟩
  exact ⟨hx i,fun hi => hz i (inactive_mean hb ha _ h.quiet hi),rfl,hm i _ (τ_pos hb)⟩

theorem ideal_misfit (hb : 0 < b) {e : ℝ → ℝ} {j : ℤ} (D : ℝ)
    (hl : ∀ i, LipschitzWith (U/(τ b)^2).toNNReal
      (cellAmp 2 (gridBand d₀ k) (τ b) m₀ e g j i))
    (G : Residual) (μ : Measure (Primary (Fin (k+1)))) [IsProbabilityMeasure μ] :
    cellMisfit D amplitudeFactor d₀ (τ b) G μ =
      G + (τ b)⁻¹ • meanResidual (optionLaw μ) (idealCell D hb hl)
        (idealCell_continuous hb hl D) := by
  rw [idealCell_mean]
  rfl

theorem grid_mean (hb : 0 < b) (D : ℝ) {e : ℝ → ℝ}
    (hl : ∀ (j : ↥I) i, LipschitzWith (U/(τ b)^2).toNNReal
      (cellAmp 2 (gridBand d₀ k) (τ b) m₀ e g j i))
    (μ : ↥I → Measure (Primary (Fin (k+1)))) [∀ j, IsProbabilityMeasure (μ j)]
    (hi : ∀ j : ↥I, CellIntegrable (τ b) (midpoint b j) F)
    {A : ↥I → Residual}
    (he : ∀ j, A j = cellMisfit D amplitudeFactor d₀ (τ b) (cellMean (hi j)) (μ j))
    (j : ↥I) (φ : SpatialTest) :
    (∫ o, idealCell D hb (hl j) o φ ∂optionLaw (μ j)) =
      -(∫ s in cell (τ b) (midpoint b j), corrected (τ b) (midpoint b) F A s φ) := by
  let J (j : ↥I) := meanResidual (optionLaw (μ j)) (idealCell D hb (hl j))
    (idealCell_continuous hb (hl j) D)
  exact corrected_mean (J := J) (τ_pos hb) (midpoint_spaced hb I) j (hi j)
    ((he j).trans (ideal_misfit hb D (hl j) _ _)) φ


end CriticalNS.Scheme
