module

public import CriticalNS.Iteration.CellDifference
public import CriticalNS.Correction.DampedLowEquation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 每个真实频带共用一次选取。时间权重恒为一，修正源以外的投影前输入全部来自实际振幅。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Scale Radial ChoiceSpace
open scoped ENNReal NNReal

def orbitBudget (U : ℝ) :=
  max (orbitForce amplitudeFactor U) (orbitStress amplitudeFactor 2 orbitHeight)

theorem orbitBudget_nonneg {U : ℝ} (hu : 0 ≤ U) : 0 ≤ orbitBudget U :=
  (orbitForce_nonneg amplitudeFactor_pos.le hu).trans (le_max_left _ _)

variable {D b p c ℓ T A K α β : ℝ} {v : Velocity} {I : Finset ℤ}

def impulseSum {X : Type} (V : ↥I → X → ℝ → RawForce) (k : ↥I → X)
    (t : ℝ) : Residual := ∑ i : ↥I, projectForce (V i (k i) t)

def EvolvedCellBand (hD : 0 < D) (hc : c < 1/4) (b ℓ T A p α β : ℝ)
    (v : Velocity) (F G : ℝ → Residual)
    (w : Bands D ℓ) (Y : ℤ → ℝ → Slice)
    {Z : ↥(timeCells T) → ℝ → Residual}
    (hs : ∀ j : ↥(timeCells T), BandSource (freqBall (ℓ/D) 2) (lowerEdge b (midpoint b j))
      (upperEdge b (midpoint b j)) K (Z j)) : Prop :=
  let d := wavelength D w
  let hd := wavelength_pos hD w
  let r₀ := coarseRadius b d
  let s := midpoint b
  let weightAt := timeWeights none s
  JointBound (-⌈T⌉-2) (⌈T⌉+3) D ℓ b A p hc v α β s w Y ∧
    BandEvolution D (√b)⁻¹ r₀ α β v
      (correctedPotential hd hD r₀ v α β s weightAt Y hs)
      (correctedSlope hd hD (√b)⁻¹ r₀ v α β s weightAt Y Z)
      (potentialError hd hD (√b)⁻¹ r₀ v α β s weightAt Y hs)
      (velocitySource hD F G ℓ w)

theorem EvolvedCellBand.of_primitive (hD : 0 < D) (hc : c < 1/4)
    (hv : TransportOn v α β) (hb : 1 ≤ b)
    (ht : ∀ i ∈ timeCells T, midpoint b i ∈ Icc α β)
    (F G : ℝ → Residual) {w : Bands D ℓ} {Y : ℤ → ℝ → Slice}
    {Z : ↥(timeCells T) → ℝ → Residual}
    (hs : ∀ j : ↥(timeCells T), BandSource (freqBall (ℓ/D) 2) (lowerEdge b (midpoint b j))
      (upperEdge b (midpoint b j)) K (Z j))
    (hy : JointBound (-⌈T⌉-2) (⌈T⌉+3) D ℓ b A p hc v α β (midpoint b) w Y)
    (he : ∀ᵐ t, D⁻¹ • curlX (bandSourceSum (wavelength_pos hD w) hD Z t) =
        residualBand (wavelength_pos hD w) hD (F t) + residualBand (wavelength_pos hD w) hD (G t))
    (hp : ∀ l x,
      let hd := wavelength_pos hD w
      let r₀ := coarseRadius b (wavelength D w)
      let s := midpoint b
      TimePrimitive (fun t => partialsSlice l
        (correctedPotential hd hD r₀ v α β s (timeWeights none s) Y hs t) x)
        (fun t => partialsSlice l
          (correctedSlope hd hD (√b)⁻¹ r₀ v α β s (timeWeights none s) Y Z t) x) α β) :
    EvolvedCellBand hD hc b ℓ T A p α β v F G w Y hs :=
  ⟨hy,hy.evolution hv hb hD ht hs (J := velocitySource hD F G ℓ w) he none hp⟩


end CriticalNS.Scheme
