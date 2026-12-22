module

public import CriticalNS.Iteration.GridRate
public import CriticalNS.Iteration.DampedGridAverage
public import CriticalNS.Iteration.CellDifference
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 由局域残差的格平均得到实际选项与等变时间修正。对外只保留被选选项、初始位置、误差两范数及各带的修正结论。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Scale Radial ChoiceSpace
open scoped NNReal ENNReal

variable {j k n : ℕ} {b a D c d₀ r P S α β T U p κ ρ : ℝ} {v : Velocity}
    {F : ℝ → Residual} {E g : ℝ → ℝ}

def EquivariantCorrection (hD : 0 < D) (j : ℕ) (b T U M p : ℝ)
    (hc : κ < 1/4) (ρ α β : ℝ) (v : Velocity) (F G : ℝ → Residual) : Prop :=
  let ℓ := wavelength D j
  let S := selectionP (timeCells T).card b D ℓ
  let A := 2*orbitBudget U
  let R := M+rawBudget U
  let P₀ := potentialTop S A p hc none R
  let Q₀ := potentialOne b γ₂ A hc R
  let K := errorConstant R 0 0 (longConstant b S A p hc none ρ)
  ∃ V H E : Bands D ℓ → Velocity,
    ∃ h : TimeCorrection hD j b ρ P₀ Q₀ K α β v F G V H E,
      (∀ w, BoundedPartialsOn (H w) α β) ∧
      (∀ t ∈ Icc α β, (∀ w, Equivariant (physicalCurl D (V w t))) ∧
        Equivariant (totalVelocity D V t)) ∧
      (∀ t, EquivariantResidual (h.residual t))

def SupportedOptions (e : ℝ → ℝ) {I : Finset ℤ}
    (z : ↥I → OptionSpace (Fin (k+1))) : Prop :=
  ∃ μ : ↥I → Measure (Primary (Fin (k+1))), (∀ j, IsProbabilityMeasure (μ j)) ∧
    (∀ j : ↥I, ¬activeCell e j → μ j = Measure.dirac blank) ∧
    (∀ j, z j ∈ (optionLaw (μ j)).support)

def HasLocalGrid (n k : ℕ) (E g : ℝ → ℝ) (c b a D d₀ r P S : ℝ)
    (hD : 0 < D) (j : ℕ) (T U p : ℝ) (hc : κ < 1/4)
    (ρ α β : ℝ) (v : Velocity) (F : ℝ → Residual) : Prop :=
  let T' := T / spacing b a
  let e := energyAt E b a
  let V := fun i : ↥(timeCells T') => rawCell D b 2 (η b γ₁) (gridBand d₀ k) e g i
  ∃ z : ↥(timeCells T') → OptionSpace (Fin (k+1)), SupportedOptions e z ∧
    (∀ i : ↥(timeCells T'), D * flatDist (anchor (z i).1) 0 ≤
      layer n (shellRadius E c b a (midpoint b i)) 7) ∧
    ∃ F' : ℝ → Residual,
      (∀ φ, AEStronglyMeasurable (fun t => F' t φ) volume) ∧
      (∀ᵐ t, EquivariantResidual (F' t)) ∧
      (∀ᵐ t, forceNorm (F' t) ≤ ENNReal.ofReal (r+P)) ∧
      (∀ᵐ t, forceNorm (F t - F' t) ≤ ENNReal.ofReal P) ∧
      (∀ᵐ t, stressNorm D (F t - F' t) ≤ ENNReal.ofReal S) ∧
      EquivariantCorrection hD j b T' U (r+P) p hc ρ α β v F' (impulseSum V z)

section
variable {ι : Type} {n : ℕ} {D b T m₀ U M α β p c ρ : ℝ} {v : Velocity}
  {F : ℝ → Residual} {d : ι → ℝ} {e g : ℝ → ℝ}
  {z : ↥(timeCells T) → OptionSpace ι} {G : ↥(timeCells T) → Residual}
  {G₀ : ↥(timeCells T) → OptionSpace ι → Residual}
  {Z : ↥(timeCells T) → ℝ → Residual}

theorem grid_equivariant (hD : 0 < D) (hv : TransportOn v α β) (hb : 1 ≤ b)
    (hℓ : b ^ (-γ₂) ≤ wavelength D n) (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4)
    (hρ : 0 < ρ) (hu : 0 ≤ U) (hM : 0 ≤ M)
    (ht : Icc (-gridEnd b T) (gridEnd b T) ⊆ Icc α β)
    (hz : ∀ t ∈ Icc α β, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t ∈ Icc α β, D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b)
    (he : ∀ t ∈ Icc α β, Equivariant (v t))
    (hF : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal M)
    (heF : ∀ᵐ t, EquivariantResidual (F t))
    (hr : ∀ i : ↥(timeCells T), RawImpulse (lowerEdge b (midpoint b i))
      (upperEdge b (midpoint b i)) (rawBudget U) (rawCell D b 2 m₀ d e g i (z i)) (G i))
    (hf : ∀ i, forceNorm (G₀ i (z i)) ≤ ENNReal.ofReal (2*orbitBudget U*τ b))
    (hg : ∀ i, stressNorm D (G₀ i (z i)) ≤ ENNReal.ofReal (2*orbitBudget U*τ b))
    (hZ : ∀ j : ↥(timeCells T), BandSource (freqBall (wavelength D n/D) 2)
      (lowerEdge b (midpoint b j)) (upperEdge b (midpoint b j)) (M+rawBudget U) (Z j))
    (h :
      let V := fun i : ↥(timeCells T) => rawCell D b 2 m₀ d e g i
      let Y := fun w => selectedInput (dyadicInput hD (wavelength D n) b (midpoint b) G₀) z w
      AppliedCorrection hD n (2*orbitBudget U) p hc v α β F (impulseSum V z) (midpoint b)
        Y hZ (fun _ => none) none 0 0 ρ) :
    let V := fun i : ↥(timeCells T) => rawCell D b 2 m₀ d e g i
    EquivariantCorrection hD n b T U M p hc ρ α β v F (impulseSum V z) := by
  obtain ⟨h₀,hH,hv',hr'⟩ := grid_average (G₀ := G₀) (z := z) (G := G)
    hD hv hb hℓ hp hc₀ hc hρ hu hM ht hz hΔ he hF heF hr hf hg hZ h
  exact ⟨_,_,_,h₀,hH,hv',hr'⟩

end

theorem LocalSource.grid (h : LocalSource n E c b a D r F)
    (hr : 0 ≤ r) (hb : 1 ≤ b) (ha : 0 < a) (hD : 0 < D) (h₀ : 0 < d₀)
    (hℓ : b ^ (-γ₂) ≤ wavelength D j) (hP : 0 ≤ P) (hS : 0 ≤ S)
    (hlaw : ∀ i : ℤ, CellLaw n k D amplitudeFactor d₀ (shellRadius E c b a (midpoint b i))
      (cellMean (h.integrable hr i)) P S)
    (hT : 0 ≤ T) (hE : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hu : 0 ≤ U) (hg : ∀ s, g s ≤ 10)
    (hl : ∀ (i : ℤ) l, LipschitzWith (U/(τ b)^2).toNNReal
      (cellAmp 2 (gridBand d₀ k) (τ b) (η b γ₁) (energyAt E b a) g i l))
    (hp : 0 < p) (hc : 2*p ≤ κ) (hc' : κ < 1/4) (hρ : 0 < ρ)
    (ht : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (hv : TransportOn v α β) (hz : ∀ t ∈ Icc α β, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t ∈ Icc α β, D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b)
    (he : ∀ t ∈ Icc α β, Equivariant (v t)) :
    HasLocalGrid n k E g c b a D d₀ r P S hD j T U p hc' ρ α β v F := by
  let T' := T/spacing b a
  let I := timeCells T'
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨μ,hμ,A,hA⟩ := h.choose_law hr hb' ha hlaw I
  obtain ⟨hm,heF,hf,hd,hs⟩ := h.fdata hb' ha hE hr hP hS (A := A)
    (fun i => (hA i).2.2.2.2.1) (fun i => (hA i).2.2.2.2.2) (fun i => (hA i).2.2.2.1)
  have hM := add_nonneg hr hP
  obtain ⟨z,hz',hw,hf₀,hg₀,hZ,hc₀⟩ := grid_correction j hv hb hD h₀ hℓ (η_pos hb' γ₁)
    hp hc hc' hρ (div_nonneg hT (spacing_pos hb' ha).le) hz hΔ ht hu hg
    (fun i => hl i) μ (fun i => h.integrable hr i) (A := A) (fun i => (hA i).2.2.1) hM hm hf
  refine ⟨z,⟨μ,hμ,fun i => (hA i).2.1,hz'⟩,fun i => (hA i).1 (z i) (hz' i),
    _,hm,heF,hf,hd,hs,?_⟩
  let G := fun i : ↥I => idealCell D hb' (hl i)
  let G₀ := fun i x => G i x - meanResidual (optionLaw (μ i)) (G i)
    (idealCell_continuous hb' (hl i) D)
  exact grid_equivariant (G₀ := G₀) (z := z) (G := fun i => G i (z i))
    (d := gridBand d₀ k) (g := g) (m₀ := η b γ₁) (e := energyAt E b a)
    hD hv hb hℓ hp (lt_of_lt_of_le (mul_pos zero_lt_two hp) hc) hc'
    hρ hu hM ht hz hΔ he hf heF hw hf₀ hg₀ hZ hc₀


end CriticalNS.Scheme
