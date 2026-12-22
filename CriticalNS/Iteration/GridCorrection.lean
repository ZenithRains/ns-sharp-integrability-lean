module

public import CriticalNS.Iteration.GridSelection
public import CriticalNS.Iteration.DampedOrbitBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 从一组格概率同时得到实际选项和全过去时间修正。离散原子和分布源使用同一个选项，所有频带共享选择。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology

open Pulse Scale Radial ChoiceSpace
open scoped ENNReal NNReal
variable {k : ℕ} {b D d₀ ρ m₀ U M p c T α β : ℝ}
    {F : ℝ → Residual} {v : Velocity} {e g : ℝ → ℝ}

theorem impulseSum_finite {I : Finset ℤ} {X : Type} {V : ↥I → X → ℝ → RawForce}
    {z : ↥I → X} {lo hi : ↥I → ℝ} {A : ℝ} {G : ↥I → Residual}
    (hr : ∀ i : ↥I, RawImpulse (lo i) (hi i) A (V i (z i)) (G i)) (t : ℝ) :
    forceNorm (impulseSum V z t) ≠ ∞ :=
  forceNorm_sum_finite fun i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hr i).force t)

theorem grid_correction (n : ℕ) (hv : TransportOn v α β)
    (hb : 1 ≤ b) (hD : 0 < D) (h₀ : 0 < d₀) (hℓ : b ^ (-γ₂) ≤ wavelength D n) (hm : 0 < m₀)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hρ : 0 < ρ) (hT : 0 ≤ T)
    (hz : ∀ t ∈ Icc α β, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t ∈ Icc α β, D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b)
    (ht : Icc (-gridEnd b T) (gridEnd b T) ⊆ Icc α β)
    (hu : 0 ≤ U) (hg : ∀ s, g s ≤ 10)
    (hl : ∀ (i : ↥(timeCells T)) j, LipschitzWith (U/(τ b)^2).toNNReal
      (cellAmp 2 (gridBand d₀ k) (τ b) m₀ e g i j))
    (μ : ↥(timeCells T) → Measure (Primary (Fin (k+1)))) [∀ i, IsProbabilityMeasure (μ i)]
    (hi : ∀ i : ↥(timeCells T), CellIntegrable (τ b) (midpoint b i) F)
    {A : ↥(timeCells T) → Residual}
    (he : ∀ i, A i = cellMisfit D amplitudeFactor d₀ (τ b) (cellMean (hi i)) (μ i))
    (hM : 0 ≤ M)
    (hF : ∀ φ, AEStronglyMeasurable (fun t => corrected (τ b) (midpoint b) F A t φ) volume)
    (hf : ∀ᵐ t, forceNorm (corrected (τ b) (midpoint b) F A t) ≤ ENNReal.ofReal M) :
    let ℓ := wavelength D n
    let s := midpoint b
    let F' := corrected (τ b) s F A
    let G := fun i => idealCell D (zero_lt_one.trans_le hb) (hl i)
    let V := fun i : ↥(timeCells T) => rawCell D b 2 m₀ (gridBand d₀ k) e g i
    let G₀ := fun i x => G i x - meanResidual (optionLaw (μ i)) (G i)
      (idealCell_continuous (zero_lt_one.trans_le hb) (hl i) D)
    ∃ z : ↥(timeCells T) → OptionSpace (Fin (k+1)),
      (∀ i, z i ∈ (optionLaw (μ i)).support) ∧
      (∀ i : ↥(timeCells T), RawImpulse (lowerEdge b (s i)) (upperEdge b (s i)) (rawBudget U)
        (V i (z i)) (G i (z i))) ∧
      (∀ i, forceNorm (G₀ i (z i)) ≤ ENNReal.ofReal (2*orbitBudget U*τ b)) ∧
      (∀ i, stressNorm D (G₀ i (z i)) ≤ ENNReal.ofReal (2*orbitBudget U*τ b)) ∧
      ∃ h : ∀ i : ↥(timeCells T), BandSource (freqBall (ℓ/D) 2)
        (lowerEdge b (s i)) (upperEdge b (s i)) (M+rawBudget U) (selectedSource b s F' V z i),
      AppliedCorrection hD n (2*orbitBudget U) p hc' v α β F' (impulseSum V z) s
        (fun w => selectedInput (dyadicInput hD ℓ b s G₀) z w) h (fun _ => none) none 0 0 ρ := by
  intro ℓ s F' G V G₀
  obtain ⟨z,hz',hr,hd₁,hd₂,h,hj⟩ := grid_select hv hb hD h₀ (wavelength_pos hD n)
    hm hp hc hc' ht hu hg hl μ hi he hM hF hf
  refine ⟨z,hz',hr,hd₁,hd₂,h,?_⟩
  have hb' := zero_lt_one.trans_le hb
  have hm' : -⌈T⌉-2 ≤ ⌈T⌉+3 := by
    have h0 := Int.ceil_nonneg hT
    omega
  have hs (i) (hi : i ∈ timeCells T) : s i ∈ Icc α β := ht (timeCells_range hb' hi).1
  have hfin : ∀ᵐ t, forceNorm (F' t) ≠ ∞ :=
    hf.mono fun _ h' => ne_top_of_le_ne_top ENNReal.ofReal_ne_top h'
  have hG : ∀ᵐ t, forceNorm (impulseSum V z t) ≠ ∞ :=
    Eventually.of_forall (impulseSum_finite (lo := fun i => lowerEdge b (s i))
      (hi := fun i => upperEdge b (s i)) (G := fun i => G i (z i)) hr)
  exact correction_uncut hv hb hD hℓ (mul_nonneg zero_le_two (orbitBudget_nonneg hu))
    hp (by linarith) hρ hm' hs ((midpoint_mono hb').monotoneOn _) (midpoint_spaced hb' _)
    (add_nonneg hM (rawBudget_nonneg hu)) hz hΔ hfin hG h hj


end CriticalNS.Scheme
