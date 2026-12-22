module

public import CriticalNS.Iteration.CellEvolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 把格平均生成的主概率与球面补偿接到引理 3.3 和强原函数。每格仅选一次，所有保留频带使用这一选择。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Scale Radial ChoiceSpace
open scoped ENNReal NNReal
variable {k : ℕ} {b D d₀ ℓ m₀ U M p c T α β : ℝ}
    {F : ℝ → Residual} {v : Velocity} {e g : ℝ → ℝ}

theorem grid_select (hv : TransportOn v α β)
    (hb : 1 ≤ b) (hD : 0 < D) (h₀ : 0 < d₀) (hℓ : 0 < ℓ) (hm : 0 < m₀)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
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
      ∀ w : Bands D ℓ, EvolvedCellBand hD hc' b ℓ T (2*orbitBudget U) p α β v F'
        (impulseSum V z) w (selectedInput (dyadicInput hD ℓ b s G₀) z w) h := by
  intro s F' G V G₀
  let hopt : OpensMeasurableSpace (OptionSpace (Fin (k+1))) := inferInstance
  unfold timeCells at *
  have hb' := zero_lt_one.trans_le hb
  have hd := gridBand_pos h₀ k
  have hs (i) (hi : i ∈ timeCells T) : s i ∈ Icc α β :=
    ht (timeCells_range hb' hi).1
  have hw (i : ↥(timeCells T)) : Ioc (lowerEdge b (s i)) (upperEdge b (s i)) ⊆ Ioc α β := by
    have h := (timeCells_range hb' i.property).2
    have hx := timeCells_range hb' i.property
    have hne := hx.1.1.trans hx.1.2
    exact h.trans (Ioc_subset_Ioc (ht (left_mem_Icc.mpr hne)).1 (ht (right_mem_Icc.mpr hne)).2)
  have hprice (i) (x) := idealCell_bound hD hb' hd hm hg hu (hl i) x
  have hτ := (τ_pos hb').le
  obtain ⟨z,hz,hr,hd₁,hd₂,h,hj⟩ :=
    select_primitive (o := -⌈T⌉-2) (q := ⌈T⌉+3)
      (X := fun _ => OptionSpace (Fin (k+1))) (s := s) (F := F') (G := G) (V := V)
      (ν := fun i => optionLaw (μ i)) hv hb hD hℓ (orbitBudget_nonneg hu) hp hc hc'
      hs ((midpoint_mono hb').monotoneOn _) (midpoint_spaced hb' _) hw hM (fun φ _ => hF φ) hf
      (corrected_off_grid _ _ _ _) (fun i => idealCell_continuous hb' (hl i) D)
      (fun i x _ => (hprice i x).1.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ)))
      (fun i x _ => (hprice i x).2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ)))
      (fun i x _ => rawCell_bound hb' hd hu (hl i) D x)
      (fun i φ _ => grid_mean hb' D hl μ hi he i φ)
  refine ⟨z,hz,hr,hd₁,hd₂,h,fun w => ?_⟩
  obtain ⟨hy,hcurl,hprim⟩ := hj w
  exact EvolvedCellBand.of_primitive hD hc' hv hb hs F' (impulseSum V z) h hy hcurl (hprim none)


end CriticalNS.Scheme
