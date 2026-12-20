module

public import Hexagon.DampedSingleOption
public import Hexagon.DampedGridAverage
public import Hexagon.SingleMisfit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# 两条脉冲的联合选取与修正

每格只抽一次。所有保留频带共享同一列原子与窗口内分布源。
格平均可用任意单格概率，覆盖完整物理频带时取 d₀ = D。
保留所有修正势的全阶空间导数在时间上的强原函数。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped Pulse Scale Radial ChoiceSpace
open scoped Real FourierTransform Topology ENNReal NNReal
variable {k : ℕ} {b D d₀ ρ m₀ U M p c T α β : ℝ}
    {F : ℝ → Residual} {v : Velocity} {e g : ℝ → ℝ}

theorem single_grid_mean {I : Finset ℤ} (hb : 0 < b) (D : ℝ)
    (hl : ∀ (j : ↥I) i, LipschitzWith (U/(τ b)^2).toNNReal
      (cellAmp 2 (gridBand d₀ k) (τ b) m₀ e g j i))
    (μ : ↥I → Measure (Primary (Fin (k+1)))) [∀ j, IsProbabilityMeasure (μ j)]
    (hi : ∀ j : ↥I, CellIntegrable (τ b) (midpoint b j) F)
    {A : ↥I → Residual}
    (he : ∀ j, A j = singleMisfit D amplitudeFactor d₀ (τ b) (cellMean (hi j)) (μ j))
    (j : ↥I) (φ : SpatialTest) :
    (∫ o, singleIdeal D hb (hl j) o φ ∂optionLaw (μ j)) =
      -(∫ s in cell (τ b) (midpoint b j), corrected (τ b) (midpoint b) F A s φ) := by
  let J (j : ↥I) := meanResidual (optionLaw (μ j)) (singleIdeal D hb (hl j))
    (singleIdeal_continuous hb (hl j) D)
  refine corrected_mean (J := J) (τ_pos hb) (midpoint_spaced hb I) j (hi j) ?_ φ
  rw [he j,show J j = _ from singleIdeal_mean (μ j) hb (hl j) D]
  rfl

theorem single_grid_correction (n : ℕ) (hv : TransportOn v α β)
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
    (he : ∀ i, A i = singleMisfit D amplitudeFactor d₀ (τ b) (cellMean (hi i)) (μ i))
    (hM : 0 ≤ M)
    (hF : ∀ φ, AEStronglyMeasurable (fun t => corrected (τ b) (midpoint b) F A t φ) volume)
    (hf : ∀ᵐ t, forceNorm (corrected (τ b) (midpoint b) F A t) ≤ ENNReal.ofReal M) :
    let ℓ := wavelength D n
    let s := midpoint b
    let F' := corrected (τ b) s F A
    let S := selectionP (timeCells T).card b D ℓ
    let A₀ := 2*orbitBudget U
    let R := M+rawBudget U
    let P₀ := potentialTop S A₀ p hc' none R
    let Q₀ := potentialOne b γ₂ A₀ hc' R
    let K := errorConstant R 0 0 (longConstant b S A₀ p hc' none ρ)
    let V := fun i : ↥(timeCells T) => singleRaw D b 2 m₀ (gridBand d₀ k) e g i
    ∃ z : ↥(timeCells T) → OptionSpace (Fin (k+1)),
      (∀ i, z i ∈ (optionLaw (μ i)).support) ∧
      (∀ i : ↥(timeCells T), RawImpulse (lowerEdge b (s i)) (upperEdge b (s i)) (rawBudget U)
        (V i (z i)) (singleIdeal D (zero_lt_one.trans_le hb) (hl i) (z i))) ∧
      ∃ W H E : Bands D ℓ → Velocity,
        TimeCorrection hD n b ρ P₀ Q₀ K α β v F' (impulseSum V z) W H E ∧
        (∀ w, BoundedPartialsOn (H w) α β) := by
  intro ℓ s F' S A₀ R P₀ Q₀ K V
  let G := fun i => singleIdeal D (zero_lt_one.trans_le hb) (hl i)
  let G₀ := fun i x => G i x - meanResidual (optionLaw (μ i)) (G i)
    (singleIdeal_continuous (zero_lt_one.trans_le hb) (hl i) D)
  have hℓ' := wavelength_pos hD n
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
  have hprice (i) (x) := singleIdeal_bound hD hb' hd hm hg hu (hl i) x
  have hτ := (τ_pos hb').le
  obtain ⟨z,hz',hr,hd₁,hd₂,h,hj⟩ :=
    select_primitive (o := -⌈T⌉-2) (q := ⌈T⌉+3)
      (X := fun _ => OptionSpace (Fin (k+1))) (s := s) (F := F') (G := G) (V := V)
      (ν := fun i => optionLaw (μ i)) hv hb hD hℓ' (orbitBudget_nonneg hu) hp hc hc'
      hs ((midpoint_mono hb').monotoneOn _) (midpoint_spaced hb' _) hw hM (fun φ _ => hF φ) hf
      (corrected_off_grid _ _ _ _) (fun i => singleIdeal_continuous hb' (hl i) D)
      (fun i x _ => (hprice i x).1.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ)))
      (fun i x _ => (hprice i x).2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ)))
      (fun i x _ => singleRaw_bound hb' hd hu (hl i) D x)
      (fun i φ _ => single_grid_mean hb' D hl μ hi he i φ)
  let Y := fun w => selectedInput (dyadicInput hD ℓ b s G₀) z w
  let Z := selectedSource b s F' V z
  let W := fun _ : Bands D ℓ => (none : Option ℝ)
  have hA := mul_nonneg zero_le_two (orbitBudget_nonneg hu)
  refine ⟨z,hz',hr,appliedPotential hD v α β s Y h W,
    appliedSlope hD b v α β s Y Z W,appliedError hD v α β s Y h W,?_,
    selectedSlope_bounded (G₀ := G₀) (z := z) hD hv hb hs hd₁ hd₂ hA h W⟩
  have hm' : -⌈T⌉-2 ≤ ⌈T⌉+3 := by
    have h0 := Int.ceil_nonneg hT
    omega
  have hfin : ∀ᵐ t, forceNorm (F' t) ≠ ∞ :=
    hf.mono fun _ h' => ne_top_of_le_ne_top ENNReal.ofReal_ne_top h'
  have hG : ∀ᵐ t, forceNorm (impulseSum V z t) ≠ ∞ :=
    Eventually.of_forall (impulseSum_finite (lo := fun i => lowerEdge b (s i))
      (hi := fun i => upperEdge b (s i)) (G := fun i => G i (z i)) hr)
  refine correction_uncut (Y := Y) (hc := hc') hv hb hD hℓ hA hp (by linarith) hρ hm' hs
    ((midpoint_mono hb').monotoneOn _) (midpoint_spaced hb' _) (add_nonneg hM (rawBudget_nonneg hu))
    hz hΔ hfin hG h (fun w => ?_)
  obtain ⟨hy,hcurl,hprim⟩ := hj w
  exact EvolvedCellBand.of_primitive hD hc' hv hb hs F' (impulseSum V z) h hy hcurl (hprim none)

end Hexagon.Positive
