module

public import CriticalNS.Correction.BogovskiiJets
public import CriticalNS.Correction.LayerMisfits
public import CriticalNS.Correction.LocalizedCorrection
public import CriticalNS.Correction.PositionTails
public import CriticalNS.Iteration.AdvectionPrices
public import CriticalNS.Iteration.DampedBudgets
public import CriticalNS.Iteration.DampedTime
public import CriticalNS.Iteration.EnergySwitches
public import CriticalNS.Iteration.GridOrbits
public import CriticalNS.Scales.Exponents
public import CriticalNS.Scales.Regimes
public import CriticalNS.Vortex.CompactInverse
public import CriticalNS.Vortex.UnitLocalization
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Local Grids, Grid Energy Steps, and Moving Radial Layer Paths

Monograph chapter `CriticalNS.Iteration.MovingLayers` consolidating 15 topological layer sections.
-/

public section
noncomputable section

section Shard_LocalGrid

/-! Obtain realized options and an equivariant time correction from cell averages of the local residual, exposing only the selected option, initial position, two error norms, and bandwise correction estimates. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Scale Radial ChoiceSpace
open scoped NNReal ENNReal

variable {j k n : ℕ} {b a D c d₀ r P S α β T U p κ ρ : ℝ} {v : Velocity}
    {F : ℝ → Residual} {E g : ℝ → ℝ}

@[expose] def EquivariantCorrection (hD : 0 < D) (j : ℕ) (b T U M p : ℝ)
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

@[expose] def SupportedOptions (e : ℝ → ℝ) {I : Finset ℤ}
    (z : ↥I → OptionSpace (Fin (k+1))) : Prop :=
  ∃ μ : ↥I → Measure (Primary (Fin (k+1))), (∀ j, IsProbabilityMeasure (μ j)) ∧
    (∀ j : ↥I, ¬activeCell e j → μ j = Measure.dirac blank) ∧
    (∀ j, z j ∈ (optionLaw (μ j)).support)

@[expose] def HasLocalGrid (n k : ℕ) (E g : ℝ → ℝ) (c b a D d₀ r P S : ℝ)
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

private theorem grid_equivariant (hD : 0 < D) (hv : TransportOn v α β) (hb : 1 ≤ b)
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

end Shard_LocalGrid

section Shard_UniformGrid

/-! A single initial threshold applies across all iteration steps. Deduce time-grid options and equivariant corrections directly from the prior velocity, Laplacian, and two residual norms, without assuming a regularity constant on compensating amplitudes. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Scale
open scoped NNReal ENNReal
variable {E : ℝ → ℝ} {u v H : Velocity} {F : ℝ → Residual}
    {d c T p κ ρ₀ C a b l : ℝ}

private theorem rescaled_top (hb : 0 < b) (hl : 0 < l)
    (hu : ∀ t x, ‖u t x‖ ≤ C * (b^2/l)) (t : ℝ) (x : Torus) :
    ‖rescaledVelocity b l u t x‖ ≤ C / τ b := by
  have hp := U_pos hb hl
  rw [rescaledVelocity,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le]
  refine (mul_le_mul_of_nonneg_left (hu _ _) (inv_pos.mpr hp).le).trans_eq ?_
  rw [← U_peak hb l]
  field_simp

theorem prior_gap_rate (hb : 0 < b) (hl : 0 < l) (hC : 0 ≤ C)
    (hs : η b γ₁ ≤ 1/16) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : ∀ s t, |energyAt E b (b*l) s - energyAt E b (b*l) t| ≤ √(η b γ₁) * |s-t|)
    (hU : ∀ t x, ‖u t x‖ ≤ C * (b^2/l))
    (hv : v = rescaledVelocity b l u)
    (hu : ∀ t, SmoothSlice (v t)) (hd : ∀ t, divergenceX (v t) = 0)
    (hm : ∀ t, (∫ x, v t x ∂dx) = 0) (ht : ∀ s t, TimeLipschitzOn v s t)
    (hΔ : ∀ t, (1/l) * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b)
    (hf : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal r)
    (hh : ∀ᵐ t, SmoothSlice (H t) ∧
      (∀ᵐ x ∂boxVolume (1/l)⁻¹, HasDerivAt (fun s => v s x) (H t x) t) ∧
      StepEquation (1/l) (√b)⁻¹ (v t) (H t) (F t)) (s t : ℝ) :
    |gapAt E u b (b*l) s - gapAt E u b (b*l) t| ≤ (1/4+4*C) * |s-t| := by
  subst v
  exact gapAt_uniform hb hl hC hs hr' he
    (physicalEnergy_rate (one_div_pos.mpr hl) hb hu hd hm
      (div_nonneg hC (τ_pos hb).le) (rescaled_top hb hl hU) ht hΔ hr hf hh) s t

theorem eventual_local_grid (hE : LipEnergy E) (hd : 0 < d) (hc : 0 < c)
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
        ∀ {u H : Velocity} {F : ℝ → Residual},
        let v := rescaledVelocity b l u
        (∀ t, gap (E t) a (energy u t)) →
        (∀ t x, ‖u t x‖ ≤ C * pace.peakLevel d γ₁ N n) →
        (∀ t, SmoothSlice (v t)) → (∀ t, divergenceX (v t) = 0) →
        (∀ t, (∫ x, v t x ∂dx) = 0) → (∀ t, Equivariant (v t)) →
        (∀ s t, TimeLipschitzOn v s t) →
        (∀ t, D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b) →
        LocalSource n E c b a D (pace.ρ N n) F →
        (∀ᵐ t, SmoothSlice (H t) ∧
          (∀ᵐ x ∂boxVolume D⁻¹, HasDerivAt (fun s => v s x) (H t x) t) ∧
          StepEquation D (√b)⁻¹ (v t) (H t) (F t)) →
        ∀ α β, Icc (-R) R ⊆ Icc α β →
        HasLocalGrid n (k-j) E (gapAt E u b a) c b a D (wavelength D j) (pace.ρ N n)
          (pace.cellPrice d N n) (pace.cellPrice d N n * wavelength D k) hD k T
          (amplitudePrice C) p hκ' ρ₀ α β v F := by
  obtain ⟨K,hK⟩ := hE.lipschitz
  filter_upwards [eventual_actual_cells (pace := pace) hE hd hc hsmall,pace.eventually_η_small γ₁_pos,
    pace.eventually_scaled_lip hK hd γ₁_pos.le (by linarith [γ₁_lt_one_fifteenth])] with N hall hs he
  intro n l D hD b a R
  obtain ⟨k,j,hjk,hk,hℓ,hℓ',h₀,h₂,hj,hlaw⟩ := hall n
  refine ⟨k,j,hjk,hk,hℓ,hℓ',h₀,h₂,hj,?_⟩
  intro u H F v hg hU hu hdiv hm heq ht hΔ hF hH α β hab
  have hb := pace.B_pos N n
  have ha := pace.δ_pos hd γ₁ N n
  have hr := (pace.ρ_pos N n).le
  have hP := pace.cellPrice_nonneg d N n
  have h₀' : 0 < wavelength D j := zero_lt_one.trans_le h₀
  have hgap : ∀ s t, |gapAt E u b a s - gapAt E u b a t| ≤ (1/4+4*C) * |s-t| := by
    have he' := he n
    have hb' : b*l = a := pace.B_mul_L d γ₁ N n
    intro s t
    rw [← hb']
    exact prior_gap_rate hb (pace.L_pos hd γ₁ N n) hC (hs n) hr (pace.ρ_le_one N n)
      (by rw [hb']; exact he') hU (v := v) rfl hu hdiv hm ht hΔ hF.force hH s t
  exact hF.grid hr (pace.B_ge_one N n) ha hD h₀' hℓ hP
    (mul_nonneg hP (wavelength_pos hD k).le) (hlaw hF) hT hbound
    (amplitudePrice_nonneg hC) (fun s => (gapAt_mem ha hg s).2.1)
    (cellAmp_uniform (gridBand_pos h₀' _) hb ha (hs n) hg (he n) hgap 2)
    hp hκ hκ' hρ₀ hab ((ht α β).transport (fun t _ => hu t) (fun t _ => hdiv t))
    (fun t _ => hm t) (fun t _ => hΔ t) (fun t _ => heq t)


end CriticalNS.Scheme

end Shard_UniformGrid

section Shard_GridEnergyBudget

/-! Use the two signed pairings separately. The energy budget of the time correction uses only the two velocities, with worst exponent 9/100. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill
open scoped Real RealInnerProductSpace Topology

variable {v y w : Slice} {l b ρ P Q K L ℓ M C F g : ℝ} {S : TensorField}

private theorem energy_two_increments (hv : SmoothSlice v) (hy : SmoothSlice y) (hw : SmoothSlice w)
    (l M : ℝ) :
    |(∫ x, ‖(v+y+w) x‖^2 ∂boxVolume l) - (∫ x, ‖v x‖^2 ∂boxVolume l) - M| ≤
      2*|energyPair l v y| + (∫ x, ‖y x‖^2 ∂boxVolume l) +
      (2*|energyPair l (v+y) w| + |(∫ x, ‖w x‖^2 ∂boxVolume l) - M|) := by
  have h₁ := energy_increment_bound (M := 0) hv hy l
  rw [sub_zero,sub_zero,abs_of_nonneg (show 0 ≤ (∫ x, ‖y x‖^2 ∂boxVolume l) from
    integral_nonneg fun _ => sq_nonneg _)] at h₁
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans
    (add_le_add h₁ (energy_increment_bound (M := M) (hv.add hy) hw l)))
  congr 1
  ring

@[expose] def correctionEnergyPrice (L ℓ b ρ P Q : ℝ) :=
  2*totalPairPrice L ℓ b ρ P Q + squareMass b ℓ P Q

private theorem correctionEnergyPrice_bound (hy : TotalBounds l⁻¹ ℓ b ρ P Q K v y S) :
    2*|energyPair l v y| + physicalEnergy l⁻¹ y ≤ correctionEnergyPrice l⁻¹ ℓ b ρ P Q := by
  have hp := hy.pair
  rw [inv_inv] at hp
  exact add_le_add (mul_le_mul_of_nonneg_left hp zero_le_two) hy.energy

private theorem energy_two_prices (hv : SmoothSlice v) (hy : SmoothSlice y)
    (hc : 2*|energyPair l v y| + physicalEnergy l⁻¹ y ≤ C)
    (hw : SmoothSlice w) (h : |energyPair l (v+y) w| + |(∫ x, ‖w x‖^2 ∂boxVolume l) - M| ≤ F) :
    |physicalEnergy l⁻¹ (v+y+w) - physicalEnergy l⁻¹ v - M| ≤ C + 2*F := by
  rw [physicalEnergy,inv_inv] at hc
  rw [physicalEnergy,physicalEnergy,inv_inv]
  refine (energy_two_increments hv hy hw l M).trans (add_le_add hc ?_)
  linarith [abs_nonneg ((∫ x, ‖w x‖^2 ∂boxVolume l) - M)]

theorem pairPrice_public (hb : 1 ≤ b) (hρ : 0 ≤ ρ) (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) (hK : 0 ≤ K) :
    2 * bandPairPrice b ρ P Q ≤ publicBandConstant ρ P Q K * b ^ (-stressDecay) := by
  have hc := curlPrice_nonneg hρ hP hQ
  have hv := fineValue_nonneg
  have hs := fineSlope_nonneg
  have hn : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg _
  have h2 : √2 ≤ 4 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have he : 2 * (√2 * curlPrice ρ P Q + fineValue * P) ≤ publicBandConstant ρ P Q K := by
    unfold publicBandConstant
    linarith [mul_nonneg (by positivity : 0 ≤ 1 + √2) hK, mul_nonneg hs hP, mul_nonneg hv hP,
      mul_le_mul_of_nonneg_right h2 hc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (Real.rpow_pos_of_pos (zero_lt_one.trans_le hb) _).le)
  rw [bandPairPrice, fineMassPrice, mul_assoc 2 (_ + _), add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb
      (neg_le_neg stressDecay_lt_commutatorDecay.le))
      (mul_nonneg hn hc)) le_rfl) zero_le_two

private theorem correctionEnergyPrice_public (hb : 1 ≤ b) (hℓ : b ^ (-γ₂) ≤ ℓ) (hρ : 0 ≤ ρ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K) (L : ℝ) :
    correctionEnergyPrice L ℓ b ρ P Q ≤ publicErrorConstant L ℓ ρ P Q K * b ^ (-stressDecay) := by
  have hb' := zero_lt_one.trans_le hb
  have h₀ := sqrtBandFactor_pos 0
  have h₁ := sqrtBandFactor_pos 1
  have hs : P * Q * (sqrtBandFactor 0) ^ 2 ≤
      P * Q * (sqrtBandFactor 0 * sqrtBandFactor 1 + 2 * (sqrtBandFactor 0) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hP hQ)
    linarith [sq_nonneg (sqrtBandFactor 0), mul_pos h₀ h₁]
  rw [correctionEnergyPrice, totalPairPrice, mul_left_comm, publicErrorConstant, add_mul, add_comm]
  exact add_le_add
    ((squareMass_margin hb' hℓ hP hQ).trans
      (mul_le_mul hs (Real.rpow_le_rpow_of_exponent_le hb
        (neg_le_neg stressDecay_lt_squareMassDecay.le)) (by positivity)
        (by positivity)))
    ((mul_le_mul_of_nonneg_left (pairPrice_public hb hρ hP hQ hK)
      (Nat.cast_nonneg (Fintype.card (Bands L ℓ)))).trans_eq (mul_assoc _ _ _).symm)

private theorem correctionEnergyPrice_margin {p : ℝ} (hb : 1 ≤ b) (hℓ : b ^ (-γ₂) ≤ ℓ) (hρ : 0 ≤ ρ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hc : publicErrorConstant L ℓ ρ P Q K ≤ C * b ^ p) :
    correctionEnergyPrice L ℓ b ρ P Q ≤ C * b ^ (p - stressDecay) := by
  have hb' := zero_lt_one.trans_le hb
  refine (correctionEnergyPrice_public hb hℓ hρ hP hQ hK L).trans
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_)
  rw [mul_assoc, ← Real.rpow_add hb', sub_eq_add_neg]

private theorem correctionEnergyPrice_applied (hb : 1 ≤ b) (hℓ : b ^ (-γ₂) ≤ ℓ) (hρ : 0 ≤ ρ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hc : publicErrorConstant l⁻¹ ℓ ρ P Q K ≤ C * b ^ γ₂)
    (hy : TotalBounds l⁻¹ ℓ b ρ P Q K v y S) :
    2 * |energyPair l v y| + physicalEnergy l⁻¹ y ≤ C * b ^ (-forceDecay) := by
  have h := correctionEnergyPrice_margin hb hℓ hρ hP hQ hK hc
  rw [show γ₂ - stressDecay = -forceDecay by unfold stressDecay forceDecay; ring] at h
  exact (correctionEnergyPrice_bound hy).trans h

theorem eventual_grid_energy_budget {p q : ℝ} (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hp : g < p) (hq : g < q) (k k' : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ k * pace.B N n ^ (-p) +
      2 * (F * m N n ^ k' * pace.B N n ^ (-q)) ≤ η (pace.B N n) g / 10 := by
  filter_upwards [pace.polynomial_rpow_lt (sub_pos.mpr hp) hC k (by norm_num : (0 : ℝ) < 1 / 20),
    pace.polynomial_rpow_lt (sub_pos.mpr hq) hF k' (by norm_num : (0 : ℝ) < 1 / 40)] with N hN hN'
  intro n
  have h := mul_lt_mul_of_pos_right (hN n) (η_pos (pace.B_pos N n) g)
  have h' := mul_lt_mul_of_pos_right (hN' n) (η_pos (pace.B_pos N n) g)
  rw [mul_assoc, η, ← Real.rpow_add (pace.B_pos N n), show -(p - g) + -g = -p by ring] at h
  rw [mul_assoc, η, ← Real.rpow_add (pace.B_pos N n), show -(q - g) + -g = -q by ring] at h'
  unfold η
  linarith

private theorem eventual_grid_energy_public (hC : 0 ≤ C) (hF : 0 ≤ F) (k k' : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ k * pace.B N n ^ (-forceDecay) +
      2 * (F * m N n ^ k' * pace.B N n ^ (-(11 / 20 : ℝ))) ≤ η (pace.B N n) γ₁ / 10 :=
  eventual_grid_energy_budget (pace := pace) hC hF γ₁_lt_forceDecay
    (by linarith [γ₁_lt_one_fifteenth]) k k'

theorem restored_energy_slice (hb : 0 < b) (hl : 0 < l) (u : Slice) :
    (∫ x, ‖(Scale.U b l • u) x‖^2 ∂dx) / (b*l) = physicalEnergy l⁻¹ u := by
  rw [physicalEnergy,inv_inv,integral_boxVolume hl]
  simp only [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (U_pos hb hl).le,mul_pow,integral_const_mul]
  rw [← U_energy hb hl]
  have hu := U_pos hb hl
  field_simp

private theorem energy_gap_physical {r o a : ℝ} (hb : 0 < b) (hl : 0 < l)
    (ha : 0 < a) (hs : a ≤ 1/16)
    (hg : gap r (b*l) o) (ho : o / (b*l) = physicalEnergy l⁻¹ v)
    (hz : r ≤ 2*(b*l*a) → v+y+w = 0)
    (hv : SmoothSlice v) (hy : SmoothSlice y) (hw : SmoothSlice w)
    (hc : 2*|energyPair l v y| + physicalEnergy l⁻¹ y ≤ C)
    (hf : |energyPair l (v+y) w| +
      |(∫ x, ‖w x‖^2 ∂boxVolume l) - Energy.target a (r/(b*l)) ((r-o)/(b*l))^2| ≤ F)
    (he : C + 2*F ≤ a/10) :
    gap r (b*l*a) (∫ x, ‖(Scale.U b l • (v+y+w)) x‖^2 ∂dx) := by
  refine gap_next (mul_pos hb hl) ha hs hg ?_ ?_
  · intro h
    simp [hz h]
  · intro _
    rw [sub_div,restored_energy_slice hb hl,ho]
    exact (energy_two_prices hv hy hc hw hf).trans he

end CriticalNS.Scheme

end Shard_GridEnergyBudget

section Shard_GridEnergyStep

/-! Single-step energy gap of the selected realized grid in restored units. The time correction inputs only the required velocity, pairings, and low-energy vanishing. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill
open scoped Real RealInnerProductSpace Topology

variable {b l a D s Q T C F H R : ℝ} {v : Velocity} {u y : Slice} {K : Hill.Kernel}
    {k : ℕ} {d : Fin (k+1) → ℝ} {E : ℝ → ℝ}

private theorem gridPhysicalEnergy_zero (hl : 0 < l) (hu : SmoothSlice u)
    (he : physicalEnergy l⁻¹ u = 0) : u = 0 := by
  rw [physicalEnergy,inv_inv,integral_boxVolume hl] at he
  have hi := (mul_eq_zero.mp he).resolve_left (by positivity)
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    ((hu.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (μ := dx) (.of_compactSpace _))).mp hi
  have hz : u =ᵐ[dx] (0 : Slice) := by
    filter_upwards [ha] with x hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  let _ : dx.IsOpenPosMeasure := by unfold dx; infer_instance
  exact Measure.eq_of_ae_eq hz hu.continuous continuous_const

private theorem gridPhysicalEnergy_old (hb : 0 < b) (hl : 0 < l)
    (hv : u = rescaledVelocity b l v (τ b*s)) :
    energy v (spacing b (b*l)*s) / (b*l) = physicalEnergy l⁻¹ u := by
  rw [hv,← one_div l,rescaledVelocity_energy hb hl,← time_spacing hb hl,
    ← mul_assoc,mul_comm (timeUnit b l) (τ b)]
  rfl

theorem gridSolenoidal_add (hu : SmoothSlice u) (hy : SmoothSlice y)
    (hu₀ : divergenceX u = 0) (hy₀ : divergenceX y = 0) : divergenceX (u+y) = 0 := by
  have he : divergenceX (u+y) = fun x => divergenceX u x + divergenceX y x := by
    funext x
    unfold divergenceX
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => congrFun (partialX_add (hu i) (hy i) i) x
  funext x
  simp [he,hu₀,hy₀]

theorem gridEquivariant_add (hu : Equivariant u) (hy : Equivariant y) : Equivariant (u+y) :=
  fun g x => by simp only [Pi.add_apply,hu g x,hy g x,map_add]

theorem SupportedOptions.nominal {z : ↥(timeCells (T/spacing b a)) → OptionSpace (Fin (k+1))}
    (hz : SupportedOptions (energyAt E b a) z)
    (hb : 0 < b) (ha : 0 < a) (hd : ∀ i, 0 < d i) (Q : ℝ)
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hη : η b γ₁ ≤ 1/16)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ (1/4) * |s-t|)
    (hg : gap (E (spacing b a*s)) a (energy v (spacing b a*s))) :
    (∑ i ∈ openOrbits b z (τ b*s), Pulse.nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b (η b γ₁) (energyAt E b a) (gapAt E v b a) z i (τ b*s))) =
      Energy.target (η b γ₁) (energyAt E b a s) (gapAt E v b a s)^2 := by
  obtain ⟨μ,_,hblank,hz⟩ := hz
  exact openOrbits_nominal hb ha hd Q hT hη he hg rfl hblank hz

theorem SupportedOptions.gap_step
    {z : ↥(timeCells (T/spacing b (b*l))) → OptionSpace (Fin (k+1))}
    {X : GridIndex (timeCells (T/spacing b (b*l))) → ℝ → Vec}
    (hz : SupportedOptions (energyAt E b (b*l)) z)
    (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b) (hK : K.rOut ≤ 1/b^4)
    (hd : ∀ i, b^(-γ₂) ≤ d i)
    (hs : 100*(D*gridRadiusUpper Q) ≤ b^(2-γ₂/3))
    (hgap : 4*gridRadiusUpper Q ≤ b^(9/10-γ₂/3))
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hη : η b γ₁ ≤ 1/16)
    (he : ∀ s t, |energyAt E b (b*l) s - energyAt E b (b*l) t| ≤ (1/4) * |s-t|)
    (hg : ∀ r, gap (E r) (b*l) (energy v r))
    (hu : u = rescaledVelocity b l v (τ b*s))
    (hsu : SmoothSlice u) (heu : Equivariant u) (hdu : divergenceX u = 0)
    (hsy : SmoothSlice y) (hey : Equivariant y) (hdy : divergenceX y = 0)
    (hy₀ : energyAt E b (b*l) s ≤ 2*η b γ₁ → y = 0)
    (hC : 2*|energyPair l u y| + physicalEnergy l⁻¹ y ≤ C)
    (hsep : GridSeparated l b z X (τ b*s))
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hf : ∀ i ∈ openOrbits b z (τ b*s), ∀ x, flatDist x (scaledWrap l (X i (τ b*s))) ≤
      l*separation b/2 → ‖(u+y) x‖ ≤ F * b^((19/20:ℝ)) + H * b^(-(1/10:ℝ)) + R)
    (hbudget : C + 2*(gridEnergyConstant Q D F H R * b^(-(11/20:ℝ))) ≤ η b γ₁ / 10) :
    let w := gridWave l Q d b (η b γ₁) (energyAt E b (b*l)) (gapAt E v b (b*l)) z K X (τ b*s)
    gap (E (spacing b (b*l)*s)) (b*l*η b γ₁)
      (∫ x, ‖(Scale.U b l • (u+y+w)) x‖^2 ∂dx) := by
  intro w
  have hb' := zero_lt_one.trans_le hb
  have ha := mul_pos hb' hl
  have hd' : ∀ i, 0 < d i := fun i => (Real.rpow_pos_of_pos hb' _).trans_le (hd i)
  have hn := hz.nominal hb' ha hd' Q hT hη he (hg (spacing b (b*l)*s))
  have hp := η_pos hb' γ₁
  have hg₂ : 0 ≤ γ₂ := γ₂_nonneg
  have ho := gridPhysicalEnergy_old hb' hl hu
  have hw : SmoothSlice w := by
    refine gridWave_smooth hb' hl hd' ?_
    intro i hi
    have hi' := (mem_openOrbits.mp hi).1
    have h := gridRadius_small hb hl hl' hg₂ hd hs hi'
    exact (mul_le_of_le_one_right (mul_pos hl (gridRadius_pos hb' hd' Q hi')).le
      (kernel_radius_le_one hb hK)).trans_lt (h.trans_lt (by norm_num))
  have hf' := gridWave_energy_rate (e := energyAt E b (b*l)) (G := gapAt E v b (b*l))
    hb hl hl' hK hg₂ hd hs hgap hp (fun x => (gapAt_mem ha hg x).2.1) hsep
    (hsu.add hsy) (gridEquivariant_add heu hey) (gridSolenoidal_add hsu hsy hdu hdy)
    hF hH hR hf (by linarith [γ₂_pos, γ₂_lt_one_fifteenth])
  dsimp only at hf'
  rw [hn] at hf'
  refine energy_gap_physical hb' hl hp hη (hg (spacing b (b*l)*s)) ho ?_ hsu hsy hw hC hf' hbudget
  intro ht
  have hx : energyAt E b (b*l) s ≤ 2*η b γ₁ := (div_le_iff₀ ha).mpr (by linarith)
  have hmin := mul_le_of_le_one_right ha.le (show η b γ₁ ≤ 1 by linarith)
  have hu₀ := gridPhysicalEnergy_zero hl hsu (ho.symm.trans (by
    rw [(hg _).1 (ht.trans (by linarith)),zero_div]))
  have hw₀ : w = 0 := gridWave_low hb' hd' hp (show energyAt E b (b*l) s ≤ 6*η b γ₁ by linarith) hn
  rw [hw₀,hu₀,hy₀ hx,add_zero,add_zero]

end CriticalNS.Scheme

end Shard_GridEnergyStep

section Shard_DampedCurlTime

/-!
# Time Differentiation Through the Adjoint Curl Operator

Keep the logarithmic radius rate R'/R separate from input derivatives. Mass and support of the derivative kernel can be used independently.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Bogovskii

open CriticalNS.Damped CriticalNS.Fourier Chart MeasureTheory Set Metric Filter
open scoped Topology NNReal

variable {I : Set ℝ} {ρ : Vec → ℝ} {f : Vec → Vec} {F : ℝ → Vec → ℝ} {G : ℝ → Vec → Vec}
  {t : ℝ}

private theorem weighted_smul_density (c : ℝ) (ρ f : Vec → ℝ) (x : Vec) :
    weighted id (c • ρ) f id x = c • weighted id ρ f id x := by
  simp only [weighted,slab,fiber,Pi.smul_apply,smul_eq_mul,mul_assoc,← smul_smul,
    integral_smul,smul_comm _ c,intervalIntegral.integral_smul]

private theorem curlAdj_smul_density (c : ℝ) (ρ : Vec → ℝ) (f : Vec → Vec) (x : Vec) :
    curlAdj (c • ρ) f x = c • curlAdj ρ f x := by
  ext i
  simp only [curlAdj_apply,weighted_smul_density,PiLp.smul_apply,smul_sub]

private theorem curlAdj_time_control (hF : TimeControl I F) (hG : TimeControl I G)
    (hf : ∀ s ∈ I, Continuous (F s)) (hg : ∀ s ∈ I, Continuous (G s))
    (h₀ : ∀ s ∈ I, tsupport (F s) ⊆ closedBall 0 (1/2))
    (h₁ : ∀ s ∈ I, tsupport (G s) ⊆ closedBall 0 (1/2)) :
    TimeControl I (fun s => curlAdj (F s) (G s)) := by
  have he (i : Axis) := weighted_time_control hF (hG.coord i) hf
    (fun s hs => (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.comp (hg s hs))
    h₀ (fun s hs => (tsupport_coord _ _).trans (h₁ s hs))
  exact TimeControl.of_coords fun i => ((he (i+1)).coord (i+2)).sub ((he (i+2)).coord (i+1))

private theorem curlAdj_time_deriv (hI : I ∈ 𝓝 t) (hF : TimeControl I F) (hG : TimeControl I G)
    (hf : ∀ s ∈ I, Continuous (F s)) (hg : ∀ s ∈ I, Continuous (G s))
    (h₀ : ∀ s ∈ I, tsupport (F s) ⊆ closedBall 0 (1/2))
    (h₁ : ∀ s ∈ I, tsupport (G s) ⊆ closedBall 0 (1/2))
    (hρ : Continuous ρ) (hu : Continuous f)
    (hsρ : tsupport ρ ⊆ closedBall 0 (1/2)) (hsu : tsupport f ⊆ closedBall 0 (1/2))
    (hF' : ∀ x, HasDerivAt (fun s => F s x) (ρ x) t)
    (hG' : ∀ x, HasDerivAt (fun s => G s x) (f x) t) (x : Vec) :
    HasDerivAt (fun s => curlAdj (F s) (G s) x)
      (curlAdj ρ (G t) x + curlAdj (F t) f x) t := by
  let e (i : Axis) := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
  have he (i j : Axis) := (e j).hasFDerivAt.comp_hasDerivAt t
    (weighted_time_deriv (f := fun y => f y i) hI hF (hG.coord i) hf
      (fun s hs => (e i).continuous.comp (hg s hs))
      h₀ (fun s hs => (tsupport_coord _ _).trans (h₁ s hs))
      hρ ((e i).continuous.comp hu) hsρ ((tsupport_coord _ i).trans hsu) hF'
      (fun y => (e i).hasFDerivAt.comp_hasDerivAt t (hG' y)) x)
  apply hasDerivAt_vec
  intro i
  refine ((he (i+1) (i+2)).fun_sub (he (i+2) (i+1))).congr_deriv ?_
  rw [map_add,map_add,add_sub_add_comm,PiLp.add_apply]
  rfl

end CriticalNS.Bogovskii


namespace CriticalNS.Fourier

open CriticalNS.Damped Bogovskii Chart MeasureTheory Set Filter Metric
open scoped Topology NNReal

variable {I : Set ℝ} {r b c t : ℝ} {R : ℝ → ℝ} {u : Slice} {V : Velocity}

@[expose] def unitCurlAdjRate (hr : 0 < r) (u : Slice) : Slice :=
  period (curlAdj (densityRate hr) (compactVectorLift u))

private theorem curlAdjRate_support (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    tsupport (curlAdj (densityRate hr) (compactVectorLift u)) ⊆ closedBall 0 b := by
  have hV := compactVectorLift_support hs
  have hc := (isCompact_closedBall _ b).of_isClosed_subset (isClosed_tsupport _) hV
  exact (tsupport_curlAdj (densityRate_compact hr) hc).trans
    (segJoin_subset_convex (convex_closedBall _ _)
      ((densityRate_tsupport hr).trans (closedBall_subset_closedBall h₀)) hV)

private theorem unitCurlAdjRate_smooth (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    SmoothSlice (unitCurlAdjRate hr u) :=
  smooth_period_slice hb (curlAdjRate_support hr h₀ hs)
    (contDiff_curlAdj (densityRate_smooth hr) (compactVectorLift_smooth hb hu hs)
      (densityRate_tsupport hr) (compactVectorLift_support hs))

private theorem unitCurlAdjRate_rep (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (x : Torus) :
    unitCurlAdjRate hr u x = curlAdj (densityRate hr) (compactVectorLift u) (rep x) :=
  period_eq_rep hb (curlAdjRate_support hr h₀ hs) x

theorem compactVectorLift_control (h : TimeControl I V) :
    TimeControl I (fun s => compactVectorLift (V s)) := by
  obtain ⟨C,hC,hL⟩ := h
  refine ⟨C,fun s hs x => ?_,fun x => ?_⟩
  · simp only [compactVectorLift_apply]
    split
    · exact hC s hs _
    simp
  simp only [compactVectorLift_apply]
  split
  · exact hL _
  exact (LipschitzWith.const _).lipschitzOnWith.weaken zero_le

private theorem compactVectorLift_deriv (h : ∀ x, HasDerivAt (fun s => V s x) (u x) t) (x : Vec) :
    HasDerivAt (fun s => compactVectorLift (V s) x) (compactVectorLift u x) t := by
  simp only [compactVectorLift_apply]
  split
  · exact h _
  exact hasDerivAt_const _ _

private theorem unitCurlAdj_time_control (hR : ∀ s, 0 < R s)
    (hr : TimeControl I (fun s => density (hR s)))
    (h₀ : ∀ s ∈ I, R s/16 ≤ b) (hb : b < 1/2)
    (hv : TimeControl I V)
    (hs : ∀ s ∈ I, SmoothSlice (V s))
    (hm : ∀ s ∈ I, ∀ x, b < flatDist x 0 → V s x = 0) :
    TimeControl I (fun s => unitCurlAdj (hR s) (V s)) := by
  have he := curlAdj_time_control hr (compactVectorLift_control hv)
    (fun s _ => (density_smooth (hR s)).continuous)
    (fun s h => (compactVectorLift_smooth hb (hs s h) (hm s h)).continuous)
    (fun s h => (density_tsupport (hR s)).subset.trans
      (closedBall_subset_closedBall ((h₀ s h).trans hb.le)))
    (fun s h => (compactVectorLift_support (hm s h)).trans (closedBall_subset_closedBall hb.le))
  exact (he.comp rep).congr fun s h x => (unitCurlAdj_eq_rep (hR s) (h₀ s h) hb (hm s h) x).symm

private theorem unitCurlAdj_time_deriv (hI : I ∈ 𝓝 t) (hR : ∀ s, 0 < R s)
    (hr : TimeControl I (fun s => density (hR s)))
    (h₀ : ∀ s ∈ I, R s/16 ≤ b) (hb : b < 1/2)
    (hv : TimeControl I V)
    (hs : ∀ s ∈ I, SmoothSlice (V s))
    (hm : ∀ s ∈ I, ∀ x, b < flatDist x 0 → V s x = 0)
    (hu : SmoothSlice u) (hmu : ∀ x, b < flatDist x 0 → u x = 0)
    (hR' : HasDerivAt R c t) (hV' : ∀ x, HasDerivAt (fun s => V s x) (u x) t) (x : Torus) :
    HasDerivAt (fun s => unitCurlAdj (hR s) (V s) x)
      ((c / R t) • unitCurlAdjRate (hR t) (V t) x + unitCurlAdj (hR t) u x) t := by
  have ht := mem_of_mem_nhds hI
  let ρ := (c / R t) • densityRate (hR t)
  have hρ : Continuous ρ := continuous_const.smul (densityRate_smooth _).continuous
  have hρ₀ : tsupport ρ ⊆ closedBall 0 (1/2) :=
    (tsupport_comp_subset (g := fun y : ℝ => (c / R t) • y) (smul_zero _) _).trans
      ((densityRate_tsupport (hR t)).trans (closedBall_subset_closedBall ((h₀ t ht).trans hb.le)))
  have he := curlAdj_time_deriv hI hr (compactVectorLift_control hv)
    (fun s _ => (density_smooth (hR s)).continuous)
    (fun s h => (compactVectorLift_smooth hb (hs s h) (hm s h)).continuous)
    (fun s h => (density_tsupport (hR s)).subset.trans
      (closedBall_subset_closedBall ((h₀ s h).trans hb.le)))
    (fun s h => (compactVectorLift_support (hm s h)).trans (closedBall_subset_closedBall hb.le))
    hρ (compactVectorLift_smooth hb hu hmu).continuous hρ₀
    ((compactVectorLift_support hmu).trans (closedBall_subset_closedBall hb.le))
    (density_hasDerivAt hR hR') (compactVectorLift_deriv hV') (rep x)
  rw [unitCurlAdjRate_rep (hR t) (h₀ t ht) hb (hm t ht),
    unitCurlAdj_eq_rep (hR t) (h₀ t ht) hb hmu,← curlAdj_smul_density]
  exact he.congr_of_eventuallyEq (by
    filter_upwards [hI] with s h
    exact unitCurlAdj_eq_rep (hR s) (h₀ s h) hb (hm s h) x)

end CriticalNS.Fourier

end Shard_DampedCurlTime

section Shard_DampedAdjKernel

/-!
# Common Central Kernel for Moving Cutoff and Diffusion

The original density, radius-derivative kernel, and spatial-derivative kernels of all orders are supported in the ball of radius r/16.
Retaining the actual support radius b of the input gives a segment mass gain of (r/16 + b)/2.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Damped Chart Bogovskii MeasureTheory Set Metric
open scoped ContDiff

variable {D r b : ℝ} {ρ : Vec → ℝ} {u v : Slice}

@[expose] def unitAdj (ρ : Vec → ℝ) (u : Slice) : Slice :=
  period (curlAdj ρ (compactVectorLift u))

structure AdjKernel (r : ℝ) (ρ : Vec → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  support : tsupport ρ ⊆ closedBall 0 (r/16)

namespace AdjKernel

theorem center (hr : 0 < r) : AdjKernel r (density hr) :=
  ⟨density_smooth hr,(density_tsupport hr).subset⟩

theorem rate (hr : 0 < r) : AdjKernel r (densityRate hr) :=
  ⟨densityRate_smooth hr,densityRate_tsupport hr⟩

theorem deriv (h : AdjKernel r ρ) (j : Axis) : AdjKernel r (dir (Hill.axis j) ρ) :=
  ⟨contDiff_dir _ h.smooth,(tsupport_dir _ _).trans h.support⟩

theorem compact (h : AdjKernel r ρ) : HasCompactSupport ρ :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h.support

private theorem lifted_support (h : AdjKernel r ρ) (h₀ : r/16 ≤ b)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    tsupport (curlAdj ρ (compactVectorLift u)) ⊆ closedBall 0 b := by
  have hu := compactVectorLift_support hs
  have hc := (isCompact_closedBall _ b).of_isClosed_subset (isClosed_tsupport _) hu
  exact (tsupport_curlAdj h.compact hc).trans
    (segJoin_subset_convex (convex_closedBall _ _)
      (h.support.trans (closedBall_subset_closedBall h₀)) hu)

theorem value (h : AdjKernel r ρ) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (x : Torus) :
    unitAdj ρ u x = curlAdj ρ (compactVectorLift u) (rep x) :=
  period_eq_rep hb (h.lifted_support h₀ hs) x

theorem outside (h : AdjKernel r ρ) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (x : Torus) (hx : b < flatDist x 0) :
    unitAdj ρ u x = 0 :=
  period_zero_of_dist_gt hb (h.lifted_support h₀ hs) hx

theorem output (h : AdjKernel r ρ) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    SmoothSlice (unitAdj ρ u) :=
  smooth_period_slice hb (h.lifted_support h₀ hs)
    (contDiff_curlAdj h.smooth (compactVectorLift_smooth hb hu hs) h.support
      (compactVectorLift_support hs))

private theorem mass_bound (h : AdjKernel r ρ) (hD : 0 < D) (hr : 0 < r)
    (h₀ : r/16 ≤ b) (hb : b < 1/2) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    physicalL1 D (unitAdj ρ u) ≤ 1/2 * (r/16+b) * mass ρ * physicalL1 D u := by
  have hp := compactVectorLift_smooth hb hu hs
  have hq := compactVectorLift_support hs
  have hr₀ : 0 < b := lt_of_lt_of_le (by positivity) h₀
  have hi : Integrable (curlAdj ρ (compactVectorLift u)) :=
    integrable_dirs_curlAdj h.smooth hp h.support hq []
  rw [physicalL1,unitAdj,integral_norm_period hb (h.lifted_support h₀ hs) hi,
    physicalL1,← compactVectorLift_mass hb hs,mul_left_comm (1/2 * _ * _) (D^3)]
  exact mul_le_mul_of_nonneg_left (mass_curlAdj h.smooth hp h.support hq
    (by positivity)) (by positivity)

private theorem mass_le (h : AdjKernel r ρ) (hD : 0 < D) (hr : 0 < r)
    (hb : r < 1/2) (hu : SmoothSlice u) (hs : ∀ x, r < flatDist x 0 → u x = 0) :
    physicalL1 D (unitAdj ρ u) ≤ 17/32 * r * mass ρ * physicalL1 D u := by
  refine (h.mass_bound hD hr (div_le_self hr.le (by norm_num)) hb hu hs).trans_eq ?_
  ring

end AdjKernel

private theorem unitCurlAdj_eq_adj (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    unitCurlAdj hr u = unitAdj (density hr) u :=
  unitCurlAdj_eq_period hr h₀ hb hs

theorem unitCurlAdjRate_eq_adj (hr : 0 < r) (u : Slice) :
    unitCurlAdjRate hr u = unitAdj (densityRate hr) u := rfl

private theorem dir_compactVectorLift (hb : b < 1/2) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (j : Axis) :
    dir (Hill.axis j) (compactVectorLift u) = compactVectorLift (partialSlice j u) := by
  ext x i
  have he := congrFun (dirs_coord (compactVectorLift_smooth hb hu hs) [Hill.axis j] i) x
  rw [dirs_cons,dirs_nil,dirs_cons,dirs_nil] at he
  rw [← he]
  exact congrFun (dir_compactLift hb (hu i) (component_outside hs i) j) x

theorem AdjKernel.partial (h : AdjKernel r ρ) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (j : Axis) :
    partialSlice j (unitAdj ρ u) =
      unitAdj ρ (partialSlice j u) + unitAdj (dir (Hill.axis j) ρ) u := by
  have hp := compactVectorLift_smooth hb hu hs
  have hq := compactVectorLift_support hs
  have he : dir (Hill.axis j) (curlAdj ρ (compactVectorLift u)) =
      curlAdj ρ (dir (Hill.axis j) (compactVectorLift u)) +
      curlAdj (dir (Hill.axis j) ρ) (compactVectorLift u) :=
    dirs_dir_curlAdj h.smooth hp h.support hq _ []
  have ht := h.lifted_support h₀ hs
  funext x
  rw [unitAdj,partialSlice_period hb ht (contDiff_curlAdj h.smooth hp h.support hq),
    period_eq_rep hb ((tsupport_dir _ _).trans ht),he,dir_compactVectorLift hb hu hs,
    Pi.add_apply,Pi.add_apply,h.value h₀ hb (partialSlice_outside hs j),
    (h.deriv j).value h₀ hb hs]

private theorem weighted_id_add {f g : Vec → ℝ} (hρ : Continuous ρ)
    (hf : Continuous f) (hg : Continuous g)
    (hsρ : tsupport ρ ⊆ closedBall 0 (1/2))
    (hsf : tsupport f ⊆ closedBall 0 (1/2))
    (hsg : tsupport g ⊆ closedBall 0 (1/2)) (x : Vec) :
    weighted id ρ (f+g) id x = weighted id ρ f id x + weighted id ρ g id x := by
  have he : tsupport (f+g) ⊆ closedBall 0 (1/2) :=
    (tsupport_add f g).trans (union_subset hsf hsg)
  rw [weighted_time_eq hρ (hf.add hg) hsρ he,weighted_time_eq hρ hf hsρ hsf,
    weighted_time_eq hρ hg hsρ hsg,
    ← integral_add (timeFiber_integrable hρ hf x) (timeFiber_integrable hρ hg x)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [timeFiber,fiber,Pi.add_apply,mul_add,add_smul,smul_add]

theorem AdjKernel.add (h : AdjKernel r ρ) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hv : SmoothSlice v)
    (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (ht : ∀ x, b < flatDist x 0 → v x = 0) :
    unitAdj ρ (u+v) = unitAdj ρ u + unitAdj ρ v := by
  have hm x (hx : b < flatDist x 0) : (u+v) x = 0 := by
    rw [Pi.add_apply,hs x hx,ht x hx,add_zero]
  have he (i : Axis) (y : Vec) :
      weighted id ρ (fun z => compactVectorLift (u+v) z i) id y =
        weighted id ρ (fun z => compactVectorLift u z i) id y +
        weighted id ρ (fun z => compactVectorLift v z i) id y := by
    have hh : (fun z => compactVectorLift (u+v) z i) =
        (fun z => compactVectorLift u z i) + (fun z => compactVectorLift v z i) := by
      funext z
      simp only [Pi.add_apply,compactVectorLift_apply]
      split <;> simp
    rw [hh]
    exact weighted_id_add h.smooth.continuous
      ((contDiff_piLp 2).mp (compactVectorLift_smooth hb hu hs) i).continuous
      ((contDiff_piLp 2).mp (compactVectorLift_smooth hb hv ht) i).continuous
      (h.support.trans (closedBall_subset_closedBall (h₀.trans hb.le)))
      ((tsupport_coord _ i).trans ((compactVectorLift_support hs).trans
        (closedBall_subset_closedBall hb.le)))
      ((tsupport_coord _ i).trans ((compactVectorLift_support ht).trans
        (closedBall_subset_closedBall hb.le))) y
  ext x i
  rw [h.value h₀ hb hm,Pi.add_apply,h.value h₀ hb hs,h.value h₀ hb ht]
  simp only [curlAdj_apply,he,PiLp.add_apply]
  ring

end CriticalNS.Fourier

end Shard_DampedAdjKernel

section Shard_DampedDensityControl

/-!
# Spatial Smoothness of Positive Radii Along Lipschitz Paths

First rewrite the positive radius in logarithmic coordinates as a smooth parameter on the whole real line. Applying a single finite Lipschitz bound
to this parameter and the compact ball avoids requiring second time derivatives of the radius.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open MeasureTheory Set Metric Filter Bogovskii
open scoped Topology NNReal ContDiff

variable {a b r : ℝ} {R : ℝ → ℝ} {K : ℝ≥0}

private theorem radius_log_lipschitz (hR : ∀ s, 0 < R s)
    (h : LipschitzOnWith K R (Icc a b)) :
    ∃ C, LipschitzOnWith C (fun s => Real.log (R s)) (Icc a b) := by
  by_cases hab : a ≤ b
  · obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) h.continuousOn
    obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) h.continuousOn
    have hc : ContDiffOn ℝ 1 Real.log (Icc (R s) (R t)) :=
      Real.contDiffOn_log.mono fun _ hx => ne_of_gt ((hR s).trans_le hx.1)
    obtain ⟨C,hC⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
    exact ⟨C*K,hC.comp h (fun _ hx => ⟨hs hx,ht hx⟩)⟩
  rw [Icc_eq_empty_of_lt (lt_of_not_ge hab)]
  exact ⟨0,fun _ h => h.elim⟩

private theorem TimeControl.of_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Vec → E} (hf : ContDiff ℝ ∞ (Function.uncurry F))
    (h : LipschitzOnWith K R (Icc a b))
    (hs : ∀ t ∈ Icc a b, tsupport (F (R t)) ⊆ closedBall 0 r) :
    TimeControl (Icc a b) (fun t => F (R t)) := by
  have hc := isCompact_Icc.image_of_continuousOn h.continuousOn
  obtain ⟨l,hl⟩ := hc.bddBelow
  obtain ⟨u,hu⟩ := hc.bddAbove
  let J := Icc l u ×ˢ closedBall (0:Vec) r
  have hj (t) (ht : t ∈ Icc a b) (x) (hx : x ∈ closedBall (0:Vec) r) : (R t,x) ∈ J :=
    ⟨⟨hl (mem_image_of_mem _ ht),hu (mem_image_of_mem _ ht)⟩,hx⟩
  have hJ : IsCompact J := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨L,hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp)
    ((convex_Icc _ _).prod (convex_closedBall _ _)) hJ
  obtain ⟨A,hA⟩ := hJ.exists_bound_of_continuousOn hf.continuous.continuousOn
  have he t ht x (hx : x ∉ closedBall (0:Vec) r) : F (R t) x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h' => hx (hs t ht h'))
  refine TimeControl.of_bounds (A := |A|) (C := (L:ℝ)*K) ?_ ?_
  · intro t ht x
    by_cases hx : x ∈ closedBall (0:Vec) r
    · exact (hA _ (hj t ht x hx)).trans (le_abs_self _)
    simp [he t ht x hx]
  intro s hs t ht x
  by_cases hx : x ∈ closedBall (0:Vec) r
  · have hw := hL.dist_le_mul _ (hj s hs x hx) _ (hj t ht x hx)
    rw [dist_prod_same_right,dist_eq_norm_sub] at hw
    rw [mul_assoc]
    exact hw.trans (mul_le_mul_of_nonneg_left (h.dist_le_mul s hs t ht) L.coe_nonneg)
  simp only [he s hs x hx,he t ht x hx,sub_zero,norm_zero]
  positivity

private theorem smooth_path_dirs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Vec → E} (hf : ContDiff ℝ ∞ (Function.uncurry F)) (l : List Vec) :
    ContDiff ℝ ∞ (Function.uncurry fun r => dirs l (F r)) := by
  induction l with
  | nil => exact hf
  | cons v l ih =>
    have h : ContDiff ℝ ∞ (Function.uncurry fun p : ℝ × Vec => dirs l (F p.1)) :=
      ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact (h.fderiv contDiff_snd (by simp)).clm_apply (contDiff_const (c := v))

theorem density_derivatives_control (hR : ∀ s, 0 < R s)
    (h : LipschitzOnWith K R (Icc a b)) (hs : ∀ t ∈ Icc a b, R t/16 ≤ r) (l : List Vec) :
    TimeControl (Icc a b) (fun t => dirs l (density (hR t))) := by
  obtain ⟨C,hC⟩ := radius_log_lipschitz hR h
  let F (s : ℝ) := density (Real.exp_pos s)
  have hf : ContDiff ℝ ∞ (Function.uncurry F) :=
    density_path_smooth Real.exp_pos Real.contDiff_exp
  have he (s) : F (Real.log (R s)) = density (hR s) := by
    unfold F
    congr
    exact Real.exp_log (hR s)
  refine (TimeControl.of_path (r := r) (smooth_path_dirs hf l) hC ?_).congr ?_
  · intro t ht
    rw [he]
    exact (tsupport_dirs _ _).trans ((density_tsupport _).subset.trans
      (closedBall_subset_closedBall (hs t ht)))
  intro t _ x
  rw [he]

private theorem density_time_control (hR : ∀ s, 0 < R s)
    (h : LipschitzOnWith K R (Icc a b)) (hs : ∀ t ∈ Icc a b, R t/16 ≤ r) :
    TimeControl (Icc a b) (fun t => density (hR t)) :=
  density_derivatives_control hR h hs []

end CriticalNS.Damped

end Shard_DampedDensityControl

section Shard_DampedDiffusion

/-!
# Diffusion Commutators of the Moving Local Operator

Differentiating the central kernel and spatial cutoff separately yields single and double commutators.
The same diffusion error admits two expansions, the second passing the outer derivative of the single commutator onto the test field.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Damped Chart Bogovskii MeasureTheory Set Metric
open scoped ContDiff

variable {D r b : ℝ} {ρ : Vec → ℝ} {u : Slice} {χ : Torus → ℝ}

private theorem partialSlice_cutoffCross (hχ : SmoothScalar χ) (hu : SmoothSlice u) (j : Axis) :
    partialSlice j (cutoffCross χ u) =
      cutoffCross χ (partialSlice j u) + cutoffCross (partialX j χ) u := by
  have hp (i k : Axis) : SmoothScalar (fun y => u y i * partialX k χ y) :=
    ContDiff.mul (hu i) (hχ.partialX k)
  ext x i
  simp only [Pi.add_apply,PiLp.add_apply,partialSlice_apply,cutoffCross_apply,
    partialX_sub (hp _ _) (hp _ _),partialX_mul (hu _) (hχ.partialX _),
    partialX_comm hχ j]
  abel

private theorem partialSlice_cutoff_mul (hχ : SmoothScalar χ) (hu : SmoothSlice u) (j : Axis) :
    partialSlice j (fun x => χ x • u x) =
      (fun x => χ x • partialSlice j u x) + (fun x => partialX j χ x • u x) := by
  ext x i
  simp only [Pi.add_apply,PiLp.add_apply,partialSlice_apply,PiLp.smul_apply,smul_eq_mul]
  exact (partialX_mul hχ (hu i) j x).trans (add_comm _ _)

private theorem AdjKernel.partial_cross (h : AdjKernel r ρ) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (j : Axis) :
    partialSlice j (unitAdj ρ (cutoffCross χ u)) =
      unitAdj ρ (cutoffCross χ (partialSlice j u)) +
      unitAdj ρ (cutoffCross (partialX j χ) u) +
      unitAdj (dir (Hill.axis j) ρ) (cutoffCross χ u) := by
  rw [h.partial h₀ hb (cutoffCross_smooth hχ hu) (cutoffCross_outside hc u),
    partialSlice_cutoffCross hχ hu,
    h.add h₀ hb (cutoffCross_smooth hχ (smooth_partialSlice hu j))
      (cutoffCross_smooth (hχ.partialX j) hu) (cutoffCross_outside hc _)
      (cutoffCross_outside (fun _ hx => partialX_outside hc hx j) u)]

@[expose] def cutCommutator (hr : 0 < r) (χ : Torus → ℝ) (j : Axis) (u : Slice) : Slice :=
  unitLocal hr (partialX j χ) u +
  unitAdj (dir (Hill.axis j) (density hr)) (cutoffCross χ u)

@[expose] def cutDouble (hr : 0 < r) (χ : Torus → ℝ) (j : Axis) (u : Slice) : Slice :=
  unitLocal hr (partialX j (partialX j χ)) u +
    (2:ℝ) • unitAdj (dir (Hill.axis j) (density hr)) (cutoffCross (partialX j χ) u) +
    unitAdj (dir (Hill.axis j) (dir (Hill.axis j) (density hr))) (cutoffCross χ u)

@[expose] def diffusionInput (D : ℝ) (hr : 0 < r) (χ : Torus → ℝ) (u : Slice) : Slice :=
  physicalLaplace D (unitLocal hr χ u) - unitLocal hr χ (physicalLaplace D u)

theorem cutCommutator_smooth (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (j : Axis) : SmoothSlice (cutCommutator hr χ j u) :=
  (unitLocal_smooth hr h₀ hb (hχ.partialX j) (fun _ hx => partialX_outside hc hx j) hu).add
    (((AdjKernel.center hr).deriv j).output h₀ hb (cutoffCross_smooth hχ hu)
      (cutoffCross_outside hc u))

theorem cutDouble_smooth (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (j : Axis) : SmoothSlice (cutDouble hr χ j u) := by
  have hx x (h : b < flatDist x 0) := partialX_outside hc h j
  have hk := (AdjKernel.center hr).deriv j
  exact ((unitLocal_smooth hr h₀ hb ((hχ.partialX j).partialX j)
    (fun _ h => partialX_outside hx h j) hu).add
    ((hk.output h₀ hb (cutoffCross_smooth (hχ.partialX j) hu)
      (cutoffCross_outside hx u)).smul 2)).add
    ((hk.deriv j).output h₀ hb (cutoffCross_smooth hχ hu) (cutoffCross_outside hc u))

theorem diffusionInput_smooth (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) : SmoothSlice (diffusionInput D hr χ u) :=
  (smooth_physicalLaplace (unitLocal_smooth hr h₀ hb hχ hc hu) D).sub
    (unitLocal_smooth hr h₀ hb hχ hc (smooth_physicalLaplace hu D))

private theorem cutCommutator_outside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (j : Axis) (u : Slice)
    (x : Torus) (hx : b < flatDist x 0) : cutCommutator hr χ j u x = 0 := by
  rw [cutCommutator,Pi.add_apply,
    unitLocal_outside hr h₀ hb (fun _ h => partialX_outside hc h j) u x hx,
    ((AdjKernel.center hr).deriv j).outside h₀ hb (cutoffCross_outside hc u) x hx,zero_add]

theorem cutDouble_outside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (j : Axis) (u : Slice)
    (x : Torus) (hx : b < flatDist x 0) : cutDouble hr χ j u x = 0 := by
  have hp y (h : b < flatDist y 0) := partialX_outside hc h j
  have hk := (AdjKernel.center hr).deriv j
  rw [cutDouble,Pi.add_apply,Pi.add_apply,
    unitLocal_outside hr h₀ hb (fun _ h => partialX_outside hp h j) u x hx,Pi.smul_apply,
    hk.outside h₀ hb (cutoffCross_outside hp u) x hx,
    (hk.deriv j).outside h₀ hb (cutoffCross_outside hc u) x hx,smul_zero,zero_add,zero_add]

theorem diffusionInput_outside (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (u : Slice)
    (x : Torus) (hx : b < flatDist x 0) : diffusionInput D hr χ u x = 0 := by
  have he := unitLocal_outside hr h₀ hb hc u
  rw [diffusionInput,Pi.sub_apply,unitLocal_outside hr h₀ hb hc _ x hx,sub_zero,
    physicalLaplace,Pi.smul_apply,laplacianSlice,Finset.sum_apply,
    Finset.sum_eq_zero (fun j _ => partialSlice_outside (partialSlice_outside he j) j x hx),
    smul_zero]

private theorem cutCommutator_eq (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (j : Axis) :
    partialSlice j (unitLocal hr χ u) =
      unitLocal hr χ (partialSlice j u) + cutCommutator hr χ j u := by
  have he : unitLocal hr χ u = (fun x => χ x • u x) + unitCurlAdj hr (cutoffCross χ u) := rfl
  have hf : SmoothSlice (fun x => χ x • u x) := fun i => ContDiff.mul hχ (hu i)
  have hg y (h : b < flatDist y 0) := partialX_outside hc h j
  have hi := cutoffCross_outside hc u
  rw [he,partialSlice_add hf (unitCurlAdj_smooth hr h₀ hb (cutoffCross_smooth hχ hu) hi),
    partialSlice_cutoff_mul hχ hu j,unitCurlAdj_eq_adj hr h₀ hb hi,
    (AdjKernel.center hr).partial_cross h₀ hb hχ hc hu j,
    ← unitCurlAdj_eq_adj hr h₀ hb (cutoffCross_outside hc _),
    ← unitCurlAdj_eq_adj hr h₀ hb (cutoffCross_outside hg _)]
  funext x
  simp only [unitLocal,cutCommutator,Pi.add_apply]
  abel

private theorem cutDouble_eq (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (j : Axis) :
    partialSlice j (cutCommutator hr χ j u) =
      cutCommutator hr χ j (partialSlice j u) + cutDouble hr χ j u := by
  have hp x (h : b < flatDist x 0) := partialX_outside hc h j
  have hk := (AdjKernel.center hr).deriv j
  rw [cutCommutator,partialSlice_add (unitLocal_smooth hr h₀ hb (hχ.partialX j) hp hu)
    (hk.output h₀ hb (cutoffCross_smooth hχ hu) (cutoffCross_outside hc u)),
    cutCommutator_eq hr h₀ hb (hχ.partialX j) hp hu j,
    hk.partial_cross h₀ hb hχ hc hu j,cutDouble,two_smul]
  unfold cutCommutator
  abel

theorem diffusion_force_form (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u) :
    diffusionInput D hr χ u =
      (D^2)⁻¹ • ∑ j, ((2:ℝ) • cutCommutator hr χ j (partialSlice j u) +
        cutDouble hr χ j u) := by
  have ht (j) := smooth_partialSlice (smooth_partialSlice hu j) j
  rw [diffusionInput,physicalLaplace,physicalLaplace,unitLocal_smul,
    ← smul_sub,laplacianSlice,laplacianSlice,unitLocal_sum hr h₀ hb hχ hc _
      (V := fun j => partialSlice j (partialSlice j u)) (fun j _ => ht j),
    ← Finset.sum_sub_distrib]
  refine congrArg ((D^2)⁻¹ • ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [cutCommutator_eq hr h₀ hb hχ hc hu j,
    partialSlice_add (unitLocal_smooth hr h₀ hb hχ hc (smooth_partialSlice hu j))
      (cutCommutator_smooth hr h₀ hb hχ hc hu j),
    cutCommutator_eq hr h₀ hb hχ hc (smooth_partialSlice hu j) j,
    cutDouble_eq hr h₀ hb hχ hc hu j,two_smul]
  abel

theorem diffusion_stress_form (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u) :
    diffusionInput D hr χ u =
      (D^2)⁻¹ • ∑ j, ((2:ℝ) • partialSlice j (cutCommutator hr χ j u) -
        cutDouble hr χ j u) := by
  rw [diffusion_force_form D hr h₀ hb hχ hc hu]
  refine congrArg ((D^2)⁻¹ • ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [cutDouble_eq hr h₀ hb hχ hc hu j,two_smul,two_smul]
  abel

private theorem diffusion_projected (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u) :
    leray (diffusionInput D hr χ u) =
      physicalLaplace D (leray (unitLocal hr χ u)) -
      leray (unitLocal hr χ (physicalLaplace D u)) := by
  have hx := unitLocal_smooth hr h₀ hb hχ hc hu
  rw [diffusionInput,leray_sub (smooth_physicalLaplace hx D)
    (unitLocal_smooth hr h₀ hb hχ hc (smooth_physicalLaplace hu D)),
    physicalLaplace,physicalLaplace,physicalLaplace,
    leray_smul (smooth_laplacianSlice hx),leray_laplacianSlice hx]

end CriticalNS.Fourier

end Shard_DampedDiffusion

section Shard_DampedLocalTime

/-!
# Time-Dependent Localization and Product Rule

Here χ may depend on both time and space, with χ' required to be the actual time derivative together with its first spatial derivative.
Since R is normalized on the unit torus, the radial term carries coefficient R'/R. Temporal cutoff factors may be absorbed directly into χ.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open CriticalNS.Damped Bogovskii Chart MeasureTheory Set Filter Metric
open scoped Topology NNReal

variable {a b r σ t c : ℝ} {R : ℝ → ℝ} {K : ℝ≥0} {U : Velocity} {u : Slice}
  {χ : ℝ → Torus → ℝ} {ψ : Torus → ℝ}

@[expose] def unitLocalMotion (hr : 0 < r) (χ ψ : Torus → ℝ) (q : ℝ) (u : Slice) : Slice :=
  unitLocal hr ψ u + q • unitCurlAdjRate hr (cutoffCross χ u)

theorem unitLocalMotion_smooth (hr : 0 < r) (h₀ : r/16 ≤ σ) (hσ : σ < 1/2)
    {φ : Torus → ℝ} (hφ : SmoothScalar φ) (hψ : SmoothScalar ψ)
    (hs : ∀ x, σ < flatDist x 0 → φ x = 0) (ht : ∀ x, σ < flatDist x 0 → ψ x = 0)
    (hu : SmoothSlice u) (q : ℝ) : SmoothSlice (unitLocalMotion hr φ ψ q u) :=
  (unitLocal_smooth hr h₀ hσ hψ ht hu).add
    ((unitCurlAdjRate_smooth hr h₀ hσ (cutoffCross_smooth hφ hu)
      (cutoffCross_outside hs u)).smul q)

private theorem cutoffCross_time_control (hU : TimeControl (Icc a b) U)
    (hχ : ∀ j, TimeControl (Icc a b) (fun s => partialX j (χ s))) :
    TimeControl (Icc a b) (fun s => cutoffCross (χ s) (U s)) := by
  refine TimeControl.of_coords fun i => ?_
  simp only [cutoffCross_apply]
  exact ((hU.coord (i+1)).mul (hχ (i+2))).sub ((hU.coord (i+2)).mul (hχ (i+1)))

private theorem cutoffCross_time_deriv (hU : ∀ x, HasDerivAt (fun s => U s x) (u x) t)
    (hχ : ∀ j x, HasDerivAt (fun s => partialX j (χ s) x) (partialX j ψ x) t) (x : Torus) :
    HasDerivAt (fun s => cutoffCross (χ s) (U s) x)
      ((cutoffCross (χ t) u + cutoffCross ψ (U t)) x) t := by
  have he (i : Axis) : HasDerivAt (fun s => U s x i) (u x i) t :=
    (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hU x)
  apply hasDerivAt_vec
  intro i
  simp only [Pi.add_apply,PiLp.add_apply,cutoffCross_apply]
  exact (((he (i+1)).fun_mul (hχ (i+2) x)).fun_sub
    ((he (i+2)).fun_mul (hχ (i+1) x))).congr_deriv (add_sub_add_comm _ _ _ _)

private theorem unitLocal_time_control (hR : ∀ s, 0 < R s) (hr : LipschitzOnWith K R (Icc a b))
    (h₀ : ∀ s ∈ Icc a b, R s/16 ≤ σ) (hσ : σ < 1/2)
    (hv : TimeControl (Icc a b) U) (hs : ∀ s ∈ Icc a b, SmoothSlice (U s))
    (hχ : TimeControl (Icc a b) χ)
    (hp : ∀ j, TimeControl (Icc a b) (fun s => partialX j (χ s)))
    (hsm : ∀ s ∈ Icc a b, SmoothScalar (χ s))
    (hm : ∀ s ∈ Icc a b, ∀ x, σ < flatDist x 0 → χ s x = 0) :
    TimeControl (Icc a b) (fun s => unitLocal (hR s) (χ s) (U s)) :=
  (hχ.smul hv).add (unitCurlAdj_time_control hR (density_time_control hR hr h₀) h₀ hσ
    (cutoffCross_time_control hv hp) (fun s h => cutoffCross_smooth (hsm s h) (hs s h))
    (fun s h => cutoffCross_outside (hm s h) (U s)))

theorem unitLocal_time_deriv (ht : t ∈ Ioo a b)
    (hR : ∀ s, 0 < R s) (hr : LipschitzOnWith K R (Icc a b))
    (h₀ : ∀ s ∈ Icc a b, R s/16 ≤ σ) (hσ : σ < 1/2)
    (hv : TimeControl (Icc a b) U) (hs : ∀ s ∈ Icc a b, SmoothSlice (U s))
    (hp : ∀ j, TimeControl (Icc a b) (fun s => partialX j (χ s)))
    (hsm : ∀ s ∈ Icc a b, SmoothScalar (χ s))
    (hm : ∀ s ∈ Icc a b, ∀ x, σ < flatDist x 0 → χ s x = 0)
    (hu : SmoothSlice u) (hψ : SmoothScalar ψ)
    (hR' : HasDerivAt R c t) (hU' : ∀ x, HasDerivAt (fun s => U s x) (u x) t)
    (hχ' : ∀ x, HasDerivAt (fun s => χ s x) (ψ x) t)
    (hp' : ∀ j x, HasDerivAt (fun s => partialX j (χ s) x) (partialX j ψ x) t)
    (x : Torus) :
    HasDerivAt (fun s => unitLocal (hR s) (χ s) (U s) x)
      (unitLocal (hR t) (χ t) u x + unitLocalMotion (hR t) (χ t) ψ (c / R t) (U t) x) t := by
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hi := Icc_mem_nhds ht.1 ht.2
  have hm' (y) (hy : σ < flatDist y 0) : ψ y = 0 := by
    have hz : (fun s => χ s y) =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
      filter_upwards [hi] with s h
      exact hm s h y hy
    exact (hχ' y).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hz)
  have hA := cutoffCross_smooth (hsm t ht') hu
  have hB := cutoffCross_smooth hψ (hs t ht')
  have hsA := cutoffCross_outside (hm t ht') u
  have hsB := cutoffCross_outside hm' (U t)
  have hd := unitCurlAdj_time_deriv hi hR (density_time_control hR hr h₀) h₀ hσ
    (cutoffCross_time_control hv hp) (fun s h => cutoffCross_smooth (hsm s h) (hs s h))
    (fun s h => cutoffCross_outside (hm s h) (U s)) (hA.add hB)
    (fun y hy => by rw [Pi.add_apply,hsA y hy,hsB y hy,zero_add]) hR'
    (cutoffCross_time_deriv hU' hp') x
  refine (((hχ' x).smul (hU' x)).add hd).congr_deriv ?_
  rw [unitCurlAdj_add (hR t) (h₀ t ht') hσ hA hB hsA hsB]
  simp only [unitLocal,unitLocalMotion,Pi.add_apply,Pi.smul_apply]
  abel

end CriticalNS.Fourier

end Shard_DampedLocalTime

section Shard_DampedMotionMass

/-!
# Mass Bounds for the Moving Local Operator

Here r, b, and gradients are in unit coordinates, while integrals always use the physical volume of the D-box.
Let ψ be the time derivative of the cutoff and q the logarithmic radius rate; the two variations are priced separately.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Damped Chart Bogovskii MeasureTheory Set Metric
open scoped ContDiff

variable {D r b q A G H : ℝ} {ρ : Vec → ℝ} {u v : Slice} {χ ψ : Torus → ℝ}

theorem physicalL1_add (hD : 0 < D) (hu : SmoothSlice u) (hv : SmoothSlice v) :
    physicalL1 D (u + v) ≤ physicalL1 D u + physicalL1 D v := by
  simp only [physicalL1_boxVolume hD,Pi.add_apply]
  exact integral_norm_add_le hu.continuous hv.continuous _

theorem physicalL1_sub (hD : 0 < D) (hu : SmoothSlice u) (hv : SmoothSlice v) :
    physicalL1 D (u - v) ≤ physicalL1 D u + physicalL1 D v := by
  simpa only [sub_eq_add_neg,neg_one_smul,physicalL1,Pi.neg_apply,norm_neg] using
    physicalL1_add hD hu (hv.smul (-1))

private theorem physicalL1_cutoffCross (hD : 0 < D) (hu : SmoothSlice u)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hg : ∀ x, ‖gradientX χ x‖ ≤ G) :
    physicalL1 D (cutoffCross χ u) ≤ G * localBoxMass D b u := by
  refine physicalL1_le_localBoxMass hD hu (cutoffCross_outside hc u) (fun x => ?_)
  rw [mul_comm]
  exact (norm_crossVec_le _ _).trans (mul_le_mul_of_nonneg_left (hg x) (norm_nonneg _))

theorem AdjKernel.cross_mass (h : AdjKernel r ρ) (hD : 0 < D) (hr : 0 < r)
    (h₀ : r/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u)
    (hg : ∀ x, ‖gradientX χ x‖ ≤ G) :
    physicalL1 D (unitAdj ρ (cutoffCross χ u)) ≤
      1/2 * (r/16+b) * mass ρ * G * localBoxMass D b u := by
  have hbp : 0 < b := lt_of_lt_of_le (by positivity) h₀
  have hm := mass_nonneg ρ
  rw [mul_assoc _ G]
  exact (h.mass_bound hD hr h₀ hb (cutoffCross_smooth hχ hu) (cutoffCross_outside hc u)).trans
    (mul_le_mul_of_nonneg_left (physicalL1_cutoffCross hD hu hc hg) (by positivity))

theorem physicalL1_unitLocal (hD : 0 < D) (hr : 0 < r)
    (h₀ : r/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u)
    (hA : ∀ x, |χ x| ≤ A) (hG : ∀ x, ‖gradientX χ x‖ ≤ G) :
    physicalL1 D (unitLocal hr χ u) ≤
      (A + 1/2*(r/16+b)*G) * localBoxMass D b u := by
  have hi : SmoothSlice (fun x => χ x • u x) := fun i => ContDiff.mul hχ (hu i)
  have he := cutoffCross_outside hc u
  have hj := unitCurlAdj_smooth hr h₀ hb (cutoffCross_smooth hχ hu) he
  refine (physicalL1_add hD hi hj).trans ?_
  rw [add_mul]
  refine add_le_add (physicalL1_le_localBoxMass hD hu (fun x hx => by rw [hc x hx,zero_smul])
    (fun x => ?_)) ?_
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _)
  rw [unitCurlAdj_eq_adj hr h₀ hb he]
  have h := (AdjKernel.center hr).cross_mass hD hr h₀ hb hχ hc hu hG
  rwa [show mass (density hr) = 1 from integral_norm_density hr,mul_one] at h

theorem unitLocalMotion_outside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hd : ∀ x, b < flatDist x 0 → ψ x = 0)
    (q : ℝ) (u : Slice) (x : Torus) (hx : b < flatDist x 0) :
    unitLocalMotion hr χ ψ q u x = 0 := by
  rw [unitLocalMotion,Pi.add_apply,unitLocal_outside hr h₀ hb hd u x hx,Pi.smul_apply,
    unitCurlAdjRate_eq_adj,(AdjKernel.rate hr).outside h₀ hb (cutoffCross_outside hc u) x hx,
    smul_zero,add_zero]

private theorem unitLocalMotion_mass (hD : 0 < D) (hr : 0 < r)
    (h₀ : r/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ) (hψ : SmoothScalar ψ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hd : ∀ x, b < flatDist x 0 → ψ x = 0)
    (hu : SmoothSlice u) (hA : ∀ x, |ψ x| ≤ A) (hG : ∀ x, ‖gradientX χ x‖ ≤ G)
    (hH : ∀ x, ‖gradientX ψ x‖ ≤ H) (q : ℝ) :
    physicalL1 D (unitLocalMotion hr χ ψ q u) ≤
      (A + 1/2*(r/16+b)*(H + |q| * densityRateMass * G)) * localBoxMass D b u := by
  have hi := unitLocal_smooth hr h₀ hb hψ hd hu
  have hj := unitCurlAdjRate_smooth hr h₀ hb (cutoffCross_smooth hχ hu) (cutoffCross_outside hc u)
  have he := (AdjKernel.rate hr).cross_mass hD hr h₀ hb hχ hc hu hG
  rw [mass_densityRate] at he
  refine (physicalL1_add hD hi (hj.smul q)).trans ?_
  rw [physicalL1_smul_eq,unitCurlAdjRate_eq_adj]
  exact (add_le_add (physicalL1_unitLocal hD hr h₀ hb hψ hd hu hA hH)
    (mul_le_mul_of_nonneg_left he (abs_nonneg q))).trans_eq (by ring)

theorem unitLocalMotion_ball (hD : 0 < D) (hr : 0 < r) (hb : r < 1/2)
    (hχ : SmoothScalar χ) (hψ : SmoothScalar ψ)
    (hc : ∀ x, r < flatDist x 0 → χ x = 0) (hd : ∀ x, r < flatDist x 0 → ψ x = 0)
    (hu : SmoothSlice u) (hA : ∀ x, |ψ x| ≤ A) (hG : ∀ x, ‖gradientX χ x‖ ≤ G)
    (hH : ∀ x, ‖gradientX ψ x‖ ≤ H) (q : ℝ) :
    physicalL1 D (unitLocalMotion hr χ ψ q u) ≤
      (A + 17/32*r*(H + |q| * densityRateMass * G)) * localBoxMass D r u := by
  refine (unitLocalMotion_mass hD hr (div_le_self hr.le (by norm_num)) hb
    hχ hψ hc hd hu hA hG hH q).trans_eq ?_
  ring

end CriticalNS.Fourier

end Shard_DampedMotionMass

section Shard_DampedMoving

/-!
# Moving Window of Localization

Here R is the radius on the unit torus, σ is a uniform support upper bound across the whole window, and ψ represents the time derivative of χ.
The temporal product rule requires only pointwise identities for ψ and its first spatial derivative.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open CriticalNS.Damped Bogovskii Chart MeasureTheory Set Filter Metric
open scoped Topology NNReal

structure MovingCut (a b σ : ℝ) (R R' : ℝ → ℝ) (χ ψ : ℝ → Torus → ℝ) : Prop where
  small : σ < 1/2
  pos : ∀ s, 0 < R s
  lip : ∃ K : ℝ≥0, LipschitzOnWith K R (Icc a b)
  radius : ∀ s ∈ Icc a b, R s / 16 ≤ σ
  smooth : ∀ s ∈ Icc a b, SmoothScalar (χ s)
  support : ∀ s ∈ Icc a b, ∀ x, σ < flatDist x 0 → χ s x = 0
  control : ∀ l : List Axis, TimeControl (Icc a b) (fun s => partials l (χ s))
  derivative : ∀ᵐ t ∂volume.restrict (Icc a b),
    HasDerivAt R (R' t) t ∧ SmoothScalar (ψ t) ∧
    (∀ x, HasDerivAt (fun s => χ s x) (ψ t x) t) ∧
    ∀ j x, HasDerivAt (fun s => partialX j (χ s) x) (partialX j (ψ t) x) t

variable {a b σ : ℝ} {R R' : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ} {V H : Velocity}

namespace MovingCut

@[expose] def localInput (h : MovingCut a b σ R R' χ ψ) (V : Velocity) (t : ℝ) : Slice :=
  unitLocal (h.pos t) (χ t) (V t)

@[expose] def motion (h : MovingCut a b σ R R' χ ψ) (V : Velocity) (t : ℝ) : Slice :=
  unitLocalMotion (h.pos t) (χ t) (ψ t) (R' t / R t) (V t)

@[expose] def slope (h : MovingCut a b σ R R' χ ψ) (V H : Velocity) (t : ℝ) : Slice :=
  h.localInput H t + h.motion V t

theorem smooth_input (h : MovingCut a b σ R R' χ ψ) {t : ℝ}
    (ht : t ∈ Icc a b) (hv : SmoothSlice (V t)) : SmoothSlice (h.localInput V t) :=
  unitLocal_smooth (h.pos t) (h.radius t ht) h.small (h.smooth t ht) (h.support t ht) hv

private theorem input_outside (h : MovingCut a b σ R R' χ ψ) {t : ℝ}
    (ht : t ∈ Icc a b) (V : Velocity) (x : Torus) (hx : σ < flatDist x 0) :
    h.localInput V t x = 0 :=
  unitLocal_outside (h.pos t) (h.radius t ht) h.small (h.support t ht) (V t) x hx

theorem input_control (h : MovingCut a b σ R R' χ ψ)
    (hv : TimeControl (Icc a b) V) (hs : ∀ s ∈ Icc a b, SmoothSlice (V s)) :
    TimeControl (Icc a b) (h.localInput V) := by
  obtain ⟨_,hr⟩ := h.lip
  exact unitLocal_time_control h.pos hr h.radius h.small hv hs (h.control [])
    (fun j => h.control [j]) h.smooth h.support

theorem interior_ae (a b : ℝ) : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioo

theorem smooth_motion (h : MovingCut a b σ R R' χ ψ)
    (hs : ∀ s ∈ Icc a b, SmoothSlice (V s)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (h.motion V t) := by
  filter_upwards [h.derivative,interior_ae a b] with t hd ht
  have ht' := Ioo_subset_Icc_self ht
  have hm (y) (hy : σ < flatDist y 0) : ψ t y = 0 := by
    have hz : (fun s => χ s y) =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s h'
      exact h.support s h' y hy
    exact (hd.2.2.1 y).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hz)
  exact unitLocalMotion_smooth (h.pos t) (h.radius t ht') h.small (h.smooth t ht') hd.2.1
    (h.support t ht') hm (hs t ht') _

theorem smooth_slope (h : MovingCut a b σ R R' χ ψ)
    (hs : ∀ s ∈ Icc a b, SmoothSlice (V s))
    (hh : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (h.slope V H t) := by
  filter_upwards [h.smooth_motion hs,hh,ae_restrict_mem measurableSet_Icc] with t hm hH ht
  exact (h.smooth_input ht hH).add hm

theorem hasDeriv (h : MovingCut a b σ R R' χ ψ)
    (hv : TimeControl (Icc a b) V) (hs : ∀ s ∈ Icc a b, SmoothSlice (V s))
    (hh : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => V s x) (H t x) t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x,
      HasDerivAt (fun s => h.localInput V s x) (h.slope V H t x) t := by
  obtain ⟨_,hr⟩ := h.lip
  filter_upwards [h.derivative,interior_ae a b,hh,hd] with t ht hm hH hV
  exact unitLocal_time_deriv hm h.pos hr h.radius h.small hv hs (fun j => h.control [j])
    h.smooth h.support hH ht.2.1 ht.1 hV ht.2.2.1 ht.2.2.2

end MovingCut
end CriticalNS.Fourier

end Shard_DampedMoving

section Shard_RadialPath

/-! Transport an arbitrary smooth unit-ball profile onto a time-rescaled small ball. Retain difference quotients of all orders first,
obtaining derivatives of all ordered partial derivatives simultaneously at every instant where the radius is differentiable. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Radial

open MeasureTheory Set Filter Metric
open scoped Real Topology ContDiff


open Chart Bogovskii Damped CriticalNS.Fourier
open scoped NNReal
variable {f : Vec → ℝ} {r a b σ d t : ℝ} {R : ℝ → ℝ} {K : ℝ≥0}

@[expose] def placed (f : Vec → ℝ) (r : ℝ) := period (resize f r)

theorem resize_tsupport (hs : tsupport f ⊆ closedBall 0 1) (hr : 0 < r) :
    tsupport (resize f r) ⊆ closedBall 0 r := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  have he := hs (subset_tsupport f (show f (r⁻¹ • x) ≠ 0 from hx))
  rw [mem_closedBall,dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    inv_mul_eq_div, div_le_one hr] at he
  rwa [mem_closedBall,dist_zero_right]

private theorem placed_smooth (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 1)
    (hr : 0 < r) (hr' : r < 1/2) : SmoothScalar (placed f r) :=
  contDiff_local_period hr' (resize_tsupport hs hr) (smooth_resize hf r)

private theorem placed_partials (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 1)
    (hr : 0 < r) (hr' : r < 1/2) (l : List Axis) (x : Torus) :
    partials l (placed f r) x = dirs (l.map Hill.axis) (resize f r) (rep x) := by
  have h := resize_tsupport hs hr
  rw [placed, partials_period hr' h (smooth_resize hf r),
    period_eq_rep hr' ((tsupport_dirs _ _).trans h)]

theorem placed_outside (hs : tsupport f ⊆ closedBall 0 1)
    (hr : 0 < r) (hr' : r < 1/2) {x : Torus} (hx : r < flatDist x 0) : placed f r x = 0 := by
  have h := resize_tsupport hs hr
  rw [placed, period_eq_rep hr' h]
  exact image_eq_zero_of_notMem_tsupport fun hh =>
    hx.not_ge (by simpa [mem_closedBall,rep_norm] using h hh)

private theorem placed_hasDerivAt (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 1)
    (hr : ∀ s, 0 < R s) (hr' : ∀ s, R s < 1/2)
    (ht : HasDerivAt R d t) (l : List Axis) (x : Torus) :
    HasDerivAt (fun s => partials l (placed f (R s)) x)
      (d / R t * partials l (placed (motion f) (R t)) x) t := by
  simp only [placed_partials hf hs (hr _) (hr' _),
    placed_partials (smooth_motion hf) ((tsupport_motion f).trans hs) (hr t) (hr' t)]
  exact dirs_resize_hasDerivAt hf (hr t) ht _ _

private theorem placed_control (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 1)
    (hr : ∀ s, 0 < R s) (hr' : ∀ s, R s < 1/2) (h : LipschitzOnWith K R (Icc a b))
    (l : List Axis) : TimeControl (Icc a b) (fun s => partials l (placed f (R s))) := by
  obtain ⟨C,hC⟩ := radius_log_lipschitz hr h
  let F (s : ℝ) := resize f (Real.exp s)
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := by
    change ContDiff ℝ ∞ (fun p : ℝ × Vec => f ((Real.exp p.1)⁻¹ • p.2))
    exact hf.comp (((Real.contDiff_exp.comp contDiff_fst).inv
      (fun p => (Real.exp_pos _).ne')).smul contDiff_snd)
  have he (s) : F (Real.log (R s)) = resize f (R s) := by
    unfold F
    rw [Real.exp_log (hr s)]
  have hc := TimeControl.of_path (r := 1/2) (smooth_path_dirs hF (l.map Hill.axis)) hC
  have hh : ∀ s ∈ Icc a b,
      tsupport (dirs (l.map Hill.axis) (F (Real.log (R s)))) ⊆ closedBall 0 (1/2) := by
    intro s _
    rw [he]
    exact (tsupport_dirs _ _).trans ((resize_tsupport hs (hr s)).trans
      (closedBall_subset_closedBall (hr' s).le))
  refine ((hc hh).comp rep).congr fun s _ x => ?_
  rw [he,placed_partials hf hs (hr s) (hr' s)]


variable {G : ℝ → ℝ} {C : ℝ≥0}

@[expose] def gated (f : Vec → ℝ) (R G : ℝ → ℝ) (t : ℝ) (x : Torus) :=
  G t * placed f (R t) x

@[expose] def gatedSlope (f : Vec → ℝ) (R G : ℝ → ℝ) (t : ℝ) :=
  (fun x => deriv G t * placed f (R t) x) +
  (fun x => (G t * (deriv R t / R t)) * placed (motion f) (R t) x)

theorem gatedSlope_smooth (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 1)
    (hr : 0 < R t) (hr' : R t < 1/2) (G : ℝ → ℝ) : SmoothScalar (gatedSlope f R G t) :=
  ContDiff.add (ContDiff.mul contDiff_const (placed_smooth hf hs hr hr'))
    (ContDiff.mul contDiff_const
      (placed_smooth (smooth_motion hf) ((tsupport_motion f).trans hs) hr hr'))

theorem gatedSlope_partials (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 1)
    (hr : 0 < R t) (hr' : R t < 1/2) (G : ℝ → ℝ) (l : List Axis) (x : Torus) :
    partials l (gatedSlope f R G t) x =
      deriv G t * partials l (placed f (R t)) x +
      (G t * (deriv R t / R t)) * partials l (placed (motion f) (R t)) x := by
  have h₁ := placed_smooth hf hs hr hr'
  have h₂ := placed_smooth (smooth_motion hf) ((tsupport_motion f).trans hs) hr hr'
  unfold gatedSlope
  have hu : SmoothScalar (fun x => deriv G t * placed f (R t) x) :=
    ContDiff.mul contDiff_const h₁
  have hv : SmoothScalar (fun x => (G t * (deriv R t / R t)) * placed (motion f) (R t) x) :=
    ContDiff.mul contDiff_const h₂
  rw [partials_add hu hv,
    partials_const_mul h₁,partials_const_mul h₂]
  rfl

private theorem gated_hasDerivAt (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 1)
    (hr : ∀ s, 0 < R s) (hr' : ∀ s, R s < 1/2)
    (hR : DifferentiableAt ℝ R t) (hG : DifferentiableAt ℝ G t)
    (l : List Axis) (x : Torus) :
    HasDerivAt (fun s => partials l (gated f R G s) x)
      (partials l (gatedSlope f R G t) x) t := by
  unfold gated
  simp only [partials_const_mul (placed_smooth hf hs (hr _) (hr' _))]
  refine (hG.hasDerivAt.mul (placed_hasDerivAt hf hs hr hr' hR.hasDerivAt l x)).congr_deriv ?_
  rw [gatedSlope_partials hf hs (hr t) (hr' t)]
  ring

private theorem gated_moving (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 1)
    (hr : ∀ s, 0 < R s) (hr' : ∀ s, R s ≤ σ) (hσ : σ < 1/2)
    (hg : ∀ s, |G s| ≤ 1) (hR : LipschitzWith K R) (hG : LipschitzWith C G) (a b : ℝ) :
    MovingCut a b σ R (deriv R) (gated f R G) (gatedSlope f R G) := by
  have hlt (s) := (hr' s).trans_lt hσ
  refine ⟨hσ,hr,⟨_,hR.lipschitzOnWith⟩,fun s _ => by linarith [hr' s,hr s],
    fun s _ => ContDiff.mul contDiff_const (placed_smooth hf hs (hr s) (hlt s)), ?_,?_,?_⟩
  · intro s _ x hx
    exact mul_eq_zero_of_right _ (placed_outside hs (hr s) (hlt s) ((hr' s).trans_lt hx))
  · intro l
    have hw : TimeControl (Icc a b) (fun s (_ : Torus) => G s) := by
      refine TimeControl.of_bounds (A := 1) (C := (C:ℝ)) ?_ ?_
      · exact fun t _ _ => (Real.norm_eq_abs _).trans_le (hg t)
      exact fun s _ t _ _ => (dist_eq_norm_sub _ _).symm.trans_le (hG.dist_le_mul s t)
    have hu := placed_control hf hs hr hlt (hR.lipschitzOnWith (s := Icc a b)) l
    refine (hw.mul hu).congr fun s _ x => ?_
    unfold gated
    rw [partials_const_mul (placed_smooth hf hs (hr s) (hlt s))]
  · filter_upwards [ae_restrict_of_ae hR.ae_differentiableAt_real,
      ae_restrict_of_ae hG.ae_differentiableAt_real] with t h₁ h₂
    exact ⟨h₁.hasDerivAt, gatedSlope_smooth hf hs (hr t) (hlt t) G,
      gated_hasDerivAt hf hs hr hlt h₁ h₂ [], fun j => gated_hasDerivAt hf hs hr hlt h₁ h₂ [j]⟩


end CriticalNS.Radial

end Shard_RadialPath

section Shard_LayerPath

/-! Radii are expressed in physical length R, and torus coordinates use R/D. For transition layers i to j, the two coefficients
are β + iζ and (j − i)ζ, respectively. Positive profile radii are retained on quiet intervals. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Radial

open MeasureTheory Set Filter Metric
open scoped Real Topology ContDiff


open Bogovskii Chart CriticalNS.Fourier
open scoped NNReal
variable {D R i j a b : ℝ}

@[expose] def layerProfile (n : ℕ) (i j : ℝ) := shell (beta n + i*zeta n) ((j-i)*zeta n)

theorem layerProfile_data (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    0 < (j-i)*zeta n ∧ (j-i)*zeta n ≤ beta n + i*zeta n ∧
    beta n + i*zeta n + (j-i)*zeta n < 3/4 := by
  have h := layer_width n zero_lt_one hi hij hj
  have h' := (layer_range n zero_lt_one (hi.trans hij.le) hj).2
  simp only [layer,mul_one] at h h'
  exact ⟨h.1,h.2,by linarith⟩

theorem layerProfile_smooth (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    ContDiff ℝ ∞ (layerProfile n i j) := by
  obtain ⟨h₁,h₂,_⟩ := layerProfile_data n hi hij hj
  exact shell_smooth (h₁.trans_le h₂) h₁

theorem layerProfile_support (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    tsupport (layerProfile n i j) ⊆ closedBall 0 1 := by
  obtain ⟨h₁,_,h₂⟩ := layerProfile_data n hi hij hj
  exact (shell_support h₁).trans (closedBall_subset_closedBall (by linarith))

theorem placed_layerProfile (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) :
    placed (layerProfile n i j) (R/D) = layerCut n D R i j := by
  have hd : 0 < D := by linarith
  have hr := div_pos hR hd
  have hs := resize_tsupport (layerProfile_support n hi hij hj) hr
  ext x
  rw [placed,period_eq_rep (by rw [div_lt_iff₀ hd]; linarith : R/D < 1/2) hs,
    resize,layerProfile,shell,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (R/D)⁻¹),
    rep_norm,layerCut,cutoff,layer]
  congr 1
  field_simp

@[expose] def relativeRadius (D : ℝ) (r : ℝ → ℝ) (s : ℝ) := r s / D

private theorem relativeRadius_lip {r : ℝ → ℝ} {K : ℝ≥0} (hr : LipschitzWith K r) (hD : 0 < D) :
    LipschitzWith ⟨K / D, by positivity⟩ (relativeRadius D r) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq,relativeRadius,relativeRadius,← sub_div,abs_div,abs_of_pos hD]
  change _ ≤ (K : ℝ) / D * _
  rw [div_mul_eq_mul_div,← Real.dist_eq]
  exact div_le_div_of_nonneg_right (hr.dist_le_mul s t) hD.le

theorem relativeRadius_rate {r : ℝ → ℝ} {t : ℝ} (hr : DifferentiableAt ℝ r t) (hD : 0 < D) :
    deriv (relativeRadius D r) t / relativeRadius D r t = deriv r t / r t := by
  rw [show deriv (relativeRadius D r) t = deriv r t / D from
    (hr.hasDerivAt.div_const D).deriv, relativeRadius,div_div_div_cancel_right₀ hD.ne']

@[expose] def layerMotion (n : ℕ) (D i j : ℝ) (r G : ℝ → ℝ) :=
  gatedSlope (layerProfile n i j) (relativeRadius D r) G

@[expose] def layerGate (n : ℕ) (D i j : ℝ) (r G : ℝ → ℝ) (s : ℝ) (x : Torus) :=
  G s * layerCut n D (r s) i j x

theorem layer_moving {r G : ℝ → ℝ} {K H : ℝ≥0} (n : ℕ)
    (hr : ∀ s, 0 < r s) (hd : ∀ s, r s ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hg : ∀ s, |G s| ≤ 1) (hR : LipschitzWith K r) (hG : LipschitzWith H G) (a b : ℝ) :
    MovingCut a b (1/40) (relativeRadius D r) (deriv (relativeRadius D r))
      (layerGate n D i j r G) (layerMotion n D i j r G) := by
  have hD : 0 < D := by linarith [hr 0,hd 0]
  have he : layerGate n D i j r G =
      gated (layerProfile n i j) (relativeRadius D r) G := by
    funext s x
    rw [layerGate,gated,relativeRadius,placed_layerProfile n (hr s) (hd s) hi hij hj]
  rw [he]
  exact gated_moving (layerProfile_smooth n hi hij hj) (layerProfile_support n hi hij hj)
    (fun s => div_pos (hr s) hD)
    (fun s => (div_le_iff₀ hD).mpr (by linarith [hd s])) (by norm_num) hg
    (relativeRadius_lip hR hD) hG a b


end CriticalNS.Radial

end Shard_LayerPath

section Shard_LayerMotion

/-! Ordered partial derivative bounds for the time-dependent cutoff. The temporal variation of a kth-order partial splits into switching and radial motion,
the latter using precisely the static estimate of order k + 1. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Radial

open MeasureTheory Set Filter Metric
open scoped Real Topology ContDiff


open Chart Bogovskii CriticalNS.Fourier
variable {D r i j : ℝ} {R G : ℝ → ℝ} {t : ℝ}

@[expose] def layerMotionCost (n : ℕ) (i j : ℝ) (k : ℕ) :=
  layerRatio n j * layerCutCost n i j (k+1) + k * layerCutCost n i j k

theorem layerMotionCost_nonneg (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (k : ℕ) :
    0 ≤ layerMotionCost n i j k :=
  add_nonneg (mul_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans
    (layerRatio_mem n (hi.trans hij.le) hj).1) (layerCutCost_nonneg n hij _))
    (mul_nonneg (Nat.cast_nonneg _) (layerCutCost_nonneg n hij _))

private theorem layerProfile_motion_bound (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (l : List Axis) (x : Vec) :
    ‖dirs (l.map Hill.axis) (motion (layerProfile n i j)) x‖ ≤ layerMotionCost n i j l.length := by
  have hm : ∀ v ∈ l.map Hill.axis, ‖v‖ ≤ 1 := by
    intro v hv
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv
    exact (Hill.axis_norm k).le
  obtain ⟨h₁,h₂,_⟩ := layerProfile_data n hi hij hj
  refine (motion_shell_bound h₁ h₂ hm x).trans_eq ?_
  rw [List.length_map,show beta n + i*zeta n + (j-i)*zeta n = layerRatio n j from
    by unfold layerRatio;ring]
  simp only [layerMotionCost,layerCutCost,layerFactor,inv_pow,div_eq_mul_inv]

private theorem placed_layerMotion (n : ℕ) (hr : 0 < r) (hr' : r < 1/2)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (l : List Axis) (x : Torus) :
    |partials l (placed (motion (layerProfile n i j)) r) x| ≤
      layerMotionCost n i j l.length / r^l.length := by
  have hf := layerProfile_smooth n hi hij hj
  have hs := (tsupport_motion _).trans (layerProfile_support n hi hij hj)
  rw [placed_partials (smooth_motion hf) hs hr hr',dirs_resize (smooth_motion hf),
    List.length_map, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity : 0 < r⁻¹^l.length),
    resize, ← Real.norm_eq_abs, inv_pow, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (layerProfile_motion_bound n hi hij hj l _) (by positivity)

private theorem layerCut_all (n : ℕ) (hr : 0 < r) (hd : r ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (l : List Axis) (x : Torus) :
    |partials l (layerCut n D r i j) x| ≤ layerCutCost n i j l.length / (r/D)^l.length := by
  refine (layerCut_partials n hr hd hi hij hj l x).trans_eq ?_
  have hD : 0 < D := by linarith
  have hw := mul_pos (sub_pos.mpr hij) (zeta_pos n)
  rw [layerCutCost,layerFactor,div_pow,mul_pow,inv_pow,div_pow]
  field_simp

private theorem layerMotion_partials (n : ℕ) (hr : 0 < R t) (hd : R t ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (hR : DifferentiableAt ℝ R t)
    (G : ℝ → ℝ) (l : List Axis) (x : Torus) :
    |partials l (layerMotion n D i j R G t) x| ≤
      (|deriv G t| * layerCutCost n i j l.length +
       |G t| * (|deriv R t| / R t) * layerMotionCost n i j l.length) / (R t / D)^l.length := by
  have hD : 0 < D := by linarith
  have hp : 0 < relativeRadius D R t := div_pos hr hD
  have hp' : relativeRadius D R t < 1/2 := (div_lt_iff₀ hD).mpr (by linarith)
  have hf := layerProfile_smooth n hi hij hj
  have hs := layerProfile_support n hi hij hj
  rw [layerMotion, gatedSlope_partials hf hs hp hp', relativeRadius_rate hR hD, relativeRadius,
    placed_layerProfile n hr hd hi hij hj]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_div,abs_of_pos hr, add_div, mul_div_assoc,
    mul_div_assoc (|G t| * _)]
  exact add_le_add (mul_le_mul_of_nonneg_left (layerCut_all n hr hd hi hij hj l x) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (placed_layerMotion n hp hp' hi hij hj l x) (by positivity))


end CriticalNS.Radial

end Shard_LayerMotion

section Shard_MovingStep

/-! Connect realized parameters to the time-dependent local operator. The time switch spans endpoints 2η and 5η,
and the spatial cutoff uses layers 13 through 17. The full-measure set is independent of spatial order. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Set Filter
open scoped Topology NNReal


open Radial CriticalNS.Fourier MeasureTheory
variable {E : ℝ → ℝ} {b a c q t : ℝ} {K : ℝ≥0}

@[expose] def movingGate (n : ℕ) (E : ℝ → ℝ) (c b a q : ℝ) :=
  layerGate n (b/a) 13 17 (extendedRadius E c b a q) (gateTime E b a q)

@[expose] def movingSlope (n : ℕ) (E : ℝ → ℝ) (c b a q : ℝ) :=
  layerMotion n (b/a) 13 17 (extendedRadius E c b a q) (gateTime E b a q)

theorem gateTime_abs (E : ℝ → ℝ) (b a q t : ℝ) : |gateTime E b a q t| ≤ 1 := by
  have hh := switch_mem (energyTime E b a) q t
  rw [gateTime,abs_of_nonneg hh.1]
  exact hh.2

theorem moving_cut (n : ℕ) (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) (u v : ℝ) :
    let r := relativeRadius (b/a) (extendedRadius E c b a q)
    MovingCut u v (1/40) r (deriv r) (movingGate n E c b a q) (movingSlope n E c b a q) := by
  obtain ⟨K,hK⟩ := hE.lipschitz
  obtain ⟨H,hH⟩ := gateTime_lipschitz hE.nonneg hK hb ha hq
  exact layer_moving n
    (fun t => let h := extendedRadius_floor hc hb ha hq E t; h.1.trans_le h.2)
    (fun t => let h := extendedRadius_upper hE hc hsmall hb ha hδ t; h.1.trans h.2.le)
    (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 17) (by norm_num)
    (gateTime_abs E b a q) (extendedRadius_lipschitz hK hc hb ha hq) hH u v

theorem moving_cut_step (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (N n : ℕ) (u v : ℝ) :
    let b := pace.B N n
    let a := pace.δ (1+supEnergy E) γ₁ N n
    let q := η b γ₁
    let r := relativeRadius (b/a) (extendedRadius E c b a q)
    MovingCut u v (1/40) r (deriv r) (movingGate n E c b a q) (movingSlope n E c b a q) := by
  refine moving_cut n hE hc hsmall (pace.B_pos N n) (pace.δ_pos (start_pos hE) _ _ _)
    (η_pos (pace.B_pos _ _) _) ?_ u v
  rw [η,← pace.δ_succ]
  exact pace.δ_le_start (start_pos hE) γ₁_pos.le N (n+1)

theorem moving_off (n : ℕ) (hq : 0 < q) (ht : energyTime E b a t ≤ 2*q) (c : ℝ) :
    movingGate n E c b a q t = 0 ∧ movingSlope n E c b a q t = 0 := by
  obtain ⟨hg,hd⟩ := gateTime_off hq ht
  constructor <;> ext x <;> simp [movingGate,layerGate,movingSlope,layerMotion,gatedSlope,hg,hd]

private theorem moving_on (n : ℕ) (ha : 0 < a) (hq : 0 < q)
    (ht : 5*q ≤ energyTime E b a t) (c : ℝ) :
    movingGate n E c b a q t = layerCut n (b/a) (shellRadius E c b a t) 13 17 ∧
    deriv (gateTime E b a q) t = 0 := by
  have hg : gateTime E b a q t = 1 := switch_one hq ht
  constructor
  · ext x
    rw [movingGate,layerGate,hg,one_mul, extendedRadius_eq ha (by linarith : q ≤ energyTime E b a t)]
  · exact IsLocalMax.deriv_eq_zero (.of_forall fun s =>
      (switch_mem (energyTime E b a) q s).2.trans_eq hg.symm)


@[expose] def movingCost (n k : ℕ) :=
  5/3 * transition_bound.choose * layerCutCost n 13 17 k +
    (1/2) * layerMotionCost n 13 17 k

theorem movingCost_nonneg (n k : ℕ) : 0 ≤ movingCost n k := by
  have hc := transition_bound.choose_spec.1
  have h₁ := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17) k
  have h₂ := layerMotionCost_nonneg n (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num) k
  unfold movingCost
  positivity

theorem movingSlope_all (n : ℕ) (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) :
    let D := b/a
    let R := extendedRadius E c b a q
    let L := c^2 * b^(-(1/2:ℝ)) * K
    ∀ᵐ t, ∀ l : List Axis, ∀ x : Torus,
      |partials l (movingSlope n E c b a q t) x| ≤
        movingCost n l.length * (L / R t^2) / (R t/D)^l.length := by
  intro D R L
  filter_upwards [extendedRadius_rate hK hc hb ha hq] with t ht
  intro l x
  have hp := extendedRadius_floor hc hb ha hq E t
  have hr : 0 < R t := hp.1.trans_le hp.2
  have hd := extendedRadius_upper hE hc hsmall hb ha hδ t
  have hD : R t ≤ D/40 := hd.1.trans hd.2.le
  have hi : (0:ℝ) ≤ 13 := by norm_num
  have hij : (13:ℝ) < 17 := by norm_num
  have hj : (17:ℝ) ≤ 20 := by norm_num
  have hf := layerCutCost_nonneg n hij l.length
  have hm := layerMotionCost_nonneg n hi hij hj l.length
  have hx := layerMotion_partials n hr hD hi hij hj ht.2.1 (gateTime E b a q) l x
  refine hx.trans (div_le_div_of_nonneg_right ?_ (by unfold D; positivity))
  have hg : |gateTime E b a q t| * (|deriv R t| / R t) ≤ L / (2*R t^2) :=
    (mul_le_of_le_one_left (by positivity) (gateTime_abs E b a q t)).trans ht.2.2.2.1
  refine (add_le_add (mul_le_mul_of_nonneg_right ht.2.2.1 hf)
    (mul_le_mul_of_nonneg_right hg hm)).trans_eq ?_
  unfold movingCost R L
  ring


end CriticalNS.Scale

end Shard_MovingStep
