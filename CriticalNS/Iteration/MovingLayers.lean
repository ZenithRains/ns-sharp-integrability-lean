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

open MeasureTheory Set Filter CriticalNS.Fourier CriticalNS.Damped Metric
open scoped Real FourierTransform Topology NNReal RealInnerProductSpace

namespace CriticalNS.Scheme

open Chart Rotations Damped Pulse Scale Hill

/-!
## Local Grid

Obtain realized options and an equivariant time correction from cell averages of the local residual, exposing only the selected option, initial position, two error norms, and bandwise correction estimates.
-/

section

variable [CriticalNS.Scale.Exponents]
open scoped ContDiff

open Radial ChoiceSpace
open scoped ENNReal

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

theorem LocalSource.grid (h : LocalSource n E c b a D r F)
    (hr : 0 ≤ r) (hb : 1 ≤ b) (ha : 0 < a) (hD : 0 < D) (h₀ : 0 < d₀)
    (hℓ : b ^ (-γ₂) ≤ wavelength D j) (hP : 0 ≤ P) (hS : 0 ≤ S)
    (hlaw : ∀ i : ℤ, CellLaw n k D amplitudeFactor d₀ (shellRadius E c b a (midpoint b i))
      (cellMean (h.integrable hr i)) P S)
    (hT : 0 ≤ T) (hE : ∀ t, E t ≠ 0 → |t| ≤ T - 1)
    (hu : 0 ≤ U) (hg : ∀ s, g s ≤ 10)
    (hl : ∀ (i : ℤ) l, LipschitzWith (U / (τ b) ^ 2).toNNReal
      (cellAmp 2 (gridBand d₀ k) (τ b) (η b γ₁) (energyAt E b a) g i l))
    (hp : 0 < p) (hc : 2 * p ≤ κ) (hc' : κ < 1 / 4) (hρ : 0 < ρ)
    (ht : Icc (-gridEnd b (T / spacing b a)) (gridEnd b (T / spacing b a)) ⊆ Icc α β)
    (hv : TransportOn v α β) (hz : ∀ t ∈ Icc α β, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t ∈ Icc α β, D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b)
    (he : ∀ t ∈ Icc α β, Equivariant (v t)) :
    HasLocalGrid n k E g c b a D d₀ r P S hD j T U p hc' ρ α β v F := by
  let T' := T / spacing b a
  let I := timeCells T'
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨μ, hμ, A, hA⟩ := h.choose_law hr hb' ha hlaw I
  obtain ⟨hm, heF, hf, hd, hs⟩ := h.fdata hb' ha hE hr hP hS (A := A)
    (fun i => (hA i).2.2.2.2.1) (fun i => (hA i).2.2.2.2.2) (fun i => (hA i).2.2.2.1)
  have hM := add_nonneg hr hP
  obtain ⟨z, hz', hw, hf₀, hg₀, hZ, hc₀⟩ := grid_correction j hv hb hD h₀ hℓ (η_pos hb' γ₁)
    hp hc hc' hρ (div_nonneg hT (spacing_pos hb' ha).le) hz hΔ ht hu hg
    (fun i => hl i) μ (fun i => h.integrable hr i) (A := A) (fun i => (hA i).2.2.1) hM hm hf
  let G := fun i : ↥I => idealCell D hb' (hl i)
  let G₀ := fun i x => G i x - meanResidual (optionLaw (μ i)) (G i)
    (idealCell_continuous hb' (hl i) D)
  obtain ⟨h₀', hH, hv', hr'⟩ := grid_average (G₀ := G₀) (z := z) (G := fun i => G i (z i))
    hD hv hb hℓ hp (lt_of_lt_of_le (mul_pos zero_lt_two hp) hc) hc'
    hρ hu hM ht hz hΔ he hf heF hw hf₀ hg₀ hZ hc₀
  exact ⟨z, ⟨μ, hμ, fun i => (hA i).2.1, hz'⟩, fun i => (hA i).1 (z i) (hz' i),
    _, hm, heF, hf, hd, hs, _, _, _, h₀', hH, hv', hr'⟩

end

/-!
## Uniform Grid

A single initial threshold applies across all iteration steps. Deduce time-grid options and equivariant corrections directly from the prior velocity, Laplacian, and two residual norms, without assuming a regularity constant on compensating amplitudes.
-/

section

open scoped ContDiff ENNReal
variable {E : ℝ → ℝ} {u v H : Velocity} {F : ℝ → Residual}
    {d c T p κ ρ₀ C a b l : ℝ}

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

theorem prior_gap_rate (hb : 0 < b) (hl : 0 < l) (hC : 0 ≤ C)
    (hs : η b γ₁ ≤ 1 / 16) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : ∀ s t, |energyAt E b (b * l) s - energyAt E b (b * l) t| ≤ √(η b γ₁) * |s - t|)
    (hU : ∀ t x, ‖u t x‖ ≤ C * (b ^ 2 / l))
    (hv : v = rescaledVelocity b l u)
    (hu : ∀ t, SmoothSlice (v t)) (hd : ∀ t, divergenceX (v t) = 0)
    (hm : ∀ t, (∫ x, v t x ∂dx) = 0) (ht : ∀ s t, TimeLipschitzOn v s t)
    (hΔ : ∀ t, (1 / l) * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b)
    (hf : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal r)
    (hh : ∀ᵐ t, SmoothSlice (H t) ∧
      (∀ᵐ x ∂boxVolume (1 / l)⁻¹, HasDerivAt (fun s => v s x) (H t x) t) ∧
      StepEquation (1 / l) (√b)⁻¹ (v t) (H t) (F t)) (s t : ℝ) :
    |gapAt E u b (b * l) s - gapAt E u b (b * l) t| ≤ (1 / 4 + 4 * C) * |s - t| := by
  subst v
  have htop (t' : ℝ) (x : Torus) : ‖rescaledVelocity b l u t' x‖ ≤ C / τ b := by
    have hp := U_pos hb hl
    rw [rescaledVelocity, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le]
    calc
      (U b l)⁻¹ * ‖u (timeUnit b l * t') x‖ ≤ (U b l)⁻¹ * (C * (b ^ 2 / l)) := by
        have := hU (timeUnit b l * t') x; gcongr
      _ = C / τ b := by rw [← U_peak hb l]; field_simp
  exact gapAt_uniform hb hl hC hs hr' he
    (physicalEnergy_rate (one_div_pos.mpr hl) hb hu hd hm
      (div_nonneg hC (τ_pos hb).le) htop ht hΔ hr hf hh) s t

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
    pace.eventually_scaled_lip hK hd γ₁_pos.le (by linarith [γ₁_lt_one_seventh])] with N hall hs he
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

end

/-!
## Grid Energy Budget

Use the two signed pairings separately. The energy budget of the time correction uses only the two velocities, with worst exponent 9/100.
-/

section

variable {v y w : Slice} {l b ρ P Q K L ℓ M C F g : ℝ} {S : TensorField}

section
variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

theorem pairPrice_public (hb : 1 ≤ b) (hρ : 0 ≤ ρ) (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) (hK : 0 ≤ K) :
    2 * bandPairPrice b ρ P Q ≤ publicBandConstant ρ P Q K * b ^ (-stressDecay) := by
  have hc := curlPrice_nonneg hρ hP hQ; have hv := fineValue_nonneg; have hs := fineSlope_nonneg
  have h2 : √2 ≤ 4 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have he : 2 * (√2 * curlPrice ρ P Q + fineValue * P) ≤ publicBandConstant ρ P Q K := by
    unfold publicBandConstant
    linarith [mul_nonneg (by positivity : 0 ≤ 1 + √2) hK, mul_nonneg hs hP, mul_nonneg hv hP,
      mul_le_mul_of_nonneg_right h2 hc]
  have hpow : b ^ (-commutatorDecay) ≤ b ^ (-stressDecay) := by scale_rpow_le hb
  calc
    2 * bandPairPrice b ρ P Q
      = 2 * (√2 * curlPrice ρ P Q * b ^ (-commutatorDecay) + fineValue * P * b ^ (-stressDecay)) := by
        rw [bandPairPrice, fineMassPrice]
    _ ≤ 2 * (√2 * curlPrice ρ P Q * b ^ (-stressDecay) + fineValue * P * b ^ (-stressDecay)) := by gcongr
    _ = 2 * (√2 * curlPrice ρ P Q + fineValue * P) * b ^ (-stressDecay) := by ring
    _ ≤ publicBandConstant ρ P Q K * b ^ (-stressDecay) := by
        have := zero_lt_one.trans_le hb; gcongr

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
  unfold η; linarith

end

theorem restored_energy_slice (hb : 0 < b) (hl : 0 < l) (u : Slice) :
    (∫ x, ‖(Scale.U b l • u) x‖ ^ 2 ∂dx) / (b * l) = physicalEnergy l⁻¹ u := by
  rw [physicalEnergy, inv_inv, integral_boxVolume hl]
  simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (U_pos hb hl).le, mul_pow, integral_const_mul]
  have hu := U_pos hb hl
  rw [← U_energy hb hl]; field_simp

end

/-!
## Grid Energy Step

Single-step energy gap of the selected realized grid in restored units. The time correction inputs only the required velocity, pairings, and low-energy vanishing.
-/

section

variable {b l a D s Q T C F H R : ℝ} {v : Velocity} {u y : Slice} {K : Hill.Kernel}
    {k : ℕ} {d : Fin (k + 1) → ℝ} {E : ℝ → ℝ}

theorem gridSolenoidal_add (hu : SmoothSlice u) (hy : SmoothSlice y)
    (hu₀ : divergenceX u = 0) (hy₀ : divergenceX y = 0) : divergenceX (u + y) = 0 := by
  funext x
  have : divergenceX (u + y) x = divergenceX u x + divergenceX y x := by
    unfold divergenceX; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => congrFun (partialX_add (hu i) (hy i) i) x
  simp [this, hu₀, hy₀]

theorem gridEquivariant_add (hu : Equivariant u) (hy : Equivariant y) : Equivariant (u + y) :=
  fun g x => by simp only [Pi.add_apply, hu g x, hy g x, map_add]

variable [CriticalNS.Scale.Exponents]

theorem SupportedOptions.nominal {z : ↥(timeCells (T / spacing b a)) → OptionSpace (Fin (k + 1))}
    (hz : SupportedOptions (energyAt E b a) z)
    (hb : 0 < b) (ha : 0 < a) (hd : ∀ i, 0 < d i) (Q : ℝ)
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T - 1) (hη : η b γ₁ ≤ 1 / 16)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ (1 / 4) * |s - t|)
    (hg : gap (E (spacing b a * s)) a (energy v (spacing b a * s))) :
    (∑ i ∈ openOrbits b z (τ b * s), Pulse.nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b (η b γ₁) (energyAt E b a) (gapAt E v b a) z i (τ b * s))) =
      Energy.target (η b γ₁) (energyAt E b a s) (gapAt E v b a s) ^ 2 := by
  obtain ⟨μ, _, hblank, hz⟩ := hz
  exact openOrbits_nominal hb ha hd Q hT hη he hg rfl hblank hz

theorem SupportedOptions.gap_step
    {z : ↥(timeCells (T / spacing b (b * l))) → OptionSpace (Fin (k + 1))}
    {X : GridIndex (timeCells (T / spacing b (b * l))) → ℝ → Vec}
    (hz : SupportedOptions (energyAt E b (b * l)) z)
    (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D / b) (hK : K.rOut ≤ 1 / b ^ 4)
    (hd : ∀ i, b ^ (-γ₂) ≤ d i)
    (hs : 100 * (D * gridRadiusUpper Q) ≤ b ^ (2 - γ₂ / 3))
    (hgap : 4 * gridRadiusUpper Q ≤ b ^ (1 - separationExp - γ₂ / 3))
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T - 1) (hη : η b γ₁ ≤ 1 / 16)
    (he : ∀ s t, |energyAt E b (b * l) s - energyAt E b (b * l) t| ≤ (1 / 4) * |s - t|)
    (hg : ∀ r, gap (E r) (b * l) (energy v r))
    (hu : u = rescaledVelocity b l v (τ b * s))
    (hsu : SmoothSlice u) (heu : Equivariant u) (hdu : divergenceX u = 0)
    (hsy : SmoothSlice y) (hey : Equivariant y) (hdy : divergenceX y = 0)
    (hy₀ : energyAt E b (b * l) s ≤ 2 * η b γ₁ → y = 0)
    (hC : 2 * |energyPair l u y| + physicalEnergy l⁻¹ y ≤ C)
    (hsep : GridSeparated l b z X (τ b * s))
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hf : ∀ i ∈ openOrbits b z (τ b * s), ∀ x, flatDist x (scaledWrap l (X i (τ b * s))) ≤
      l * separation b / 2 → ‖(u + y) x‖ ≤ F * b ^ driftVelExp + H * b ^ smallCoreExp + R)
    (hbudget : C + 2 * (gridEnergyConstant Q D F H R * b ^ (-driftEnergyDecay)) ≤ η b γ₁ / 10) :
    let w := gridWave l Q d b (η b γ₁) (energyAt E b (b * l)) (gapAt E v b (b * l)) z K X (τ b * s)
    gap (E (spacing b (b * l) * s)) (b * l * η b γ₁)
      (∫ x, ‖(Scale.U b l • (u + y + w)) x‖ ^ 2 ∂dx) := by
  intro w
  have hb' := zero_lt_one.trans_le hb; have ha := mul_pos hb' hl
  have hd' : ∀ i, 0 < d i := fun i => (Real.rpow_pos_of_pos hb' _).trans_le (hd i)
  have hn := hz.nominal hb' ha hd' Q hT hη he (hg (spacing b (b * l) * s))
  have hp := η_pos hb' γ₁
  have ho : energy v (spacing b (b * l) * s) / (b * l) = physicalEnergy l⁻¹ u := by
    rw [hu, ← one_div l, rescaledVelocity_energy hb' hl, ← time_spacing hb' hl,
      ← mul_assoc, mul_comm (timeUnit b l) (τ b)]; rfl
  have hw : SmoothSlice w := gridWave_smooth hb' hl hd' fun i hi =>
    (mul_le_of_le_one_right (mul_pos hl (gridRadius_pos hb' hd' Q (mem_openOrbits.mp hi).1)).le
      (kernel_radius_le_one hb hK)).trans_lt
      ((gridRadius_small hb hl hl' γ₂_nonneg hd hs (mem_openOrbits.mp hi).1).trans_lt (by norm_num))
  have hf' := gridWave_energy_rate (e := energyAt E b (b * l)) (G := gapAt E v b (b * l))
    hb hl hl' hK γ₂_nonneg hd hs hgap hp (fun x => (gapAt_mem ha hg x).2.1) hsep
    (hsu.add hsy) (gridEquivariant_add heu hey) (gridSolenoidal_add hsu hsy hdu hdy)
    hF hH hR hf driftEnergyDecay_le_six_sub_γ₂
  dsimp only at hf'; rw [hn] at hf'
  refine gap_next ha hp hη (hg (spacing b (b * l) * s)) ?_ ?_
  · intro ht
    have hx : energyAt E b (b * l) s ≤ 2 * η b γ₁ := (div_le_iff₀ ha).mpr (by linarith)
    have hmin := mul_le_of_le_one_right ha.le (show η b γ₁ ≤ 1 by linarith)
    have hu0_en : physicalEnergy l⁻¹ u = 0 := ho.symm.trans (by rw [(hg _).1 (ht.trans (by linarith)), zero_div])
    have hu₀ : u = 0 := by
      rw [physicalEnergy, inv_inv, integral_boxVolume hl] at hu0_en
      have hi := (mul_eq_zero.mp hu0_en).resolve_left (by positivity)
      have hzero := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        ((hsu.continuous.norm.pow 2).integrable_of_hasCompactSupport (μ := dx) (.of_compactSpace _))).mp hi
      exact Measure.eq_of_ae_eq (hzero.mono fun x hx => norm_eq_zero.mp (sq_eq_zero_iff.mp hx))
        hsu.continuous continuous_const
    have hw₀ : w = 0 := gridWave_low hb' hd' hp (show energyAt E b (b * l) s ≤ 6 * η b γ₁ by linarith) hn
    simp [hw₀, hu₀, hy₀ hx]
  · intro _
    rw [sub_div, restored_energy_slice hb' hl, ho]
    let M := Energy.target (η b γ₁) (energyAt E b (b * l) s) (gapAt E v b (b * l) s) ^ 2
    have h₁ := energy_increment_bound (M := 0) hsu hsy l
    rw [sub_zero, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h₁
    have h₂ := energy_increment_bound (M := M) (hsu.add hsy) hw l
    rw [physicalEnergy, inv_inv] at hC
    rw [physicalEnergy, physicalEnergy, inv_inv]
    have hsplit : (∫ x, ‖(u + y + w) x‖ ^ 2 ∂boxVolume l) - (∫ x, ‖u x‖ ^ 2 ∂boxVolume l) - M =
        ((∫ x, ‖(u + y) x‖ ^ 2 ∂boxVolume l) - (∫ x, ‖u x‖ ^ 2 ∂boxVolume l)) +
        ((∫ x, ‖(u + y + w) x‖ ^ 2 ∂boxVolume l) - (∫ x, ‖(u + y) x‖ ^ 2 ∂boxVolume l) - M) := by ring
    change |((∫ x, ‖(u + y + w) x‖ ^ 2 ∂boxVolume l) - (∫ x, ‖u x‖ ^ 2 ∂boxVolume l)) - M| ≤ η b γ₁ / 10
    rw [hsplit]
    linarith [abs_add_le ((∫ x, ‖(u + y) x‖ ^ 2 ∂boxVolume l) - (∫ x, ‖u x‖ ^ 2 ∂boxVolume l))
      ((∫ x, ‖(u + y + w) x‖ ^ 2 ∂boxVolume l) - (∫ x, ‖(u + y) x‖ ^ 2 ∂boxVolume l) - M),
      abs_nonneg ((∫ x, ‖w x‖ ^ 2 ∂boxVolume l) - M)]

end

end CriticalNS.Scheme

/-!
## Time Differentiation Through the Adjoint Curl Operator

Keep the logarithmic radius rate R'/R separate from input derivatives. Mass and support of the derivative kernel can be used independently.
-/

section

namespace CriticalNS.Fourier

open Bogovskii Chart

variable {I : Set ℝ} {r b c t : ℝ} {R : ℝ → ℝ} {u : Slice} {V : Velocity}

@[expose] def unitCurlAdjRate (hr : 0 < r) (u : Slice) : Slice :=
  period (curlAdj (densityRate hr) (compactVectorLift u))

theorem compactVectorLift_control (h : TimeControl I V) :
    TimeControl I (fun s => compactVectorLift (V s)) := by
  obtain ⟨C, hC, hL⟩ := h
  refine ⟨C, fun s hs x => ?_, fun x => ?_⟩
  · simp only [compactVectorLift_apply]; split
    · exact hC s hs _
    · simp
  · simp only [compactVectorLift_apply]; split
    · exact hL _
    · exact (LipschitzWith.const _).lipschitzOnWith.weaken zero_le

private theorem unitCurlAdj_time_control (hR : ∀ s, 0 < R s)
    (hr : TimeControl I (fun s => density (hR s)))
    (h₀ : ∀ s ∈ I, R s / 16 ≤ b) (hb : b < 1 / 2)
    (hv : TimeControl I V) (hs : ∀ s ∈ I, SmoothSlice (V s))
    (hm : ∀ s ∈ I, ∀ x, b < flatDist x 0 → V s x = 0) :
    TimeControl I (fun s => unitCurlAdj (hR s) (V s)) := by
  have hG := compactVectorLift_control hv
  have he (i : Axis) := weighted_time_control hr (hG.coord i)
    (fun s _ => (density_smooth (hR s)).continuous)
    (fun s h => (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.comp
      (compactVectorLift_smooth hb (hs s h) (hm s h)).continuous)
    (fun s h => (density_tsupport (hR s)).subset.trans (closedBall_subset_closedBall ((h₀ s h).trans hb.le)))
    (fun s h => (tsupport_coord _ _).trans ((compactVectorLift_support (hm s h)).trans
      (closedBall_subset_closedBall hb.le)))
  have hca : TimeControl I (fun s => curlAdj (density (hR s)) (compactVectorLift (V s))) :=
    TimeControl.of_coords fun i => ((he (i + 1)).coord (i + 2)).sub ((he (i + 2)).coord (i + 1))
  exact (hca.comp rep).congr fun s h x => (unitCurlAdj_eq_rep (hR s) (h₀ s h) hb (hm s h) x).symm

private theorem unitCurlAdj_time_deriv (hI : I ∈ 𝓝 t) (hR : ∀ s, 0 < R s)
    (hr : TimeControl I (fun s => density (hR s)))
    (h₀ : ∀ s ∈ I, R s / 16 ≤ b) (hb : b < 1 / 2)
    (hv : TimeControl I V) (hs : ∀ s ∈ I, SmoothSlice (V s))
    (hm : ∀ s ∈ I, ∀ x, b < flatDist x 0 → V s x = 0)
    (hu : SmoothSlice u) (hmu : ∀ x, b < flatDist x 0 → u x = 0)
    (hR' : HasDerivAt R c t) (hV' : ∀ x, HasDerivAt (fun s => V s x) (u x) t) (x : Torus) :
    HasDerivAt (fun s => unitCurlAdj (hR s) (V s) x)
      ((c / R t) • unitCurlAdjRate (hR t) (V t) x + unitCurlAdj (hR t) u x) t := by
  have ht := mem_of_mem_nhds hI
  let ρ := (c / R t) • densityRate (hR t)
  have hρ : Continuous ρ := continuous_const.smul (densityRate_smooth _).continuous
  have hρ₀ : tsupport ρ ⊆ closedBall 0 (1 / 2) :=
    (tsupport_comp_subset (g := fun y : ℝ => (c / R t) • y) (smul_zero _) _).trans
      ((densityRate_tsupport (hR t)).trans (closedBall_subset_closedBall ((h₀ t ht).trans hb.le)))
  have hG := compactVectorLift_control hv
  have hV'' (y : Vec) : HasDerivAt (fun s => compactVectorLift (V s) y) (compactVectorLift u y) t := by
    simp only [compactVectorLift_apply]; split
    · exact hV' _
    · exact hasDerivAt_const _ _
  let e (i : Axis) := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
  have he (i j : Axis) := (e j).hasFDerivAt.comp_hasDerivAt t
    (weighted_time_deriv (f := fun y => compactVectorLift u y i) hI hr (hG.coord i)
      (fun s _ => (density_smooth (hR s)).continuous)
      (fun s h => (e i).continuous.comp (compactVectorLift_smooth hb (hs s h) (hm s h)).continuous)
      (fun s h => (density_tsupport (hR s)).subset.trans (closedBall_subset_closedBall ((h₀ s h).trans hb.le)))
      (fun s h => (tsupport_coord _ _).trans ((compactVectorLift_support (hm s h)).trans
        (closedBall_subset_closedBall hb.le)))
      hρ ((e i).continuous.comp (compactVectorLift_smooth hb hu hmu).continuous) hρ₀
      ((tsupport_coord _ i).trans ((compactVectorLift_support hmu).trans (closedBall_subset_closedBall hb.le)))
      (density_hasDerivAt hR hR') (fun y => (e i).hasFDerivAt.comp_hasDerivAt t (hV'' y)) (rep x))
  have hderiv : HasDerivAt (fun s => curlAdj (density (hR s)) (compactVectorLift (V s)) (rep x))
      (curlAdj ρ (compactVectorLift (V t)) (rep x) + curlAdj (density (hR t)) (compactVectorLift u) (rep x)) t :=
    hasDerivAt_vec fun i => ((he (i + 1) (i + 2)).fun_sub (he (i + 2) (i + 1))).congr_deriv
      (by rw [map_add, map_add, add_sub_add_comm, PiLp.add_apply]; rfl)
  have hsupp_rate : tsupport (curlAdj (densityRate (hR t)) (compactVectorLift (V t))) ⊆ closedBall 0 b :=
    (tsupport_curlAdj (densityRate_compact (hR t))
      ((isCompact_closedBall _ b).of_isClosed_subset (isClosed_tsupport _) (compactVectorLift_support (hm t ht)))).trans
      (segJoin_subset_convex (convex_closedBall _ _)
        ((densityRate_tsupport (hR t)).trans (closedBall_subset_closedBall (h₀ t ht)))
        (compactVectorLift_support (hm t ht)))
  have hsmul : curlAdj ρ (compactVectorLift (V t)) (rep x) =
      (c / R t) • curlAdj (densityRate (hR t)) (compactVectorLift (V t)) (rep x) := by
    ext i
    simp only [curlAdj_apply, weighted, slab, fiber, ρ, Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← smul_smul, integral_smul, smul_comm _ (c / R t), intervalIntegral.integral_smul,
      PiLp.smul_apply]
    ring
  rw [unitCurlAdjRate, period_eq_rep hb hsupp_rate, unitCurlAdj_eq_rep (hR t) (h₀ t ht) hb hmu, ← hsmul]
  exact hderiv.congr_of_eventuallyEq (by
    filter_upwards [hI] with s h; exact unitCurlAdj_eq_rep (hR s) (h₀ s h) hb (hm s h) x)

end CriticalNS.Fourier

end

namespace CriticalNS.Fourier

/-!
## Common Central Kernel for Moving Cutoff and Diffusion

The original density, radius-derivative kernel, and spatial-derivative kernels of all orders are supported in the ball of radius r/16.
Retaining the actual support radius b of the input gives a segment mass gain of (r/16 + b)/2.
-/

open Damped Chart Bogovskii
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

end AdjKernel

theorem unitCurlAdjRate_eq_adj (hr : 0 < r) (u : Slice) :
    unitCurlAdjRate hr u = unitAdj (densityRate hr) u := rfl

theorem AdjKernel.partial (h : AdjKernel r ρ) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (j : Axis) :
    partialSlice j (unitAdj ρ u) =
      unitAdj ρ (partialSlice j u) + unitAdj (dir (Hill.axis j) ρ) u := by
  have hp := compactVectorLift_smooth hb hu hs; have hq := compactVectorLift_support hs
  have hdir : dir (Hill.axis j) (compactVectorLift u) = compactVectorLift (partialSlice j u) := by
    ext x i
    have he := congrFun (dirs_coord hp [Hill.axis j] i) x
    rw [dirs_cons, dirs_nil, dirs_cons, dirs_nil] at he
    exact he.symm.trans (congrFun (dir_compactLift hb (hu i) (component_outside hs i) j) x)
  have he : dir (Hill.axis j) (curlAdj ρ (compactVectorLift u)) =
      curlAdj ρ (dir (Hill.axis j) (compactVectorLift u)) +
      curlAdj (dir (Hill.axis j) ρ) (compactVectorLift u) :=
    dirs_dir_curlAdj h.smooth hp h.support hq _ []
  have ht := h.lifted_support h₀ hs
  funext x
  rw [unitAdj, partialSlice_period hb ht (contDiff_curlAdj h.smooth hp h.support hq),
    period_eq_rep hb ((tsupport_dir _ _).trans ht), he, hdir,
    Pi.add_apply, Pi.add_apply, h.value h₀ hb (partialSlice_outside hs j), (h.deriv j).value h₀ hb hs]

theorem AdjKernel.add (h : AdjKernel r ρ) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hu : SmoothSlice u) (hv : SmoothSlice v)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (ht : ∀ x, b < flatDist x 0 → v x = 0) :
    unitAdj ρ (u + v) = unitAdj ρ u + unitAdj ρ v := by
  have hm x (hx : b < flatDist x 0) : (u + v) x = 0 := by rw [Pi.add_apply, hs x hx, ht x hx, add_zero]
  have hρs := h.support.trans (closedBall_subset_closedBall (h₀.trans hb.le))
  have he (i : Axis) (y : Vec) :
      weighted id ρ (fun z => compactVectorLift (u + v) z i) id y =
        weighted id ρ (fun z => compactVectorLift u z i) id y +
        weighted id ρ (fun z => compactVectorLift v z i) id y := by
    have hcu := ((contDiff_piLp 2).mp (compactVectorLift_smooth hb hu hs) i).continuous
    have hcv := ((contDiff_piLp 2).mp (compactVectorLift_smooth hb hv ht) i).continuous
    have hsu := (tsupport_coord _ i).trans ((compactVectorLift_support hs).trans (closedBall_subset_closedBall hb.le))
    have hsv := (tsupport_coord _ i).trans ((compactVectorLift_support ht).trans (closedBall_subset_closedBall hb.le))
    have hh : (fun z => compactVectorLift (u + v) z i) =
        (fun z => compactVectorLift u z i) + (fun z => compactVectorLift v z i) := by
      funext z; simp only [Pi.add_apply, compactVectorLift_apply]; split <;> simp
    rw [hh, weighted_time_eq h.smooth.continuous (hcu.add hcv) hρs ((tsupport_add _ _).trans (union_subset hsu hsv)),
      weighted_time_eq h.smooth.continuous hcu hρs hsu, weighted_time_eq h.smooth.continuous hcv hρs hsv,
      ← integral_add (timeFiber_integrable h.smooth.continuous hcu y) (timeFiber_integrable h.smooth.continuous hcv y)]
    exact integral_congr_ae (.of_forall fun p => by simp only [timeFiber, fiber, Pi.add_apply, mul_add, add_smul, smul_add])
  ext x i
  rw [h.value h₀ hb hm, Pi.add_apply, h.value h₀ hb hs, h.value h₀ hb ht]
  simp only [curlAdj_apply, he, PiLp.add_apply]; ring

end CriticalNS.Fourier

namespace CriticalNS.Damped

/-!
## Spatial Smoothness of Positive Radii Along Lipschitz Paths

First rewrite the positive radius in logarithmic coordinates as a smooth parameter on the whole real line. Applying a single finite Lipschitz bound
to this parameter and the compact ball avoids requiring second time derivatives of the radius.
-/

open Bogovskii
open scoped ContDiff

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
    (h : LipschitzOnWith K R (Icc a b)) (hs : ∀ t ∈ Icc a b, R t / 16 ≤ r) (l : List Vec) :
    TimeControl (Icc a b) (fun t => dirs l (density (hR t))) := by
  obtain ⟨C, hC⟩ := radius_log_lipschitz hR h
  let F (s : ℝ) := density (Real.exp_pos s)
  have hf : ContDiff ℝ ∞ (Function.uncurry F) := density_path_smooth Real.exp_pos Real.contDiff_exp
  have he (s) : F (Real.log (R s)) = density (hR s) := by unfold F; congr; exact Real.exp_log (hR s)
  refine (TimeControl.of_path (r := r) (smooth_path_dirs hf l) hC fun t ht => ?_).congr
    fun t _ x => by rw [he]
  rw [he]
  exact (tsupport_dirs _ _).trans ((density_tsupport _).subset.trans (closedBall_subset_closedBall (hs t ht)))

end CriticalNS.Damped

namespace CriticalNS.Fourier

open Damped Chart Bogovskii

/-!
## Diffusion Commutators of the Moving Local Operator

Differentiating the central kernel and spatial cutoff separately yields single and double commutators.
The same diffusion error admits two expansions, the second passing the outer derivative of the single commutator onto the test field.
-/

section

open scoped ContDiff

variable {D r b : ℝ} {ρ : Vec → ℝ} {u : Slice} {χ : Torus → ℝ}

private theorem AdjKernel.partial_cross (h : AdjKernel r ρ) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (j : Axis) :
    partialSlice j (unitAdj ρ (cutoffCross χ u)) =
      unitAdj ρ (cutoffCross χ (partialSlice j u)) +
      unitAdj ρ (cutoffCross (partialX j χ) u) +
      unitAdj (dir (Hill.axis j) ρ) (cutoffCross χ u) := by
  have hcc : partialSlice j (cutoffCross χ u) =
      cutoffCross χ (partialSlice j u) + cutoffCross (partialX j χ) u := by
    have hp (i k : Axis) : SmoothScalar (fun y => u y i * partialX k χ y) := ContDiff.mul (hu i) (hχ.partialX k)
    ext x i
    simp only [Pi.add_apply, PiLp.add_apply, partialSlice_apply, cutoffCross_apply,
      partialX_sub (hp _ _) (hp _ _), partialX_mul (hu _) (hχ.partialX _), partialX_comm hχ j]; abel
  rw [h.partial h₀ hb (cutoffCross_smooth hχ hu) (cutoffCross_outside hc u), hcc,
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

private theorem cutCommutator_eq (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (j : Axis) :
    partialSlice j (unitLocal hr χ u) =
      unitLocal hr χ (partialSlice j u) + cutCommutator hr χ j u := by
  have he : unitLocal hr χ u = (fun x => χ x • u x) + unitCurlAdj hr (cutoffCross χ u) := rfl
  have hf : SmoothSlice (fun x => χ x • u x) := fun i => ContDiff.mul hχ (hu i)
  have hmul : partialSlice j (fun x => χ x • u x) =
      (fun x => χ x • partialSlice j u x) + (fun x => partialX j χ x • u x) := by
    ext x i; simp only [Pi.add_apply, PiLp.add_apply, partialSlice_apply, PiLp.smul_apply, smul_eq_mul]
    exact (partialX_mul hχ (hu i) j x).trans (add_comm _ _)
  have hg y (h : b < flatDist y 0) := partialX_outside hc h j
  have hi := cutoffCross_outside hc u
  rw [he, partialSlice_add hf (unitCurlAdj_smooth hr h₀ hb (cutoffCross_smooth hχ hu) hi),
    hmul, show unitCurlAdj hr (cutoffCross χ u) = unitAdj (density hr) (cutoffCross χ u) from
      unitCurlAdj_eq_period hr h₀ hb hi,
    (AdjKernel.center hr).partial_cross h₀ hb hχ hc hu j,
    ← show unitCurlAdj hr (cutoffCross χ (partialSlice j u)) = unitAdj (density hr) _ from
      unitCurlAdj_eq_period hr h₀ hb (cutoffCross_outside hc _),
    ← show unitCurlAdj hr (cutoffCross (partialX j χ) u) = unitAdj (density hr) _ from
      unitCurlAdj_eq_period hr h₀ hb (cutoffCross_outside hg _)]
  funext x; simp only [unitLocal, cutCommutator, Pi.add_apply]; abel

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

end

/-!
## Time-Dependent Localization and Product Rule

Here χ may depend on both time and space, with χ' required to be the actual time derivative together with its first spatial derivative.
Since R is normalized on the unit torus, the radial term carries coefficient R'/R. Temporal cutoff factors may be absorbed directly into χ.
-/

section

variable {a b r σ t c : ℝ} {R : ℝ → ℝ} {K : ℝ≥0} {U : Velocity} {u : Slice}
  {χ : ℝ → Torus → ℝ} {ψ : Torus → ℝ}

@[expose] def unitLocalMotion (hr : 0 < r) (χ ψ : Torus → ℝ) (q : ℝ) (u : Slice) : Slice :=
  unitLocal hr ψ u + q • unitCurlAdjRate hr (cutoffCross χ u)

theorem unitLocalMotion_smooth (hr : 0 < r) (h₀ : r / 16 ≤ σ) (hσ : σ < 1 / 2)
    {φ : Torus → ℝ} (hφ : SmoothScalar φ) (hψ : SmoothScalar ψ)
    (hs : ∀ x, σ < flatDist x 0 → φ x = 0) (ht : ∀ x, σ < flatDist x 0 → ψ x = 0)
    (hu : SmoothSlice u) (q : ℝ) : SmoothSlice (unitLocalMotion hr φ ψ q u) :=
  (unitLocal_smooth hr h₀ hσ hψ ht hu).add
    (((AdjKernel.rate hr).output h₀ hσ (cutoffCross_smooth hφ hu) (cutoffCross_outside hs u)).smul q)

private theorem cutoffCross_time_control (hU : TimeControl (Icc a b) U)
    (hχ : ∀ j, TimeControl (Icc a b) (fun s => partialX j (χ s))) :
    TimeControl (Icc a b) (fun s => cutoffCross (χ s) (U s)) :=
  TimeControl.of_coords fun i => by
    simp only [cutoffCross_apply]; exact ((hU.coord (i + 1)).mul (hχ (i + 2))).sub ((hU.coord (i + 2)).mul (hχ (i + 1)))

theorem unitLocal_time_deriv (ht : t ∈ Ioo a b)
    (hR : ∀ s, 0 < R s) (hr : LipschitzOnWith K R (Icc a b))
    (h₀ : ∀ s ∈ Icc a b, R s / 16 ≤ σ) (hσ : σ < 1 / 2)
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
  have ht' := Ioo_subset_Icc_self ht; have hi := Icc_mem_nhds ht.1 ht.2
  have hm' (y) (hy : σ < flatDist y 0) : ψ y = 0 :=
    (hχ' y).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [hi] with s h; exact hm s h y hy))
  have hA := cutoffCross_smooth (hsm t ht') hu; have hB := cutoffCross_smooth hψ (hs t ht')
  have hsA := cutoffCross_outside (hm t ht') u; have hsB := cutoffCross_outside hm' (U t)
  have hcc' (y : Torus) : HasDerivAt (fun s => cutoffCross (χ s) (U s) y)
      ((cutoffCross (χ t) u + cutoffCross ψ (U t)) y) t := by
    have he (i : Axis) := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hU' y)
    refine hasDerivAt_vec fun i => ?_
    simp only [Pi.add_apply, PiLp.add_apply, cutoffCross_apply]
    exact (((he (i + 1)).fun_mul (hp' (i + 2) y)).fun_sub
      ((he (i + 2)).fun_mul (hp' (i + 1) y))).congr_deriv (add_sub_add_comm _ _ _ _)
  have hd := unitCurlAdj_time_deriv hi hR (density_derivatives_control hR hr h₀ []) h₀ hσ
    (cutoffCross_time_control hv hp) (fun s h => cutoffCross_smooth (hsm s h) (hs s h))
    (fun s h => cutoffCross_outside (hm s h) (U s)) (hA.add hB)
    (fun y hy => by rw [Pi.add_apply, hsA y hy, hsB y hy, zero_add]) hR' hcc' x
  refine (((hχ' x).smul (hU' x)).add hd).congr_deriv ?_
  rw [unitCurlAdj_add (hR t) (h₀ t ht') hσ hA hB hsA hsB]
  simp only [unitLocal, unitLocalMotion, Pi.add_apply, Pi.smul_apply]; abel

end

/-!
## Mass Bounds for the Moving Local Operator

Here r, b, and gradients are in unit coordinates, while integrals always use the physical volume of the D-box.
Let ψ be the time derivative of the cutoff and q the logarithmic radius rate; the two variations are priced separately.
-/

section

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

theorem AdjKernel.cross_mass (h : AdjKernel r ρ) (hD : 0 < D) (hr : 0 < r)
    (h₀ : r / 16 ≤ b) (hb : b < 1 / 2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u)
    (hg : ∀ x, ‖gradientX χ x‖ ≤ G) :
    physicalL1 D (unitAdj ρ (cutoffCross χ u)) ≤
      1 / 2 * (r / 16 + b) * mass ρ * G * localBoxMass D b u := by
  have hbp : 0 < b := lt_of_lt_of_le (by positivity) h₀
  have hm := mass_nonneg ρ
  have hcc : physicalL1 D (cutoffCross χ u) ≤ G * localBoxMass D b u :=
    physicalL1_le_localBoxMass hD hu (cutoffCross_outside hc u) fun x => by
      rw [mul_comm]; exact (norm_crossVec_le _ _).trans (mul_le_mul_of_nonneg_left (hg x) (norm_nonneg _))
  calc
    physicalL1 D (unitAdj ρ (cutoffCross χ u))
      ≤ 1 / 2 * (r / 16 + b) * mass ρ * physicalL1 D (cutoffCross χ u) :=
        h.mass_bound hD hr h₀ hb (cutoffCross_smooth hχ hu) (cutoffCross_outside hc u)
    _ ≤ 1 / 2 * (r / 16 + b) * mass ρ * (G * localBoxMass D b u) := by gcongr
    _ = 1 / 2 * (r / 16 + b) * mass ρ * G * localBoxMass D b u := by ring

theorem physicalL1_unitLocal (hD : 0 < D) (hr : 0 < r)
    (h₀ : r / 16 ≤ b) (hb : b < 1 / 2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u)
    (hA : ∀ x, |χ x| ≤ A) (hG : ∀ x, ‖gradientX χ x‖ ≤ G) :
    physicalL1 D (unitLocal hr χ u) ≤
      (A + 1 / 2 * (r / 16 + b) * G) * localBoxMass D b u := by
  have hi : SmoothSlice (fun x => χ x • u x) := fun i => ContDiff.mul hχ (hu i)
  have he := cutoffCross_outside hc u
  have h1 : physicalL1 D (fun x => χ x • u x) ≤ A * localBoxMass D b u :=
    physicalL1_le_localBoxMass hD hu (fun x hx => by rw [hc x hx, zero_smul]) fun x => by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _)
  have h2 := (AdjKernel.center hr).cross_mass hD hr h₀ hb hχ hc hu hG
  rw [show mass (density hr) = 1 from integral_norm_density hr, mul_one] at h2
  calc
    physicalL1 D (unitLocal hr χ u)
      ≤ physicalL1 D (fun x => χ x • u x) + physicalL1 D (unitCurlAdj hr (cutoffCross χ u)) :=
        physicalL1_add hD hi (unitCurlAdj_smooth hr h₀ hb (cutoffCross_smooth hχ hu) he)
    _ ≤ A * localBoxMass D b u + 1 / 2 * (r / 16 + b) * G * localBoxMass D b u := by
        rw [show unitCurlAdj hr (cutoffCross χ u) = unitAdj (density hr) (cutoffCross χ u) from
          unitCurlAdj_eq_period hr h₀ hb he]; gcongr
    _ = (A + 1 / 2 * (r / 16 + b) * G) * localBoxMass D b u := by ring

theorem unitLocalMotion_outside (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hd : ∀ x, b < flatDist x 0 → ψ x = 0)
    (q : ℝ) (u : Slice) (x : Torus) (hx : b < flatDist x 0) :
    unitLocalMotion hr χ ψ q u x = 0 := by
  rw [unitLocalMotion, Pi.add_apply, unitLocal_outside hr h₀ hb hd u x hx, Pi.smul_apply,
    unitCurlAdjRate_eq_adj, (AdjKernel.rate hr).outside h₀ hb (cutoffCross_outside hc u) x hx,
    smul_zero, add_zero]

theorem unitLocalMotion_ball (hD : 0 < D) (hr : 0 < r) (hb : r < 1 / 2)
    (hχ : SmoothScalar χ) (hψ : SmoothScalar ψ)
    (hc : ∀ x, r < flatDist x 0 → χ x = 0) (hd : ∀ x, r < flatDist x 0 → ψ x = 0)
    (hu : SmoothSlice u) (hA : ∀ x, |ψ x| ≤ A) (hG : ∀ x, ‖gradientX χ x‖ ≤ G)
    (hH : ∀ x, ‖gradientX ψ x‖ ≤ H) (q : ℝ) :
    physicalL1 D (unitLocalMotion hr χ ψ q u) ≤
      (A + 17 / 32 * r * (H + |q| * densityRateMass * G)) * localBoxMass D r u := by
  have h₀ : r / 16 ≤ r := div_le_self hr.le (by norm_num)
  have he := (AdjKernel.rate hr).cross_mass hD hr h₀ hb hχ hc hu hG
  rw [mass_densityRate] at he
  calc
    physicalL1 D (unitLocalMotion hr χ ψ q u)
      ≤ physicalL1 D (unitLocal hr ψ u) + |q| * physicalL1 D (unitAdj (densityRate hr) (cutoffCross χ u)) := by
        rw [← physicalL1_smul_eq, ← unitCurlAdjRate_eq_adj]
        exact physicalL1_add hD (unitLocal_smooth hr h₀ hb hψ hd hu)
          (((AdjKernel.rate hr).output h₀ hb (cutoffCross_smooth hχ hu) (cutoffCross_outside hc u)).smul q)
    _ ≤ (A + 1 / 2 * (r / 16 + r) * H) * localBoxMass D r u +
        |q| * (1 / 2 * (r / 16 + r) * densityRateMass * G * localBoxMass D r u) := by
        have := physicalL1_unitLocal hD hr h₀ hb hψ hd hu hA hH; gcongr
    _ = (A + 17 / 32 * r * (H + |q| * densityRateMass * G)) * localBoxMass D r u := by ring

end

/-!
## Moving Window of Localization

Here R is the radius on the unit torus, σ is a uniform support upper bound across the whole window, and ψ represents the time derivative of χ.
The temporal product rule requires only pointwise identities for ψ and its first spatial derivative.
-/

section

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

theorem input_control (h : MovingCut a b σ R R' χ ψ)
    (hv : TimeControl (Icc a b) V) (hs : ∀ s ∈ Icc a b, SmoothSlice (V s)) :
    TimeControl (Icc a b) (h.localInput V) := by
  obtain ⟨_, hr⟩ := h.lip
  exact ((h.control []).smul hv).add (unitCurlAdj_time_control h.pos
    (density_derivatives_control h.pos hr h.radius []) h.radius h.small
    (cutoffCross_time_control hv fun j => h.control [j])
    (fun s h' => cutoffCross_smooth (h.smooth s h') (hs s h'))
    (fun s h' => cutoffCross_outside (h.support s h') (V s)))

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

end

end CriticalNS.Fourier

namespace CriticalNS.Radial

open Chart Bogovskii

/-!
## Radial Path

Transport an arbitrary smooth unit-ball profile onto a time-rescaled small ball. Retain difference quotients of all orders first,
obtaining derivatives of all ordered partial derivatives simultaneously at every instant where the radius is differentiable.
-/

section

open scoped ContDiff

open Damped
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

variable {G : ℝ → ℝ} {C : ℝ≥0}

def gated (f : Vec → ℝ) (R G : ℝ → ℝ) (t : ℝ) (x : Torus) :=
  G t * placed f (R t) x

@[expose] def gatedSlope (f : Vec → ℝ) (R G : ℝ → ℝ) (t : ℝ) :=
  (fun x => deriv G t * placed f (R t) x) +
  (fun x => (G t * (deriv R t / R t)) * placed (motion f) (R t) x)

theorem gatedSlope_smooth (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 1)
    (hr : 0 < R t) (hr' : R t < 1 / 2) (G : ℝ → ℝ) : SmoothScalar (gatedSlope f R G t) :=
  ContDiff.add (ContDiff.mul contDiff_const (placed_smooth hf hs hr hr'))
    (ContDiff.mul contDiff_const
      (placed_smooth (smooth_motion hf) ((tsupport_motion f).trans hs) hr hr'))

theorem gatedSlope_partials (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 1)
    (hr : 0 < R t) (hr' : R t < 1 / 2) (G : ℝ → ℝ) (l : List Axis) (x : Torus) :
    partials l (gatedSlope f R G t) x =
      deriv G t * partials l (placed f (R t)) x +
      (G t * (deriv R t / R t)) * partials l (placed (motion f) (R t)) x := by
  have h₁ := placed_smooth hf hs hr hr'
  have h₂ := placed_smooth (smooth_motion hf) ((tsupport_motion f).trans hs) hr hr'
  have hu : SmoothScalar (fun x => deriv G t * placed f (R t) x) := ContDiff.mul contDiff_const h₁
  have hv : SmoothScalar (fun x => (G t * (deriv R t / R t)) * placed (motion f) (R t) x) :=
    ContDiff.mul contDiff_const h₂
  unfold gatedSlope
  rw [partials_add hu hv, partials_const_mul h₁, partials_const_mul h₂]; rfl

private theorem gated_moving (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ closedBall 0 1)
    (hr : ∀ s, 0 < R s) (hr' : ∀ s, R s ≤ σ) (hσ : σ < 1 / 2)
    (hg : ∀ s, |G s| ≤ 1) (hR : LipschitzWith K R) (hG : LipschitzWith C G) (a b : ℝ) :
    MovingCut a b σ R (deriv R) (gated f R G) (gatedSlope f R G) := by
  have hlt (s) := (hr' s).trans_lt hσ
  have hder {t} (hRt : DifferentiableAt ℝ R t) (hGt : DifferentiableAt ℝ G t) (l : List Axis) (x : Torus) :
      HasDerivAt (fun s => partials l (gated f R G s) x) (partials l (gatedSlope f R G t) x) t := by
    unfold gated
    simp only [partials_const_mul (placed_smooth hf hs (hr _) (hlt _))]
    have hp : HasDerivAt (fun s => partials l (placed f (R s)) x)
        (deriv R t / R t * partials l (placed (motion f) (R t)) x) t := by
      simp only [placed_partials hf hs (hr _) (hlt _),
        placed_partials (smooth_motion hf) ((tsupport_motion f).trans hs) (hr t) (hlt t)]
      exact dirs_resize_hasDerivAt hf (hr t) hRt.hasDerivAt _ _
    refine (hGt.hasDerivAt.mul hp).congr_deriv ?_
    rw [gatedSlope_partials hf hs (hr t) (hlt t)]; ring
  refine ⟨hσ, hr, ⟨_, hR.lipschitzOnWith⟩, fun s _ => by linarith [hr' s, hr s],
    fun s _ => ContDiff.mul contDiff_const (placed_smooth hf hs (hr s) (hlt s)),
    fun s _ x hx => mul_eq_zero_of_right _ (placed_outside hs (hr s) (hlt s) ((hr' s).trans_lt hx)),
    fun l => ?_, ?_⟩
  · have hw : TimeControl (Icc a b) (fun s (_ : Torus) => G s) :=
      TimeControl.of_bounds (A := 1) (C := (C : ℝ))
        (fun t _ _ => (Real.norm_eq_abs _).trans_le (hg t))
        (fun s _ t _ _ => (dist_eq_norm_sub _ _).symm.trans_le (hG.dist_le_mul s t))
    obtain ⟨L, hL⟩ := radius_log_lipschitz hr (hR.lipschitzOnWith (s := Icc a b))
    let F (s : ℝ) := resize f (Real.exp s)
    have hF : ContDiff ℝ ∞ (Function.uncurry F) :=
      hf.comp (((Real.contDiff_exp.comp contDiff_fst).inv fun p => (Real.exp_pos _).ne').smul contDiff_snd)
    have he (s) : F (Real.log (R s)) = resize f (R s) := by unfold F; rw [Real.exp_log (hr s)]
    have hu : TimeControl (Icc a b) (fun s => partials l (placed f (R s))) :=
      ((TimeControl.of_path (r := 1 / 2) (smooth_path_dirs hF (l.map Hill.axis)) hL fun s _ => by
        rw [he]; exact (tsupport_dirs _ _).trans ((resize_tsupport hs (hr s)).trans
          (closedBall_subset_closedBall (hlt s).le))).comp rep).congr fun s _ x => by
        rw [he, placed_partials hf hs (hr s) (hlt s)]
    exact (hw.mul hu).congr fun s _ x => by
      unfold gated; rw [partials_const_mul (placed_smooth hf hs (hr s) (hlt s))]
  · filter_upwards [ae_restrict_of_ae hR.ae_differentiableAt_real,
      ae_restrict_of_ae hG.ae_differentiableAt_real] with t h₁ h₂
    exact ⟨h₁.hasDerivAt, gatedSlope_smooth hf hs (hr t) (hlt t) G, hder h₁ h₂ [], fun j => hder h₁ h₂ [j]⟩

end

/-!
## Layer Path

Radii are expressed in physical length R, and torus coordinates use R/D. For transition layers i to j, the two coefficients
are β + iζ and (j − i)ζ, respectively. Positive profile radii are retained on quiet intervals.
-/

section

open scoped ContDiff

variable {D R i j a b : ℝ}

section
variable [CriticalNS.Scale.Exponents]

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

end

@[expose] def relativeRadius (D : ℝ) (r : ℝ → ℝ) (s : ℝ) := r s / D

theorem relativeRadius_rate {r : ℝ → ℝ} {t : ℝ} (hr : DifferentiableAt ℝ r t) (hD : 0 < D) :
    deriv (relativeRadius D r) t / relativeRadius D r t = deriv r t / r t := by
  rw [show deriv (relativeRadius D r) t = deriv r t / D from
    (hr.hasDerivAt.div_const D).deriv, relativeRadius, div_div_div_cancel_right₀ hD.ne']

variable [CriticalNS.Scale.Exponents]

@[expose] def layerMotion (n : ℕ) (D i j : ℝ) (r G : ℝ → ℝ) :=
  gatedSlope (layerProfile n i j) (relativeRadius D r) G

@[expose] def layerGate (n : ℕ) (D i j : ℝ) (r G : ℝ → ℝ) (s : ℝ) (x : Torus) :=
  G s * layerCut n D (r s) i j x

theorem layer_moving {r G : ℝ → ℝ} {K H : ℝ≥0} (n : ℕ)
    (hr : ∀ s, 0 < r s) (hd : ∀ s, r s ≤ D / 40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hg : ∀ s, |G s| ≤ 1) (hR : LipschitzWith K r) (hG : LipschitzWith H G) (a b : ℝ) :
    MovingCut a b (1 / 40) (relativeRadius D r) (deriv (relativeRadius D r))
      (layerGate n D i j r G) (layerMotion n D i j r G) := by
  have hD : 0 < D := by linarith [hr 0, hd 0]
  have hrlip : LipschitzWith ⟨K / D, by positivity⟩ (relativeRadius D r) :=
    LipschitzWith.of_dist_le_mul fun s t => by
      rw [Real.dist_eq, relativeRadius, relativeRadius, ← sub_div, abs_div, abs_of_pos hD]
      change _ ≤ (K : ℝ) / D * _
      rw [div_mul_eq_mul_div, ← Real.dist_eq]; exact div_le_div_of_nonneg_right (hR.dist_le_mul s t) hD.le
  have he : layerGate n D i j r G = gated (layerProfile n i j) (relativeRadius D r) G := by
    funext s x; rw [layerGate, gated, relativeRadius, placed_layerProfile n (hr s) (hd s) hi hij hj]
  rw [he]
  exact gated_moving (layerProfile_smooth n hi hij hj) (layerProfile_support n hi hij hj)
    (fun s => div_pos (hr s) hD) (fun s => (div_le_iff₀ hD).mpr (by linarith [hd s])) (by norm_num)
    hg hrlip hG a b

end

/-!
## Layer Motion

Ordered partial derivative bounds for the time-dependent cutoff. The temporal variation of a kth-order partial splits into switching and radial motion,
the latter using precisely the static estimate of order k + 1.
-/

section

variable [CriticalNS.Scale.Exponents]
open scoped ContDiff

variable {D r i j : ℝ} {R G : ℝ → ℝ} {t : ℝ}

@[expose] def layerMotionCost (n : ℕ) (i j : ℝ) (k : ℕ) :=
  layerRatio n j * layerCutCost n i j (k + 1) + k * layerCutCost n i j k

theorem layerMotionCost_nonneg (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (k : ℕ) :
    0 ≤ layerMotionCost n i j k :=
  add_nonneg (mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans
    (layerRatio_mem n (hi.trans hij.le) hj).1) (layerCutCost_nonneg n hij _))
    (mul_nonneg (Nat.cast_nonneg _) (layerCutCost_nonneg n hij _))

end

end CriticalNS.Radial

namespace CriticalNS.Scale

/-!
## Moving Step

Connect realized parameters to the time-dependent local operator. The time switch spans endpoints 2η and 5η,
and the spatial cutoff uses layers 13 through 17. The full-measure set is independent of spatial order.
-/

open Radial
variable {E : ℝ → ℝ} {b a c q t : ℝ} {K : ℝ≥0}

theorem gateTime_abs (E : ℝ → ℝ) (b a q t : ℝ) : |gateTime E b a q t| ≤ 1 := by
  have hh := switch_mem (energyTime E b a) q t
  rw [gateTime, abs_of_nonneg hh.1]; exact hh.2

variable [CriticalNS.Scale.Exponents]

@[expose] def movingGate (n : ℕ) (E : ℝ → ℝ) (c b a q : ℝ) :=
  layerGate n (b / a) 13 17 (extendedRadius E c b a q) (gateTime E b a q)

@[expose] def movingSlope (n : ℕ) (E : ℝ → ℝ) (c b a q : ℝ) :=
  layerMotion n (b / a) 13 17 (extendedRadius E c b a q) (gateTime E b a q)

theorem moving_cut (n : ℕ) (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1 + supEnergy E) < 1 / 40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a * q ≤ 1 + supEnergy E) (u v : ℝ) :
    let r := relativeRadius (b / a) (extendedRadius E c b a q)
    MovingCut u v (1 / 40) r (deriv r) (movingGate n E c b a q) (movingSlope n E c b a q) := by
  obtain ⟨K, hK⟩ := hE.lipschitz
  obtain ⟨H, hH⟩ := gateTime_lipschitz hE.nonneg hK hb ha hq
  exact layer_moving n
    (fun t => let h := extendedRadius_floor hc hb ha hq E t; h.1.trans_le h.2)
    (fun t => let h := extendedRadius_upper hE hc hsmall hb ha hδ t; h.1.trans h.2.le)
    (by norm_num : (0 : ℝ) ≤ 13) (by norm_num : (13 : ℝ) < 17) (by norm_num)
    (gateTime_abs E b a q) (extendedRadius_lipschitz hK hc hb ha hq) hH u v

theorem moving_cut_step (pace : Pace) (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1 + supEnergy E) < 1 / 40) (N n : ℕ) (u v : ℝ) :
    let b := pace.B N n
    let a := pace.δ (1 + supEnergy E) γ₁ N n
    let q := η b γ₁
    let r := relativeRadius (b / a) (extendedRadius E c b a q)
    MovingCut u v (1 / 40) r (deriv r) (movingGate n E c b a q) (movingSlope n E c b a q) := by
  refine moving_cut n hE hc hsmall (pace.B_pos N n) (pace.δ_pos (start_pos hE) _ _ _)
    (η_pos (pace.B_pos _ _) _) ?_ u v
  rw [η, ← pace.δ_succ]; exact pace.δ_le_start (start_pos hE) γ₁_pos.le N (n + 1)

theorem moving_off (n : ℕ) (hq : 0 < q) (ht : energyTime E b a t ≤ 2 * q) (c : ℝ) :
    movingGate n E c b a q t = 0 ∧ movingSlope n E c b a q t = 0 := by
  obtain ⟨hg, hd⟩ := gateTime_off hq ht
  constructor <;> ext x <;> simp [movingGate, layerGate, movingSlope, layerMotion, gatedSlope, hg, hd]

@[expose] def movingCost (n k : ℕ) :=
  5 / 3 * transition_bound.choose * layerCutCost n 13 17 k +
    (1 / 2) * layerMotionCost n 13 17 k

theorem movingCost_nonneg (n k : ℕ) : 0 ≤ movingCost n k := by
  have := transition_bound.choose_spec.1
  have := layerCutCost_nonneg n (by norm_num : (13 : ℝ) < 17) k
  have := layerMotionCost_nonneg n (by norm_num : (0 : ℝ) ≤ 13) (by norm_num : (13 : ℝ) < 17) (by norm_num) k
  unfold movingCost; positivity

theorem movingSlope_all (n : ℕ) (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1 + supEnergy E) < 1 / 40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a * q ≤ 1 + supEnergy E) :
    let D := b / a
    let R := extendedRadius E c b a q
    let L := c ^ 2 * b ^ (-(1 / 2 : ℝ)) * K
    ∀ᵐ t, ∀ l : List Axis, ∀ x : Torus,
      |partials l (movingSlope n E c b a q t) x| ≤
        movingCost n l.length * (L / R t ^ 2) / (R t / D) ^ l.length := by
  intro D R L
  filter_upwards [extendedRadius_rate hK hc hb ha hq] with t ht
  intro l x
  have hDpos : 0 < D := div_pos hb ha
  have hr : 0 < R t := (extendedRadius_floor hc hb ha hq E t).1.trans_le (extendedRadius_floor hc hb ha hq E t).2
  have hD : R t ≤ D / 40 := (extendedRadius_upper hE hc hsmall hb ha hδ t).1.trans
    (extendedRadius_upper hE hc hsmall hb ha hδ t).2.le
  have hi : (0 : ℝ) ≤ 13 := by norm_num
  have hij : (13 : ℝ) < 17 := by norm_num
  have hj : (17 : ℝ) ≤ 20 := by norm_num
  have hp : 0 < R t / D := div_pos hr hDpos
  have hp' : R t / D < 1 / 2 := (div_lt_iff₀ hDpos).mpr (by linarith)
  have hf := layerProfile_smooth n hi hij hj; have hs := layerProfile_support n hi hij hj
  have hcut : |partials l (layerCut n D (R t) 13 17) x| ≤ layerCutCost n 13 17 l.length / (R t / D) ^ l.length := by
    refine (layerCut_partials n hr hD hi hij hj l x).trans_eq ?_
    have hw := mul_pos (sub_pos.mpr hij) (zeta_pos n)
    rw [layerCutCost, layerFactor, div_pow, mul_pow, inv_pow, div_pow]; dsimp only [D]
    rw [div_div_eq_mul_div, div_pow, mul_pow]; field_simp; ring
  have hmot : |partials l (placed (motion (layerProfile n 13 17)) (R t / D)) x| ≤
      layerMotionCost n 13 17 l.length / (R t / D) ^ l.length := by
    obtain ⟨h₁, h₂, _⟩ := layerProfile_data n hi hij hj
    have hmb : ‖Bogovskii.dirs (l.map Hill.axis) (motion (layerProfile n 13 17)) ((R t / D)⁻¹ • Chart.rep x)‖ ≤
        layerMotionCost n 13 17 l.length := by
      refine (motion_shell_bound h₁ h₂ (fun v hv => let ⟨k, _, hk⟩ := List.mem_map.mp hv; hk ▸ (Hill.axis_norm k).le) _).trans_eq ?_
      rw [List.length_map, show beta n + 13 * zeta n + (17 - 13) * zeta n = layerRatio n 17 by unfold layerRatio; ring]
      simp only [layerMotionCost, layerCutCost, layerFactor, inv_pow, div_eq_mul_inv]
    rw [placed_partials (smooth_motion hf) ((tsupport_motion _).trans hs) hp hp',
      dirs_resize (smooth_motion hf), List.length_map, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (by positivity : 0 < (R t / D)⁻¹ ^ l.length), resize, ← Real.norm_eq_abs,
      inv_pow, inv_mul_eq_div]
    gcongr
  have hlc := layerCutCost_nonneg n hij l.length
  have hlm := layerMotionCost_nonneg n hi hij hj l.length
  have hg : |gateTime E b a q t| * (|deriv R t| / R t) ≤ L / (2 * R t ^ 2) :=
    (mul_le_of_le_one_left (by positivity) (gateTime_abs E b a q t)).trans ht.2.2.2.1
  have hgd := ht.2.2.1
  rw [movingSlope, layerMotion, gatedSlope_partials (R := relativeRadius D R) hf hs hp hp',
    relativeRadius_rate ht.2.1 hDpos, relativeRadius, placed_layerProfile n hr hD hi hij hj]
  calc
    |deriv (gateTime E b a q) t * partials l (layerCut n D (R t) 13 17) x +
        gateTime E b a q t * (deriv R t / R t) * partials l (placed (motion (layerProfile n 13 17)) (R t / D)) x|
      ≤ |deriv (gateTime E b a q) t| * |partials l (layerCut n D (R t) 13 17) x| +
        |gateTime E b a q t| * (|deriv R t| / R t) * |partials l (placed (motion (layerProfile n 13 17)) (R t / D)) x| := by
        simpa only [abs_mul, abs_div, abs_of_pos hr] using
          abs_add_le (deriv (gateTime E b a q) t * partials l (layerCut n D (R t) 13 17) x)
            (gateTime E b a q t * (deriv R t / R t) * partials l (placed (motion (layerProfile n 13 17)) (R t / D)) x)
    _ ≤ (5 / 3 * transition_bound.choose * (L / R t ^ 2)) * (layerCutCost n 13 17 l.length / (R t / D) ^ l.length) +
        (L / (2 * R t ^ 2)) * (layerMotionCost n 13 17 l.length / (R t / D) ^ l.length) := by
        have := transition_bound.choose_spec.1; gcongr
    _ = movingCost n l.length * (L / R t ^ 2) / (R t / D) ^ l.length := by unfold movingCost; ring

end CriticalNS.Scale
