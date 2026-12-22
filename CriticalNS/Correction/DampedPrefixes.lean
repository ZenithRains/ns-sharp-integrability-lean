module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import CriticalNS.Correction.FourDRounding
public import CriticalNS.Correction.LayerMisfits
public import CriticalNS.Correction.OrbitImpulses
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Damped Intervals, Applied Prefix Operators, and Short-Time Integrals

Monograph chapter `CriticalNS.Correction.DampedPrefixes` consolidating 10 topological layer sections.
-/

public section
noncomputable section

open CriticalNS.Fourier Set CriticalNS.Scheme MeasureTheory Filter
open scoped Topology RealInnerProductSpace

namespace CriticalNS.Damped

/-!
## Post-Selection Contiguous Intervals and Two-Time Estimates

The same selection applies simultaneously to subsequently given weights, arbitrary true subintervals, and any window covering the subinterval and the transport endpoint.
There is no upper bound on the heat terminal time t; for an old velocity defined at all times, one may take the shortest required window.
-/

section

open scoped ENNReal

variable {o q i j : ℤ} {L d r₀ a b σ t C A p c P S rate : ℝ}
  {v : Velocity} {s : ℤ → ℝ} {Y : ℤ → ℝ → Slice}

def weightVariation (i j : ℤ) (h : i < j) (ω : ℤ → ℝ) : ℝ :=
  (Finset.Ico i j).sup' ⟨i, Finset.mem_Ico.mpr ⟨le_rfl, h⟩⟩ (fun m => |ω m|) +
    ∑ m ∈ Finset.Ico i (j - 1), |ω (m + 1) - ω m|

private theorem selection_grid_covers (hP : 0 < P) (hN : ((Finset.Ico o q).card : ℝ) ≤ P) :
    q ≤ o + 2 ^ selectionDepth P := by
  have h : (Finset.Ico o q).card ≤ 2 ^ selectionDepth P := by exact_mod_cast hN.trans (le_pow_selectionDepth hP)
  rw [Int.card_Ico] at h; have : (((q - o).toNat : ℕ) : ℤ) ≤ 2 ^ selectionDepth P := by exact_mod_cast h
  omega

/-! Uses the sharper endpoint coefficient from Abel summation, from which the public maximum-weight coefficient follows directly. -/
@[expose] def ChosenIntervals (o q : ℤ) (L d r₀ : ℝ) (v : Velocity) (s : ℤ → ℝ)
    (Y : ℤ → ℝ → Slice) (C rate : ℝ) : Prop :=
  ∀ ⦃i j : ℤ⦄, o ≤ i → i < j → j ≤ q →
  ∀ ⦃a b σ t : ℝ⦄, TransportOn v a b → σ ∈ Icc a b → σ ≤ t →
    (∀ m ∈ Finset.Ico i j, s m ∈ Icc a b) → (∀ m ∈ Finset.Ico i j, s m ≤ σ) →
  ∀ ω : ℤ → ℝ,
    sliceNorm L d 3 ∞ (∑ m ∈ Finset.Ico i j, ω m • transportedAtom L r₀ v a b s Y σ t m) ≤
      ENNReal.ofReal (abelMass i j ω * (C * Real.exp (-(rate * (t - σ)))))

/-- For a drift defined at all times, no ambient window is specified; taking the window from the earliest start to σ suffices. -/
theorem ChosenIntervals.all_times (h : ChosenIntervals o q L d r₀ v s Y C rate) (hC : 0 ≤ C)
    (hi : o ≤ i) (hij : i < j) (hj : j ≤ q) (hv : Continuous (Function.uncurry v))
    (hvsm : ∀ r, SmoothSlice (v r)) (hdiv : ∀ r, divergenceX (v r) = 0)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ)) (ht : σ ≤ t)
    (hprev : ∀ m ∈ Finset.Ico i j, s m ≤ σ) (ω : ℤ → ℝ) :
    sliceNorm L d 3 ∞ (∑ m ∈ Finset.Ico i j, ω m • transportedAtom L r₀ v (s i) σ s Y σ t m) ≤
      ENNReal.ofReal (weightVariation i j hij ω * (C * Real.exp (-(rate * (t - σ))))) := by
  have hsub := Finset.Ico_subset_Ico hi hj; have hmem : i ∈ Finset.Ico i j := Finset.mem_Ico.mpr ⟨le_rfl, hij⟩
  exact (h hi hij hj (transportOn_of_global hv hvsm hdiv _ _) (right_mem_Icc.mpr (hprev i hmem)) ht
    (fun m h' => ⟨hm (hsub hmem) (hsub h') (Finset.mem_Ico.mp h').1, hprev _ h'⟩) hprev ω).trans <|
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (abelMass_le hij fun _ hm' => Finset.le_sup' (fun m => |ω m|) hm') (by positivity))

end

/-!
## Actual Residual Inputs for Lemma 3.3

The standalone lemma requires only that the finite projected mean vanish on each true band.
This suffices to center the heat-age response of the potential for every age, without requiring the residual itself to have zero mean.
-/

section

open scoped ENNReal

variable {L d ℓ B A p c a b : ℝ}

private theorem residualPotential_initial_zero (hd : 0 < d) (hL : 0 < L) (ν : ℝ) {G : Residual}
    (he : residualBand hd hL G = 0) : residualPotential hd hL ν G 0 = 0 := by
  rw [residualBand, FiniteSymbol.physicalResidual, smul_eq_zero_iff_right (inv_ne_zero (pow_pos hL _).ne')] at he
  have hEq {m m' : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m) (hm' : FiniteSymbol m') (h : m = m') :
      hm.residual G = hm'.residual G := by subst m'; rfl
  rw [residualPotential, (hEq _ _ (heatBandSymbol_initial L d ν)).trans he, vectorPotential_zero, smul_zero]

private theorem smooth_residualPotential (hd : 0 < d) (hL : 0 < L) (ν t : ℝ) {G : Residual} (hf : forceNorm G ≠ ⊤) :
    SmoothSlice (residualPotential hd hL ν G t) :=
  (smooth_vectorPotential ((finite_heatBandSymbol hd hL ν t).smooth_residual_of_force (heatBandSymbol_zero _ _ _ _) hf)).smul _

abbrev Bands (L ℓ : ℝ) := ↥(retained L ℓ)

variable [Scale.Exponents]

@[expose] def coarseRadius (B d : ℝ) := B ^ (1 - Scale.α) * d
theorem coarseRadius_ge (hB : 1 ≤ B) (hd : 0 < d) : d ≤ coarseRadius B d :=
  le_mul_of_one_le_left hd.le (Real.one_le_rpow hB (by linarith [Scale.α_lt_one]))

variable {o q : ℤ} {X : ↥(Finset.Ico o q) → Type} [∀ j, Fintype (X j)]
  {P : ∀ j, X j → ℝ} {G : ∀ j, X j → Residual} {v : Velocity} {s : ℤ → ℝ}

omit [∀ j, Fintype (X j)] in
@[expose] def dyadicInput (hL : 0 < L) (ℓ B : ℝ) (s : ℤ → ℝ) (G : ∀ j, X j → Residual)
    (j : ↥(Finset.Ico o q)) (l : X j) (w : Bands L ℓ) : ℝ → Slice :=
  residualInput (wavelength_pos hL w) hL (√B)⁻¹ (s j) (G j l)

/-! For a selected band, states the atomic inputs, the terminal-cell block bound, and all subsequent two-time conclusions. -/
@[expose] def JointBound (o q : ℤ) (L ℓ B A p : ℝ) (hc : c < 1 / 4)
    (v : Velocity) (a b : ℝ) (s : ℤ → ℝ) (w : Bands L ℓ) (Y : ℤ → ℝ → Slice) : Prop :=
  let D := selectionP (Finset.Ico o q).card B L ℓ
  let d := wavelength L w
  let r₀ := coarseRadius B d
  let rate := p / bandTime d (√B)⁻¹
  (∀ j ∈ Finset.Ico o q, HeatImpulse L d (√B)⁻¹ (s j) (A * Scale.τ B) (Y j)) ∧
  SelectedBlocks o (selectionDepth D) (Finset.Ico o q) L d r₀ 3 v a b s Y
    (blockCoefficient p hc * A * Real.log D ^ 10 * Scale.τ B * (d ^ 2)⁻¹ * sigma d) rate ∧
  ChosenIntervals o q L d r₀ v s Y
    (intervalCoefficient p hc * A * Real.log D ^ 11 * (Scale.τ B * (d ^ 2)⁻¹ * sigma d)) rate

/-- Public Lemma 3.3. The option type may vary with the cell, and band averages are checked only on the actual retained bands.
Given the old velocity, the selection depends only on an arbitrary window containing the true lattice points;
ChosenIntervals.all_times then provides arbitrary two-time bounds. -/
private theorem lemma_3_3 (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : 0 < ℓ) (hA : 0 ≤ A)
    (hp : 0 < p) (hc : 2 * p ≤ c) (hc' : c < 1 / 4) (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ)) (hP : ∀ j l, 0 ≤ P j l) (hP' : ∀ j, ∑ l, P j l = 1)
    (hf : ∀ j l, forceNorm (G j l) ≤ ENNReal.ofReal (A * Scale.τ B))
    (hM : ∀ j l, stressNorm L (G j l) ≤ ENNReal.ofReal (A * Scale.τ B))
    (h0 : ∀ j, ∀ w : Bands L ℓ, (∑ l, P j l • residualBand (wavelength_pos hL w) hL (G j l)) = 0) :
    ∃ k : ∀ j, X j, ∀ w : Bands L ℓ, JointBound o q L ℓ B A p hc' v a b s w
      (selectedInput (dyadicInput hL ℓ B s G) k w) := by
  let I := Finset.Ico o q; let d (w : Bands L ℓ) := wavelength L w; let D := selectionP I.card B L ℓ; let H := selectionDepth D
  have hB' := zero_lt_one.trans_le hB; have hτ := Scale.τ_pos hB'; have hν : 0 < (√B)⁻¹ := by positivity
  have hd (w : Bands L ℓ) := wavelength_pos hL (w : ℕ); have hr (w : Bands L ℓ) := coarseRadius_ge hB (hd w)
  have hY (j : ↥I) (l : X j) (w : Bands L ℓ) :
      HeatImpulse L (d w) (√B)⁻¹ (s j) (A * Scale.τ B) (dyadicInput hL ℓ B s G j l w) :=
    heatImpulse_of_residual (hd w) hL _ _ (mul_nonneg hA hτ.le) (hf j l) (hM j l)
  have hz (j : ↥I) (w : Bands L ℓ) (t : ℝ) : (∑ l, P j l • dyadicInput hL ℓ B s G j l w t) = 0 := by
    have hfin (l : X j) : forceNorm (G j l) ≠ ⊤ := ((hf j l).trans_lt ENNReal.ofReal_lt_top).ne
    have hband := h0 j w; rw [← weighted_band] at hband
    have hinit := residualPotential_initial_zero (hd w) hL (√B)⁻¹ hband
    rw [weighted_potential (hd w) hL (√B)⁻¹ 0 (P j) hfin] at hinit
    let F (u : ℝ) (l : X j) := P j l • residualPotential (hd w) hL (√B)⁻¹ (G j l) u
    have hsm (u : ℝ) (l : X j) : SmoothSlice (F u l) := (smooth_residualPotential (hd w) hL _ u (hfin l)).smul _
    refine smoothSlice_ext_of_coeff (smoothSlice_sum _ fun l _ => hsm _ l) (fun _ => contDiff_const) fun k => ?_
    have hz0 : sliceCoeff 0 k = 0 := by simpa only [zero_smul, Complex.ofReal_zero] using sliceCoeff_smul 0 k 0
    have hcoeff : ∑ l, sliceCoeff (F 0 l) k = 0 := by
      have hc0 := congrArg (fun f => sliceCoeff f k) hinit
      change sliceCoeff (∑ l, F 0 l) k = sliceCoeff 0 k at hc0; rwa [sliceCoeff_sum (hsm 0), hz0] at hc0
    have hstep (l : X j) : sliceCoeff (F (t - s j) l) k =
        Real.exp (-(frequencySquare k * ((√B)⁻¹ * (t - s j) / L ^ 2))) • sliceCoeff (F 0 l) k := by
      obtain ⟨_, _, _, _, hu, _, he⟩ := forceNorm_density (hfin l); dsimp only [F]
      rw [sliceCoeff_smul, sliceCoeff_smul, residualPotential_force (hd w) hL _ hu he,
        physicalPotential_coeff (hd w) hL _ _ hu k, smul_comm]
    change sliceCoeff (∑ l, F (t - s j) l) k = sliceCoeff 0 k
    rw [sliceCoeff_sum (hsm (t - s j)), hz0]; simp_rw [hstep, ← Finset.smul_sum, hcoeff, smul_zero]
  obtain ⟨k, hk⟩ := hv.select_blocks (d := d) (r₀ := fun w => coarseRadius B (d w))
    hL hd hr hν hτ hA hp hc hc' hs hm hP hP' hY hz o H (6 * H + 1) (4 * H)
  obtain ⟨hD, hN, hsize⟩ := selectionP_bounds hB'.le hL hℓ I.card
  refine ⟨k, fun w => ?_⟩
  have hy := selectedInput_heat hY k w; have hsig := sigma_pos (hd w); have hbc := blockCoefficient_nonneg hp hc'
  have hb := (hk w).mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (chosenConstant_log hL hℓ hsize hD hN hA hp hc' w) hτ.le)
    (inv_pos.mpr (pow_pos (hd w) 2)).le) hsig.le)
  refine ⟨hy, hb, fun i j hi _ hj a' b' σ t hv' hσ ht hs' hprev ω => ?_⟩
  have hsub := Finset.Ico_subset_Ico hi hj
  have hres := hv'.chosen_weighted hL (hd w) (hr w) (by decide : 3 ≤ 6) hσ ht
    (by have := Real.log_nonneg (by linarith : 1 ≤ D); positivity) (div_pos hp (bandTime_pos (hd w) hν)).le
    (hb.window hL ((hd w).trans_le (hr w)) hv.continuous hv'.continuous hsub (fun m hm' => hs m (hsub hm')) hs')
    hi (hj.trans (selection_grid_covers (by linarith) hN)) Finset.Subset.rfl hs' hprev
    (fun m hm' => (hy m (hsub hm')).smooth (hd w) hL t) ω
  refine hres.trans (ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
    ((le_of_eq (by ring)).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (intervalCoefficient_log hD hA hp hc' o i) (by positivity)) (Real.exp_pos _).le)
    (abelMass_nonneg _ _ _))

end

/-!
## Applying a Single Selection Under Both Time Schemes

Here none denotes no cutoff, while some T alters only the weight evaluated at the terminal time t.
The transport endpoint σ determines the active prefix, whereas the heat potential and weight remain at t.
-/

section

open scoped ENNReal

variable {o q : ℤ} {L ℓ B A p c a b σ t : ℝ} {s : ℤ → ℝ} {v : Velocity}
  {Y : ℤ → ℝ → Slice} {T : Option ℝ} {hc : c < 1 / 4} {w : Bands L ℓ}

@[expose] def timeWeights (T : Option ℝ) (s : ℤ → ℝ) : ℤ → ℝ → ℝ := T.elim (fun _ _ => 1) (fun r => timeWeight r s)
@[expose] def variationFactor (T : Option ℝ) : ℝ := T.elim 1 (fun _ => 2)
theorem variationFactor_bounds (T : Option ℝ) : 1 ≤ variationFactor T ∧ variationFactor T ≤ 2 := by
  cases T <;> norm_num [variationFactor]
theorem timeWeights_smooth (T : Option ℝ) (s : ℤ → ℝ) (j : ℤ) : ContDiff ℝ 1 (timeWeights T s j) := by
  cases T with | none => exact contDiff_const | some r => exact contDiff_timeWeight r s j
theorem timeWeights_self (T : Option ℝ) (s : ℤ → ℝ) (j : ℤ) : timeWeights T s j (s j) = 1 := by
  cases T with | none => rfl | some r => exact timeWeight_self r s j
private theorem abs_timeWeights_le (T : Option ℝ) (s : ℤ → ℝ) (j : ℤ) (t : ℝ) : |timeWeights T s j t| ≤ 1 := by
  cases T with | none => exact abs_one.le | some r => exact abs_timeWeight_le r s j t

@[expose] def stepTopConstant (P A p : ℝ) (hc : c < 1 / 4) (T : Option ℝ) : ℝ :=
  prefixTopConstant (selectionDepth P) 3 (blockCoefficient p hc * A * Real.log P ^ 10) (variationFactor T)
theorem stepTopConstant_nonneg (P : ℝ) (hA : 0 ≤ A) (hp : 0 < p) (hc : c < 1 / 4) (T : Option ℝ) :
    0 ≤ stepTopConstant P A p hc T := by
  have := blockCoefficient_nonneg hp hc
  exact prefixTopConstant_nonneg (by positivity) (zero_le_one.trans (variationFactor_bounds T).1) _ _

variable [CriticalNS.Scale.Exponents]

theorem JointBound.distribution (h : JointBound o q L ℓ B A p hc v a b s w Y) (hv : TransportOn v a b)
    (hB : 1 ≤ B) (hL : 0 < L) (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b) (T : Option ℝ) (l : List Axis) (x : Torus) :
    let I := Finset.Ico o q
    let r₀ := coarseRadius B (wavelength L w)
    let P := fun r => partialsSlice l (prefixSolution L r₀ v a b I s (timeWeights T s) Y r r) x
    let D := fun r => partialsSlice l (prefixSlope (√B)⁻¹ L r₀ v a b I s (timeWeights T s) Y r) x
    IntegrableOn P (Icc a b) ∧ IntegrableOn D (Icc a b) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ b = 0 →
        (∫ r in Icc a b, φ r • D r + deriv φ r • P r) = ∑ j ∈ I, φ (s j) • partialsSlice l (Y j (s j)) x :=
  prefix_distribution (wavelength_pos hL w) hL ((wavelength_pos hL w).trans_le (coarseRadius_ge hB (wavelength_pos hL w)))
    hv.continuous hs (R := fun _ => A * Scale.τ B) h.1 (fun j _ => timeWeights_smooth T s j)
    (fun j _ => timeWeights_self T s j) l x

theorem JointBound.top (h : JointBound o q L ℓ B A p hc v a b s w Y) (hv : TransportOn v a b)
    (hB : 1 ≤ B) (hL : 0 < L) (hℓ : 0 < ℓ) (hA : 0 ≤ A) (hp : 0 < p) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b) (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hT : ∀ r ∈ T, 0 < r) (hσ : σ ∈ Icc a b) (ht : σ ≤ t) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let H := prefixSolution L (coarseRadius B d) v a b I s (timeWeights T s) Y σ t
    let P := stepTopConstant (selectionP I.card B L ℓ) A p hc T
    SmoothSlice H ∧ sliceNorm L d 3 ∞ H ≤
      ENNReal.ofReal (P * Scale.τ B * (d ^ 2)⁻¹ * sigma d * Real.exp (-(p / bandTime d (√B)⁻¹ * (t - σ)))) := by
  have hB' := zero_lt_one.trans_le hB; have hd := wavelength_pos hL w; have hcst := blockCoefficient_nonneg hp hc
  obtain ⟨hD, hN, _⟩ := selectionP_bounds hB'.le hL hℓ (Finset.Ico o q).card
  exact hv.prefix_Ainf hB' hL hd (coarseRadius_ge hB hd) (by decide : 3 ≤ 6)
    hσ ht (by positivity) hp.le h.2.1 ho (selection_grid_covers (by linarith) hN) hm
    (fun j hj _ => hs j hj) (fun j hj _ => (h.1 j hj).smooth hd hL t) fun _ _ hr _ => by
      cases T with
      | none => exact abelMass_free o _
      | some u => exact abelMass_timeWeight (hT u (by simp)) (hm.mono (Finset.coe_subset.mpr (Finset.Ico_subset_Ico le_rfl hr))) t

variable {γ z : ℝ}

theorem JointBound.one (h : JointBound o q L ℓ B A p hc v a b s w Y) (hv : TransportOn v a b)
    (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-γ) ≤ ℓ) (hA : 0 ≤ A) (hc₀ : 0 < c)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b) (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (T : Option ℝ) (hσ : σ ∈ Icc a b) (ht : σ ≤ t) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let H := prefixSolution L (coarseRadius B d) v a b I s (timeWeights T s) Y σ t
    SmoothSlice H ∧ sliceNorm L d 3 1 H ≤ ENNReal.ofReal
      (prefixOneConstant B γ A 1 hc 3 * (√B * d ^ 3 * sigma d) * Real.exp (-(c / bandTime d (√B)⁻¹ * (t - σ)))) := by
  have hB' := zero_lt_one.trans_le hB
  exact hv.prefix_Aone hL hB' (hℓ.trans ((mem_retained ((Real.rpow_pos_of_pos hB' _).trans_le hℓ)).mp w.property))
    (coarseRadius_ge hB (wavelength_pos hL w)) (by decide : 3 ≤ 6) hσ ht (fun j hj _ => hs j hj)
    hsp hc₀ hc hA zero_le_one (fun j _ _ => abs_timeWeights_le T s j t) (fun j hj _ => h.1 j hj)

/-! Interpolation constant for both endpoints over the same option family; z is the free splitting parameter in the pairing estimate. -/
@[expose] def selectedCommutatorConstant (B γ D A p : ℝ) (hc : c < 1 / 4) (T : Option ℝ) (z : ℝ) : ℝ :=
  commutatorConstant 1 z * (stepTopConstant D A p hc T ^ (2 / 3 : ℝ) * prefixOneConstant B γ A 1 hc 3 ^ (1 / 3 : ℝ))

omit [CriticalNS.Scale.Exponents] in
theorem selectedCommutatorConstant_nonneg (hB : 0 < B) (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c)
    (hc : c < 1 / 4) (hz : 0 < z) (γ D : ℝ) (T : Option ℝ) : 0 ≤ selectedCommutatorConstant B γ D A p hc T z := by
  have := stepTopConstant_nonneg D hA hp hc T
  have := prefixOneConstant_nonneg hB hA zero_le_one hc₀ hc γ 3
  have := commutatorConstant_nonneg 1 hz.le
  unfold selectedCommutatorConstant; positivity

theorem JointBound.commutator (h : JointBound o q L ℓ B A p hc v a b s w Y) (hv : TransportOn v a b)
    (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-γ) ≤ ℓ) (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (hz : 0 < z)
    (ho : o ≤ q) (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b) (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B)) (hT : ∀ r ∈ T, 0 < r) (ht : t ∈ Icc a b)
    (hΔ : ∀ r ∈ Icc a t, L * (∫ x, ‖laplacianSlice (v r) x‖ ∂dx) ≤ √B) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let E := commutatorError (√B)⁻¹ L (coarseRadius B d) v a b I s (timeWeights T s) Y t
    let C := selectedCommutatorConstant B γ (selectionP I.card B L ℓ) A p hc T z
    sliceNorm L d 1 1 E ≤ ENNReal.ofReal (C * commutatorScale B d (3 / 2) * heatWindow d (√B)⁻¹ ((2 * p + c) / 3) a t) := by
  have hB' := zero_lt_one.trans_le hB; have hℓ' := (Real.rpow_pos_of_pos hB' _).trans_le hℓ
  exact hv.commutator_heat_impulses hL hB' (hℓ.trans ((mem_retained hℓ').mp w.property))
    (coarseRadius_ge hB (wavelength_pos hL w)) hz (by decide : 2 + 1 ≤ 6) ht (fun j hj _ => (hs j hj).1)
    hsp hΔ hA zero_le_one (stepTopConstant_nonneg _ hA hp hc T) hc₀ hc (by positivity : 0 < (2 * p + c) / 3)
    (fun j _ _ => abs_timeWeights_le T s j t) (fun j hj _ => h.1 j hj)
    (fun r hr => (h.top hv hB hL hℓ' hA hp ho hs hm hT (σ := r) ⟨hr.1, hr.2.trans ht.2⟩ hr.2).2)

end

/-!
## Summing Square Roots of Odd Inverse Wavelengths in Energy Bounds

Any finite subfamily is bounded directly by its final wavelength. Exact geometric factors are preserved;
each additional spatial derivative multiplies the common ratio by two, independently of the number of retained bands.
-/

section

variable {b L ℓ d : ℝ}

@[expose] def sqrtBandFactor (j : ℕ) := 2 ^ j * √2 / (2 ^ j * √2 - 1)
private theorem sqrt_band_ratio (j : ℕ) : 1 < 2 ^ j * √2 :=
  ((Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two) : 1 < √2).trans_le
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (by norm_num)))
theorem sqrtBandFactor_pos (j : ℕ) : 0 < sqrtBandFactor j :=
  div_pos (zero_lt_one.trans (sqrt_band_ratio j)) (sub_pos.mpr (sqrt_band_ratio j))

theorem sum_sqrt_bands_sq (hb : 0 < b) (hL : 0 < L) (hℓ : 0 < ℓ) (j : ℕ) :
    (∑ w : Bands L ℓ, √(1 / (b * (wavelength L w) ^ (2 * j + 1)))) ^ 2 ≤
      (sqrtBandFactor j) ^ 2 * (1 / (b * ℓ ^ (2 * j + 1))) := by
  have hsum : ∑ w : Bands L ℓ, √(1 / (b * (wavelength L w) ^ (2 * j + 1))) ≤
      sqrtBandFactor j * √(1 / (b * ℓ ^ (2 * j + 1))) := by
    rw [Finset.sum_coe_sort (retained L ℓ) (fun i => √(1 / (b * (wavelength L i) ^ (2 * j + 1))))]
    refine sum_geometric_rising (sqrt_band_ratio j) (fun _ => Real.sqrt_nonneg _) (fun i => ?_)
      (Real.sqrt_nonneg _) fun i hi => Real.sqrt_le_sqrt <| div_le_div_of_nonneg_left zero_le_one
        (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ.le ((mem_retained hℓ).mp hi) _) hb.le)
    have hw := wavelength_pos hL i
    rw [wavelength_succ, show 1 / (b * (wavelength L i / 2) ^ (2 * j + 1)) =
        (2 ^ j * √2) ^ 2 * (1 / (b * wavelength L i ^ (2 * j + 1))) by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity),
        show (2 : ℝ) ^ (2 * j + 1) = (2 ^ j) ^ 2 * 2 by rw [two_mul, pow_add, pow_add, pow_one]; ring]
      field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) hsum 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt (by positivity)])

@[expose] def inverseBandFactor (n : ℕ) : ℝ := 2 ^ n / (2 ^ n - 1)
theorem inverseBandFactor_pos {n : ℕ} (hn : 0 < n) : 0 < inverseBandFactor n :=
  div_pos (by positivity) (sub_pos.mpr (one_lt_pow₀ (by norm_num) hn.ne'))
theorem sum_inv_bands (hL : 0 < L) (hℓ : 0 < ℓ) {n : ℕ} (hn : 0 < n) :
    ∑ w : Bands L ℓ, ((wavelength L w) ^ n)⁻¹ ≤ inverseBandFactor n * (ℓ ^ n)⁻¹ := by
  rw [Finset.sum_coe_sort (retained L ℓ) (fun i => ((wavelength L i) ^ n)⁻¹)]; exact sum_retained_inv_pow_le hn hL hℓ

end

end CriticalNS.Damped

namespace CriticalNS.Scheme

/-!
## Finite Joint

Obtain the finite inputs required for simultaneous selection directly from continuous full options, using the center of the primary law in each cell.
-/

open Chart Rotations Damped
open scoped Real FourierTransform ContDiff ENNReal

section Families
variable [Scale.Exponents] {o q₀ : ℤ} {Z : ↥(Finset.Ico o q₀) → Type}
    [∀ j, TopologicalSpace (Z j)] [∀ j, CompactSpace (Z j)] [∀ j, SecondCountableTopology (Z j)]
    [∀ j, MeasurableSpace (Z j)] [∀ j, OpensMeasurableSpace (Z j)]
    {ν : ∀ j, Measure (Z j)} [∀ j, IsProbabilityMeasure (ν j)]
    {F : ∀ j, Z j → Residual} {s : ℤ → ℝ} {v : Velocity} {D ℓ B a b c p A : ℝ}

theorem select_supported (hv : TransportOn v a b) (hB : 1 ≤ B) (hD : 0 < D) (hℓ : 0 < ℓ) (hA : 0 ≤ A)
    (hp : 0 < p) (hc : 2 * p ≤ c) (hc' : c < 1 / 4)
    (hs : ∀ j ∈ Finset.Ico o q₀, s j ∈ Icc a b) (hm : MonotoneOn s (↑(Finset.Ico o q₀) : Set ℤ))
    (hcont : ∀ j (φ : SpatialTest), Continuous fun x => F j x φ)
    (hf : ∀ j x, x ∈ (ν j).support → forceNorm (F j x) ≤ ENNReal.ofReal (A * Scale.τ B))
    (hM : ∀ j x, x ∈ (ν j).support → stressNorm D (F j x) ≤ ENNReal.ofReal (A * Scale.τ B)) :
    let G := fun j x => F j x - meanResidual (ν j) (F j) (hcont j)
    ∃ k : ∀ j, Z j, (∀ j, k j ∈ (ν j).support) ∧
      (∀ j, forceNorm (G j (k j)) ≤ ENNReal.ofReal (2 * A * Scale.τ B)) ∧
      (∀ j, stressNorm D (G j (k j)) ≤ ENNReal.ofReal (2 * A * Scale.τ B)) ∧
      ∀ w : Bands D ℓ, JointBound o q₀ D ℓ B (2 * A) p hc' v a b s w
        (selectedInput (dyadicInput hD ℓ B s G) k w) := by
  intro G
  have hAt := mul_nonneg hA (Scale.τ_pos (zero_lt_one.trans_le hB)).le
  have hfin (j : ↥(Finset.Ico o q₀)) :
      ∃ (n : ℕ) (r : Fin n → Z j) (P : Fin n → ℝ), (∀ i, r i ∈ (ν j).support) ∧ (∀ i, 0 < P i) ∧ (∑ i, P i = 1) ∧
        (∀ i, forceNorm (G j (r i)) ≤ ENNReal.ofReal (2 * A * Scale.τ B)) ∧
        (∀ i, stressNorm D (G j (r i)) ≤ ENNReal.ofReal (2 * A * Scale.τ B)) ∧
        ∀ φ ∈ bandTests (freqBall (ℓ / D) 2), (∑ i, P i • G j (r i)) φ = 0 := by
    obtain ⟨n, r, P, _, hr, hP, hP', hc₀, _⟩ := finite_band_options (q := F j) (μ := ν j)
      (G := meanResidual (ν j) (F j) (hcont j)) hD hℓ (hcont j) fun _ => rfl
    have hsup : ∀ᵐ x ∂ν j, x ∈ (ν j).support := Measure.support_mem_ae
    rw [mul_assoc 2 A]
    exact ⟨n, r, P, hr, hP, hP',
      fun i => center_dualSize (hcont j) hAt (hsup.mono (hf j)) (hf j _ (hr i)),
      fun i => center_dualSize (hcont j) hAt (hsup.mono (hM j)) (hM j _ (hr i)), hc₀⟩
  choose n r P hr hP hP' hf' hM' hzero using hfin
  obtain ⟨k, hk⟩ := lemma_3_3 (G := fun j i => G j (r j i)) (P := P) hv hB hD hℓ
    (mul_nonneg zero_le_two hA) hp hc hc' hs hm (fun j i => (hP j i).le) hP' hf' hM'
    (fun j w => weighted_band_center (wavelength_pos hD w) hD hℓ ((mem_retained hℓ).mp w.property) (hzero j))
  exact ⟨fun j => r j (k j), fun j => hr j (k j), fun j => hf' j (k j), fun j => hM' j (k j), hk⟩

end Families

end CriticalNS.Scheme

namespace CriticalNS.Damped

/-!
## Strong-Form Primitives with Temporal Atoms

Applying the fundamental theorem of calculus on subintervals to each partial derivative retains the left endpoint and atoms activated at the current time;
upon cancellation, the true value of the potential agrees everywhere with the integral primitive.
-/

section

open scoped ENNReal

variable {a b t : ℝ} {ι : Type} {I : Finset ι} {s : ι → ℝ} {ω : ι → ℝ → ℝ} {Y : ι → ℝ → Slice}
  {L r₀ d ν : ℝ} {v : Velocity}

theorem prefix_primitive {R : ι → ℝ} (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hY : ∀ j ∈ I, HeatImpulse L d ν (s j) (R j) (Y j))
    (hw : ∀ j ∈ I, ContDiff ℝ 1 (ω j)) (hw₀ : ∀ j ∈ I, ω j (s j) = 1) (ht : t ∈ Icc a b) (l : List Axis) (x : Torus) :
    (∫ r in Ioc a t, partialsSlice l (prefixSlope ν L r₀ v a b I s ω Y r) x) =
      partialsSlice l (prefixSolution L r₀ v a b I s ω Y t t) x +
        ∑ j ∈ I.filter (fun j => s j ≤ t), partialsSlice l (Y j (s j)) x := by
  let X (j : ι) (r : ℝ) := partialsSlice l (solution L (retained L r₀) (wavelength L) v a b r (s j) (Y j r)) x
  let H (j : ι) (r : ℝ) := partialsSlice l (solutionSlope ν L r₀ v a b r (s j) (Y j r)) x
  let Q (j : ι) (r : ℝ) := (-ω j r) • H j r + (-deriv (ω j) r) • X j r
  have he (j : ι) (hj : j ∈ I) : ContinuousOn (Q j) (Icc a b) ∧ ∀ u ∈ Icc (s j) b,
      (∫ r in Icc (s j) u, Q j r) = (-ω j u) • X j u + X j (s j) := by
    obtain ⟨hH, hX⟩ := (hY j hj).solution_deriv hd hL h₀ hv (hs j hj) l x
    have hc : ContinuousOn (X j) (Icc a b) := fun r hr => (hX r hr).continuousWithinAt
    have hQ : ContinuousOn (Q j) (Icc a b) :=
      ((hw j hj).continuous.continuousOn.neg.smul hH).add ((hw j hj).continuous_deriv_one.continuousOn.neg.smul hc)
    refine ⟨hQ, fun u hu => ?_⟩
    have sub : Icc (s j) u ⊆ Icc a b := Icc_subset_Icc (hs j hj).1 hu.2
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun r => (-ω j r) • X j r) (f' := Q j) hu.1
        (((hw j hj).continuous.continuousOn.neg.smul hc).mono sub)
        (fun r hr => ((((hw j hj).differentiable one_ne_zero r).hasDerivAt.hasDerivWithinAt.neg).smul
          (hX r (sub (mem_Icc_of_Ioo hr))) |>.mono sub).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
        ((hQ.mono (by rw [uIcc_of_le hu.1]; exact sub)).intervalIntegrable)]
    simp [hw₀ j hj]
  have hf (r : ℝ) (j : ι) (hj : j ∈ I) := (hY j hj).smooth hd hL r
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  rw [← integral_Icc_eq_integral_Ioc, partialsSlice_prefixSolution hL h₀ hv ht hs (hf _) ω, ← Finset.sum_add_distrib]
  refine (setIntegral_congr_fun (g := fun r => ∑ j ∈ I.filter (fun j => s j ≤ r), Q j r)
    measurableSet_Icc fun r hr => partialsSlice_prefixSlope hL h₀ hv (sub hr) hs (hf r) ω ν l x).trans ?_
  rw [integral_time_prefix (s := s) (G := Q) (fun j hj => (hs j hj).1) (fun j hj => (he j hj).1.mono sub)]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hi, hjt⟩ := Finset.mem_filter.mp hj
  rw [(he j hi).2 t ⟨hjt, ht.2⟩]; unfold X; rw [dyadic_solution_self hL h₀ hv (hs j hi)]

end

/-!
## First-Order Norm of the Physical Damping Product

Derivatives hitting the envelope use its true minimum wavelength r₀, retaining the factor d/r₀.
Ordered derivatives of the product of the potential and the envelope are paired once against total mass.
-/

section

open Chart
open scoped ENNReal

variable {L d r₀ t r C B U A z : ℝ} {m : Torus → ℝ} {f : Slice} {v : Velocity}

theorem smooth_scalar_product (hm : SmoothScalar m) (hf : SmoothSlice f) : SmoothSlice (m • f) :=
  fun i => ContDiff.mul hm (hf i)

theorem jetMass_one (r : ℝ) (f : Slice) (x : Torus) :
    jetMass r 1 (fun j => partialsSlice j f) x = ‖f x‖ + ∑ i, ‖r • partialSlice i f x‖ := by
  have hw : words 1 = insert [] (Finset.univ.image fun j : Axis => [j]) := by
    ext l; cases l with | nil => simp | cons _ l => cases l <;> simp
  rw [jetMass, hw, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => by simpa using h)]; simp

theorem jetMass_one_le (r : ℝ) (f : Slice) (x : Torus) : ‖f x‖ ≤ jetMass r 1 (fun j => partialsSlice j f) x := by
  rw [jetMass_one]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem jetMass_product (hm : SmoothScalar m) (hf : SmoothSlice f) (r : ℝ) (x : Torus) :
    jetMass r 1 (fun j => partialsSlice j (m • f)) x ≤
      |m x| * jetMass r 1 (fun j => partialsSlice j f) x + (∑ i, |r * partialX i m x|) * ‖f x‖ := by
  have hprod (j : Axis) : partialSlice j (m • f) = (partialX j m) • f + m • partialSlice j f := by
    ext y i; rw [partialSlice_apply]; exact partialX_mul hm (hf i) j y
  have hsm (m : Torus → ℝ) (f : Slice) : (m • f) x = m x • f x := rfl
  rw [jetMass_one, jetMass_one, hsm, norm_smul, Real.norm_eq_abs, mul_add, add_assoc,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  rw [hprod, Pi.add_apply, hsm, hsm, smul_add, smul_smul, smul_comm r (m x), add_comm]
  exact (norm_add_le _ _).trans_eq (by simp only [norm_smul, Real.norm_eq_abs])

@[expose] def dampingTerm (L r₀ : ℝ) (v : Velocity) (t : ℝ) (f : Slice) : Slice := fixedDamping • (majorant L r₀ v t • f)
@[expose] def dampingProductCost (d r₀ : ℝ) : ℝ := fixedDamping * (1 + 3 * (d / r₀ * envelopeCosts 36 4 0))
theorem fixedDamping_pos : 0 < fixedDamping := zero_lt_one.trans_le (dampingCoeff_ge _ _ _)
theorem dampingProductCost_nonneg (hd : 0 ≤ d) (h₀ : 0 < r₀) : 0 ≤ dampingProductCost d r₀ := by
  have := envelopeCosts_nonneg 36 4 0; have := fixedDamping_pos; unfold dampingProductCost; positivity

variable {o q : ℤ} {ℓ p c a b γ : ℝ} {s : ℤ → ℝ} {Y : ℤ → ℝ → Slice} {T : Option ℝ} {hc : c < 1 / 4} {w : Bands L ℓ}
variable [CriticalNS.Scale.Exponents]

@[expose] def selectedDampingConstant (B γ d D A p : ℝ) (hc : c < 1 / 4) (T : Option ℝ) (z : ℝ) : ℝ :=
  dampingProductCost d (coarseRadius B d) * balancedConstant z (stepTopConstant D A p hc T) (prefixOneConstant B γ A 1 hc 3)

theorem selectedDampingConstant_nonneg (hB : 1 ≤ B) (hd : 0 < d) (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c)
    (hc : c < 1 / 4) (hz : 0 < z) (γ D : ℝ) (T : Option ℝ) : 0 ≤ selectedDampingConstant B γ d D A p hc T z :=
  mul_nonneg (dampingProductCost_nonneg hd.le (hd.trans_le (coarseRadius_ge hB hd)))
    (balancedConstant_nonneg hz.le (stepTopConstant_nonneg _ hA hp hc T)
      (prefixOneConstant_nonneg (zero_lt_one.trans_le hB) hA zero_le_one hc₀ hc γ 3))

theorem JointBound.damping (h : JointBound o q L ℓ B A p hc v a b s w Y) (hv : TransportOn v a b)
    (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-γ) ≤ ℓ) (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (hz : 0 < z)
    (ho : o ≤ q) (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b) (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B)) (hT : ∀ r ∈ T, 0 < r) (ht : t ∈ Icc a b)
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let H := prefixSolution L (coarseRadius B d) v a b I s (timeWeights T s) Y t t
    let C := selectedDampingConstant B γ d (selectionP I.card B L ℓ) A p hc T z
    sliceNorm L d 1 1 (dampingTerm L (coarseRadius B d) v t H) ≤ ENNReal.ofReal (C * commutatorScale B d (3 / 2)) := by
  have hB' := zero_lt_one.trans_le hB; have hℓ' := (Real.rpow_pos_of_pos hB' _).trans_le hℓ
  set d := wavelength L w; set r₀ := coarseRadius B d
  have hd : 0 < d := wavelength_pos hL w; have h₀ : 0 < r₀ := hd.trans_le (coarseRadius_ge hB hd)
  obtain ⟨hf, htop⟩ := h.top hv hB hL hℓ' hA hp ho hs hm hT ht le_rfl
  have hone := (h.one hv hB hL hℓ hA hc₀ hs hsp T ht le_rfl).2
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at htop hone
  set H := prefixSolution L r₀ v a b (Finset.Ico o q) s (timeWeights T s) Y t t
  have hms := majorant_smooth hL r₀ v t
  have hpart (i : Axis) (x : Torus) :
      |d / L * partialX i (majorant L r₀ v t) x| ≤ (d / r₀ * envelopeCosts 36 4 0) * |majorant L r₀ v t x| := by
    have hb := (Scheme.actual_kernel.majorized hL h₀ (J := retained L r₀) (ρ := wavelength L)
      (fun _ hj => (mem_retained h₀).mp hj) v 1 t (rep x)).envelope i [] (by simp)
    have hhe : totalEnvelope Scheme.positiveKernel L (retained L r₀) (wavelength L) v t = majorant L r₀ v t ∘ wrap :=
      (funext (majorant_wrap L r₀ v t)).symm
    have hjet := jet_wrap (g := majorant L r₀ v t) (G := majorant L r₀ v t ∘ wrap)
      (fun _ => rfl) (smooth_wrap hms) (r₀ / L) [i] (rep x)
    rw [jet_cons, jet_nil, List.length_singleton, pow_one, partials_cons, partials_nil, wrap_rep] at hjet
    rw [hhe, jet_nil, hjet, Function.comp_apply, wrap_rep] at hb
    rw [show d / L = d / r₀ * (r₀ / L) by field_simp, mul_assoc, abs_mul,
      abs_of_nonneg (div_nonneg hd.le h₀.le), abs_of_nonneg (majorant_nonneg hL _ _ _ _), mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (div_nonneg hd.le h₀.le)
  have hprod : sliceNorm L d 1 1 (dampingTerm L r₀ v t H) ≤ ENNReal.ofReal (dampingProductCost d r₀) *
      physicalNorm L d 1 1 (fun j x => majorant L r₀ v t x • partialsSlice j H x) := by
    have hK : 0 ≤ d / r₀ * envelopeCosts 36 4 0 := mul_nonneg (div_nonneg hd.le h₀.le) (envelopeCosts_nonneg 36 4 0)
    have hi (j : List Axis) (_ : j ∈ words 1) := (smooth_partialsSlice (smooth_scalar_product hms hf) j).integrable
    have hj (j : List Axis) (_ : j ∈ words 1) : Integrable (fun x => majorant L r₀ v t x • partialsSlice j H x) dx :=
      (smooth_scalar_product hms (smooth_partialsSlice hf j)).integrable
    rw [dampingTerm, sliceNorm_smul _ _ _ _ (smooth_scalar_product hms hf), abs_of_pos fixedDamping_pos,
      dampingProductCost, ENNReal.ofReal_mul fixedDamping_pos.le, mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [sliceNorm, physicalNorm_one_jetMass hL hd.le hi, physicalNorm_one_jetMass hL hd.le hj,
      ← ENNReal.ofReal_mul (by positivity), mul_left_comm (1 + 3 * _), ← integral_const_mul (1 + 3 * _)]
    refine ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
      (integral_mono (jetMass_integrable _ hi) ((jetMass_integrable _ hj).const_mul _) fun x => ?_) (pow_pos hL _).le
    have hsum : (∑ i, |d / L * partialX i (majorant L r₀ v t) x|) ≤
        3 * (d / r₀ * envelopeCosts 36 4 0 * |majorant L r₀ v t x|) := by
      simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using
        Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => hpart i x
    rw [jetMass_smul (g := fun j => partialsSlice j H), norm_smul, Real.norm_eq_abs,
      Real.norm_of_nonneg (jetMass_nonneg _ _ _ _)]
    exact (jetMass_product hms hf (d / L) x).trans ((add_le_add le_rfl
      (mul_le_mul hsum (jetMass_one_le (d / L) H x) (norm_nonneg _) (by positivity))).trans_eq (by ring))
  have hP := stepTopConstant_nonneg (selectionP (Finset.Ico o q).card B L ℓ) hA hp hc T
  have hQ := prefixOneConstant_nonneg hB' hA zero_le_one hc₀ hc γ 3
  rw [Scale.τ_rpow hB'] at htop
  rw [← mul_assoc (prefixOneConstant B γ A 1 hc 3), ← mul_assoc (prefixOneConstant B γ A 1 hc 3)] at hone
  have hint := physicalNorm_interpolation hz hL hd.le h₀ (hv.smooth t ht) hΔ (k := 1)
    (g := fun l => partialsSlice l H) (fun l _ => (smooth_partialsSlice hf l).integrable)
    (U := stepTopConstant (selectionP (Finset.Ico o q).card B L ℓ) A p hc T * B ^ (-(3 / 2 : ℝ)) * (d ^ 2)⁻¹ * sigma d)
    (A := prefixOneConstant B γ A 1 hc 3 * √B * d ^ 3 * sigma d) (by positivity) (by positivity)
    ((sliceNorm_mono L le_rfl (by decide : 1 ≤ 3) _ _).trans htop)
    ((sliceNorm_mono L le_rfl (by decide : 1 ≤ 3) _ _).trans hone)
  refine (hprod.trans (mul_le_mul_right hint _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (dampingProductCost_nonneg hd.le h₀), mul_assoc (_ * z + _),
    commutatorScale_interpolation hB' hd hP hQ]
  simp only [selectedDampingConstant, balancedConstant, mul_assoc, r₀]

end

/-!
## Test Functions for Band-Limited Potentials

Each component of every spatial partial derivative of the potential at a fixed point is a common band-limited test function.
Using the curl cancels the two gradient corrections, avoiding the need to select a measurable force representative at each time.
-/

section

open scoped ENNReal

variable {m : Freq → ℂ} {S : Finset Freq} {L d ℓ : ℝ} {G : Residual}

@[expose] def bandPotential (hd : 0 < d) (hL : 0 < L) (G : Residual) : Slice :=
  (L / L ^ 3) • vectorPotential ((finite_bandSymbol (div_pos hd hL)).residual G)

theorem residualInput_self (hd : 0 < d) (hL : 0 < L) (ν s : ℝ) (G : Residual) :
    residualInput hd hL ν s G s = bandPotential hd hL G := residualInput_at_time hd hL ν s G
private theorem potential_at_zero (hd : 0 < d) (hL : 0 < L) (ν : ℝ) (G : Residual) :
    residualPotential hd hL ν G 0 = bandPotential hd hL G := by simpa only [residualInput, sub_self] using residualInput_self hd hL ν 0 G
theorem smooth_bandPotential (hd : 0 < d) (hL : 0 < L) (hG : forceNorm G ≠ ∞) : SmoothSlice (bandPotential hd hL G) := by
  rw [← potential_at_zero hd hL 0]; exact smooth_residualPotential hd hL 0 0 hG
theorem curl_bandPotential (hd : 0 < d) (hL : 0 < L) (hG : forceNorm G ≠ ∞) :
    L⁻¹ • curlX (bandPotential hd hL G) = residualBand hd hL G := by
  rw [← potential_at_zero hd hL 0]; exact residualPotential_initial_curl hd hL 0 hG

private theorem bandPotential_test (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    (l : List Axis) (x : Torus) (i : Axis) :
    ∃ φ ∈ bandTests (freqBall (ℓ / L) 2), ∀ G : Residual, forceNorm G ≠ ∞ →
      partialsSlice l (bandPotential hd hL G) x i = G φ := by
  have hm := finite_bandSymbol (div_pos hd hL); have hn := hm.derivs l; have hv (j : Axis) := hn.green.deriv j
  let φ (j k : Axis) := projectTest (kernelTest (derivSymbol j (greenSymbol (derivsSymbol l (bandSymbol (d / L))))) x k)
    ((hv j).smooth_kernelTest x k)
  have hφ (j k : Axis) : φ j k ∈ bandTests (freqBall (ℓ / L) 2) :=
    kernelTest_band (hv j) (fun a ha => by
      rw [derivSymbol, greenSymbol, derivsSymbol_zero_at (band_outside hL hℓ hle a ha) l, zero_div, mul_zero]) x k
  refine ⟨(L / L ^ 3) • (φ (i + 1) (i + 2) - φ (i + 2) (i + 1)),
    (bandTests _).smul_mem _ ((bandTests _).sub_mem (hφ _ _) (hφ _ _)), fun G hG => ?_⟩
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density hG
  have heval (j k : Axis) : G (φ j k) =
      scalarDensity (derivSymbol j (greenSymbol (derivsSymbol l (bandSymbol (d / L))))) μ (fun y => u y k) x +
      ∑ a, scalarDensity (derivSymbol k (derivSymbol a (greenSymbol (derivSymbol j
        (greenSymbol (derivsSymbol l (bandSymbol (d / L)))))))) μ (fun y => u y a) x := by
    have hz : derivSymbol j (greenSymbol (derivsSymbol l (bandSymbol (d / L)))) 0 = 0 := by simp [derivSymbol]
    change (hv j).residual G x k = _; rw [(hv j).residual_of_force hz hu he, (hv j).leray_density_apply hz hu]
  rw [bandPotential, partialsSlice_smul (smooth_vectorPotential (hm.smooth_residual_of_force (bandSymbol_zero _) hG)),
    Pi.smul_apply, PiLp.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
  congr 1
  rw [hm.residual_of_force (bandSymbol_zero _) hu he, vectorPotential_leray (hm.smooth_vectorDensity hu),
    partialsSlice_potential (hm.smooth_vectorDensity hu), hm.partials_vectorDensity hu,
    hn.potential_density_apply hu, map_sub, heval, heval]
  simp_rw [show ∀ a, derivSymbol (i + 2) (derivSymbol a (greenSymbol (derivSymbol (i + 1) (greenSymbol (derivsSymbol l (bandSymbol (d / L))))))) =
    derivSymbol (i + 1) (derivSymbol a (greenSymbol (derivSymbol (i + 2) (greenSymbol (derivsSymbol l (bandSymbol (d / L))))))) from
    fun _ => funext fun _ => by simp only [derivSymbol, greenSymbol]; ring]; ring

theorem bandPotential_eq (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d) {H : Residual}
    (he : ∀ φ ∈ bandTests (freqBall (ℓ / L) 2), G φ = H φ) : bandPotential hd hL G = bandPotential hd hL H := by
  have hm := finite_bandSymbol (div_pos hd hL)
  rw [bandPotential, bandPotential, show hm.residual G = hm.residual H by
    ext x i; exact he _ (kernelTest_band hm (band_outside hL hℓ hle) x i)]

/-- The short primitive is controlled solely by the total variation of the force, requiring neither a stress representative nor the σ gain. -/
theorem exists_bandPotential_constant (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ {L d R : ℝ} (hd : 0 < d) (hL : 0 < L) {G : Residual}, 0 ≤ R →
      forceNorm G ≤ ENNReal.ofReal R →
      sliceNorm L d k 1 (bandPotential hd hL G) ≤ ENNReal.ofReal (C * (R * d)) ∧
      sliceNorm L d k ∞ (bandPotential hd hL G) ≤ ENNReal.ofReal (C * (R * (d ^ 2)⁻¹)) := by
  choose C hC hc using fun j => physicalPotential_estimates (by norm_num : (0 : ℝ) < 1 / 4) 0 j
  refine ⟨∑ l ∈ words k, C l.length, Finset.sum_pos (fun _ _ => hC _) ⟨[], by simp⟩, fun {L d R} hd hL {G} hR hf => ?_⟩
  obtain ⟨μ, _, _, u, hu, hmass, he⟩ := forceNorm_density (hf.trans_lt ENNReal.ofReal_lt_top).ne
  have hm := hmass.trans_le (ENNReal.toReal_le_of_le_ofReal hR hf)
  rw [← potential_at_zero hd hL 0, residualPotential_force hd hL 0 hu he,
    ← physicalMixed_zero L (physicalPotential L d 0 μ u) 0, Finset.sum_mul, Finset.sum_mul]
  have hs := smooth_physicalMixed_potential hd hL 0 0 hu 0 []
  have hb (l : List Axis) := hc l.length 0 le_rfl l rfl hd hL (by norm_num : (0 : ℝ) ≤ 0 * 0) hu
  have hstep {l : List Axis} {s X : ℝ} (hs' : 0 ≤ s)
      (hX : X ≤ C l.length * s * heatFactor d (0 / d ^ 2) 0 0 0 l.length * ∫ y, ‖u y‖ ∂μ) :
      d ^ l.length * X ≤ C l.length * (R * s) := by
    simp only [heatFactor, pow_zero, mul_zero, neg_zero, Real.exp_zero, one_mul] at hX
    exact (mul_le_mul_of_nonneg_left (hX.trans (mul_le_mul_of_nonneg_left hm (by have := hC l.length; positivity)))
      (pow_nonneg hd.le _)).trans_eq (by field_simp)
  refine ⟨sliceNorm_one_of_orders hL hd.le hs fun l _ => by
      rw [physicalPartial_mixed_potential hd hL 0 0 hu]; exact hstep hd.le (hb l).1,
    sliceNorm_top_of_orders L hd.le hs fun l _ x => by
      rw [physicalPartial_mixed_potential hd hL 0 0 hu]
      exact (hstep (by positivity) ((hb l).2 x)).trans_eq (by field_simp)⟩

@[expose] def bandPotentialConstant (k : ℕ) := (exists_bandPotential_constant k).choose
theorem bandPotentialConstant_pos (k : ℕ) : 0 < bandPotentialConstant k := (exists_bandPotential_constant k).choose_spec.1
theorem bandPotential_bound (k : ℕ) (hd : 0 < d) (hL : 0 < L) {R : ℝ} (hR : 0 ≤ R) (hf : forceNorm G ≤ ENNReal.ofReal R) :
    sliceNorm L d k 1 (bandPotential hd hL G) ≤ ENNReal.ofReal (bandPotentialConstant k * (R * d)) ∧
    sliceNorm L d k ∞ (bandPotential hd hL G) ≤ ENNReal.ofReal (bandPotentialConstant k * (R * (d ^ 2)⁻¹)) :=
  (exists_bandPotential_constant k).choose_spec.2 hd hL hR hf

end

/-!
## From Zero-Initial-Data Integral Identities to Pointwise and Distributional Equations

Any Banach-space-valued primitive takes its true integral value at every time. This transfers continuity,
almost-everywhere time differentiability, and integration by parts with a right-endpoint term, without continuity of the right-hand side.
-/

section

open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a b : ℝ} {P H Q K : ℝ → E}

structure TimePrimitive (P H : ℝ → E) (a b : ℝ) : Prop where
  integrable : IntegrableOn H (Icc a b)
  value : ∀ t ∈ Icc a b, P t = ∫ r in Ioc a t, H r

namespace TimePrimitive

theorem start (h : TimePrimitive P H a b) (hab : a ≤ b) : P a = 0 := by rw [h.value a ⟨le_rfl, hab⟩]; simp
theorem continuous (h : TimePrimitive P H a b) : ContinuousOn P (Icc a b) :=
  (intervalIntegral.continuousOn_primitive h.integrable).congr h.value
theorem integrableOn (h : TimePrimitive P H a b) : IntegrableOn P (Icc a b) := h.continuous.integrableOn_Icc
theorem part (h : TimePrimitive P H a b) {t : ℝ} (ht : t ∈ Icc a b) : IntegrableOn H (Ioc a t) :=
  h.integrable.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
theorem interval (h : TimePrimitive P H a b) (hab : a ≤ b) : IntervalIntegrable H volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (h.part ⟨hab, le_rfl⟩)
theorem sub (h : TimePrimitive P H a b) (g : TimePrimitive Q K a b) :
    TimePrimitive (fun t => P t - Q t) (fun t => H t - K t) a b :=
  ⟨h.integrable.sub g.integrable, fun t ht => by rw [h.value t ht, g.value t ht, integral_sub (h.part ht) (g.part ht)]⟩
theorem add (h : TimePrimitive P H a b) (g : TimePrimitive Q K a b) :
    TimePrimitive (fun t => P t + Q t) (fun t => H t + K t) a b :=
  ⟨h.integrable.add g.integrable, fun t ht => by rw [h.value t ht, g.value t ht, integral_add (h.part ht) (g.part ht)]⟩
theorem sum {ι : Type*} {I : Finset ι} {P H : ι → ℝ → E} (h : ∀ j ∈ I, TimePrimitive (P j) (H j) a b) :
    TimePrimitive (fun t => ∑ j ∈ I, P j t) (fun t => ∑ j ∈ I, H j t) a b :=
  ⟨integrable_finsetSum _ fun j hj => (h j hj).integrable, fun t ht => by
    rw [integral_finsetSum _ fun j hj => (h j hj).part ht]; exact Finset.sum_congr rfl fun j hj => (h j hj).value t ht⟩
theorem map [CompleteSpace E] [CompleteSpace F] (h : TimePrimitive P H a b) (L : E →L[ℝ] F) :
    TimePrimitive (fun t => L (P t)) (fun t => L (H t)) a b :=
  ⟨L.integrable_comp h.integrable, fun t ht => by rw [h.value t ht, L.integral_comp_comm (h.part ht)]⟩
theorem congr (h : TimePrimitive P H a b) (he : EqOn P Q (Icc a b)) (hf : H =ᵐ[volume.restrict (Icc a b)] K) :
    TimePrimitive Q K a b :=
  ⟨h.integrable.congr hf, fun t ht => by
    rw [← he ht, h.value t ht]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl) hf)⟩

theorem derivative [CompleteSpace E] (h : TimePrimitive P H a b) (hab : a ≤ b) :
    ∀ᵐ t, t ∈ Icc a b → HasDerivAt P (H t) t := by
  filter_upwards [(h.interval hab).ae_hasDerivAt_integral,
    Eventually.and (by simp [ae_iff] : ∀ᵐ t : ℝ, t ≠ a) (by simp [ae_iff] : ∀ᵐ t : ℝ, t ≠ b)] with t hd ht hmem
  rw [uIcc_of_le hab] at hd
  refine (hd hmem a ⟨le_rfl, hab⟩).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (lt_of_le_of_ne hmem.1 ht.1.symm) (lt_of_le_of_ne hmem.2 ht.2)] with u hu
  rw [h.value u hu, intervalIntegral.integral_of_le hu.1]

theorem parts {P H : ℝ → Vec} (h : TimePrimitive P H a b) (hab : a ≤ b) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    (∫ t in Icc a b, φ t • H t + deriv φ t • P t) = φ b • P b := by
  have hi : IntegrableOn (fun t => φ t • H t + deriv φ t • P t) (Icc a b) :=
    (h.integrable.continuousOn_smul hφ.continuous.continuousOn isCompact_Icc).add
      (h.integrableOn.continuousOn_smul hφ.continuous_deriv_one.continuousOn isCompact_Icc)
  ext i; let L := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
  change L (∫ t in Icc a b, φ t • H t + deriv φ t • P t) = L (φ b • P b)
  rw [← L.integral_comp_comm hi]; simp only [map_add, map_smul, smul_eq_mul]
  have hL := h.map L
  have hac : AbsolutelyContinuousOnInterval (fun t => L (P t)) a b :=
    ((hL.interval hab).absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)).congr fun t ht => by
      rw [uIcc_of_le hab] at ht; dsimp only; rw [hL.value t ht, intervalIntegral.integral_of_le ht.1]
  have hp := hφ.contDiffOn.absolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hac
  rw [hL.start hab, mul_zero, sub_zero] at hp
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, ← hp]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hL.derivative hab] with t hd ht
  rw [(hd (by rw [← uIcc_of_le hab]; exact uIoc_subset_uIcc ht)).deriv, add_comm]

theorem increment (h : TimePrimitive P H a b) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hle : s ≤ t) :
    P t - P s = ∫ r in Ioc s t, H r := by
  rw [h.value t ht, h.value s hs, ← intervalIntegral.integral_of_le ht.1, ← intervalIntegral.integral_of_le hs.1,
    ← intervalIntegral.integral_of_le hle, sub_eq_iff_eq_add, add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr (h.part hs))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr ((h.part ht).mono_set (Ioc_subset_Ioc hs.1 le_rfl)))).symm

theorem lipschitz (h : TimePrimitive P H a b) {C : ℝ≥0} (hC : ∀ᵐ t ∂volume.restrict (Icc a b), ‖H t‖ ≤ C) :
    LipschitzOnWith C P (Icc a b) := by
  have hd (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hle : s ≤ t) : dist (P t) (P s) ≤ C * dist t s := by
    rw [dist_eq_norm_sub, h.increment hs ht hle, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (norm_setIntegral_le_of_norm_le_const_ae (by simp)
      (ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)) le_rfl) hC)).trans_eq
      (by rw [Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hle)])
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht => ?_
  rcases le_total t s with hle | hle
  · exact hd _ _ ht hs hle
  · rw [dist_comm, dist_comm s]; exact hd _ _ hs ht hle

end TimePrimitive

end

/-!
## Time-Measurable Band-Limited Sources and Definite Integrals

Measurability is required only on a fixed finite-spectrum test space. The action on each bounded time interval
is integrated on that subspace first and then extended to all test fields; this extension is used only for bounds,
and the integral against a band-limited potential is independent of the choice of extension.
-/

section

open scoped ENNReal

/-- The full-time source vanishes outside (α, β], allowing arbitrary modification at endpoints or on null sets. -/
structure BandSource (S : Finset Freq) (α β A : ℝ) (F : ℝ → Residual) : Prop where
  nonneg : 0 ≤ A
  measurable : ∀ φ ∈ bandTests S, AEStronglyMeasurable (fun t => F t φ) volume
  bound : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal A
  supported : ∀ᵐ t, t ∉ Ioc α β → F t = 0

variable {S : Finset Freq} {a b t α β A : ℝ} {F : ℝ → Residual}

namespace BandSource

theorem finite_ae (h : BandSource S α β A F) : ∀ᵐ r, forceNorm (F r) ≠ ∞ :=
  h.bound.mono fun _ hr => (hr.trans_lt ENNReal.ofReal_lt_top).ne

private theorem action_bound (h : BandSource S α β A F) (φ : SpatialTest) : ∀ᵐ r, ‖F r φ‖ ≤ A * ‖forceTest φ‖ := by
  simp only [Real.norm_eq_abs]; exact h.bound.mono fun _ hr => dualSize_bound h.nonneg hr φ

theorem eq_indicator_ae (h : BandSource S α β A F) (φ : SpatialTest) :
    (fun t => F t φ) =ᵐ[volume] (Ioc α β).indicator (fun t => F t φ) :=
  h.supported.mono fun t ht => by
    by_cases hm : t ∈ Ioc α β
    · rw [indicator_of_mem hm]
    · rw [indicator_of_notMem hm]; dsimp only; rw [ht hm]; rfl

theorem integral_eq_of_subset (h : BandSource S α β A F) (hsub : Ioc α β ⊆ Ioc a b) (φ : SpatialTest) :
    (∫ r in Ioc a b, F r φ) = ∫ r in Ioc α β, F r φ := by
  rw [integral_congr_ae (ae_restrict_of_ae (h.eq_indicator_ae φ)), setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right hsub]

theorem integrable (h : BandSource S α β A F) {φ : SpatialTest} (hφ : φ ∈ bandTests S) (a b : ℝ) :
    IntegrableOn (fun t => F t φ) (Ioc a b) :=
  IntegrableOn.of_bound (by simp) (h.measurable _ hφ).restrict _ (ae_restrict_of_ae (h.action_bound φ))

private theorem extend_test_action {V E : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (J : V →ₗ[ℝ] E) {U : Submodule ℝ V} (G : U →ₗ[ℝ] ℝ) (h : ∀ φ : U, |G φ| ≤ R * ‖J φ.val‖) :
    ∃ H : V →ₗ[ℝ] ℝ, (∀ φ : U, H φ.val = G φ) ∧ dualSize J H ≤ ENNReal.ofReal R := by
  obtain ⟨P, hP, hp⟩ := dualSize_extension_le hR (dualSize_le_bound (J := J.comp U.subtype) (G := G) hR h)
  exact ⟨P.toLinearMap.comp J, hP,
    (dualSize_le_rep (J := J) (G := P.toLinearMap.comp J) (L := P) fun _ => rfl).trans (ENNReal.ofReal_le_ofReal hp)⟩

theorem exists_integral (h : BandSource S α β A F) (a b : ℝ) :
    ∃ G : Residual, (∀ φ ∈ bandTests S, G φ = ∫ t in Ioc a b, F t φ) ∧
      forceNorm G ≤ ENNReal.ofReal (A * volume.real (Ioc a b ∩ Ioc α β)) := by
  let act : bandTests S →ₗ[ℝ] ℝ :=
    { toFun := fun φ => ∫ t in Ioc a b, F t φ.val
      map_add' := fun φ ψ => by simp only [Submodule.coe_add, map_add]; exact integral_add (h.integrable φ.property a b) (h.integrable ψ.property a b)
      map_smul' := fun c φ => by simp only [Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, integral_const_mul, RingHom.id_apply] }
  obtain ⟨H, hH, hb⟩ := extend_test_action (mul_nonneg h.nonneg (measureReal_nonneg (μ := volume) (s := Ioc a b ∩ Ioc α β)))
    forceTest (U := bandTests S) act fun φ => by
    change |∫ t in Ioc a b, F t φ.val| ≤ _
    rw [integral_congr_ae (ae_restrict_of_ae (h.eq_indicator_ae φ.val)), setIntegral_indicator measurableSet_Ioc,
      ← Real.norm_eq_abs, mul_right_comm]
    exact norm_setIntegral_le_of_norm_le_const_ae ((measure_mono inter_subset_left).trans_lt (by simp))
      (ae_restrict_of_ae (h.action_bound _))
  exact ⟨H, fun φ hφ => hH ⟨φ, hφ⟩, hb⟩

@[expose] def integral (h : BandSource S α β A F) (a b : ℝ) : Residual := (h.exists_integral a b).choose
theorem integral_apply (h : BandSource S α β A F) (a b : ℝ) {φ : SpatialTest} (hφ : φ ∈ bandTests S) :
    h.integral a b φ = ∫ t in Ioc a b, F t φ := (h.exists_integral a b).choose_spec.1 φ hφ
theorem integral_bound (h : BandSource S α β A F) (a b : ℝ) :
    forceNorm (h.integral a b) ≤ ENNReal.ofReal (A * volume.real (Ioc a b ∩ Ioc α β)) :=
  (h.exists_integral a b).choose_spec.2
theorem integral_finite (h : BandSource S α β A F) (a b : ℝ) : forceNorm (h.integral a b) ≠ ∞ :=
  ((h.integral_bound a b).trans_lt ENNReal.ofReal_lt_top).ne

end BandSource

variable {L d ℓ : ℝ}

theorem integrable_of_components {μ : Measure ℝ} {g : ℝ → Vec} (h : ∀ i, Integrable (fun t => g t i) μ) : Integrable g μ :=
  (integrable_finsetSum Finset.univ fun i _ => (h i).smul_const (Hill.axis i)).congr (Eventually.of_forall fun t => axes_sum (g t))

namespace BandSource

theorem integrable_bandPotential (h : BandSource (freqBall (ℓ / L) 2) α β A F)
    (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d) (l : List Axis) (x : Torus) (a b : ℝ) :
    IntegrableOn (fun r => partialsSlice l (bandPotential hd hL (F r)) x) (Ioc a b) :=
  integrable_of_components fun i => by
    obtain ⟨φ, hφ, he⟩ := bandPotential_test hd hL hℓ hle l x i
    exact (h.integrable hφ a b).congr (ae_restrict_of_ae (h.finite_ae.mono fun r hr => (he _ hr).symm))

theorem integral_bandPotential (h : BandSource (freqBall (ℓ / L) 2) α β A F)
    (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d) (l : List Axis) (x : Torus) (a b : ℝ) :
    partialsSlice l (bandPotential hd hL (h.integral a b)) x =
      ∫ t in Ioc a b, partialsSlice l (bandPotential hd hL (F t)) x := by
  ext i; obtain ⟨φ, hφ, he⟩ := bandPotential_test hd hL hℓ hle l x i
  rw [he _ (h.integral_finite _ _), integral_apply h _ _ hφ]
  let P := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
  change _ = P (∫ t in Ioc a b, partialsSlice l (bandPotential hd hL (F t)) x)
  rw [← P.integral_comp_comm (h.integrable_bandPotential hd hL hℓ hle l x a b)]
  exact integral_congr_ae (ae_restrict_of_ae (h.finite_ae.mono fun r hr => (he _ hr).symm))

theorem potential_disjoint (h : BandSource (freqBall (ℓ / L) 2) α β A F)
    (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d) (he : Disjoint (Ioc a b) (Ioc α β)) :
    bandPotential hd hL (h.integral a b) = 0 := by
  rw [← potential_at_zero hd hL 0]
  refine residualPotential_initial_zero hd hL 0 (band_centered hd hL hℓ hle fun φ hφ => ?_)
  rw [h.integral_apply a b hφ]
  exact integral_eq_zero_of_ae ((ae_restrict_iff' measurableSet_Ioc).mpr <|
    h.supported.mono fun _ hr hmem => by dsimp only; rw [hr fun hm => Set.disjoint_left.mp he hmem hm]; rfl)

end BandSource

end

end CriticalNS.Damped
