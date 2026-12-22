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

section Shard_DampedIntervals

/-!
# Post-Selection Contiguous Intervals and Two-Time Estimates

The same selection applies simultaneously to subsequently given weights, arbitrary true subintervals, and any window covering the subinterval and the transport endpoint.
There is no upper bound on the heat terminal time t; for an old velocity defined at all times, one may take the shortest required window.
-/

namespace CriticalNS.Damped

open CriticalNS.Fourier Set
open scoped ENNReal

variable {o q i j : ℤ} {L d r₀ a b σ t C A p c P S rate : ℝ}
  {v : Velocity} {s : ℤ → ℝ} {Y : ℤ → ℝ → Slice}

@[expose] def weightVariation (i j : ℤ) (h : i < j) (ω : ℤ → ℝ) : ℝ :=
  (Finset.Ico i j).sup' ⟨i, Finset.mem_Ico.mpr ⟨le_rfl,h⟩⟩ (fun m => |ω m|) +
    ∑ m ∈ Finset.Ico i (j-1), |ω (m+1) - ω m|

private theorem abelMass_le_variation (h : i < j) (ω : ℤ → ℝ) :
    abelMass i j ω ≤ weightVariation i j h ω :=
  abelMass_le h (fun _ hm => Finset.le_sup' (fun m => |ω m|) hm)

private theorem selection_grid_covers (hP : 0 < P) (hN : ((Finset.Ico o q).card : ℝ) ≤ P) :
    q ≤ o + 2 ^ selectionDepth P := by
  have h : (Finset.Ico o q).card ≤ 2 ^ selectionDepth P := by
    exact_mod_cast hN.trans (le_pow_selectionDepth hP)
  rw [Int.card_Ico] at h
  have h' : (((q-o).toNat : ℕ) : ℤ) ≤ 2 ^ selectionDepth P := by exact_mod_cast h
  omega

/-! Uses the sharper endpoint coefficient from Abel summation, from which the public maximum-weight coefficient follows directly. -/
@[expose] def ChosenIntervals (o q : ℤ) (L d r₀ : ℝ) (v : Velocity) (s : ℤ → ℝ)
    (Y : ℤ → ℝ → Slice) (C rate : ℝ) : Prop :=
  ∀ ⦃i j : ℤ⦄, o ≤ i → i < j → j ≤ q →
  ∀ ⦃a b σ t : ℝ⦄, TransportOn v a b → σ ∈ Icc a b → σ ≤ t →
    (∀ m ∈ Finset.Ico i j, s m ∈ Icc a b) → (∀ m ∈ Finset.Ico i j, s m ≤ σ) →
  ∀ ω : ℤ → ℝ,
    sliceNorm L d 3 ∞ (∑ m ∈ Finset.Ico i j, ω m • transportedAtom L r₀ v a b s Y σ t m) ≤
      ENNReal.ofReal (abelMass i j ω * (C * Real.exp (-(rate*(t-σ)))))

private theorem SelectedBlocks.chosen_log (hP : 4 ≤ P) (hN : ((Finset.Ico o q).card : ℝ) ≤ P)
    (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀)
    (hA : 0 ≤ A) (hp : 0 < p) (hc : c < 1/4) (hS : 0 ≤ S) (hrate : 0 ≤ rate)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ m ∈ Finset.Ico o q, s m ∈ Icc a b)
    (hY : ∀ m ∈ Finset.Ico o q, ∀ t, SmoothSlice (Y m t))
    (hsel : SelectedBlocks o (selectionDepth P) (Finset.Ico o q) L d r₀ 3 v a b s Y
      (blockCoefficient p hc * A * Real.log P ^ 10 * S) rate) :
    ChosenIntervals o q L d r₀ v s Y
      (intervalCoefficient p hc * A * Real.log P ^ 11 * S) rate := by
  intro i j hi _ hj a' b' σ t hv' hσ ht hs' hprev ω
  have hsub := Finset.Ico_subset_Ico hi hj
  have hq := selection_grid_covers (by linarith : 0 < P) hN
  have hsel' := hsel.window hL (hd.trans_le hr) hv hv'.continuous hsub
    (fun m hm => hs m (hsub hm)) hs'
  have hcst := blockCoefficient_nonneg hp hc
  have hb := hv'.chosen_weighted hL hd hr (by decide : 3 ≤ 6) hσ ht (by positivity)
    hrate hsel' hi (hj.trans hq) (by exact Finset.Subset.refl _) hs' hprev
    (fun m hm => hY _ (hsub hm) t) ω
  refine hb.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
    (abelMass_nonneg _ _ _)))
  refine (le_of_eq ?_).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (intervalCoefficient_log hP hA hp hc o i) hS) (Real.exp_pos _).le
  ring

private theorem ChosenIntervals.with_variation (h : ChosenIntervals o q L d r₀ v s Y C rate)
    (hC : 0 ≤ C) (hi : o ≤ i) (hij : i < j) (hj : j ≤ q)
    (hv : TransportOn v a b) (hσ : σ ∈ Icc a b) (ht : σ ≤ t)
    (hs : ∀ m ∈ Finset.Ico i j, s m ∈ Icc a b)
    (hprev : ∀ m ∈ Finset.Ico i j, s m ≤ σ) (ω : ℤ → ℝ) :
    sliceNorm L d 3 ∞ (∑ m ∈ Finset.Ico i j, ω m • transportedAtom L r₀ v a b s Y σ t m) ≤
      ENNReal.ofReal (weightVariation i j hij ω * (C * Real.exp (-(rate*(t-σ))))) :=
  (h hi hij hj hv hσ ht hs hprev ω).trans <| ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (abelMass_le_variation hij ω) (by positivity))

private theorem ChosenIntervals.unweighted (h : ChosenIntervals o q L d r₀ v s Y C rate)
    (hi : o ≤ i) (hij : i < j) (hj : j ≤ q)
    (hv : TransportOn v a b) (hσ : σ ∈ Icc a b) (ht : σ ≤ t)
    (hs : ∀ m ∈ Finset.Ico i j, s m ∈ Icc a b)
    (hprev : ∀ m ∈ Finset.Ico i j, s m ≤ σ) :
    sliceNorm L d 3 ∞ (∑ m ∈ Finset.Ico i j, transportedAtom L r₀ v a b s Y σ t m) ≤
      ENNReal.ofReal (C * Real.exp (-(rate*(t-σ)))) := by
  simpa [abelMass_eq hij] using h hi hij hj hv hσ ht hs hprev (fun _ => 1)

/-- For a drift defined at all times, no ambient window is specified; taking the window from the earliest start to σ suffices. -/
theorem ChosenIntervals.all_times (h : ChosenIntervals o q L d r₀ v s Y C rate)
    (hC : 0 ≤ C) (hi : o ≤ i) (hij : i < j) (hj : j ≤ q)
    (hv : Continuous (Function.uncurry v)) (hvsm : ∀ r, SmoothSlice (v r))
    (hdiv : ∀ r, divergenceX (v r) = 0)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (ht : σ ≤ t) (hprev : ∀ m ∈ Finset.Ico i j, s m ≤ σ) (ω : ℤ → ℝ) :
    sliceNorm L d 3 ∞
      (∑ m ∈ Finset.Ico i j, ω m • transportedAtom L r₀ v (s i) σ s Y σ t m) ≤
        ENNReal.ofReal (weightVariation i j hij ω * (C * Real.exp (-(rate*(t-σ))))) := by
  have hsub := Finset.Ico_subset_Ico hi hj
  have hmem : i ∈ Finset.Ico i j := Finset.mem_Ico.mpr ⟨le_rfl,hij⟩
  exact h.with_variation hC hi hij hj (transportOn_of_global hv hvsm hdiv _ _)
    (right_mem_Icc.mpr (hprev i hmem)) ht
    (fun m h => ⟨hm (hsub hmem) (hsub h) (Finset.mem_Ico.mp h).1, hprev _ h⟩) hprev ω

end CriticalNS.Damped

end Shard_DampedIntervals

section Shard_DampedJoint

/-!
# Actual Residual Inputs for Lemma 3.3

The standalone lemma requires only that the finite projected mean vanish on each true band.
This suffices to center the heat-age response of the potential for every age, without requiring the residual itself to have zero mean.
-/

namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Set
open scoped ENNReal

variable {L d ℓ B A p c a b : ℝ}

private theorem residualPotential_initial_zero (hd : 0 < d) (hL : 0 < L) (ν : ℝ) {G : Residual}
    (he : residualBand hd hL G = 0) : residualPotential hd hL ν G 0 = 0 := by
  rw [residualBand, FiniteSymbol.physicalResidual,
    smul_eq_zero_iff_right (inv_ne_zero (pow_pos hL _).ne')] at he
  have hEq {m m' : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m) (hm' : FiniteSymbol m')
      (h : m = m') : hm.residual G = hm'.residual G := by subst m'; rfl
  have h : (finite_heatBandSymbol hd hL ν 0).residual G = 0 :=
    (hEq _ _ (heatBandSymbol_initial L d ν)).trans he
  rw [residualPotential, h, vectorPotential_zero, smul_zero]

private theorem residualPotential_coeff (hd : 0 < d) (hL : 0 < L) (ν t : ℝ) {G : Residual}
    (hf : forceNorm G ≠ ⊤) (k : Axis → ℤ) :
    sliceCoeff (residualPotential hd hL ν G t) k =
      Real.exp (-(frequencySquare k * (ν*t/L^2))) • sliceCoeff (residualPotential hd hL ν G 0) k := by
  obtain ⟨_, _, _, _, hu, _, he⟩ := forceNorm_density hf
  rw [residualPotential_force hd hL ν hu he]
  exact physicalPotential_coeff hd hL ν t hu k

private theorem smooth_residualPotential (hd : 0 < d) (hL : 0 < L) (ν t : ℝ) {G : Residual}
    (hf : forceNorm G ≠ ⊤) : SmoothSlice (residualPotential hd hL ν G t) :=
  (smooth_vectorPotential ((finite_heatBandSymbol hd hL ν t).smooth_residual_of_force
    (heatBandSymbol_zero _ _ _ _) hf)).smul _

private theorem weighted_heat_of_band {ι : Type} [Fintype ι] {w : ι → ℝ} {G : ι → Residual}
    (hd : 0 < d) (hL : 0 < L) (hf : ∀ i, forceNorm (G i) ≠ ⊤)
    (he : (∑ i, w i • residualBand hd hL (G i)) = 0) (ν s t : ℝ) :
    (∑ i, w i • residualInput hd hL ν s (G i) t) = 0 := by
  rw [← weighted_band] at he
  have h0 := residualPotential_initial_zero hd hL ν he
  rw [weighted_potential hd hL ν 0 w hf] at h0
  let F (t : ℝ) (i : ι) := w i • residualPotential hd hL ν (G i) t
  have hs (t : ℝ) (i : ι) : SmoothSlice (F t i) :=
    (smooth_residualPotential hd hL ν t (hf i)).smul _
  change (∑ i, F 0 i) = 0 at h0
  change (∑ i, F (t-s) i) = 0
  refine smoothSlice_ext_of_coeff (smoothSlice_sum _ fun i _ => hs _ i)
    (fun _ => contDiff_const) ?_
  intro k
  have hz : sliceCoeff 0 k = 0 := by
    simpa only [zero_smul, Complex.ofReal_zero] using sliceCoeff_smul 0 k 0
  have hcoeff := congrArg (fun f => sliceCoeff f k) h0
  change sliceCoeff (∑ i, F 0 i) k = sliceCoeff 0 k at hcoeff
  rw [sliceCoeff_sum (hs 0), hz] at hcoeff
  rw [sliceCoeff_sum (hs (t-s)), hz]
  let e := Real.exp (-(frequencySquare k * (ν*(t-s)/L^2)))
  have hc (i : ι) : sliceCoeff (F (t-s) i) k = e • sliceCoeff (F 0 i) k := by
    dsimp only [F, e]
    rw [sliceCoeff_smul, sliceCoeff_smul, residualPotential_coeff hd hL ν (t-s) (hf i)]
    exact smul_comm _ _ _
  simp_rw [hc, ← Finset.smul_sum, hcoeff, smul_zero]

abbrev Bands (L ℓ : ℝ) := ↥(retained L ℓ)

variable [Scale.Exponents]

@[expose] def coarseRadius (B d : ℝ) := B ^ (1 - Scale.α) * d

theorem coarseRadius_ge (hB : 1 ≤ B) (hd : 0 < d) : d ≤ coarseRadius B d :=
  le_mul_of_one_le_left hd.le (Real.one_le_rpow hB (by linarith [Scale.α_le_two_thirds]))

variable {o q : ℤ} {X : ↥(Finset.Ico o q) → Type} [∀ j, Fintype (X j)]
  {P : ∀ j, X j → ℝ} {G : ∀ j, X j → Residual} {v : Velocity} {s : ℤ → ℝ}

omit [∀ j, Fintype (X j)] in
@[expose] def dyadicInput (hL : 0 < L) (ℓ B : ℝ) (s : ℤ → ℝ) (G : ∀ j, X j → Residual)
    (j : ↥(Finset.Ico o q)) (l : X j) (w : Bands L ℓ) : ℝ → Slice :=
  residualInput (wavelength_pos hL w) hL (√B)⁻¹ (s j) (G j l)

/-! For a selected band, states the atomic inputs, the terminal-cell block bound, and all subsequent two-time conclusions. -/
@[expose] def JointBound (o q : ℤ) (L ℓ B A p : ℝ) (hc : c < 1/4)
    (v : Velocity) (a b : ℝ) (s : ℤ → ℝ) (w : Bands L ℓ) (Y : ℤ → ℝ → Slice) : Prop :=
  let D := selectionP (Finset.Ico o q).card B L ℓ
  let d := wavelength L w
  let r₀ := coarseRadius B d
  let rate := p / bandTime d (√B)⁻¹
  (∀ j ∈ Finset.Ico o q, HeatImpulse L d (√B)⁻¹ (s j) (A * Scale.τ B) (Y j)) ∧
  SelectedBlocks o (selectionDepth D) (Finset.Ico o q) L d r₀ 3 v a b s Y
    (blockCoefficient p hc * A * Real.log D ^ 10 * Scale.τ B * (d^2)⁻¹ * sigma d) rate ∧
  ChosenIntervals o q L d r₀ v s Y
    (intervalCoefficient p hc * A * Real.log D ^ 11 *
      (Scale.τ B * (d^2)⁻¹ * sigma d)) rate

/-- Public Lemma 3.3. The option type may vary with the cell, and band averages are checked only on the actual retained bands.
Given the old velocity, the selection depends only on an arbitrary window containing the true lattice points;
ChosenIntervals.all_times then provides arbitrary two-time bounds. -/
private theorem lemma_3_3 (hv : TransportOn v a b)
    (hB : 1 ≤ B) (hL : 0 < L) (hℓ : 0 < ℓ) (hA : 0 ≤ A)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hP : ∀ j l, 0 ≤ P j l) (hP' : ∀ j, ∑ l, P j l = 1)
    (hf : ∀ j l, forceNorm (G j l) ≤ ENNReal.ofReal (A * Scale.τ B))
    (hM : ∀ j l, stressNorm L (G j l) ≤ ENNReal.ofReal (A * Scale.τ B))
    (h0 : ∀ j, ∀ w : Bands L ℓ, (∑ l, P j l • residualBand
      (wavelength_pos hL w) hL (G j l)) = 0) :
    ∃ k : ∀ j, X j, ∀ w : Bands L ℓ, JointBound o q L ℓ B A p hc' v a b s w
      (selectedInput (dyadicInput hL ℓ B s G) k w) := by
  let I := Finset.Ico o q
  let d := fun w : Bands L ℓ => wavelength L w
  let Y := dyadicInput hL ℓ B s G
  let N := I.card
  let D := selectionP N B L ℓ
  let H := selectionDepth D
  have hB' := zero_lt_one.trans_le hB
  have hτ := Scale.τ_pos hB'
  have hν : 0 < (√B)⁻¹ := by positivity
  have hd (w : Bands L ℓ) := wavelength_pos hL (w : ℕ)
  have hr (w : Bands L ℓ) := coarseRadius_ge hB (hd w)
  have hY (j : ↥I) (l : X j) (w : Bands L ℓ) :
      HeatImpulse L (d w) (√B)⁻¹ (s j) (A * Scale.τ B) (Y j l w) :=
    heatImpulse_of_residual (hd w) hL _ _ (mul_nonneg hA hτ.le) (hf j l) (hM j l)
  have hz (j : ↥I) (w : Bands L ℓ) (t : ℝ) : (∑ l, P j l • Y j l w t) = 0 :=
    weighted_heat_of_band (hd w) hL
      (fun l => ((hf j l).trans_lt ENNReal.ofReal_lt_top).ne) (h0 j w) _ _ _
  obtain ⟨k,hk⟩ := hv.select_blocks (d := d) (r₀ := fun w => coarseRadius B (d w))
    hL hd hr hν hτ hA hp hc hc' hs hm hP hP' hY hz o H (6*H+1) (4*H)
  obtain ⟨hD,hN,hsize⟩ := selectionP_bounds hB'.le hL hℓ N
  refine ⟨k, fun w => ?_⟩
  have hy := selectedInput_heat hY k w
  have hcst := chosenConstant_log hL hℓ hsize hD hN hA hp hc' w
  have hsig := sigma_pos (hd w)
  have hb := (hk w).mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcst hτ.le)
      (inv_pos.mpr (pow_pos (hd w) 2)).le) hsig.le)
  refine ⟨hy, hb, ?_⟩
  rw [mul_assoc _ (Scale.τ B) _, mul_assoc _ (_ * _) (sigma _)] at hb
  exact SelectedBlocks.chosen_log hD hN hL (hd w) (hr w) hA hp hc'
    (mul_nonneg (mul_nonneg hτ.le (inv_pos.mpr (pow_pos (hd w) 2)).le) hsig.le)
    (div_pos hp (bandTime_pos (hd w) hν)).le hv.continuous hs
    (fun j hj => (hy j hj).smooth (hd w) hL) hb

/-- Connects to the zero-mean condition on the common test space for finitization, requiring only a single invocation of finitization. -/
private theorem lemma_3_3_tests (hv : TransportOn v a b)
    (hB : 1 ≤ B) (hL : 0 < L) (hℓ : 0 < ℓ) (hA : 0 ≤ A)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hP : ∀ j l, 0 ≤ P j l) (hP' : ∀ j, ∑ l, P j l = 1)
    (hf : ∀ j l, forceNorm (G j l) ≤ ENNReal.ofReal (A * Scale.τ B))
    (hM : ∀ j l, stressNorm L (G j l) ≤ ENNReal.ofReal (A * Scale.τ B))
    (h0 : ∀ j, ∀ φ ∈ bandTests (freqBall (ℓ/L) 2), (∑ l, P j l • G j l) φ = 0) :
    ∃ k : ∀ j, X j, ∀ w : Bands L ℓ, JointBound o q L ℓ B A p hc' v a b s w
      (selectedInput (dyadicInput hL ℓ B s G) k w) :=
  lemma_3_3 hv hB hL hℓ hA hp hc hc' hs hm hP hP' hf hM (fun j w =>
    weighted_band_center (wavelength_pos hL w) hL hℓ ((mem_retained hℓ).mp w.property) (h0 j))

end CriticalNS.Damped

end Shard_DampedJoint

section Shard_DampedAppliedPrefix

/-!
# Applying a Single Selection Under Both Time Schemes

Here none denotes no cutoff, while some T alters only the weight evaluated at the terminal time t.
The transport endpoint σ determines the active prefix, whereas the heat potential and weight remain at t.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Set MeasureTheory
open scoped ENNReal

variable {o q : ℤ} {L ℓ B A p c a b σ t : ℝ} {s : ℤ → ℝ} {v : Velocity}
  {Y : ℤ → ℝ → Slice} {T : Option ℝ} {hc : c < 1/4} {w : Bands L ℓ}

@[expose] def timeWeights (T : Option ℝ) (s : ℤ → ℝ) : ℤ → ℝ → ℝ :=
  T.elim (fun _ _ => 1) (fun r => timeWeight r s)

@[expose] def variationFactor (T : Option ℝ) : ℝ := T.elim 1 (fun _ => 2)

theorem variationFactor_bounds (T : Option ℝ) : 1 ≤ variationFactor T ∧ variationFactor T ≤ 2 := by
  cases T <;> norm_num [variationFactor]

theorem timeWeights_smooth (T : Option ℝ) (s : ℤ → ℝ) (j : ℤ) :
    ContDiff ℝ 1 (timeWeights T s j) := by
  cases T with
  | none => exact contDiff_const
  | some r => exact contDiff_timeWeight r s j

theorem timeWeights_self (T : Option ℝ) (s : ℤ → ℝ) (j : ℤ) :
    timeWeights T s j (s j) = 1 := by
  cases T with
  | none => rfl
  | some r => exact timeWeight_self r s j

private theorem abs_timeWeights_le (T : Option ℝ) (s : ℤ → ℝ) (j : ℤ) (t : ℝ) :
    |timeWeights T s j t| ≤ 1 := by
  cases T with
  | none => exact abs_one.le
  | some r => exact abs_timeWeight_le r s j t

private theorem abelMass_timeWeights (hT : ∀ r ∈ T, 0 < r)
    (hs : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ)) (t : ℝ) :
    abelMass o q (fun j => timeWeights T s j t) ≤ variationFactor T := by
  cases T with
  | none => exact abelMass_free o q
  | some r => exact abelMass_timeWeight (hT r (by simp)) hs t

@[expose] def stepTopConstant (P A p : ℝ) (hc : c < 1/4) (T : Option ℝ) : ℝ :=
  prefixTopConstant (selectionDepth P) 3
    (blockCoefficient p hc * A * Real.log P ^ 10) (variationFactor T)

theorem stepTopConstant_nonneg (P : ℝ) (hA : 0 ≤ A) (hp : 0 < p)
    (hc : c < 1/4) (T : Option ℝ) : 0 ≤ stepTopConstant P A p hc T := by
  have hb := blockCoefficient_nonneg hp hc
  exact prefixTopConstant_nonneg (by positivity)
    (zero_le_one.trans (variationFactor_bounds T).1) _ _

private theorem stepTopConstant_le {P : ℝ} (hP : 4 ≤ P) (hA : 0 ≤ A) (hp : 0 < p)
    (hc : c < 1/4) (T : Option ℝ) :
    stepTopConstant P A p hc T ≤ intervalCoefficient p hc * A * Real.log P ^ 11 := by
  have hb := blockCoefficient_nonneg hp hc
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hl := Real.log_pos (by linarith : 1 < P)
  unfold stepTopConstant prefixTopConstant
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (variationFactor_bounds T).2 (selectionDepth_add_one hP)
      (by positivity) zero_le_two) ENNReal.toReal_nonneg) (by positivity)).trans_eq ?_
  unfold intervalCoefficient
  ring

theorem JointBound.distribution (h : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (T : Option ℝ) (l : List Axis) (x : Torus) :
    let I := Finset.Ico o q
    let r₀ := coarseRadius B (wavelength L w)
    let P := fun r => partialsSlice l (prefixSolution L r₀ v a b I s (timeWeights T s) Y r r) x
    let D := fun r => partialsSlice l (prefixSlope (√B)⁻¹ L r₀ v a b I s (timeWeights T s) Y r) x
    IntegrableOn P (Icc a b) ∧ IntegrableOn D (Icc a b) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ b = 0 →
        (∫ r in Icc a b, φ r • D r + deriv φ r • P r) =
          ∑ j ∈ I, φ (s j) • partialsSlice l (Y j (s j)) x := by
  have hd := wavelength_pos hL w
  exact prefix_distribution hd hL (hd.trans_le (coarseRadius_ge hB hd)) hv.continuous hs
    (R := fun _ => A * Scale.τ B) h.1 (fun j _ => timeWeights_smooth T s j)
    (fun j _ => timeWeights_self T s j) l x

theorem JointBound.top (h : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : 0 < ℓ)
    (hA : 0 ≤ A) (hp : 0 < p) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hT : ∀ r ∈ T, 0 < r) (hσ : σ ∈ Icc a b) (ht : σ ≤ t) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let H := prefixSolution L (coarseRadius B d) v a b I s (timeWeights T s) Y σ t
    let P := stepTopConstant (selectionP I.card B L ℓ) A p hc T
    SmoothSlice H ∧ sliceNorm L d 3 ∞ H ≤
      ENNReal.ofReal (P * Scale.τ B * (d^2)⁻¹ * sigma d *
        Real.exp (-(p / bandTime d (√B)⁻¹ * (t-σ)))) := by
  have hB' := zero_lt_one.trans_le hB
  have hd := wavelength_pos hL w
  have hcst := blockCoefficient_nonneg hp hc
  obtain ⟨hD,hN,_⟩ := selectionP_bounds hB'.le hL hℓ (Finset.Ico o q).card
  exact hv.prefix_Ainf hB' hL hd (coarseRadius_ge hB hd) (by decide : 3 ≤ 6)
    hσ ht (by positivity) hp.le h.2.1 ho (selection_grid_covers (by linarith) hN) hm
    (fun j hj _ => hs j hj) (fun j hj _ => (h.1 j hj).smooth hd hL t)
    (fun _ _ hr _ => abelMass_timeWeights hT
      (hm.mono (Finset.coe_subset.mpr (Finset.Ico_subset_Ico le_rfl hr))) t)


variable {γ z : ℝ}

theorem JointBound.one (h : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-γ) ≤ ℓ)
    (hA : 0 ≤ A) (hc₀ : 0 < c) (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (T : Option ℝ) (hσ : σ ∈ Icc a b) (ht : σ ≤ t) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let H := prefixSolution L (coarseRadius B d) v a b I s (timeWeights T s) Y σ t
    SmoothSlice H ∧ sliceNorm L d 3 1 H ≤ ENNReal.ofReal
      (prefixOneConstant B γ A 1 hc 3 * (√B * d^3 * sigma d) *
        Real.exp (-(c / bandTime d (√B)⁻¹ * (t-σ)))) := by
  have hB' := zero_lt_one.trans_le hB
  have hℓ' := (Real.rpow_pos_of_pos hB' _).trans_le hℓ
  have hd := wavelength_pos hL w
  exact hv.prefix_Aone hL hB' (hℓ.trans ((mem_retained hℓ').mp w.property))
    (coarseRadius_ge hB hd) (by decide : 3 ≤ 6) hσ ht (fun j hj _ => hs j hj)
    hsp hc₀ hc hA zero_le_one (fun j _ _ => abs_timeWeights_le T s j t)
    (fun j hj _ => h.1 j hj)

/-! Interpolation constant for both endpoints over the same option family; z is the free splitting parameter in the pairing estimate. -/
@[expose] def selectedCommutatorConstant (B γ D A p : ℝ) (hc : c < 1/4) (T : Option ℝ) (z : ℝ) : ℝ :=
  commutatorConstant 1 z *
    (stepTopConstant D A p hc T ^ (2/3 : ℝ) * prefixOneConstant B γ A 1 hc 3 ^ (1/3 : ℝ))

theorem selectedCommutatorConstant_nonneg (hB : 0 < B) (hA : 0 ≤ A) (hp : 0 < p)
    (hc₀ : 0 < c) (hc : c < 1/4) (hz : 0 < z) (γ D : ℝ) (T : Option ℝ) :
    0 ≤ selectedCommutatorConstant B γ D A p hc T z := by
  have hu := stepTopConstant_nonneg D hA hp hc T
  have ha := prefixOneConstant_nonneg hB hA zero_le_one hc₀ hc γ 3
  have hm := commutatorConstant_nonneg 1 hz.le
  unfold selectedCommutatorConstant
  positivity

theorem JointBound.commutator (h : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-γ) ≤ ℓ)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (hz : 0 < z) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hT : ∀ r ∈ T, 0 < r) (ht : t ∈ Icc a b)
    (hΔ : ∀ r ∈ Icc a t, L * (∫ x, ‖laplacianSlice (v r) x‖ ∂dx) ≤ √B) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let E := commutatorError (√B)⁻¹ L (coarseRadius B d) v a b I s (timeWeights T s) Y t
    let C := selectedCommutatorConstant B γ (selectionP I.card B L ℓ) A p hc T z
    sliceNorm L d 1 1 E ≤ ENNReal.ofReal
      (C * commutatorScale B d (3/2) * heatWindow d (√B)⁻¹ ((2*p+c)/3) a t) := by
  have hB' := zero_lt_one.trans_le hB
  have hℓ' := (Real.rpow_pos_of_pos hB' _).trans_le hℓ
  have hd := wavelength_pos hL w
  exact hv.commutator_heat_impulses hL hB' (hℓ.trans ((mem_retained hℓ').mp w.property))
    (coarseRadius_ge hB hd) hz (by decide : 2 + 1 ≤ 6) ht (fun j hj _ => (hs j hj).1) hsp hΔ
    hA zero_le_one (stepTopConstant_nonneg _ hA hp hc T) hc₀ hc (by positivity : 0 < (2*p+c)/3)
    (fun j _ _ => abs_timeWeights_le T s j t) (fun j hj _ => h.1 j hj)
    (fun r hr => (h.top hv hB hL hℓ' hA hp ho hs hm hT
      (σ := r) ⟨hr.1,hr.2.trans ht.2⟩ hr.2).2)


/-- Retains the true uniform power for the commutator term, with an extra loss of d⁻¹ on the first-order physical derivative. -/
private theorem JointBound.commutator_public (h : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (hz : 0 < z) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hT : ∀ r ∈ T, 0 < r) (ht : t ∈ Icc a b)
    (hΔ : ∀ r ∈ Icc a t, L * (∫ x, ‖laplacianSlice (v r) x‖ ∂dx) ≤ √B) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let E := commutatorError (√B)⁻¹ L (coarseRadius B d) v a b I s (timeWeights T s) Y t
    let C := selectedCommutatorConstant B Scale.γ₂ (selectionP I.card B L ℓ) A p hc T z
    sliceNorm L d 1 1 E ≤ ENNReal.ofReal
      (C * B ^ (-Scale.commutatorDecay) * ((2 * p + c) / 3)⁻¹) ∧
    ENNReal.ofReal d⁻¹ * sliceNorm L d 1 1 E ≤ ENNReal.ofReal
      (C * B ^ (-Scale.commutatorForceDecay) * ((2 * p + c) / 3)⁻¹) := by
  have hB' := zero_lt_one.trans_le hB
  have hℓ' := (Real.rpow_pos_of_pos hB' _).trans_le hℓ
  exact commutator_public_bound hB' (hℓ.trans ((mem_retained hℓ').mp w.property))
    (by positivity : 0 < (2*p+c)/3)
    (selectedCommutatorConstant_nonneg hB' hA hp hc₀ hc hz _ _ T)
    (h.commutator hv hB hL hℓ hA hp hc₀ hz ho hs hm hsp hT ht hΔ)

end CriticalNS.Damped

end Shard_DampedAppliedPrefix

section Shard_DampedGeometric

/-!
# Summing Square Roots of Odd Inverse Wavelengths in Energy Bounds

Any finite subfamily is bounded directly by its final wavelength. Exact geometric factors are preserved;
each additional spatial derivative multiplies the common ratio by two, independently of the number of retained bands.
-/

namespace CriticalNS.Damped

variable {b L ℓ d : ℝ}

private theorem sqrt_band_step {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (j : ℕ) :
    √(1 / (b * (d/2)^(2*j+1))) =
      (2^j * √2) * √(1 / (b * d^(2*j+1))) := by
  have h_eq : 1 / (b * (d / 2) ^ (2 * j + 1)) =
      (2 ^ j * √2) ^ 2 * (1 / (b * d ^ (2 * j + 1))) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have h2 : (2 : ℝ) ^ (2 * j + 1) = (2 ^ j) ^ 2 * 2 := by
      rw [two_mul, pow_add, pow_add, pow_one]
      ring
    rw [h2]
    field_simp
  rw [h_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

@[expose] def sqrtBandFactor (j : ℕ) := 2^j * √2 / (2^j * √2 - 1)

private theorem sqrt_band_ratio (j : ℕ) : 1 < 2^j * √2 := by
  have h₂ : 1 < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  exact h₂.trans_le (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (by norm_num)))

theorem sqrtBandFactor_pos (j : ℕ) : 0 < sqrtBandFactor j :=
  div_pos (zero_lt_one.trans (sqrt_band_ratio j)) (sub_pos.mpr (sqrt_band_ratio j))

private theorem sqrt_band_square (hb : 0 < b) (hd : 0 < d) (j : ℕ) :
    (sqrtBandFactor j * √(1 / (b * d^(2*j+1)))) ^ 2 =
      (sqrtBandFactor j)^2 * (1 / (b * d^(2*j+1))) := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]

private theorem sum_sqrt_subfamily (hb : 0 < b) (hL : 0 < L) (hℓ : 0 < ℓ) (j : ℕ)
    {J : Finset ℕ} (hJ : ∀ i ∈ J, ℓ ≤ wavelength L i) :
    ∑ i ∈ J, √(1/(b*(wavelength L i)^(2*j+1))) ≤
      sqrtBandFactor j * √(1/(b*ℓ^(2*j+1))) := by
  refine sum_geometric_rising (sqrt_band_ratio j) (fun _ => Real.sqrt_nonneg _)
    (fun i => ?_) (Real.sqrt_nonneg _) (fun i hi => ?_)
  · rw [wavelength_succ,sqrt_band_step hb (wavelength_pos hL i)]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ.le (hJ i hi) _) hb.le))

private theorem sum_sqrt_bands (hb : 0 < b) (hL : 0 < L) (hℓ : 0 < ℓ) (j : ℕ) :
    ∑ w : Bands L ℓ, √(1/(b*(wavelength L w)^(2*j+1))) ≤
      sqrtBandFactor j * √(1/(b*ℓ^(2*j+1))) := by
  rw [Finset.sum_coe_sort (retained L ℓ)
    (fun i => √(1/(b*(wavelength L i)^(2*j+1))))]
  exact sum_sqrt_subfamily hb hL hℓ j fun _ hi => (mem_retained hℓ).mp hi

theorem sum_sqrt_bands_sq (hb : 0 < b) (hL : 0 < L) (hℓ : 0 < ℓ) (j : ℕ) :
    (∑ w : Bands L ℓ, √(1/(b*(wavelength L w)^(2*j+1))))^2 ≤
      (sqrtBandFactor j)^2 * (1/(b*ℓ^(2*j+1))) := by
  rw [← sqrt_band_square hb hℓ]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    (sum_sqrt_bands hb hL hℓ j) 2

@[expose] def inverseBandFactor (n : ℕ) : ℝ := 2^n / (2^n - 1)

theorem inverseBandFactor_pos {n : ℕ} (hn : 0 < n) : 0 < inverseBandFactor n :=
  div_pos (by positivity) (sub_pos.mpr (one_lt_pow₀ (by norm_num) hn.ne'))

theorem sum_inv_bands (hL : 0 < L) (hℓ : 0 < ℓ) {n : ℕ} (hn : 0 < n) :
    ∑ w : Bands L ℓ, ((wavelength L w)^n)⁻¹ ≤ inverseBandFactor n * (ℓ^n)⁻¹ := by
  rw [Finset.sum_coe_sort (retained L ℓ) (fun i => ((wavelength L i)^n)⁻¹)]
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n => exact sum_retained_inv_pow hL hℓ n

end CriticalNS.Damped

end Shard_DampedGeometric

section Shard_FiniteJoint

/-! Obtain the finite inputs required for simultaneous selection directly from continuous full options, using the center of the primary law in each cell. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open scoped ENNReal
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {D ℓ B : ℝ} {μ : Measure X}
    [IsProbabilityMeasure μ] {q : X → Residual}

private theorem finite_centered (hD : 0 < D) (hℓ : 0 < ℓ) (hB : 0 ≤ B)
    (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (hf : ∀ x ∈ μ.support, forceNorm (q x) ≤ ENNReal.ofReal B)
    (hs : ∀ x ∈ μ.support, stressNorm D (q x) ≤ ENNReal.ofReal B) :
    let G := fun x => q x - meanResidual μ q hc
    ∃ (n : ℕ) (o : Fin n → X) (p : Fin n → ℝ),
      n ≤ Module.finrank ℝ (bandTests (freqBall (ℓ/D) 2)) + 1 ∧
      (∀ i, o i ∈ μ.support) ∧ (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, forceNorm (G (o i)) ≤ ENNReal.ofReal (2*B)) ∧
      (∀ i, stressNorm D (G (o i)) ≤ ENNReal.ofReal (2*B)) ∧
      ∀ φ ∈ bandTests (freqBall (ℓ/D) 2), (∑ i, p i • G (o i)) φ = 0 := by
  obtain ⟨n,o,p,hn,ho,hp,ht,hc₀,_⟩ := finite_band_options (q := q) (μ := μ)
    (G := meanResidual μ q hc) hD hℓ hc (fun _ => rfl)
  have hf' : ∀ᵐ x ∂μ, forceNorm (q x) ≤ ENNReal.ofReal B :=
    (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).mono hf
  have hs' : ∀ᵐ x ∂μ, stressNorm D (q x) ≤ ENNReal.ofReal B :=
    (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).mono hs
  exact ⟨n,o,p,hn,ho,hp,ht,
    fun i => center_dualSize hc hB hf' (hf _ (ho i)),
    fun i => center_dualSize hc hB hs' (hs _ (ho i)),hc₀⟩


section Families
variable [Scale.Exponents] {o q₀ : ℤ} {Z : ↥(Finset.Ico o q₀) → Type}
    [∀ j, TopologicalSpace (Z j)] [∀ j, CompactSpace (Z j)] [∀ j, SecondCountableTopology (Z j)]
    [∀ j, MeasurableSpace (Z j)] [∀ j, OpensMeasurableSpace (Z j)]
    {ν : ∀ j, Measure (Z j)} [∀ j, IsProbabilityMeasure (ν j)]
    {F : ∀ j, Z j → Residual} {s : ℤ → ℝ} {v : Velocity} {a b c p A : ℝ}

theorem select_supported (hv : TransportOn v a b)
    (hB : 1 ≤ B) (hD : 0 < D) (hℓ : 0 < ℓ) (hA : 0 ≤ A)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hs : ∀ j ∈ Finset.Ico o q₀, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q₀) : Set ℤ))
    (hcont : ∀ j (φ : SpatialTest), Continuous fun x => F j x φ)
    (hf : ∀ j x, x ∈ (ν j).support → forceNorm (F j x) ≤ ENNReal.ofReal (A * Scale.τ B))
    (hM : ∀ j x, x ∈ (ν j).support → stressNorm D (F j x) ≤ ENNReal.ofReal (A * Scale.τ B)) :
    let G := fun j x => F j x - meanResidual (ν j) (F j) (hcont j)
    ∃ k : ∀ j, Z j, (∀ j, k j ∈ (ν j).support) ∧
      (∀ j, forceNorm (G j (k j)) ≤ ENNReal.ofReal (2*A*Scale.τ B)) ∧
      (∀ j, stressNorm D (G j (k j)) ≤ ENNReal.ofReal (2*A*Scale.τ B)) ∧
      ∀ w : Bands D ℓ, JointBound o q₀ D ℓ B (2*A) p hc' v a b s w
        (selectedInput (dyadicInput hD ℓ B s G) k w) := by
  intro G
  have ht := Scale.τ_pos (zero_lt_one.trans_le hB)
  have h (j : ↥(Finset.Ico o q₀)) :=
    finite_centered (μ := ν j) hD hℓ (mul_nonneg hA ht.le) (hcont j) (hf j) (hM j)
  simp only [← mul_assoc 2 A] at h
  choose n r P hn hr hP hP' hf' hM' hzero using h
  obtain ⟨k,hk⟩ := lemma_3_3_tests (G := fun j i => G j (r j i)) (P := P) hv hB hD hℓ
    (mul_nonneg (by norm_num) hA) hp hc hc' hs hm (fun j i => (hP j i).le) hP' hf' hM' hzero
  exact ⟨fun j => r j (k j), fun j => hr j (k j), fun j => hf' j (k j),
    fun j => hM' j (k j),hk⟩

end Families

end CriticalNS.Scheme

end Shard_FiniteJoint

section Shard_DampedPrimitive

/-!
# Strong-Form Primitives with Temporal Atoms

Applying the fundamental theorem of calculus on subintervals to each partial derivative retains the left endpoint and atoms activated at the current time;
upon cancellation, the true value of the potential agrees everywhere with the integral primitive.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier MeasureTheory Set
open scoped ENNReal

variable {a b t : ℝ}

private theorem weighted_atom_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s : ℝ} {w : ℝ → ℝ} {X H : ℝ → E}
    (hs : s ∈ Icc a b) (hH : ContinuousOn H (Icc a b))
    (hX : ∀ r ∈ Icc a b, HasDerivWithinAt X (H r) (Icc a b) r)
    (hw : ContDiff ℝ 1 w) (hw₀ : w s = 1) :
    let Q := fun r => (-w r) • H r + (-deriv w r) • X r
    ContinuousOn Q (Icc a b) ∧ ∀ t ∈ Icc s b,
      (∫ r in Icc s t, Q r) = (-w t) • X t + X s := by
  let Q (r : ℝ) := (-w r) • H r + (-deriv w r) • X r
  let P (r : ℝ) := (-w r) • X r
  have hc : ContinuousOn X (Icc a b) := fun r hr => (hX r hr).continuousWithinAt
  have hQ : ContinuousOn Q (Icc a b) := (hw.continuous.continuousOn.neg.smul hH).add
    (hw.continuous_deriv_one.continuousOn.neg.smul hc)
  have hP (r : ℝ) (hr : r ∈ Icc a b) : HasDerivWithinAt P (Q r) (Icc a b) r :=
    ((hw.differentiable one_ne_zero r).hasDerivAt.hasDerivWithinAt.neg).smul (hX r hr)
  refine ⟨hQ,fun t ht => ?_⟩
  have sub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hp : ContinuousOn P (Icc s t) := (hw.continuous.continuousOn.neg.smul hc).mono sub
  have hi : IntervalIntegrable Q volume s t :=
    (hQ.mono (by rw [uIcc_of_le ht.1]; exact sub)).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hp
    (fun r hr => ((hP r (sub (mem_Icc_of_Ioo hr))).mono sub).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)) hi
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1, he]
  simp [P, hw₀]

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {ω : ι → ℝ → ℝ} {Y : ι → ℝ → Slice}
  {L r₀ d ν : ℝ} {v : Velocity}

theorem prefix_primitive {R : ι → ℝ}
    (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hY : ∀ j ∈ I, HeatImpulse L d ν (s j) (R j) (Y j))
    (hw : ∀ j ∈ I, ContDiff ℝ 1 (ω j)) (hw₀ : ∀ j ∈ I, ω j (s j) = 1)
    (ht : t ∈ Icc a b) (l : List Axis) (x : Torus) :
    (∫ r in Ioc a t, partialsSlice l (prefixSlope ν L r₀ v a b I s ω Y r) x) =
      partialsSlice l (prefixSolution L r₀ v a b I s ω Y t t) x +
        ∑ j ∈ I.filter (fun j => s j ≤ t), partialsSlice l (Y j (s j)) x := by
  let X (j : ι) (r : ℝ) := partialsSlice l
    (solution L (retained L r₀) (wavelength L) v a b r (s j) (Y j r)) x
  let H (j : ι) (r : ℝ) := partialsSlice l (solutionSlope ν L r₀ v a b r (s j) (Y j r)) x
  let Q (j : ι) (r : ℝ) := (-ω j r) • H j r + (-deriv (ω j) r) • X j r
  have he (j : ι) (hj : j ∈ I) : ContinuousOn (Q j) (Icc a b) ∧ ∀ u ∈ Icc (s j) b,
      (∫ r in Icc (s j) u, Q j r) = (-ω j u) • X j u + X j (s j) := by
    obtain ⟨hH,hX⟩ := (hY j hj).solution_deriv hd hL h₀ hv (hs j hj) l x
    exact weighted_atom_primitive (hs j hj) hH hX (hw j hj) (hw₀ j hj)
  have hf (r : ℝ) (j : ι) (hj : j ∈ I) := (hY j hj).smooth hd hL r
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  rw [← integral_Icc_eq_integral_Ioc, partialsSlice_prefixSolution hL h₀ hv ht hs (hf _) ω,
    ← Finset.sum_add_distrib]
  refine Eq.trans (setIntegral_congr_fun (g := fun r => ∑ j ∈ I.filter (fun j => s j ≤ r), Q j r)
    measurableSet_Icc fun r hr => partialsSlice_prefixSlope hL h₀ hv (sub hr) hs (hf r) ω ν l x) ?_
  rw [integral_time_prefix (s := s) (G := Q) (fun j hj => (hs j hj).1)
    (fun j hj => (he j hj).1.mono sub)]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hi,hjt⟩ := Finset.mem_filter.mp hj
  rw [(he j hi).2 t ⟨hjt,ht.2⟩]
  unfold X
  rw [dyadic_solution_self hL h₀ hv (hs j hi)]

end CriticalNS.Damped

end Shard_DampedPrimitive

section Shard_DampedProduct

/-!
# First-Order Norm of the Physical Damping Product

Derivatives hitting the envelope use its true minimum wavelength r₀, retaining the factor d/r₀.
Ordered derivatives of the product of the potential and the envelope are paired once against total mass.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory
open scoped ENNReal

variable {L d r₀ t r C B U A z : ℝ} {m : Torus → ℝ} {f : Slice} {v : Velocity}

theorem smooth_scalar_product (hm : SmoothScalar m) (hf : SmoothSlice f) :
    SmoothSlice (m • f) :=
  fun i => ContDiff.mul hm (hf i)

private theorem partialSlice_product (hm : SmoothScalar m) (hf : SmoothSlice f) (j : Axis) :
    partialSlice j (m • f) = (partialX j m) • f + m • partialSlice j f := by
  ext x i
  rw [partialSlice_apply]
  exact partialX_mul hm (hf i) j x

private theorem words_one : words 1 = insert [] (Finset.univ.image (fun j : Axis => [j])) := by
  ext l
  cases l with
  | nil => simp
  | cons j l =>
    cases l with
    | nil => simp
    | cons => simp

theorem jetMass_one (r : ℝ) (f : Slice) (x : Torus) :
    jetMass r 1 (fun j => partialsSlice j f) x =
      ‖f x‖ + ∑ i, ‖r • partialSlice i f x‖ := by
  rw [jetMass, words_one, Finset.sum_insert (by simp), Finset.sum_image]
  · simp
  · intro i _ j _ h
    simpa using h

theorem jetMass_one_le (r : ℝ) (f : Slice) (x : Torus) :
    ‖f x‖ ≤ jetMass r 1 (fun j => partialsSlice j f) x := by
  rw [jetMass_one]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem jetMass_product (hm : SmoothScalar m) (hf : SmoothSlice f) (r : ℝ) (x : Torus) :
    jetMass r 1 (fun j => partialsSlice j (m • f)) x ≤
      |m x| * jetMass r 1 (fun j => partialsSlice j f) x +
      (∑ i, |r * partialX i m x|) * ‖f x‖ := by
  have hsm (m : Torus → ℝ) (f : Slice) : (m • f) x = m x • f x := rfl
  rw [jetMass_one, jetMass_one, hsm, norm_smul, Real.norm_eq_abs, mul_add,
    add_assoc, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  rw [partialSlice_product hm hf, Pi.add_apply, hsm, hsm, smul_add,
    smul_smul, smul_comm r (m x), add_comm]
  exact (norm_add_le _ _).trans_eq (by simp only [norm_smul, Real.norm_eq_abs])

private theorem jetMass_product_le (hm : SmoothScalar m) (hf : SmoothSlice f) (hC : 0 ≤ C)
    (hb : ∀ i x, |r * partialX i m x| ≤ C * |m x|) (x : Torus) :
    jetMass r 1 (fun j => partialsSlice j (m • f)) x ≤
      (1+3*C) * jetMass r 1 (fun j y => m y • partialsSlice j f y) x := by
  have h : (∑ i, |r * partialX i m x|) ≤ 3 * (C * |m x|) := by
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using
      Finset.sum_le_card_nsmul Finset.univ _ (C * |m x|) (fun i _ => hb i x)
  rw [jetMass_smul (g := fun j => partialsSlice j f), norm_smul, Real.norm_eq_abs,
    Real.norm_of_nonneg (jetMass_nonneg _ _ _ _)]
  refine (jetMass_product hm hf r x).trans ((add_le_add le_rfl
    (mul_le_mul h (jetMass_one_le r f x) (norm_nonneg _) (by positivity))).trans_eq ?_)
  ring

private theorem sliceNorm_product (hL : 0 < L) (hd : 0 ≤ d) (hm : SmoothScalar m)
    (hf : SmoothSlice f) (hC : 0 ≤ C)
    (hb : ∀ i x, |d/L * partialX i m x| ≤ C * |m x|) :
    sliceNorm L d 1 1 (m • f) ≤ ENNReal.ofReal (1+3*C) *
      physicalNorm L d 1 1 (fun j x => m x • partialsSlice j f x) := by
  have hmf := smooth_scalar_product hm hf
  have hi (j : List Axis) (_ : j ∈ words 1) := (smooth_partialsSlice hmf j).integrable
  have hj (j : List Axis) (_ : j ∈ words 1) : Integrable (fun x => m x • partialsSlice j f x) dx :=
    (smooth_scalar_product hm (smooth_partialsSlice hf j)).integrable
  rw [sliceNorm, physicalNorm_one_jetMass hL hd hi, physicalNorm_one_jetMass hL hd hj,
    ← ENNReal.ofReal_mul (by positivity), mul_left_comm (1+3*C), ← integral_const_mul (1+3*C)]
  exact ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
    (integral_mono (jetMass_integrable _ hi) ((jetMass_integrable _ hj).const_mul _)
      (jetMass_product_le hm hf hC hb)) (pow_pos hL _).le

private theorem majorant_partial_bound (hL : 0 < L) (hd : 0 ≤ d) (h₀ : 0 < r₀)
    (v : Velocity) (t : ℝ) (i : Axis) (x : Torus) :
    |d/L * partialX i (majorant L r₀ v t) x| ≤
      (d/r₀ * envelopeCosts 36 4 0) * |majorant L r₀ v t x| := by
  have h := Scheme.actual_kernel.majorized hL h₀ (J := retained L r₀) (ρ := wavelength L)
    (fun j hj => (mem_retained h₀).mp hj) v 1 t (rep x)
  have he : totalEnvelope Scheme.positiveKernel L (retained L r₀) (wavelength L) v t =
      majorant L r₀ v t ∘ wrap := (funext (majorant_wrap L r₀ v t)).symm
  have hb := h.envelope i [] (by simp)
  have hjet := jet_wrap (g := majorant L r₀ v t) (G := majorant L r₀ v t ∘ wrap)
    (fun _ => rfl) (smooth_wrap (majorant_smooth hL r₀ v t)) (r₀/L) [i] (rep x)
  rw [jet_cons, jet_nil, List.length_singleton, pow_one, partials_cons, partials_nil, wrap_rep] at hjet
  rw [he, jet_nil, hjet, Function.comp_apply, wrap_rep] at hb
  rw [show d/L = d/r₀*(r₀/L) by field_simp, mul_assoc, abs_mul,
    abs_of_nonneg (div_nonneg hd h₀.le), abs_of_nonneg (majorant_nonneg hL _ _ _ _),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (div_nonneg hd h₀.le)

@[expose] def dampingTerm (L r₀ : ℝ) (v : Velocity) (t : ℝ) (f : Slice) : Slice :=
  fixedDamping • (majorant L r₀ v t • f)

@[expose] def dampingProductCost (d r₀ : ℝ) : ℝ :=
  fixedDamping * (1+3*(d/r₀ * envelopeCosts 36 4 0))

theorem fixedDamping_pos : 0 < fixedDamping :=
  zero_lt_one.trans_le (dampingCoeff_ge _ _ _)

theorem dampingProductCost_nonneg (hd : 0 ≤ d) (h₀ : 0 < r₀) :
    0 ≤ dampingProductCost d r₀ := by
  have h := envelopeCosts_nonneg 36 4 0
  have h' := fixedDamping_pos
  unfold dampingProductCost
  positivity

private theorem sliceNorm_damping (hL : 0 < L) (hd : 0 ≤ d) (h₀ : 0 < r₀)
    (v : Velocity) (t : ℝ) (hf : SmoothSlice f) :
    sliceNorm L d 1 1 (dampingTerm L r₀ v t f) ≤ ENNReal.ofReal (dampingProductCost d r₀) *
      physicalNorm L d 1 1 (fun j x => majorant L r₀ v t x • partialsSlice j f x) := by
  have hm := majorant_smooth hL r₀ v t
  rw [dampingTerm, sliceNorm_smul _ _ _ _ (smooth_scalar_product hm hf),
    abs_of_pos fixedDamping_pos, dampingProductCost, ENNReal.ofReal_mul fixedDamping_pos.le,
    mul_assoc]
  exact mul_le_mul_right (sliceNorm_product hL hd hm hf
    (mul_nonneg (div_nonneg hd h₀.le) (envelopeCosts_nonneg _ _ _))
    (majorant_partial_bound hL hd h₀ v t)) _

private theorem sliceNorm_damping_interpolation (hz : 0 < z) (hL : 0 < L) (hd : 0 ≤ d)
    (h₀ : 0 < r₀) (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B)
    (hf : SmoothSlice f) (hU : 0 ≤ U) (hA : 0 ≤ A)
    (htop : sliceNorm L d 1 ∞ f ≤ ENNReal.ofReal U)
    (hone : sliceNorm L d 1 1 f ≤ ENNReal.ofReal A) :
    sliceNorm L d 1 1 (dampingTerm L r₀ v t f) ≤
      ENNReal.ofReal (dampingProductCost d r₀ *
        ((midConstant*z + farConstant*(z^2)⁻¹) * √B * (U^(2/3 : ℝ) * A^(1/3 : ℝ)))) := by
  rw [ENNReal.ofReal_mul (dampingProductCost_nonneg hd h₀)]
  exact (sliceNorm_damping hL hd h₀ v t hf).trans (mul_le_mul_right
    (physicalNorm_interpolation hz hL hd h₀ hv hΔ (k := 1) (g := fun l => partialsSlice l f)
      (fun l _ => (smooth_partialsSlice hf l).integrable) hU hA htop hone) _)

private theorem sliceNorm_damping_balanced {P Q : ℝ} (hz : 0 < z) (hL : 0 < L)
    (hd : 0 < d) (h₀ : 0 < r₀) (hB : 0 < B) (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B) (hf : SmoothSlice f)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (htop : sliceNorm L d 3 ∞ f ≤ ENNReal.ofReal (P * Scale.τ B * (d^2)⁻¹ * sigma d))
    (hone : sliceNorm L d 3 1 f ≤ ENNReal.ofReal (Q * (√B * d^3 * sigma d))) :
    sliceNorm L d 1 1 (dampingTerm L r₀ v t f) ≤ ENNReal.ofReal
      (dampingProductCost d r₀ * balancedConstant z P Q * commutatorScale B d (3/2)) := by
  have hs := sigma_pos hd
  rw [Scale.τ_rpow hB] at htop
  rw [← mul_assoc Q, ← mul_assoc Q] at hone
  have he := sliceNorm_damping_interpolation hz hL hd.le h₀ hv hΔ hf
    (U := P * B ^ (-(3/2 : ℝ)) * (d^2)⁻¹ * sigma d)
    (A := Q * √B * d^3 * sigma d) (by positivity) (by positivity)
    ((sliceNorm_mono L le_rfl (by decide : 1 ≤ 3) _ _).trans htop)
    ((sliceNorm_mono L le_rfl (by decide : 1 ≤ 3) _ _).trans hone)
  rw [mul_assoc _ (√B), commutatorScale_interpolation hB hd hP hQ] at he
  simpa only [balancedConstant, mul_assoc] using he

open Set

variable {o q : ℤ} {ℓ p c a b γ : ℝ} {s : ℤ → ℝ} {Y : ℤ → ℝ → Slice}
  {T : Option ℝ} {hc : c < 1/4} {w : Bands L ℓ}

@[expose] def selectedDampingConstant (B γ d D A p : ℝ) (hc : c < 1/4) (T : Option ℝ) (z : ℝ) : ℝ :=
  dampingProductCost d (coarseRadius B d) *
    balancedConstant z (stepTopConstant D A p hc T) (prefixOneConstant B γ A 1 hc 3)

theorem selectedDampingConstant_nonneg (hB : 1 ≤ B) (hd : 0 < d) (hA : 0 ≤ A)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (hz : 0 < z) (γ D : ℝ) (T : Option ℝ) :
    0 ≤ selectedDampingConstant B γ d D A p hc T z :=
  mul_nonneg (dampingProductCost_nonneg hd.le (hd.trans_le (coarseRadius_ge hB hd)))
    (balancedConstant_nonneg hz.le (stepTopConstant_nonneg _ hA hp hc T)
      (prefixOneConstant_nonneg (zero_lt_one.trans_le hB) hA zero_le_one hc₀ hc γ 3))

theorem JointBound.damping (h : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-γ) ≤ ℓ)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (hz : 0 < z) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hT : ∀ r ∈ T, 0 < r) (ht : t ∈ Icc a b)
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let H := prefixSolution L (coarseRadius B d) v a b I s (timeWeights T s) Y t t
    let C := selectedDampingConstant B γ d (selectionP I.card B L ℓ) A p hc T z
    sliceNorm L d 1 1 (dampingTerm L (coarseRadius B d) v t H) ≤ ENNReal.ofReal
      (C * commutatorScale B d (3/2)) := by
  have hB' := zero_lt_one.trans_le hB
  have hℓ' := (Real.rpow_pos_of_pos hB' _).trans_le hℓ
  have hd := wavelength_pos hL w
  obtain ⟨hf,htop⟩ := h.top hv hB hL hℓ' hA hp ho hs hm hT ht le_rfl
  have hone := (h.one hv hB hL hℓ hA hc₀ hs hsp T ht le_rfl).2
  simp only [sub_self,mul_zero,neg_zero,Real.exp_zero,mul_one] at htop hone
  exact sliceNorm_damping_balanced hz hL hd (hd.trans_le (coarseRadius_ge hB hd)) hB'
    (hv.smooth t ht) hΔ hf (stepTopConstant_nonneg _ hA hp hc T)
    (prefixOneConstant_nonneg hB' hA zero_le_one hc₀ hc γ 3) htop hone


private theorem damping_public_bound {M : ℝ≥0∞}
    (hB : 0 < B) (hd : B ^ (-Scale.γ₂) ≤ d) (hC : 0 ≤ C)
    (h : M ≤ ENNReal.ofReal (C * commutatorScale B d (3 / 2))) :
    M ≤ ENNReal.ofReal (C * B ^ (-Scale.commutatorDecay)) ∧
    ENNReal.ofReal d⁻¹ * M ≤ ENNReal.ofReal (C * B ^ (-Scale.commutatorForceDecay)) := by
  obtain ⟨h₁, h₂⟩ := commutatorScale_public hB hd
  refine ⟨h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₁ hC)),
    (mul_le_mul_right h _).trans ?_⟩
  have hd' := (Real.rpow_pos_of_pos hB _).trans_le hd
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hd'.le), mul_left_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₂ hC)

private theorem JointBound.damping_public (h : JointBound o q L ℓ B A p hc v a b s w Y)
    (hv : TransportOn v a b) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hA : 0 ≤ A) (hp : 0 < p) (hc₀ : 0 < c) (hz : 0 < z) (ho : o ≤ q)
    (hs : ∀ j ∈ Finset.Ico o q, s j ∈ Icc a b)
    (hm : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hsp : Spaced (Finset.Ico o q) s (Scale.τ B))
    (hT : ∀ r ∈ T, 0 < r) (ht : t ∈ Icc a b)
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B) :
    let I := Finset.Ico o q
    let d := wavelength L w
    let H := prefixSolution L (coarseRadius B d) v a b I s (timeWeights T s) Y t t
    let C := selectedDampingConstant B Scale.γ₂ d (selectionP I.card B L ℓ) A p hc T z
    let E := dampingTerm L (coarseRadius B d) v t H
    sliceNorm L d 1 1 E ≤ ENNReal.ofReal (C * B ^ (-Scale.commutatorDecay)) ∧
    ENNReal.ofReal d⁻¹ * sliceNorm L d 1 1 E ≤ ENNReal.ofReal (C * B ^ (-Scale.commutatorForceDecay)) := by
  have hB' := zero_lt_one.trans_le hB
  have hℓ' := (Real.rpow_pos_of_pos hB' _).trans_le hℓ
  exact damping_public_bound hB' (hℓ.trans ((mem_retained hℓ').mp w.property))
    (selectedDampingConstant_nonneg hB (wavelength_pos hL w) hA hp hc₀ hc hz _ _ T)
    (h.damping hv hB hL hℓ hA hp hc₀ hz ho hs hm hsp hT ht hΔ)

end CriticalNS.Damped

end Shard_DampedProduct

section Shard_DampedTest

/-!
# Test Functions for Band-Limited Potentials

Each component of every spatial partial derivative of the potential at a fixed point is a common band-limited test function.
Using the curl cancels the two gradient corrections, avoiding the need to select a measurable force representative at each time.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {m : Freq → ℂ} {S : Finset Freq} {L d ℓ : ℝ} {G : Residual}

/-! The two second-order Leray-projection corrections cancel identically in the curl difference. -/
private theorem curl_order_symbol (m : Freq → ℂ) (i j k : Axis) :
    derivSymbol i (derivSymbol k (greenSymbol (derivSymbol j (greenSymbol m)))) =
    derivSymbol j (derivSymbol k (greenSymbol (derivSymbol i (greenSymbol m)))) := by
  funext n
  simp only [derivSymbol, greenSymbol]
  ring

private theorem potential_derivative_test (hm : FiniteSymbol m)
    (hzero : m 0 = 0) (hs : ∀ k ∉ S, m (-k) = 0) (l : List Axis) (x : Torus) (i : Axis) :
    ∃ φ ∈ bandTests S, ∀ G : Residual, forceNorm G ≠ ∞ →
      partialsSlice l (vectorPotential (hm.residual G)) x i = G φ := by
  let n := derivsSymbol l m
  have hn := hm.derivs l
  have hv (j : Axis) : FiniteSymbol (derivSymbol j (greenSymbol n)) := hn.green.deriv j
  let φ (j k : Axis) := projectTest (kernelTest (derivSymbol j (greenSymbol n)) x k)
    ((hv j).smooth_kernelTest x k)
  have hφ (j k : Axis) : φ j k ∈ bandTests S := by
    apply kernelTest_band (hv j)
    intro a ha
    rw [derivSymbol, greenSymbol, show n (-a) = 0 from derivsSymbol_zero_at (hs a ha) l,
      zero_div, mul_zero]
  refine ⟨φ (i+1) (i+2) - φ (i+2) (i+1), (bandTests S).sub_mem (hφ _ _) (hφ _ _), ?_⟩
  intro G hG
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density hG
  have heval (j k : Axis) : G (φ j k) =
      scalarDensity (derivSymbol j (greenSymbol n)) μ (fun y => u y k) x +
      ∑ a, scalarDensity (derivSymbol k (derivSymbol a
        (greenSymbol (derivSymbol j (greenSymbol n))))) μ (fun y => u y a) x := by
    have hz : derivSymbol j (greenSymbol n) 0 = 0 := by simp [derivSymbol]
    change (hv j).residual G x k = _
    rw [(hv j).residual_of_force hz hu he, (hv j).leray_density_apply hz hu]
  rw [hm.residual_of_force hzero hu he, vectorPotential_leray (hm.smooth_vectorDensity hu),
    partialsSlice_potential (hm.smooth_vectorDensity hu), hm.partials_vectorDensity hu,
    hn.potential_density_apply hu, map_sub, heval, heval]
  · simp_rw [curl_order_symbol n (i+2) (i+1)]
    ring

@[expose] def bandPotential (hd : 0 < d) (hL : 0 < L) (G : Residual) : Slice :=
  (L/L^3) • vectorPotential ((finite_bandSymbol (div_pos hd hL)).residual G)

theorem residualInput_self (hd : 0 < d) (hL : 0 < L) (ν s : ℝ) (G : Residual) :
    residualInput hd hL ν s G s = bandPotential hd hL G :=
  residualInput_at_time hd hL ν s G

private theorem potential_at_zero (hd : 0 < d) (hL : 0 < L) (ν : ℝ) (G : Residual) :
    residualPotential hd hL ν G 0 = bandPotential hd hL G := by
  simpa only [residualInput, sub_self] using residualInput_self hd hL ν 0 G

theorem smooth_bandPotential (hd : 0 < d) (hL : 0 < L) (hG : forceNorm G ≠ ∞) :
    SmoothSlice (bandPotential hd hL G) := by
  rw [← potential_at_zero hd hL 0]
  exact smooth_residualPotential hd hL 0 0 hG

theorem curl_bandPotential (hd : 0 < d) (hL : 0 < L) (hG : forceNorm G ≠ ∞) :
    L⁻¹ • curlX (bandPotential hd hL G) = residualBand hd hL G := by
  rw [← potential_at_zero hd hL 0]
  exact residualPotential_initial_curl hd hL 0 hG

private theorem bandPotential_test (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    (l : List Axis) (x : Torus) (i : Axis) :
    ∃ φ ∈ bandTests (freqBall (ℓ/L) 2), ∀ G : Residual, forceNorm G ≠ ∞ →
      partialsSlice l (bandPotential hd hL G) x i = G φ := by
  have hm := finite_bandSymbol (div_pos hd hL)
  obtain ⟨φ,hφ,he⟩ := potential_derivative_test hm (bandSymbol_zero _) (band_outside hL hℓ hle) l x i
  refine ⟨(L/L^3) • φ, (bandTests _).smul_mem _ hφ, fun G hG => ?_⟩
  have hs := hm.smooth_residual_of_force (bandSymbol_zero _) hG
  rw [bandPotential, partialsSlice_smul (smooth_vectorPotential hs), Pi.smul_apply,
    PiLp.smul_apply, he G hG, map_smul]

theorem bandPotential_eq (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    {H : Residual} (he : ∀ φ ∈ bandTests (freqBall (ℓ/L) 2), G φ = H φ) :
    bandPotential hd hL G = bandPotential hd hL H := by
  have hm := finite_bandSymbol (div_pos hd hL)
  have hc : hm.residual G = hm.residual H := by
    ext x i
    exact he _ (kernelTest_band hm (band_outside hL hℓ hle) x i)
  rw [bandPotential, bandPotential, hc]

private theorem bandPotential_zero (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    (he : ∀ φ ∈ bandTests (freqBall (ℓ/L) 2), G φ = 0) : bandPotential hd hL G = 0 := by
  rw [← potential_at_zero hd hL 0]
  exact residualPotential_initial_zero hd hL 0 (band_centered hd hL hℓ hle he)

/-- The short primitive is controlled solely by the total variation of the force, requiring neither a stress representative nor the σ gain. -/
theorem exists_bandPotential_constant (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ {L d R : ℝ} (hd : 0 < d) (hL : 0 < L) {G : Residual}, 0 ≤ R →
      forceNorm G ≤ ENNReal.ofReal R →
      sliceNorm L d k 1 (bandPotential hd hL G) ≤ ENNReal.ofReal (C * (R*d)) ∧
      sliceNorm L d k ∞ (bandPotential hd hL G) ≤ ENNReal.ofReal (C * (R*(d^2)⁻¹)) := by
  choose C hC hc using fun j => physicalPotential_estimates (by norm_num : (0:ℝ) < 1/4) 0 j
  refine ⟨∑ l ∈ words k, C l.length, Finset.sum_pos (fun l _ => hC _) ⟨[], by simp⟩, ?_⟩
  intro L d R hd hL G hR hf
  obtain ⟨μ, _, _, u, hu, hmass, he⟩ := forceNorm_density (hf.trans_lt ENNReal.ofReal_lt_top).ne
  have hm := hmass.trans_le (ENNReal.toReal_le_of_le_ofReal hR hf)
  rw [← potential_at_zero hd hL 0, residualPotential_force hd hL 0 hu he,
    ← physicalMixed_zero L (physicalPotential L d 0 μ u) 0, Finset.sum_mul, Finset.sum_mul]
  have hs := smooth_physicalMixed_potential hd hL 0 0 hu 0 []
  have hb (l : List Axis) := hc l.length 0 le_rfl l rfl hd hL (by norm_num : (0:ℝ) ≤ 0*0) hu
  constructor
  · apply sliceNorm_one_of_orders hL hd.le hs
    intro l _
    rw [physicalPartial_mixed_potential hd hL 0 0 hu]
    have h := (hb l).1
    simp only [heatFactor, pow_zero, mul_zero, neg_zero, Real.exp_zero, one_mul] at h
    refine (mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_left hm (by have := hC l.length; positivity)))
      (pow_nonneg hd.le _)).trans_eq ?_
    field_simp
  · apply sliceNorm_top_of_orders L hd.le hs
    intro l _ x
    rw [physicalPartial_mixed_potential hd hL 0 0 hu]
    have h := (hb l).2 x
    simp only [heatFactor, pow_zero, mul_zero, neg_zero, Real.exp_zero, one_mul] at h
    refine (mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_left hm (by have := hC l.length; positivity)))
      (pow_nonneg hd.le _)).trans_eq ?_
    field_simp

@[expose] def bandPotentialConstant (k : ℕ) := (exists_bandPotential_constant k).choose

theorem bandPotentialConstant_pos (k : ℕ) : 0 < bandPotentialConstant k :=
  (exists_bandPotential_constant k).choose_spec.1

theorem bandPotential_bound (k : ℕ) (hd : 0 < d) (hL : 0 < L) {R : ℝ} (hR : 0 ≤ R)
    (hf : forceNorm G ≤ ENNReal.ofReal R) :
    sliceNorm L d k 1 (bandPotential hd hL G) ≤ ENNReal.ofReal (bandPotentialConstant k * (R*d)) ∧
    sliceNorm L d k ∞ (bandPotential hd hL G) ≤
      ENNReal.ofReal (bandPotentialConstant k * (R*(d^2)⁻¹)) :=
  (exists_bandPotential_constant k).choose_spec.2 hd hL hR hf

end CriticalNS.Damped

end Shard_DampedTest

section Shard_DampedStrong

/-!
# From Zero-Initial-Data Integral Identities to Pointwise and Distributional Equations

Any Banach-space-valued primitive takes its true integral value at every time. This transfers continuity,
almost-everywhere time differentiability, and integration by parts with a right-endpoint term, without continuity of the right-hand side.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a b : ℝ} {P H Q K : ℝ → E}

structure TimePrimitive (P H : ℝ → E) (a b : ℝ) : Prop where
  integrable : IntegrableOn H (Icc a b)
  value : ∀ t ∈ Icc a b, P t = ∫ r in Ioc a t, H r

namespace TimePrimitive

theorem start (h : TimePrimitive P H a b) (hab : a ≤ b) : P a = 0 := by
  rw [h.value a ⟨le_rfl,hab⟩]
  simp

theorem continuous (h : TimePrimitive P H a b) : ContinuousOn P (Icc a b) :=
  (intervalIntegral.continuousOn_primitive h.integrable).congr h.value

theorem integrableOn (h : TimePrimitive P H a b) : IntegrableOn P (Icc a b) :=
  h.continuous.integrableOn_Icc

theorem part (h : TimePrimitive P H a b) {t : ℝ} (ht : t ∈ Icc a b) :
    IntegrableOn H (Ioc a t) :=
  h.integrable.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))

theorem interval (h : TimePrimitive P H a b) (hab : a ≤ b) :
    IntervalIntegrable H volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (h.part ⟨hab,le_rfl⟩)

theorem sub (h : TimePrimitive P H a b) (g : TimePrimitive Q K a b) :
    TimePrimitive (fun t => P t - Q t) (fun t => H t - K t) a b := by
  refine ⟨h.integrable.sub g.integrable,fun t ht => ?_⟩
  rw [h.value t ht, g.value t ht, integral_sub (h.part ht) (g.part ht)]

theorem add (h : TimePrimitive P H a b) (g : TimePrimitive Q K a b) :
    TimePrimitive (fun t => P t + Q t) (fun t => H t + K t) a b := by
  refine ⟨h.integrable.add g.integrable,fun t ht => ?_⟩
  rw [h.value t ht, g.value t ht, integral_add (h.part ht) (g.part ht)]

theorem sum {ι : Type*} {I : Finset ι} {P H : ι → ℝ → E}
    (h : ∀ j ∈ I, TimePrimitive (P j) (H j) a b) :
    TimePrimitive (fun t => ∑ j ∈ I, P j t) (fun t => ∑ j ∈ I, H j t) a b := by
  refine ⟨integrable_finsetSum _ (fun j hj => (h j hj).integrable),fun t ht => ?_⟩
  rw [integral_finsetSum _ (fun j hj => (h j hj).part ht)]
  exact Finset.sum_congr rfl fun j hj => (h j hj).value t ht

theorem map [CompleteSpace E] [CompleteSpace F] (h : TimePrimitive P H a b) (L : E →L[ℝ] F) :
    TimePrimitive (fun t => L (P t)) (fun t => L (H t)) a b := by
  refine ⟨L.integrable_comp h.integrable,fun t ht => ?_⟩
  rw [h.value t ht, L.integral_comp_comm (h.part ht)]

theorem congr (h : TimePrimitive P H a b) (he : EqOn P Q (Icc a b))
    (hf : H =ᵐ[volume.restrict (Icc a b)] K) : TimePrimitive Q K a b := by
  refine ⟨h.integrable.congr hf,fun t ht => ?_⟩
  rw [← he ht,h.value t ht]
  exact integral_congr_ae (ae_mono (Measure.restrict_mono
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl) hf)

theorem derivative [CompleteSpace E] (h : TimePrimitive P H a b) (hab : a ≤ b) :
    ∀ᵐ t, t ∈ Icc a b → HasDerivAt P (H t) t := by
  have hne : ∀ᵐ t : ℝ, t ≠ a ∧ t ≠ b := by
    exact Eventually.and (by simp [ae_iff]) (by simp [ae_iff])
  filter_upwards [(h.interval hab).ae_hasDerivAt_integral,hne] with t hd ht hmem
  rw [uIcc_of_le hab] at hd
  apply (hd hmem a ⟨le_rfl,hab⟩).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (lt_of_le_of_ne hmem.1 ht.1.symm)
    (lt_of_le_of_ne hmem.2 ht.2)] with u hu
  rw [h.value u hu, intervalIntegral.integral_of_le hu.1]

private theorem ac_real {P H : ℝ → ℝ} (h : TimePrimitive P H a b) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval P a b := by
  refine ((h.interval hab).absolutelyContinuousOnInterval_intervalIntegral
    (c := a) (by simp)).congr ?_
  rw [uIcc_of_le hab]
  intro t ht
  dsimp only
  rw [h.value t ht, intervalIntegral.integral_of_le ht.1]

private theorem parts_real {P H : ℝ → ℝ} (h : TimePrimitive P H a b) (hab : a ≤ b)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    (∫ t in Icc a b, φ t * H t + deriv φ t * P t) = φ b * P b := by
  have hp := (hφ.contDiffOn.absolutelyContinuousOnInterval).integral_deriv_mul_eq_sub (h.ac_real hab)
  rw [h.start hab, mul_zero, sub_zero] at hp
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, ← hp]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [h.derivative hab] with t hd ht
  rw [(hd (by rw [← uIcc_of_le hab]; exact uIoc_subset_uIcc ht)).deriv,add_comm]

theorem parts {P H : ℝ → Vec} (h : TimePrimitive P H a b) (hab : a ≤ b)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    (∫ t in Icc a b, φ t • H t + deriv φ t • P t) = φ b • P b := by
  have hi : IntegrableOn (fun t => φ t • H t + deriv φ t • P t) (Icc a b) :=
    (h.integrable.continuousOn_smul hφ.continuous.continuousOn isCompact_Icc).add
    (h.integrableOn.continuousOn_smul hφ.continuous_deriv_one.continuousOn isCompact_Icc)
  ext i
  let L := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
  change L (∫ t in Icc a b, φ t • H t + deriv φ t • P t) = L (φ b • P b)
  rw [← L.integral_comp_comm hi]
  simp only [map_add, map_smul, smul_eq_mul]
  exact (h.map L).parts_real hab hφ

theorem increment (h : TimePrimitive P H a b) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hle : s ≤ t) :
    P t - P s = ∫ r in Ioc s t, H r := by
  rw [h.value t ht,h.value s hs,← intervalIntegral.integral_of_le ht.1,
    ← intervalIntegral.integral_of_le hs.1, ← intervalIntegral.integral_of_le hle]
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr (h.part hs))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
      ((h.part ht).mono_set (Ioc_subset_Ioc hs.1 le_rfl)))).symm

theorem lipschitz (h : TimePrimitive P H a b) {C : ℝ≥0}
    (hC : ∀ᵐ t ∂volume.restrict (Icc a b), ‖H t‖ ≤ C) :
    LipschitzOnWith C P (Icc a b) := by
  have hd (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hle : s ≤ t) :
      dist (P t) (P s) ≤ C * dist t s := by
    rw [dist_eq_norm_sub, h.increment hs ht hle, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
    have sub : Ioc s t ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)
    have hC' := ae_mono (Measure.restrict_mono sub le_rfl) hC
    refine (norm_setIntegral_le_of_norm_le_const_ae (by simp) hC').trans_eq ?_
    rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hle)]
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro s hs t ht
  rcases le_total t s with hle|hle
  · exact hd _ _ ht hs hle
  rw [dist_comm,dist_comm s]
  exact hd _ _ hs ht hle

end TimePrimitive
end CriticalNS.Damped

end Shard_DampedStrong

section Shard_DampedIntegral

/-!
# Time-Measurable Band-Limited Sources and Definite Integrals

Measurability is required only on a fixed finite-spectrum test space. The action on each bounded time interval
is integrated on that subspace first and then extended to all test fields; this extension is used only for bounds,
and the integral against a band-limited potential is independent of the choice of extension.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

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

private theorem action_bound (h : BandSource S α β A F) (φ : SpatialTest) :
    ∀ᵐ r, ‖F r φ‖ ≤ A * ‖forceTest φ‖ := by
  simp only [Real.norm_eq_abs]
  exact h.bound.mono fun _ hr => dualSize_bound h.nonneg hr φ

theorem integrable (h : BandSource S α β A F)
    {φ : SpatialTest} (hφ : φ ∈ bandTests S) (a b : ℝ) :
    IntegrableOn (fun t => F t φ) (Ioc a b) :=
  IntegrableOn.of_bound (by simp) (h.measurable _ hφ).restrict _
    (ae_restrict_of_ae (h.action_bound φ))

@[expose] def actionIntegral (h : BandSource S α β A F) (a b : ℝ) : bandTests S →ₗ[ℝ] ℝ where
  toFun φ := ∫ t in Ioc a b, F t φ.val
  map_add' := by
    intro φ ψ
    simp only [Submodule.coe_add, map_add]
    exact integral_add (h.integrable φ.property a b) (h.integrable ψ.property a b)
  map_smul' := by
    intro c φ
    simp only [Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, integral_const_mul,
      RingHom.id_apply]

private theorem actionIntegral_bound (h : BandSource S α β A F) (a b : ℝ) (φ : bandTests S) :
    |h.actionIntegral a b φ| ≤ A * volume.real (Ioc a b ∩ Ioc α β) * ‖forceTest φ.val‖ := by
  have he : (fun t => F t φ.val) =ᵐ[volume] (Ioc α β).indicator (fun t => F t φ.val) := by
    filter_upwards [h.supported] with t ht
    by_cases hmem : t ∈ Ioc α β
    · rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem, ht hmem]
      rfl
  change |∫ t in Ioc a b, F t φ.val| ≤ _
  rw [integral_congr_ae (ae_restrict_of_ae he), setIntegral_indicator measurableSet_Ioc,
    ← Real.norm_eq_abs, mul_right_comm]
  exact norm_setIntegral_le_of_norm_le_const_ae
    ((measure_mono inter_subset_left).trans_lt (by simp)) (ae_restrict_of_ae (h.action_bound _))

private theorem extend_test_action {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (J : V →ₗ[ℝ] E) {U : Submodule ℝ V}
    (G : U →ₗ[ℝ] ℝ) (h : ∀ φ : U, |G φ| ≤ R * ‖J φ.val‖) :
    ∃ H : V →ₗ[ℝ] ℝ, (∀ φ : U, H φ.val = G φ) ∧ dualSize J H ≤ ENNReal.ofReal R := by
  let K := J.comp U.subtype
  have hb : dualSize K G ≤ ENNReal.ofReal R := dualSize_le_bound (J := K) (G := G) hR h
  obtain ⟨P,hP,hp⟩ := dualSize_extension_le hR hb
  let H : V →ₗ[ℝ] ℝ := P.toLinearMap.comp J
  have hH : dualSize J H ≤ ENNReal.ofReal ‖P‖ :=
    dualSize_le_rep (J := J) (G := H) (L := P) (fun _ => rfl)
  exact ⟨H,hP,hH.trans (ENNReal.ofReal_le_ofReal hp)⟩

theorem exists_integral (h : BandSource S α β A F) (a b : ℝ) :
    ∃ G : Residual,
      (∀ φ ∈ bandTests S, G φ = ∫ t in Ioc a b, F t φ) ∧
      forceNorm G ≤ ENNReal.ofReal (A * volume.real (Ioc a b ∩ Ioc α β)) := by
  have hm := mul_nonneg h.nonneg (measureReal_nonneg (μ := volume) (s := Ioc a b ∩ Ioc α β))
  obtain ⟨H,hH,hb⟩ := extend_test_action hm forceTest (U := bandTests S) (h.actionIntegral a b) (h.actionIntegral_bound a b)
  exact ⟨H,fun φ hφ => hH ⟨φ,hφ⟩,hb⟩

@[expose] def integral (h : BandSource S α β A F) (a b : ℝ) : Residual := (h.exists_integral a b).choose

theorem integral_apply (h : BandSource S α β A F) (a b : ℝ)
    {φ : SpatialTest} (hφ : φ ∈ bandTests S) :
    h.integral a b φ = ∫ t in Ioc a b, F t φ := (h.exists_integral a b).choose_spec.1 φ hφ

theorem integral_bound (h : BandSource S α β A F) (a b : ℝ) :
    forceNorm (h.integral a b) ≤ ENNReal.ofReal (A * volume.real (Ioc a b ∩ Ioc α β)) :=
  (h.exists_integral a b).choose_spec.2

theorem integral_finite (h : BandSource S α β A F) (a b : ℝ) :
    forceNorm (h.integral a b) ≠ ∞ := ((h.integral_bound a b).trans_lt ENNReal.ofReal_lt_top).ne

private theorem integral_mass (h : BandSource S α β A F) (a b : ℝ) :
    forceNorm (h.integral a b) ≤ ENNReal.ofReal (A * max (β-α) 0) := by
  refine (h.integral_bound a b).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left ?_ h.nonneg))
  rw [← Real.volume_real_Ioc]
  exact measureReal_mono inter_subset_right (by simp)

end BandSource

variable {L d ℓ : ℝ}

theorem integrable_of_components {μ : Measure ℝ} {g : ℝ → Vec}
    (h : ∀ i, Integrable (fun t => g t i) μ) : Integrable g μ := by
  have he (t : ℝ) : (∑ i, g t i • EuclideanSpace.single i (1:ℝ)) = g t := by
    ext j
    rw [show (∑ i, g t i • EuclideanSpace.single i (1:ℝ)) j =
      ∑ i, (g t i • EuclideanSpace.single i (1:ℝ)) j from
      map_sum (EuclideanSpace.proj j : Vec →L[ℝ] ℝ)
        (fun i => g t i • EuclideanSpace.single i (1:ℝ)) Finset.univ]
    simp
  exact (integrable_finsetSum Finset.univ (fun i _ => (h i).smul_const
    (EuclideanSpace.single i (1:ℝ)))).congr (Eventually.of_forall he)

namespace BandSource

theorem integrable_bandPotential (h : BandSource (freqBall (ℓ/L) 2) α β A F)
    (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d) (l : List Axis) (x : Torus)
    (a b : ℝ) :
    IntegrableOn (fun r => partialsSlice l (bandPotential hd hL (F r)) x) (Ioc a b) := by
  apply integrable_of_components
  intro i
  obtain ⟨φ,hφ,he⟩ := bandPotential_test hd hL hℓ hle l x i
  exact (h.integrable hφ a b).congr (ae_restrict_of_ae
    (h.finite_ae.mono fun r hr => (he _ hr).symm))

theorem integral_bandPotential (h : BandSource (freqBall (ℓ/L) 2) α β A F)
    (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d) (l : List Axis) (x : Torus)
    (a b : ℝ) :
    partialsSlice l (bandPotential hd hL (h.integral a b)) x =
    ∫ t in Ioc a b, partialsSlice l (bandPotential hd hL (F t)) x := by
  ext i
  obtain ⟨φ,hφ,he⟩ := bandPotential_test hd hL hℓ hle l x i
  rw [he _ (h.integral_finite _ _), integral_apply h _ _ hφ]
  let P := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
  change _ = P (∫ t in Ioc a b, partialsSlice l (bandPotential hd hL (F t)) x)
  rw [← P.integral_comp_comm (h.integrable_bandPotential hd hL hℓ hle l x a b)]
  exact integral_congr_ae (ae_restrict_of_ae (h.finite_ae.mono fun r hr => (he _ hr).symm))

theorem potential_disjoint (h : BandSource (freqBall (ℓ/L) 2) α β A F)
    (hd : 0 < d) (hL : 0 < L) (hℓ : 0 < ℓ) (hle : ℓ ≤ d)
    (he : Disjoint (Ioc a b) (Ioc α β)) :
    bandPotential hd hL (h.integral a b) = 0 := by
  refine bandPotential_zero hd hL hℓ hle fun φ hφ => ?_
  rw [h.integral_apply a b hφ]
  refine integral_eq_zero_of_ae ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
  filter_upwards [h.supported] with r hr hmem
  rw [hr (fun hmem' => Set.disjoint_left.mp he hmem hmem')]
  rfl

end BandSource
end CriticalNS.Damped

end Shard_DampedIntegral
