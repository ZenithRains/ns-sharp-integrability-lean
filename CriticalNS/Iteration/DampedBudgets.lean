module

public import CriticalNS.Correction.BogovskiiJets
public import CriticalNS.Correction.DampedEvolution
public import CriticalNS.Correction.LocalizedCorrection
public import CriticalNS.Correction.OrbitImpulses
import Mathlib.Analysis.Calculus.TangentCone.DimOne
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRightNhds
import CriticalNS.Correction.HarmonicAnnuli

/-!
# Joint Damped Masses, Logarithmic Budgets, Rotated PDEs, and Spatial Tests

Monograph chapter `CriticalNS.Iteration.DampedBudgets` consolidating 12 topological layer sections.
-/

public section
noncomputable section

open Set MeasureTheory CriticalNS.Fourier CriticalNS.Scheme Filter
open scoped Real RealInnerProductSpace NNReal

namespace CriticalNS.Bogovskii

/-!
## Bogovskii Rate Zero

The total integral of the derivative kernel vanishes. Differentiate the total mass along a bounded smooth path at unit radius,
and obtain the result for all positive radii by scaling.
-/

open Metric
open scoped ContDiff

theorem density_path_smooth {R : ℝ → ℝ} (hR : ∀ s, 0 < R s) (hc : ContDiff ℝ ∞ R) :
    ContDiff ℝ ∞ (fun p : ℝ × Vec => density (hR p.1) p.2) := by
  have he : (fun p : ℝ × Vec => density (hR p.1) p.2) =
      fun p => ((R p.1) ^ 3)⁻¹ * density zero_lt_one ((R p.1)⁻¹ • p.2) :=
    funext fun p => density_rescale (hR p.1) p.2
  rw [he]
  have hi : ContDiff ℝ ∞ (fun p : ℝ × Vec => R p.1) := hc.comp contDiff_fst
  exact ((hi.pow 3).inv fun p => pow_ne_zero _ (hR p.1).ne').mul
    ((density_smooth zero_lt_one).comp ((hi.inv fun p => (hR p.1).ne').smul contDiff_snd))

end CriticalNS.Bogovskii

namespace CriticalNS.Damped

open Chart

/-!
## Joint Budget for Zeroth- and First-Order Local Masses

Sum the velocity and three directional derivatives within a single norm. After weighting the distinct commutator terms, only the
maximum of the corresponding coefficients is paid, and the ball-volume constant is retained until the final step.
-/

section

open Scale
open scoped ENNReal

variable {D R d B P Q r : ℝ} {u : Slice}

@[expose] def localBandBudget (B R d P Q : ℝ) : ℝ :=
  min (Q * bandMass B d) (π * 4 / 3 * P * (R ^ 3 * bandPeak B d))

theorem localBandBudget_le (hB : 0 < B) (hR : 0 < R) (hd : 0 < d) (P : ℝ) (hQ : 0 ≤ Q) :
    localBandBudget B R d P Q ≤ max Q (π * 4 / 3 * P) * localMass B R d := by
  rw [localBandBudget, localMass, mul_min_of_nonneg _ _ (le_max_of_le_left hQ)]
  exact min_le_min (mul_le_mul_of_nonneg_right (le_max_left _ _) (bandMass_pos hB hd).le)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by positivity) (bandPeak_pos hB hd).le))

theorem VelocityBounds.localBox_linear (h : VelocityBounds D d B P Q u) (hD : 0 < D) (hd : 0 < d)
    (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 < R) (hs : R / D < 1 / 2) {A : ℝ} (hA : 0 ≤ A) (C : ℝ) :
    A * localBoxMass D (R / D) u + C * (∑ j, localBoxMass D (R / D) (physicalDiff D j u)) ≤
      max A (C / d) * localBandBudget B R d P Q := by
  have hjet : localBoxMass D (R / D) u + d * (∑ j, localBoxMass D (R / D) (physicalDiff D j u)) ≤
      localBandBudget B R d P Q := by
    refine le_min ((add_le_add (localBoxMass_le hD h.smooth _)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        localBoxMass_le hD (smooth_physicalDiff h.smooth D j) _) hd.le)).trans (h.one_mass hD hd hQ)) ?_
    let μ := (boxVolume D⁻¹).restrict {x | flatDist x 0 ≤ R / D}
    have hi (i : Axis) : Integrable (fun x => ‖physicalDiff D i u x‖) μ :=
      (smooth_integrable_finite (smooth_physicalDiff h.smooth D i)).norm
    have heq : localBoxMass D (R / D) u + d * (∑ j, localBoxMass D (R / D) (physicalDiff D j u)) =
        ∫ x in {x | flatDist x 0 ≤ R / D}, jetMass (d / D) 1 (fun l => partialsSlice l u) x ∂boxVolume D⁻¹ := by
      simp only [localBoxMass, jetMass_physical D hd.le]
      rw [integral_add (smooth_integrable_finite (μ := μ) h.smooth).norm
        ((integrable_finsetSum _ fun j _ => hi j).const_mul _), integral_const_mul,
        integral_finsetSum _ fun j _ => hi j]
    have ht := τ_pos hB
    rw [heq]
    refine (integral_mono_of_nonneg (.of_forall fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (integrable_const _) (.of_forall (jetMass_le_top hD hd.le h.smooth (by positivity)
        ((sliceNorm_mono D le_rfl (by decide : 1 ≤ 2) ∞ u).trans h.top)))).trans_eq ?_
    rw [setIntegral_const, Scheme.box_ball hD hR.le hs, smul_eq_mul, bandPeak]; ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hjet (le_max_of_le_left hA))
  rw [mul_add, ← mul_assoc _ d]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (localBoxMass_nonneg _ _ _))
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp (le_max_right _ _))
      (Finset.sum_nonneg fun _ _ => localBoxMass_nonneg _ _ _))

end

/-!
## Logarithmic Constants for Simultaneous Selection

Here D is the total scale selectionP in the simultaneous selection. The L∞ coefficients of the third-order potential and second-order velocity
lose at most (log D)^11, while the L¹ coefficients incur no logarithmic loss. The truncated high-frequency term carries a separate log B.
-/

section

open scoped ENNReal

variable {L ℓ D B ρ A U W C cE p c : ℝ}

theorem log_ge_one (hD : 4 ≤ D) : 1 ≤ Real.log D := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹); rw [Real.log_inv] at hh
  have he := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2) (show (2 : ℝ) ^ 2 ≤ D by linarith)
  rw [Real.log_pow] at he; norm_num at he; linarith

theorem log_band_count (hℓ : 0 < ℓ) (hr : L / ℓ ≤ D ^ 2) (hD : 4 ≤ D) :
    (Fintype.card (Bands L ℓ) : ℝ) ≤ 4 / Real.log 2 * Real.log D := by
  have hh : (Fintype.card (Bands L ℓ) : ℝ) ≤ 2 * (selectionDepth D : ℝ) + 1 := by
    rw [Fintype.card_coe]; exact_mod_cast selection_band_count hℓ hr (by linarith : 0 < D)
  rw [show (4 : ℝ) / Real.log 2 = 2 * (2 / Real.log 2) by ring, mul_assoc]
  exact hh.trans ((by linarith : 2 * (selectionDepth D : ℝ) + 1 ≤ 2 * (selectionDepth D + 1 : ℝ)).trans
    (mul_le_mul_of_nonneg_left (selectionDepth_add_one hD) zero_le_two))

private theorem stepTop_log (hD : 4 ≤ D) (hA : 0 ≤ A) (hp : 0 < p) (hc : c < 1 / 4) (T : Option ℝ) :
    stepTopConstant D A p hc T ≤ intervalCoefficient p hc * A * Real.log D ^ 11 := by
  obtain ⟨hw, hW⟩ := variationFactor_bounds T
  have hx := blockCoefficient_nonneg hp hc; have h := intervalCoefficient_nonneg hp hc
  have hlog := zero_le_one.trans (log_ge_one hD)
  have h1 : prefixTopConstant (selectionDepth D) 3 (blockCoefficient p hc * A * Real.log D ^ 10) (variationFactor T) ≤
      (variationFactor T / 2 * intervalCoefficient p hc) * A * Real.log D ^ 11 := by
    unfold prefixTopConstant
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (selectionDepth_add_one hD) (zero_le_one.trans hw))
      (by positivity)) (by positivity)).trans_eq ?_
    unfold intervalCoefficient; ring
  exact h1.trans (by gcongr; exact mul_le_of_le_one_left h (by linarith))

section
variable [CriticalNS.Scale.Exponents]

private theorem prefixOne_log (hB : 1 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hc : c < 1 / 4) :
    prefixOneConstant B Scale.γ₂ A W hc 3 ≤ prefixOneConstant 1 Scale.γ₂ 1 W hc 3 * A := by
  have hc' := impulseConstant_pos hc 3
  have he := Real.rpow_le_one_of_one_le_of_nonpos hB (by linarith [Scale.γ₂_lt_quarter] : 2 * Scale.γ₂ - 2 ≤ 0)
  unfold prefixOneConstant
  exact (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by positivity)).trans_eq (by rw [Real.one_rpow]; ring)

@[expose] def topFactor (p : ℝ) (hc : c < 1 / 4) := max (intervalCoefficient p hc) (shortConstant 1)
@[expose] def oneFactor (hc : c < 1 / 4) := max (prefixOneConstant 1 Scale.γ₂ 1 1 hc 3) (shortConstant 1)

end

theorem topFactor_nonneg (p : ℝ) (hc : c < 1 / 4) : 0 ≤ topFactor p hc :=
  (shortConstant_nonneg zero_le_one).trans (le_max_right _ _)

section
variable [CriticalNS.Scale.Exponents]
theorem oneFactor_nonneg (hc : c < 1 / 4) : 0 ≤ oneFactor hc :=
  (shortConstant_nonneg zero_le_one).trans (le_max_right _ _)
end

theorem potentialTop_log (hD : 4 ≤ D) (hA : 0 ≤ A) (hU : 0 ≤ U) (hp : 0 < p) (hc : c < 1 / 4) (T : Option ℝ) :
    potentialTop D A p hc T U ≤ topFactor p hc * (A + U) * Real.log D ^ 11 := by
  have h := log_ge_one hD; have h₀ := zero_le_one.trans h
  have hu : shortConstant U = shortConstant 1 * U := by unfold shortConstant; ring
  rw [potentialTop, mul_add, add_mul]
  refine add_le_add ((stepTop_log hD hA hp hc T).trans (by gcongr; exact le_max_left _ _)) ?_
  refine (le_mul_of_one_le_right (shortConstant_nonneg hU) (one_le_pow₀ h (n := 11))).trans ?_
  rw [hu]; gcongr; exact le_max_right _ _

variable [CriticalNS.Scale.Exponents]

theorem potentialOne_log (hB : 1 ≤ B) (hA : 0 ≤ A) (hU : 0 ≤ U) (hc : c < 1 / 4) :
    potentialOne B Scale.γ₂ A hc U ≤ oneFactor hc * (A + U) := by
  have he := Real.rpow_le_one_of_one_le_of_nonpos hB (by linarith [Scale.γ₂_lt_quarter] : 2 * Scale.γ₂ - 2 ≤ 0)
  rw [potentialOne, mul_add]
  refine add_le_add ((prefixOne_log hB hA zero_le_one hc).trans (by gcongr; exact le_max_left _ _)) ?_
  refine (mul_le_of_le_one_right (shortConstant_nonneg hU) he).trans ?_
  rw [show shortConstant U = shortConstant 1 * U by unfold shortConstant; ring]; gcongr; exact le_max_right _ _

end

/-!
## Public Exponents and Margins for the Time Correction

Mass, divergence, pairing, and energy still admit their sharper individual estimates; here they are combined for the iteration.
The quadratic terms retain −99/100 and −49/50; the worst exponent −2/25 comes from the zeroth-order complementary drift term multiplied by the correction gradient.
-/

section

variable [CriticalNS.Scale.Exponents]
open scoped ENNReal

variable {L ℓ B ρ P Q K a b : ℝ}

theorem squareMass_margin (hB : 0 < B) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    squareMass B ℓ P Q ≤ P * Q * (sqrtBandFactor 0) ^ 2 * B ^ (-Scale.squareMassDecay) := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [one_div, mul_inv, ← Real.rpow_neg_one B]
  exact (mul_le_mul_of_nonneg_left (inv_le_of_cutoff hB hℓ) (by positivity)).trans_eq (by
    rw [← Real.rpow_add hB, show -(1 : ℝ) + Scale.γ₂ = -Scale.squareMassDecay by unfold Scale.squareMassDecay; ring])

theorem squareForce_margin (hB : 0 < B) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    squareForce B ℓ P Q ≤ P * Q * sqrtBandFactor 0 * sqrtBandFactor 1 * B ^ (-Scale.squareForceDecay) := by
  have := sqrtBandFactor_pos 0; have := sqrtBandFactor_pos 1
  have hℓ' := (Real.rpow_pos_of_pos hB _).trans_le hℓ
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [one_div, mul_inv, ← inv_pow, ← Real.rpow_neg_one B]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr hℓ').le (inv_le_of_cutoff hB hℓ) 2)
    (by positivity)).trans_eq (by
      rw [← Real.rpow_mul_natCast hB.le, ← Real.rpow_add hB,
        show -(1 : ℝ) + Scale.γ₂ * ↑(2 : ℕ) = -Scale.squareForceDecay by unfold Scale.squareForceDecay; push_cast; ring])

@[expose] def publicBandConstant (ρ P Q K : ℝ) :=
  (1 + √2) * K + (4 + √2) * curlPrice ρ P Q + (4 * fineValue + fineSlope) * P

theorem bandPrice_public (hB : 1 ≤ B) (hρ : 0 ≤ ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K) :
    bandForcePrice B ρ P Q K + bandStressPrice B ρ P Q K + bandPairPrice B ρ P Q ≤
      publicBandConstant ρ P Q K * B ^ (-Scale.forceDecay) := by
  have := curlPrice_nonneg hρ hP hQ; have := fineValue_nonneg; have := fineSlope_nonneg
  have h₁ : B ^ (-Scale.commutatorForceDecay) ≤ B ^ (-Scale.forceDecay) :=
    Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg Scale.forceDecay_le_commutatorForceDecay)
  have h₂ : B ^ (-Scale.commutatorDecay) ≤ B ^ (-Scale.forceDecay) :=
    Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg Scale.forceDecay_lt_commutatorDecay.le)
  have h₃ : B ^ (-Scale.fineSlopeDecay) ≤ B ^ (-Scale.forceDecay) :=
    Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg Scale.forceDecay_lt_fineSlopeDecay.le)
  have h₄ : B ^ (-Scale.stressDecay) ≤ B ^ (-Scale.forceDecay) :=
    Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg Scale.forceDecay_lt_stressDecay.le)
  unfold bandForcePrice bandStressPrice bandPairPrice fineDivPrice fineMassPrice publicBandConstant
  calc _ ≤ ((K + 2 * curlPrice ρ P Q) * B ^ (-Scale.forceDecay) +
            P * (fineValue * B ^ (-Scale.forceDecay) + fineSlope * B ^ (-Scale.forceDecay))) +
           ((√2 * K + 2 * curlPrice ρ P Q) * B ^ (-Scale.forceDecay) +
            2 * (fineValue * P * B ^ (-Scale.forceDecay))) +
           (√2 * curlPrice ρ P Q * B ^ (-Scale.forceDecay) + fineValue * P * B ^ (-Scale.forceDecay)) := by gcongr
    _ = _ := by ring

end

end CriticalNS.Damped

namespace CriticalNS.Scale

/-!
## Physical Prior Velocity in Current Step Units

Here l is the length unit of the current step, with physical box side length D = 1/l. The torus keeps unit-period coordinates:
velocity is divided by U, time is multiplied by timeUnit, and each physical spatial derivative is multiplied by l.
-/

open CriticalNS.Damped Chart

@[expose] def rescaledVelocity (B L : ℝ) (u : Velocity) (t : ℝ) : Slice := (U B L)⁻¹ • u (timeUnit B L * t)

variable {B l a b α β t : ℝ} {u : Velocity}

theorem rescaledVelocity_laplace (hB : 0 < B) (hl : 0 < l) (hu : SmoothSlice (u (timeUnit B l * t)))
    (hΔ : (∫ x, ‖laplacianSlice (u (timeUnit B l * t)) x‖ ∂dx) ≤ B) :
    (1 / l) * (∫ x, ‖laplacianSlice (rescaledVelocity B l u t) x‖ ∂dx) ≤ √B := by
  have heq : (1 / l) * (∫ x, ‖laplacianSlice (rescaledVelocity B l u t) x‖ ∂dx) =
      (∫ x, ‖laplacianSlice (u (timeUnit B l * t)) x‖ ∂dx) / √B := by
    simp only [rescaledVelocity, laplacianSlice_smul hu, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr (U_pos hB hl)).le, integral_const_mul]
    rw [U]; field_simp
  rw [heq, div_le_iff₀ (Real.sqrt_pos.mpr hB), Real.mul_self_sqrt hB.le]; exact hΔ

theorem rescaledVelocity_energy (hB : 0 < B) (hl : 0 < l) (u : Velocity) (t : ℝ) :
    physicalEnergy (1 / l) (rescaledVelocity B l u t) = (∫ x, ‖u (timeUnit B l * t) x‖ ^ 2 ∂dx) / (B * l) := by
  rw [physicalEnergy, one_div, inv_inv, integral_boxVolume hl]
  simp only [rescaledVelocity, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (U_pos hB hl)).le,
    mul_pow, integral_const_mul, inv_pow]
  rw [← U_energy hB hl, div_eq_mul_inv, mul_inv, ← mul_assoc]; ac_rfl

end CriticalNS.Scale

namespace CriticalNS.Damped

/-!
## Signed Rotations and the Time Correction

Apply rotations to the constructed bands. Ordered partial derivatives of any order undergo only sign changes and permutations,
so the full sliceNorm is rotation-invariant and orbit averaging does not increase it. No drift or damping equivariance is needed here.
-/

open Chart Rotations
open scoped ENNReal

variable {L d B P Q : ℝ} {u f : Slice} {q : ℝ≥0∞}

@[expose] def axisSign (g : Gamma) : List Axis → ℝ
  | [] => 1
  | j :: l => axisSign g l * ((g.ε j : ℤ) : ℝ)

theorem norm_axisSign (g : Gamma) (l : List Axis) : ‖axisSign g l‖ = 1 := by
  induction l with
  | nil => simp [axisSign]
  | cons j l ih => rw [axisSign, norm_mul, ih]; rcases Int.units_eq_one_or (g.ε j) with h | h <;> simp [h]

private theorem partialsSlice_push (hu : SmoothSlice u) (g : Gamma) (l : List Axis) :
    partialsSlice l (push g u) = axisSign g l • push g (partialsSlice (l.map g.perm) u) := by
  induction l with
  | nil => simp [axisSign]
  | cons j l ih =>
    rw [partialsSlice_cons, ih, partialSlice_smul (smooth_push (smooth_partialsSlice hu _) _),
      List.map_cons, partialsSlice_cons, axisSign, mul_smul]
    funext x; rw [Pi.smul_apply, partialSlice_push (smooth_partialsSlice hu _)]; rfl

private theorem smooth_average (hu : SmoothSlice u) : SmoothSlice (average u) := (smooth_orbit hu).smul _

private theorem sliceNorm_average (hu : SmoothSlice u) (L d : ℝ) (k : ℕ) (hq : 1 ≤ q) :
    sliceNorm L d k q (average u) ≤ sliceNorm L d k q u := by
  have hpush (g : Gamma) : sliceNorm L d k q (push g u) = sliceNorm L d k q u := by
    rw [sliceNorm_eq, sliceNorm_eq]
    refine Finset.sum_bij' (fun l _ => l.map g.perm) (fun l _ => l.map g.perm.symm)
      (by simp) (by simp) (by simp [Function.comp_def]) (by simp [Function.comp_def]) fun l _ => ?_
    have hpp : physicalPartial L l (push g u) = axisSign g l • push g (physicalPartial L (l.map g.perm) u) := by
      simp only [physicalPartial, partialsSlice_push hu, List.length_map]
      rw [smul_comm]; funext x; simp only [Pi.smul_apply, push, map_smul]
    have hsl : SmoothSlice (physicalPartial L (l.map g.perm) u) := (smooth_partialsSlice hu _).smul _
    have hep : eLpNorm (push g (physicalPartial L (l.map g.perm) u)) q (boxVolume L⁻¹) =
        eLpNorm (physicalPartial L (l.map g.perm) u) q (boxVolume L⁻¹) := by
      rw [← eLpNorm_comp_measurePreserving hsl.continuous.aestronglyMeasurable (measurePreserving_box_act L g⁻¹)]
      exact eLpNorm_congr_norm_ae (smooth_push hsl g).continuous.aestronglyMeasurable
        (hsl.continuous.comp (continuous_act g⁻¹)).aestronglyMeasurable (ae_of_all _ fun _ => (rotate g).norm_map _)
    rw [hpp, eLpNorm_const_smul, ← ofReal_norm, norm_axisSign, ENNReal.ofReal_one, one_mul, hep, List.length_map]
  rw [Rotations.average, sliceNorm_smul _ _ _ _ (smooth_orbit hu), orbit_eq_sum]
  refine (mul_le_mul_right (sliceNorm_sum_le L d k hq (J := Finset.univ) fun g _ => smooth_push hu g) _).trans_eq ?_
  simp only [hpush, Finset.sum_const, Finset.card_univ, card_gamma, nsmul_eq_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (24 : ℝ)⁻¹), ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 24)]
  norm_num [← mul_assoc, ENNReal.inv_mul_cancel]

theorem PotentialBounds.average (h : PotentialBounds L d B P Q u) :
    PotentialBounds L d B P Q (Rotations.average u) :=
  ⟨smooth_average h.smooth, (sliceNorm_average h.smooth L d 3 le_top).trans h.top,
    (sliceNorm_average h.smooth L d 3 le_rfl).trans h.one⟩

@[expose] def averageVelocity (V : Velocity) (t : ℝ) : Slice := Rotations.average (V t)

theorem partialsSlice_average (hu : SmoothSlice u) (l : List Axis) (x : Torus) :
    partialsSlice l (Rotations.average u) x =
      (24 : ℝ)⁻¹ • ∑ g : Gamma, axisSign g l • rotate g (partialsSlice (l.map g.perm) u (act g⁻¹ x)) := by
  rw [Rotations.average, partialsSlice_smul (smooth_orbit hu), orbit_eq_sum,
    partialsSlice_sum fun g => smooth_push hu g, Pi.smul_apply, Finset.sum_apply]
  simp only [partialsSlice_push hu, Pi.smul_apply, push]

variable {a b : ℝ} {V H : Velocity}

theorem TimeLipschitzOn.average (h : TimeLipschitzOn V a b) (hs : ∀ t ∈ Icc a b, SmoothSlice (V t)) :
    TimeLipschitzOn (averageVelocity V) a b := fun k => by
  obtain ⟨C, hC⟩ := h k
  refine ⟨C, fun l hl x => lipschitzOnWith_iff_dist_le_mul.mpr fun t ht r hr => ?_⟩
  rw [averageVelocity, averageVelocity, partialsSlice_average (hs t ht), partialsSlice_average (hs r hr),
    dist_eq_norm_sub, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum (s := Finset.univ)
    (g := fun _ => (C : ℝ) * dist t r) fun g _ => by
      rw [← smul_sub, ← map_sub, norm_smul, norm_axisSign, one_mul, LinearIsometryEquiv.norm_map, ← dist_eq_norm_sub]
      exact (hC (l.map g.perm) (by simpa) (act g⁻¹ x)).dist_le_mul t ht r hr)) (norm_nonneg _)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, card_gamma, nsmul_eq_mul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < (24 : ℝ)⁻¹)]
  norm_num [← mul_assoc]

end CriticalNS.Damped

namespace CriticalNS.Scheme

/-!
## Spatial Integration by Parts in Physical Coordinates

Preserve the component ordering of the time slope and nonlinear terms. Divergence-free test fields may carry a constant vector,
which is annihilated by the zero-mean property of the slope without imposing a zero-mean assumption on the test.
-/

open Damped Chart

variable {u X ψ : Slice} {f g : Torus → ℝ} {R : TensorField} {F : Residual}

theorem solenoidal_spatial_test (hu : SmoothSlice u) (hd : divergenceX u = 0)
    {ψ : Torus → ℝ} (hψ : SmoothScalar ψ) : (∫ x, ∑ i, u x i * partialX i ψ x ∂dx) = 0 := by
  have hi := integral_inner_gradientX hψ hu
  rw [hd] at hi; simp only [Pi.zero_apply, mul_zero, integral_zero, neg_zero] at hi
  simp_rw [real_inner_comm _ (gradientX ψ _), Hill.inner_sum] at hi; exact hi

private theorem spatialProduct_integrable (hf : SmoothScalar f) (hg : SmoothScalar g) :
    Integrable (fun x => f x * g x) dx :=
  (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem spatial_test_integrable (hu : SmoothSlice u) (hs : SmoothSlice ψ) :
    Integrable (fun x => ∑ i, (u x i * laplacianX (fun y => ψ y i) x +
      ∑ j, u x i * u x j * partialX j (fun y => ψ y i) x)) dx :=
  integrable_finsetSum _ fun i _ => (spatialProduct_integrable (hu i) (smooth_laplacianX (hs i))).add
    (integrable_finsetSum _ fun j _ => spatialProduct_integrable (smooth_outerTensor hu hu i j) ((hs i).partialX j))

private theorem project_solenoidal (hs : SmoothSlice ψ) (hd : divergenceX ψ = 0) :
    (projectTest ψ hs).val = fun x => ψ x - ∫ y, ψ y ∂dx :=
  funext fun _ => by change leray ψ _ = _; simp only [leray, hd, solvePoisson_zero, gradientX_zero, Pi.zero_apply, sub_zero]

theorem spatialGradient_project_solenoidal (hs : SmoothSlice ψ) (hd : divergenceX ψ = 0) :
    spatialGradient 1 (projectTest ψ hs).val = spatialGradient 1 ψ := by
  ext x i j
  simp only [spatialGradient, inv_one, one_smul, partialSlice, project_solenoidal hs hd, PiLp.sub_apply, partialX_sub_const]

theorem StepEquation.solenoidal_test (h : StepEquation 1 1 u X F) (hu : SmoothSlice u) (hX : SmoothSlice X)
    (hXm : (∫ x, X x ∂dx) = 0) (hs : SmoothSlice ψ) (hd : divergenceX ψ = 0) :
    F (projectTest ψ hs) = (∫ x, ∑ i, X x i * ψ x i ∂dx) -
      ∫ x, ∑ i, (u x i * laplacianX (fun y => ψ y i) x + ∑ j, u x i * u x j * partialX j (fun y => ψ y i) x) ∂dx := by
  let φ := projectTest ψ hs; have hφ := test_smooth φ; have hi := smooth_outerTensor hu hu
  have hdiff : (∫ x, ⟪φ.val x, laplacianSlice u x⟫ ∂dx) =
      ∫ x, ∑ i, u x i * laplacianX (fun y => φ.val y i) x ∂dx := by
    simp_rw [real_inner_comm _ (φ.val _), Hill.inner_sum, laplacianSlice_apply]
    rw [integral_finsetSum _ fun i _ => spatialProduct_integrable (smooth_laplacianX (hu i)) (hφ i),
      integral_finsetSum _ fun i _ => spatialProduct_integrable (hu i) (smooth_laplacianX (hφ i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [laplacianX, Finset.sum_mul, Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => spatialProduct_integrable (((hu i).partialX j).partialX j) (hφ i),
      integral_finsetSum _ fun j _ => spatialProduct_integrable (hu i) (((hφ i).partialX j).partialX j)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [integral_partialX_mul ((hu i).partialX j) (hφ i), integral_partialX_mul (hu i) ((hφ i).partialX j), neg_neg]
  have hdiv : (∫ x, ⟪φ.val x, tensorDiv (outerTensor u u) x⟫ ∂dx) =
      -(∫ x, ∑ i, ∑ j, outerTensor u u i j x * partialX j (fun y => φ.val y i) x ∂dx) := by
    have hf (i j) := spatialProduct_integrable ((hi i j).partialX j) (hφ i)
    have hg (i j) := spatialProduct_integrable (hi i j) ((hφ i).partialX j)
    simp_rw [real_inner_comm _ (φ.val _), Hill.inner_sum, tensorDiv_apply, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hf i j,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hg i j, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hf i j, integral_finsetSum _ fun j _ => hg i j, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => integral_partialX_mul (hi i j) (hφ i) j
  have hpair : (∫ x, ∑ i, X x i * φ.val x i ∂dx) = ∫ x, ∑ i, X x i * ψ x i ∂dx := by
    have hc : SmoothSlice (fun _ => ∫ y, ψ y ∂dx) := fun _ => contDiff_const
    dsimp only [φ]
    simp_rw [← Hill.inner_sum, real_inner_comm _ (X _), project_solenoidal hs hd, inner_sub_left]
    rw [integral_sub (integrable_inner_slice hs hX) (integrable_inner_slice hc hX),
      integral_inner hX.integrable, hXm, inner_zero_right, sub_zero]
  have hst : F φ = (∫ x, ∑ i, X x i * φ.val x i ∂dx) -
      ∫ x, ∑ i, (u x i * laplacianX (fun y => φ.val y i) x +
        ∑ j, u x i * u x j * partialX j (fun y => φ.val y i) x) ∂dx := by
    rw [h φ, momentum, physicalLaplace, physicalDiv, one_pow, inv_one, one_smul, one_smul, one_smul,
      boxPair_add _ _ (hX.sub (smooth_laplacianSlice hu)) hi.div, boxPair_sub _ _ hX (smooth_laplacianSlice hu)]
    simp only [boxPair, inv_one, integral_boxVolume zero_lt_one, one_pow, one_mul]
    rw [hdiff, hdiv]; simp_rw [Finset.sum_add_distrib]
    have hij (i j : Axis) : Integrable (fun x => u x i * u x j * partialX j (fun y => φ.val y i) x) dx :=
      spatialProduct_integrable (hi i j) ((hφ i).partialX j)
    rw [integral_add (integrable_finsetSum _ fun i _ => spatialProduct_integrable (hu i) (smooth_laplacianX (hφ i)))
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j)]
    simp_rw [real_inner_comm _ (φ.val _), Hill.inner_sum, outerTensor]; ring
  rw [hst, hpair]
  simp only [φ, project_solenoidal hs hd, PiLp.sub_apply, laplacianX, partialX_sub_const]

end CriticalNS.Scheme

namespace CriticalNS.Damped

open Chart Rotations

/-!
## Logarithmic Dependence of Long-Time Terms

The eleventh-power logarithmic loss in the L∞ coefficient becomes (log D)^(22/3) under 2/3-interpolation.
Constants for cross terms, commutators, and damping are listed separately here without combining A + U into the long-time term.
-/

section

open scoped ENNReal

variable {D B ρ A U P Q p c X Y : ℝ}

private theorem mixed_log (hD : 4 ≤ D) (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h₀ : P ≤ X * A * Real.log D ^ 11) (h₁ : Q ≤ Y * A) :
    P ^ (2 / 3 : ℝ) * Q ^ (1 / 3 : ℝ) ≤ (X ^ (2 / 3 : ℝ) * Y ^ (1 / 3 : ℝ)) * A * Real.log D ^ (22 / 3 : ℝ) := by
  have hl := zero_le_one.trans (log_ge_one hD)
  refine (mul_le_mul (Real.rpow_le_rpow hP h₀ (by norm_num : (0 : ℝ) ≤ 2 / 3))
    (Real.rpow_le_rpow hQ h₁ (by norm_num : (0 : ℝ) ≤ 1 / 3)) (by positivity) (by positivity)).trans_eq ?_
  have he : (Real.log D ^ 11) ^ (2 / 3 : ℝ) = Real.log D ^ (22 / 3 : ℝ) := by
    rw [← Real.rpow_natCast_mul hl]; norm_num
  have ha : A ^ (2 / 3 : ℝ) * A ^ (1 / 3 : ℝ) = A := by
    rw [← Real.rpow_add_of_nonneg hA (by norm_num) (by norm_num), show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
  rw [Real.mul_rpow (mul_nonneg hX hA) (pow_nonneg hl 11), Real.mul_rpow hX hA, Real.mul_rpow hY hA, he]
  calc _ = (X ^ (2 / 3 : ℝ) * Y ^ (1 / 3 : ℝ)) * (A ^ (2 / 3 : ℝ) * A ^ (1 / 3 : ℝ)) * Real.log D ^ (22 / 3 : ℝ) := by ring
    _ = _ := by rw [ha]

private theorem balanced_log (hD : 4 ≤ D) (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h₀ : P ≤ X * A * Real.log D ^ 11) (h₁ : Q ≤ Y * A) :
    balancedConstant ρ P Q ≤ balancedConstant ρ X Y * A * Real.log D ^ (22 / 3 : ℝ) := by
  have := midConstant_nonneg; have := farConstant_nonneg; unfold balancedConstant
  exact (mul_le_mul_of_nonneg_left (mixed_log hD hA hX hY hP hQ h₀ h₁) (by positivity)).trans_eq (by ring)

variable [CriticalNS.Scale.Exponents]

@[expose] def longFactor (p : ℝ) (hc : c < 1 / 4) (ρ : ℝ) :=
  let X := intervalCoefficient p hc; let Y := prefixOneConstant 1 Scale.γ₂ 1 1 hc 3
  commutatorConstant 1 ρ * (X ^ (2 / 3 : ℝ) * Y ^ (1 / 3 : ℝ)) * ((2 * p + c) / 3)⁻¹ +
    dampingProductCost 1 1 * balancedConstant ρ X Y

theorem longFactor_nonneg (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1 / 4) (hρ : 0 ≤ ρ) : 0 ≤ longFactor p hc ρ := by
  have hx := intervalCoefficient_nonneg hp hc
  have hy := prefixOneConstant_nonneg zero_lt_one zero_le_one zero_le_one hc₀ hc Scale.γ₂ 3
  have := commutatorConstant_nonneg 1 hρ; have := dampingProductCost_nonneg zero_le_one zero_lt_one
  have := balancedConstant_nonneg hρ hx hy; unfold longFactor; dsimp only; positivity

private theorem longConstant_log (hD : 4 ≤ D) (hρ : 0 ≤ ρ) (hB : 1 ≤ B) (hA : 0 ≤ A)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1 / 4) (T : Option ℝ) :
    longConstant B D A p hc T ρ ≤ longFactor p hc ρ * A * Real.log D ^ (22 / 3 : ℝ) := by
  have hx := intervalCoefficient_nonneg hp hc
  have hy := prefixOneConstant_nonneg zero_lt_one zero_le_one zero_le_one hc₀ hc Scale.γ₂ 3
  have hP := stepTopConstant_nonneg D hA hp hc T
  have hQ := prefixOneConstant_nonneg (zero_lt_one.trans_le hB) hA zero_le_one hc₀ hc Scale.γ₂ 3
  have h₀ := stepTop_log hD hA hp hc T; have h₁ := prefixOne_log hB hA zero_le_one hc
  have hd : dampingProductCost 1 (coarseRadius B 1) ≤ dampingProductCost 1 1 := by
    have := fixedDamping_pos; have := envelopeCosts_nonneg 36 4 0; unfold dampingProductCost
    gcongr; exact coarseRadius_ge hB zero_lt_one
  have hcc := commutatorConstant_nonneg 1 hρ; have hdc := dampingProductCost_nonneg zero_le_one zero_lt_one
  have hbal := balancedConstant_nonneg hρ hP hQ
  have hml := mixed_log hD hA hx hy hP hQ h₀ h₁; have hbl := balanced_log hD hρ hA hx hy hP hQ h₀ h₁
  unfold longConstant selectedCommutatorConstant selectedDampingConstant longFactor; dsimp only
  calc _ ≤ commutatorConstant 1 ρ * ((intervalCoefficient p hc ^ (2 / 3 : ℝ) *
              prefixOneConstant 1 Scale.γ₂ 1 1 hc 3 ^ (1 / 3 : ℝ)) * A * Real.log D ^ (22 / 3 : ℝ)) *
              ((2 * p + c) / 3)⁻¹ +
            dampingProductCost 1 1 * (balancedConstant ρ (intervalCoefficient p hc)
              (prefixOneConstant 1 Scale.γ₂ 1 1 hc 3) * A * Real.log D ^ (22 / 3 : ℝ)) := by gcongr
    _ = _ := by ring

end

/-!
## Rotational Averaging and the Physical Transport Term

When the prior velocity is already equivariant, averaging commutes with the truncated physical transport operator.
The proof requires only orientation-preserving signed coordinate permutations and the rotational invariance of each band symbol.
-/

section

open scoped ENNReal

variable {L r B : ℝ} {u v f : Slice}

private def pushSlice (g : Gamma) : Slice →ₗ[ℝ] Slice where
  toFun := push g
  map_add' _ _ := funext fun _ => by simp [push]
  map_smul' _ _ := funext fun _ => by simp [push]

private def averageSlice : Slice →ₗ[ℝ] Slice where
  toFun := Rotations.average
  map_add' _ _ := funext fun _ => by
    simp only [Rotations.average, orbit, Pi.smul_apply, Pi.add_apply, push, map_add, Finset.sum_add_distrib, smul_add]
  map_smul' z _ := funext fun _ => by
    simp only [Rotations.average, orbit, Pi.smul_apply, push, map_smul, RingHom.id_apply, ← Finset.smul_sum, smul_comm (24 : ℝ)⁻¹ z]

theorem push_sum {ι : Type} (g : Gamma) (V : ι → Slice) (I : Finset ι) :
    push g (∑ j ∈ I, V j) = ∑ j ∈ I, push g (V j) := map_sum (pushSlice g) _ _
theorem push_smul (g : Gamma) (a : ℝ) (u : Slice) : push g (a • u) = a • push g u := map_smul (pushSlice g) a u

private theorem average_comm (T : Slice → Slice) (hf : SmoothSlice f)
    (hsmul : ∀ (a : ℝ) (h : Slice), SmoothSlice h → T (a • h) = a • T h)
    (hsum : ∀ (V : Gamma → Slice), (∀ g, SmoothSlice (V g)) → T (∑ g, V g) = ∑ g, T (V g))
    (hpush : ∀ g : Gamma, T (push g f) = push g (T f)) :
    T (Rotations.average f) = Rotations.average (T f) := by
  rw [Rotations.average, hsmul _ _ (smooth_orbit hf), orbit_eq_sum, hsum _ fun g => smooth_push hf g,
    Rotations.average, orbit_eq_sum]
  simp only [hpush]

private theorem equivariant_of_push {T : Slice → Slice} (he : Equivariant f)
    (hp : ∀ g, T (push g f) = push g (T f)) : Equivariant (T f) :=
  (equivariant_iff_push _).mpr fun g => by rw [← hp g, (equivariant_iff_push _).mp he]

private theorem equivariant_add (hu : Equivariant u) (hf : Equivariant f) : Equivariant (u + f) :=
  (equivariant_iff_push _).mpr fun g => by
    rw [show push g (u + f) = push g u + push g f from map_add (pushSlice g) u f,
      (equivariant_iff_push _).mp hu, (equivariant_iff_push _).mp hf]

private theorem equivariant_sub (hu : Equivariant u) (hf : Equivariant f) : Equivariant (u - f) :=
  (equivariant_iff_push _).mpr fun g => by
    rw [show push g (u - f) = push g u - push g f from map_sub (pushSlice g) u f,
      (equivariant_iff_push _).mp hu, (equivariant_iff_push _).mp hf]

private theorem coarseVelocity_push (hL : 0 < L) (g : Gamma) (r : ℝ) (v : Slice) :
    coarseVelocity L r (push g v) = push g (coarseVelocity L r v) := by
  rw [coarseVelocity, coarseVelocity, push_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (finite_bandSymbol (div_pos (wavelength_pos hL i) hL)).vector_push g (bandSymbol_act _ g) _

private theorem physicalCurl_push (hf : SmoothSlice f) (g : Gamma) (L : ℝ) :
    physicalCurl L (push g f) = push g (physicalCurl L f) := by
  rw [physicalCurl, curlX_push hf, physicalCurl, push_smul]

theorem physicalLaplace_push (hf : SmoothSlice f) (g : Gamma) (L : ℝ) :
    physicalLaplace L (push g f) = push g (physicalLaplace L f) := by
  rw [physicalLaplace, physicalLaplace, push_smul, laplacianSlice, laplacianSlice, push_sum,
    ← Equiv.sum_comp g.perm fun j => push g (partialSlice j (partialSlice j f))]
  refine congrArg ((L ^ 2)⁻¹ • ·) (Finset.sum_congr rfl fun j _ => ?_)
  have hh : axisSign g [j, j] = 1 := by rcases Int.units_eq_one_or (g.ε j) with h | h <;> simp [axisSign, h]
  simpa only [hh, one_smul, List.map_cons, List.map_nil, partialsSlice_cons, partialsSlice_nil] using
    partialsSlice_push hf g [j, j]

private theorem physicalAdvection_push (hf : SmoothSlice f) (g : Gamma) (L : ℝ) (u : Slice) :
    physicalAdvection L (push g u) (push g f) = push g (physicalAdvection L u f) := by
  funext x; change _ = rotate g (physicalAdvection L u f (act g⁻¹ x))
  rw [physicalAdvection_apply, physicalAdvection_apply, map_sum,
    ← Equiv.sum_comp g.perm fun j => rotate g (u (act g⁻¹ x) j • physicalDiff L j f (act g⁻¹ x))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [physicalDiff, Pi.smul_apply]; rw [partialSlice_push hf, push, rotate_apply]
  rcases Int.units_eq_one_or (g.ε j) with h | h <;> simp [h, map_smul]

theorem physicalAdvection_smul (hf : SmoothSlice f) (L : ℝ) (u : Slice) (a : ℝ) :
    physicalAdvection L u (a • f) = a • physicalAdvection L u f := by
  simp only [physicalAdvection, physicalDiff, partialSlice_smul hf, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_comm L⁻¹, smul_comm]

private theorem physicalCurl_average (hf : SmoothSlice f) (L : ℝ) :
    physicalCurl L (Rotations.average f) = Rotations.average (physicalCurl L f) :=
  average_comm (physicalCurl L) hf (fun a _ h => physicalCurl_smul h L a)
    (fun V hV => by simp only [physicalCurl, curlX_sum hV, Finset.smul_sum]) (fun g => physicalCurl_push hf g L)

private theorem transportPart_average (hf : SmoothSlice f) (hu : Equivariant u) (L ν : ℝ) :
    transportPart L ν u (Rotations.average f) = Rotations.average (transportPart L ν u f) := by
  have ha := average_comm (physicalAdvection L u) hf (fun a _ h => physicalAdvection_smul h L u a)
    (fun V hV => by simp only [physicalAdvection, physicalDiff, partialSlice_sum hV, Finset.smul_sum]; rw [Finset.sum_comm])
    (fun g => by rw [← physicalAdvection_push hf, (equivariant_iff_push _).mp hu])
  have hl := average_comm (physicalLaplace L) hf
    (fun a _ h => by rw [physicalLaplace, laplacianSlice_smul h, physicalLaplace, smul_comm])
    (fun V hV => physicalLaplace_sum hV L) (fun g => physicalLaplace_push hf g L)
  rw [transportPart, ha, hl, transportPart]
  exact (congrArg (_ - ·) (map_smul averageSlice ν _).symm).trans (map_sub averageSlice _ _).symm

private theorem equivariant_physicalAdvection (hf : SmoothSlice f) (hu : Equivariant u) (he : Equivariant f) (L : ℝ) :
    Equivariant (physicalAdvection L u f) :=
  equivariant_of_push he fun g => by rw [← physicalAdvection_push hf, (equivariant_iff_push _).mp hu]

variable {E H : Slice}

/-! Reduce the original velocity equation directly to a curl; E and H are not required to come from the actual evolution. -/
private theorem correction_balance (hL : 0 < L) (hv : SmoothSlice v) (hz : divergenceX v = 0)
    (hf : SmoothSlice f) (hH : SmoothSlice H) (hE : SmoothSlice E) (r ν : ℝ) :
    let z := physicalCurl L f
    physicalCurl L H - ν • physicalLaplace L z + physicalDiv L (advectiveStress v z) =
      physicalDiv L (correctionStress L r v f E) -
        physicalCurl L (E - (H + transportPart L ν (coarseVelocity L r v) f)) :=
  velocity_equation hL hv hz hf hH hE
    (hE.sub (hH.add (smooth_transportPart (smooth_coarse hL r v) hf L ν))) (sub_sub_cancel _ _).symm

private theorem equivariant_correction_div (hL : 0 < L) (hv : SmoothSlice v) (hz : divergenceX v = 0)
    (hf : SmoothSlice f) (hE : SmoothSlice E) (hve : Equivariant v) (hfe : Equivariant f)
    (hEe : Equivariant E) (r : ℝ) :
    Equivariant (physicalDiv L (correctionStress L r v f E)) := by
  have hdiv : physicalDiv L (correctionStress L r v f E) =
      physicalDiv L (advectiveStress v (physicalCurl L f)) +
        physicalCurl L (E - physicalAdvection L (coarseVelocity L r v) f) := by
    have h := correction_balance hL hv hz hf (H := 0) (fun _ => contDiff_const) hE r 0
    have he : physicalCurl L 0 = 0 := by simpa using physicalCurl_smul hf L 0
    simp only [he, transportPart, zero_smul, sub_zero, zero_add] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  have hzc := equivariant_of_push hfe fun g => physicalCurl_push hf g L
  have hco := equivariant_of_push hve fun g => coarseVelocity_push hL g r v
  rw [hdiv, physicalDiv_advectiveStress hv (smooth_physicalCurl hf L) hz (physicalCurl_divergence hf L)]
  exact equivariant_add
    (equivariant_add (equivariant_physicalAdvection (smooth_physicalCurl hf L) hve hzc L)
      (equivariant_physicalAdvection hv hzc hve L))
    (equivariant_of_push (equivariant_sub hEe (equivariant_physicalAdvection hf hco hfe L)) fun g =>
      physicalCurl_push (hE.sub (smooth_physicalAdvection (smooth_coarse hL r v) hf L)) g L)

end

/-!
## Explicit Total Budget for Bandwise and Quadratic Costs

Here H and J bound the two truncation coefficients and vanish when untruncated; J may include an extra log B.
Quadratic terms incur no band-count loss, while linear terms count bands via log D with D = selectionP.
-/

section

open scoped ENNReal

variable {L ℓ B D ρ A U P Q M N H J p c : ℝ}

@[expose] def shortErrorFactor := shortConstant 1 * (16 * (3 / π) ^ 3 + 1)
theorem shortErrorFactor_nonneg : 0 ≤ shortErrorFactor := mul_nonneg (shortConstant_nonneg zero_le_one) (by positivity)

section
variable [CriticalNS.Scale.Exponents]
@[expose] def errorFactor (p : ℝ) (hc : c < 1 / 4) (ρ H J : ℝ) := max H J + longFactor p hc ρ + shortErrorFactor
end

private theorem power_log_le (hD : 4 ≤ D) : Real.log D ^ (22 / 3 : ℝ) ≤ Real.log D ^ 11 := by
  rw [← Real.rpow_natCast _ 11]; exact Real.rpow_le_rpow_of_exponent_le (log_ge_one hD) (by norm_num)

variable [CriticalNS.Scale.Exponents]

@[expose] def bandFactor (p : ℝ) (hc : c < 1 / 4) (ρ H J : ℝ) :=
  publicBandConstant ρ (topFactor p hc) (oneFactor hc) (errorFactor p hc ρ H J)

theorem bandFactor_nonneg (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1 / 4) (hρ : 0 ≤ ρ) (hH : 0 ≤ H) (J : ℝ) :
    0 ≤ bandFactor p hc ρ H J := by
  have he : 0 ≤ errorFactor p hc ρ H J :=
    add_nonneg (add_nonneg (hH.trans (le_max_left _ _)) (longFactor_nonneg hp hc₀ hc hρ)) shortErrorFactor_nonneg
  have ht := topFactor_nonneg p hc; have := curlPrice_nonneg hρ ht (oneFactor_nonneg hc)
  have := fineSlope_nonneg; have := fineValue_nonneg
  unfold bandFactor publicBandConstant; positivity

theorem publicBandConstant_log (hD : 4 ≤ D) (hB : 1 ≤ B) (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hU : 0 ≤ U)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1 / 4) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (hM : M ≤ H * A) (hN : N ≤ J * A * Real.log D ^ 11) (T : Option ℝ) :
    let P := potentialTop D A p hc T U; let Q := potentialOne B Scale.γ₂ A hc U
    let K := errorConstant U M N (longConstant B D A p hc T ρ)
    publicBandConstant ρ P Q K ≤ bandFactor p hc ρ H J * (A + U) * Real.log D ^ 11 := by
  have hl := zero_le_one.trans (log_ge_one hD); have he : 1 ≤ Real.log D ^ 11 := one_le_pow₀ (log_ge_one hD)
  have h₀ := longFactor_nonneg hp hc₀ hc hρ; have hc₁ := shortErrorFactor_nonneg
  have hK : errorConstant U M N (longConstant B D A p hc T ρ) ≤ errorFactor p hc ρ H J * (A + U) * Real.log D ^ 11 := by
    have hm : A ≤ A + U := le_add_of_nonneg_right hU; have hj : U ≤ A + U := le_add_of_nonneg_left hA
    have hmax : max M N ≤ max H J * (A + U) * Real.log D ^ 11 := max_le
      (hM.trans ((le_mul_of_one_le_right (mul_nonneg hH hA) he).trans
        (by gcongr; exact le_max_left _ _)))
      (hN.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right _ _) hm hA (hJ.trans (le_max_right _ _))) (by positivity)))
    have hlong : longConstant B D A p hc T ρ ≤ longFactor p hc ρ * (A + U) * Real.log D ^ 11 :=
      (longConstant_log hD hρ hB hA hp hc₀ hc T).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hm h₀) (power_log_le hD) (by positivity) (by positivity))
    have hsh : shortConstant U * (16 * (3 / π) ^ 3 + 1) ≤ shortErrorFactor * (A + U) * Real.log D ^ 11 := by
      rw [show shortConstant U * (16 * (3 / π) ^ 3 + 1) = shortErrorFactor * U by unfold shortErrorFactor shortConstant; ring]
      exact (le_mul_of_one_le_right (mul_nonneg hc₁ hU) he).trans (by gcongr)
    rw [errorConstant, errorFactor, add_mul, add_mul, add_mul, add_mul]
    exact add_le_add (add_le_add hmax hlong) hsh
  have hcp : curlPrice ρ (potentialTop D A p hc T U) (potentialOne B Scale.γ₂ A hc U) ≤
      curlPrice ρ (topFactor p hc) (oneFactor hc) * (A + U) * Real.log D ^ 11 := by
    have hd := driftCost_nonneg; have hx := curlPrice_nonneg hρ (topFactor_nonneg p hc) (oneFactor_nonneg hc)
    have hbal := balanced_log hD hρ (add_nonneg hA hU) (topFactor_nonneg p hc) (oneFactor_nonneg hc)
      (potentialTop_nonneg D hA hp hc T hU) (potentialOne_nonneg (zero_lt_one.trans_le hB) _ hA hc₀ hc hU)
      (potentialTop_log hD hA hU hp hc T) (potentialOne_log hB hA hU hc)
    exact ((mul_le_mul_of_nonneg_left hbal (by positivity) : curlPrice ρ _ _ ≤ _).trans_eq
      (by unfold curlPrice; ring)).trans (mul_le_mul_of_nonneg_left (power_log_le hD) (by positivity))
  have hpt := potentialTop_log hD hA hU hp hc T
  have := fineValue_nonneg; have := fineSlope_nonneg
  dsimp only; unfold bandFactor publicBandConstant
  calc _ ≤ (1 + √2) * (errorFactor p hc ρ H J * (A + U) * Real.log D ^ 11) +
           (4 + √2) * (curlPrice ρ (topFactor p hc) (oneFactor hc) * (A + U) * Real.log D ^ 11) +
           (4 * fineValue + fineSlope) * (topFactor p hc * (A + U) * Real.log D ^ 11) := by gcongr
    _ = _ := by ring

end

/-!
## Equivariant Selection of the Time Correction

Group-average the potential, its time derivative, and the potential error on each band. Equivariance of the prior velocity commutes transport with averaging.
The final quadratic stress is formed directly from the averaged velocity, preserving the same quantitative constants.
-/

section

open scoped ENNReal

variable {a b L r ν B ℓ ρ P Q K : ℝ} {v V H E J : Velocity}

theorem BandEvolution.average (h : BandEvolution L ν r a b v V H E J) (hL : 0 < L)
    (hv : TransportOn v a b) (he : ∀ t ∈ Icc a b, Equivariant (v t))
    (hj : ∀ᵐ t ∂volume.restrict (Icc a b), Equivariant (J t)) :
    BandEvolution L ν r a b v (averageVelocity V) (averageVelocity H) (averageVelocity E) J := by
  refine ⟨fun t ht => smooth_average (h.smooth t ht), h.slope.mono fun _ ht => smooth_average ht,
    fun t ht => smooth_average (h.error t ht), fun l x =>
      ((TimePrimitive.sum (I := Finset.univ) fun g _ =>
        ((h.primitive (l.map g.perm) (act g⁻¹ x)).map (rotate g).toContinuousLinearEquiv.toContinuousLinearMap).smul
          (axisSign g l)).smul (24 : ℝ)⁻¹).congr
        (fun t ht => (partialsSlice_average (h.smooth t ht) l x).symm)
        (h.slope.mono fun _ ht => (partialsSlice_average ht l x).symm), ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, h.slope, h.equation, hj] with t ht hH hq hJ
  have hV := h.smooth t ht; have hE := h.error t ht; have hu := hv.smooth t ht; have hz := hv.div t ht
  have hd := hE.sub (hH.add (smooth_transportPart (smooth_coarse hL r (v t)) hV L ν))
  have h₀ : physicalCurl L (E t - (H t + transportPart L ν (coarseVelocity L r (v t)) (V t))) = J t :=
    sub_right_inj.mp ((correction_balance hL hu hz hV hH hE r ν).symm.trans hq)
  have ha : averageVelocity E t - (averageVelocity H t + transportPart L ν (coarseVelocity L r (v t)) (averageVelocity V t)) =
      Rotations.average (E t - (H t + transportPart L ν (coarseVelocity L r (v t)) (V t))) := by
    rw [averageVelocity, averageVelocity, averageVelocity,
      transportPart_average hV (equivariant_of_push (he t ht) fun g => coarseVelocity_push hL g r (v t))]
    change averageSlice (E t) - (averageSlice (H t) + averageSlice _) = averageSlice _
    rw [map_sub, map_add]
  dsimp only
  rw [correction_balance hL hu hz (show SmoothSlice (averageVelocity V t) from smooth_average hV)
    (show SmoothSlice (averageVelocity H t) from smooth_average hH)
    (show SmoothSlice (averageVelocity E t) from smooth_average hE),
    ha, physicalCurl_average hd, h₀, hJ.average_eq_self]

section
variable [CriticalNS.Scale.Exponents]

theorem BandPrices.average {V E : Bands L ℓ → Velocity} {t : ℝ} (h : BandPrices L ℓ B P Q K V E t) :
    BandPrices L ℓ B P Q K (fun w => averageVelocity (V w)) (fun w => averageVelocity (E w)) t :=
  ⟨fun w => (h.potential w).average, fun w => smooth_average (h.smooth w), fun w =>
    let hs := sliceNorm_average (h.smooth w) L (wavelength L w) 1 le_rfl
    ⟨hs.trans (h.error w).1, (mul_le_mul_right hs _).trans (h.error w).2⟩⟩

end

variable {ι : Type} [Fintype ι] {F G : ℝ → Residual}

theorem equivariant_sum {U : ι → Slice} (h : ∀ j, Equivariant (U j)) : Equivariant (∑ j, U j) :=
  (equivariant_iff_push _).mpr fun g => by
    rw [push_sum]; exact Finset.sum_congr rfl fun j _ => (equivariant_iff_push _).mp (h j) g

variable [CriticalNS.Scale.Exponents]

section Correction

variable {n : ℕ} {hL : 0 < L} {V H E : Bands L (wavelength L n) → Velocity}

theorem TimeCorrection.average (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    (hv : TransportOn v a b) (he : ∀ t ∈ Icc a b, Equivariant (v t))
    (hB : 1 ≤ B) (hℓ : B ^ (-Scale.γ₂) ≤ wavelength L n) (hρ : 0 < ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hm : ∀ t ∈ Icc a b, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t ∈ Icc a b, L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B)
    (hF : ∀ᵐ t, forceNorm (F t) ≠ ∞) (hG : ∀ᵐ t, forceNorm (G t) ≠ ∞)
    (heF : ∀ᵐ t ∂volume.restrict (Icc a b), EquivariantResidual (F t))
    (heG : ∀ᵐ t ∂volume.restrict (Icc a b), EquivariantResidual (G t)) :
    TimeCorrection hL n B ρ P Q K a b v F G
      (fun i => averageVelocity (V i)) (fun i => averageVelocity (H i)) (fun i => averageVelocity (E i)) :=
  TimeCorrection.of_prices hv hL hB hℓ hρ hP hQ hK hm hΔ hF hG
    (fun w => (h.evolution w).average hL hv he <| by
      filter_upwards [heF, heG] with t ht hu
      exact equivariant_add (ht.band (wavelength_pos hL w) hL) (hu.band (wavelength_pos hL w) hL))
    (fun t ht => (h.bands t ht).average)

theorem TimeCorrection.equivariant (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    (hv : TransportOn v a b) (hu : ∀ t ∈ Icc a b, Equivariant (v t))
    (he : ∀ t ∈ Icc a b, ∀ w, Equivariant (V w t)) (hg : ∀ t ∈ Icc a b, ∀ w, Equivariant (E w t)) :
    (∀ t ∈ Icc a b, (∀ w, Equivariant (physicalCurl L (V w t))) ∧
      Equivariant (totalVelocity L V t) ∧
      Equivariant (physicalDiv L (totalStress L (radii L (wavelength L n) B) v V E t))) ∧
    (∀ t, EquivariantResidual (h.residual t)) := by
  have hf t (ht : t ∈ Icc a b) w := (h.evolution w).smooth t ht
  have hc t (ht : t ∈ Icc a b) w : Equivariant (physicalCurl L (V w t)) :=
    equivariant_of_push (he t ht w) fun g => physicalCurl_push (hf t ht w) g L
  have htot t (ht : t ∈ Icc a b) : Equivariant (totalVelocity L V t) := equivariant_sum (hc t ht)
  have h₀ t (ht : t ∈ Icc a b) : Equivariant (physicalDiv L (totalStress L (radii L (wavelength L n) B) v V E t)) := by
    have hsm := smooth_totalVelocity L (hf t ht)
    have hs w := smooth_correctionStress hL (hv.smooth t ht) (hf t ht w) ((h.evolution w).error t ht) (radii L (wavelength L n) B w)
    rw [totalStress, physicalDiv_add (smooth_outerTensor hsm hsm) (smoothTensor_sum hs),
      physicalDiv_outer hsm hsm (totalVelocity_solenoidal L (hf t ht)), physicalDiv_sum hs]
    exact equivariant_add (equivariant_physicalAdvection hsm (htot t ht) (htot t ht) L)
      (equivariant_sum fun w => equivariant_correction_div hL (hv.smooth t ht) (hv.div t ht)
        (hf t ht w) ((h.evolution w).error t ht) (hu t ht) (he t ht w) (hg t ht w) _)
  refine ⟨fun t ht => ⟨hc t ht, htot t ht, h₀ t ht⟩, fun t => ?_⟩
  by_cases ht : t ∈ Icc a b
  · rw [h.residual_eq ht]
    intro g; rw [stressResidual, pushResidual_force_box hL ((h.total t ht).stress.smooth.div.smul L⁻¹)]
    ext φ; change (∫ x, ⟪φ.val x, push g (physicalDiv L _) x⟫ ∂boxVolume L⁻¹) =
      ∫ x, ⟪φ.val x, physicalDiv L _ x⟫ ∂boxVolume L⁻¹
    rw [(equivariant_iff_push _).mp (h₀ t ht)]
  · intro g; simp [residual, ht]

theorem TimeCorrection.average_equivariant
    (h : TimeCorrection hL n B ρ P Q K a b v F G
      (fun i => averageVelocity (V i)) (fun i => averageVelocity (H i)) (fun i => averageVelocity (E i)))
    (hv : TransportOn v a b) (hu : ∀ t ∈ Icc a b, Equivariant (v t)) :
    (∀ t ∈ Icc a b, (∀ w, Equivariant (physicalCurl L (averageVelocity (V w) t))) ∧
      Equivariant (totalVelocity L (fun i => averageVelocity (V i)) t)) ∧
    (∀ t, EquivariantResidual (h.residual t)) :=
  let he := h.equivariant hv hu (fun _ _ _ => Rotations.average_equivariant _) (fun _ _ _ => Rotations.average_equivariant _)
  ⟨fun t ht => ⟨(he.1 t ht).1, (he.1 t ht).2.1⟩, he.2⟩

end Correction

end

end CriticalNS.Damped

namespace CriticalNS.Scheme

/-!
## Raw Support

Time derivative of the pre-projected input on the moving support and quiet times. Remove at most countably many right-isolated points of the quiet set; the resulting null set is uniform across all spatial points.
-/

open Chart Rotations Damped Scale Radial
open scoped FourierTransform Topology ContDiff

theorem ae_zero_epochs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ s →
      ∀ (f : ℝ → E) (v : E), (∀ r ∈ s, f r = 0) → HasDerivAt f v t → v = 0 := by
  refine (countable_setOfPred_isolated_right_within (s := s).ae_notMem volume).mono fun t ht hts f v hfs hdf => ?_
  have hu : UniqueDiffWithinAt ℝ s t := by
    rw [uniqueDiffWithinAt_iff_accPt, accPt_principal_iff_nhdsWithin]
    exact (neBot_iff.mpr fun hbot => ht ⟨hts, hbot⟩).mono (nhdsWithin_mono t fun x hx => ⟨hx.1, ne_of_gt hx.2⟩)
  exact hu.eq_deriv s hdf.hasDerivWithinAt ((hasDerivWithinAt_const t s (0 : E)).congr hfs (hfs t hts))

variable {F : Residual} {D ν r t : ℝ} {u X : Slice} {W : Velocity}

theorem slope_equivariant (he : ∀ s, Equivariant (W s))
    (hd : ∀ x, HasDerivAt (fun s => W s x) (X x) t) : Equivariant X := fun g x =>
  (hd (act g x)).unique (((rotate g).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hd x)).congr_of_eventuallyEq (Eventually.of_forall fun s => he s g x))

theorem StepEquation.equivariant (h : StepEquation D ν u X F) (hD : 0 < D) (hu : SmoothSlice u)
    (hX : SmoothSlice X) (hd : divergenceX u = 0) (he : Equivariant u) (hx : Equivariant X) :
    EquivariantResidual F := by
  have hm := momentum_smooth hu hX D ν
  have hf : F = forceAction (boxVolume D⁻¹) _ (smooth_integrable_finite hm) := by ext φ; exact h φ
  have hmeq : Equivariant (momentum D ν u X) := (equivariant_iff_push _).mpr fun g => by
    have hadd (a b : Slice) : push g (a + b) = push g a + push g b := map_add (pushSlice g) a b
    have hsub (a b : Slice) : push g (a - b) = push g a - push g b := map_sub (pushSlice g) a b
    rw [momentum, physicalDiv_outer hu hu hd, hadd, hsub, push_smul, ← physicalLaplace_push hu,
      ← physicalAdvection_push hu, (equivariant_iff_push _).mp he g, (equivariant_iff_push _).mp hx g]
  intro g; rw [hf, pushResidual_force_box hD hm]; ext φ
  change boxPair D φ (push g (momentum D ν u X)) = boxPair D φ (momentum D ν u X)
  rw [(equivariant_iff_push _).mp hmeq g]

variable [CriticalNS.Scale.Exponents]

theorem LocalSource.of_input {n : ℕ} {E : ℝ → ℝ} {c b a : ℝ} {F : ℝ → Residual} {Y : Velocity}
    (hE : Continuous E) (hD : 0 < D) (hw : ∀ t, SmoothSlice (W t)) (he : ∀ t, Equivariant (W t))
    (hs : ∀ t x, beta n * shellRadius E c b a t / D < flatDist x 0 → W t x = 0)
    (hq : ∀ t, energyTime E b a t ≤ 2 → W t = 0)
    (hd : ∀ᵐ t, SmoothSlice (Y t) ∧ ∀ x, HasDerivAt (fun s => W s x) (Y t x) t)
    (hf : ∀ᵐ t, StepEquation D ν (leray (W t)) (leray (Y t)) (F t))
    (hm : ∀ φ, AEStronglyMeasurable (fun t => F t φ) volume)
    (hb : ∀ᵐ t, forceNorm (F t) + stressNorm D (F t) ≤ ENNReal.ofReal r) :
    LocalSource n E c b a D r F := by
  have hr : Continuous (fun t => beta n * shellRadius E c b a t / D) := by
    unfold shellRadius
    exact (continuous_const.mul (continuous_const.mul (hE.comp (continuous_const.mul continuous_id)).sqrt)).div_const _
  refine ⟨hm, hb, ?_, ?_, ?_⟩
  · filter_upwards [hd, hf] with t h ht
    exact ht.equivariant hD (smooth_leray (hw t)) (smooth_leray h.1) (divergenceX_leray (hw t))
      (equivariant_leray (hw t) (he t)) (equivariant_leray h.1 (slope_equivariant he h.2))
  · filter_upwards [hd, hf] with t h ht
    exact ht.localAt hD (hw t) h.1 (hs t) fun x hx =>
      (h.2 x).unique ((hasDerivAt_const t (0 : Vec)).congr_of_eventuallyEq
        ((hr.continuousAt.eventually (gt_mem_nhds hx)).mono fun s hs' => hs s x hs'))
  · filter_upwards [hd, hf, ae_zero_epochs (E := Vec) {s | energyTime E b a s ≤ 2}] with t h ht hz hq'
    exact ht.zero hD (hw t) h.1 (hq t hq')
      (funext fun x => hz hq' (fun s => W s x) (Y t x) (fun s hs' => congrFun (hq s hs') x) (h.2 x))

end CriticalNS.Scheme
