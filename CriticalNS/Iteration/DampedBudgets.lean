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

section Shard_BogovskiiRateZero

/-! The total integral of the derivative kernel vanishes. Differentiate the total mass along a bounded smooth path at unit radius,
and obtain the result for all positive radii by scaling. -/
namespace CriticalNS.Bogovskii
open Set MeasureTheory Metric
open scoped ContDiff

theorem density_path_smooth {R : ℝ → ℝ} (hR : ∀ s, 0 < R s) (hc : ContDiff ℝ ∞ R) :
    ContDiff ℝ ∞ (fun p : ℝ × Vec => density (hR p.1) p.2) := by
  have he : (fun p : ℝ × Vec => density (hR p.1) p.2) =
      fun p => ((R p.1)^3)⁻¹ * density zero_lt_one ((R p.1)⁻¹ • p.2) :=
    funext fun p => density_rescale (hR p.1) p.2
  rw [he]
  have hi : ContDiff ℝ ∞ (fun p : ℝ × Vec => R p.1) := hc.comp contDiff_fst
  have hu : ContDiff ℝ ∞ (fun p : ℝ × Vec => (R p.1)⁻¹ • p.2) :=
    (hi.inv (fun p => (hR p.1).ne')).smul contDiff_snd
  exact ((hi.pow 3).inv (fun p => pow_ne_zero _ (hR p.1).ne')).mul
    ((density_smooth zero_lt_one).comp hu)

private theorem integral_rateProfile : (∫ x, rateProfile x) = 0 := by
  let R := fun t : ℝ => 1 + t / (1+t^2)
  have hR (s : ℝ) : 0 < R s := by
    rw [show R s = (1+s^2+s)/(1+s^2) by unfold R; field_simp]
    exact div_pos (by nlinarith [sq_nonneg (s+1/2)]) (by positivity)
  have hR' (s : ℝ) : R s ≤ 2 := by
    unfold R
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (s-1/2)]
  have hc : ContDiff ℝ ∞ R := contDiff_const.add
    (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) (fun s => by
      change 1+s^2 ≠ (0:ℝ)
      positivity))
  have ht : HasDerivAt R 1 0 := by
    have h := hasDerivAt_id' (0:ℝ)
    refine ((h.div ((h.pow 2).const_add 1) (by norm_num)).const_add 1).congr_deriv ?_
    norm_num
  have hp := HarmonicMean.scale_deriv_compact (A:=fun s x => density (hR s) x)
    (B:=rateProfile) (t:=0) (density_path_smooth hR hc) (by
      intro s y hy
      apply image_eq_zero_of_notMem_tsupport
      rw [density_tsupport,mem_closedBall,dist_zero_right]
      linarith [hR' s]) (fun x => by
        refine (density_hasDerivAt hR ht x).congr_deriv ?_
        simp [densityRate,R])
  simp_rw [density_unit] at hp
  exact hp.unique (hasDerivAt_const _ _)

private theorem integral_densityRate {r : ℝ} (hr : 0 < r) : (∫ x, densityRate hr x) = 0 := by
  unfold densityRate
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume rateProfile hr.le,
    integral_rateProfile,smul_zero,mul_zero]
end CriticalNS.Bogovskii

end Shard_BogovskiiRateZero

section Shard_DampedJointMass

/-!
# Joint Budget for Zeroth- and First-Order Local Masses

Sum the velocity and three directional derivatives within a single norm. After weighting the distinct commutator terms, only the
maximum of the corresponding coefficients is paid, and the ball-volume constant is retained until the final step.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart MeasureTheory Scale
open scoped Real ENNReal

variable {D R d B P Q r : ℝ} {u : Slice}

@[expose] def localBandBudget (B R d P Q : ℝ) : ℝ :=
  min (Q * bandMass B d) (π*4/3*P * (R^3 * bandPeak B d))

theorem localBandBudget_le (hB : 0 < B) (hR : 0 < R) (hd : 0 < d) (P : ℝ) (hQ : 0 ≤ Q) :
    localBandBudget B R d P Q ≤ max Q (π*4/3*P) * localMass B R d := by
  rw [localBandBudget,localMass,mul_min_of_nonneg _ _ (le_max_of_le_left hQ)]
  exact min_le_min (mul_le_mul_of_nonneg_right (le_max_left _ _) (bandMass_pos hB hd).le)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by positivity) (bandPeak_pos hB hd).le))

private theorem localBoxMass_jet (D : ℝ) (hd : 0 ≤ d) (hu : SmoothSlice u) (r : ℝ) :
    localBoxMass D r u + d * (∑ j, localBoxMass D r (physicalDiff D j u)) =
      ∫ x in {x | flatDist x 0 ≤ r}, jetMass (d/D) 1 (fun l => partialsSlice l u) x
        ∂boxVolume D⁻¹ := by
  let μ := (boxVolume D⁻¹).restrict {x | flatDist x 0 ≤ r}
  have hi (i : Axis) : Integrable (fun x => ‖physicalDiff D i u x‖) μ :=
    (smooth_integrable_finite (smooth_physicalDiff hu D i)).norm
  simp only [localBoxMass,jetMass_physical D hd]
  rw [integral_add (smooth_integrable_finite (μ := μ) hu).norm
      ((integrable_finsetSum _ fun j _ => hi j).const_mul _),
    integral_const_mul,integral_finsetSum _ (fun j _ => hi j)]

private theorem VelocityBounds.localBox_jet (h : VelocityBounds D d B P Q u)
    (hD : 0 < D) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 < R) (hs : R/D < 1/2) :
    localBoxMass D (R/D) u + d * (∑ j, localBoxMass D (R/D) (physicalDiff D j u)) ≤
      localBandBudget B R d P Q := by
  refine le_min ?_ ?_
  · refine le_trans ?_ (h.one_mass hD hd hQ)
    exact add_le_add (localBoxMass_le hD h.smooth _)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        localBoxMass_le hD (smooth_physicalDiff h.smooth D j) _) hd.le)
  have ht := τ_pos hB
  have hp := jetMass_le_top hD hd.le h.smooth (by positivity)
    ((sliceNorm_mono D le_rfl (by decide : 1 ≤ 2) ∞ u).trans h.top)
  rw [localBoxMass_jet D hd.le h.smooth]
  refine (integral_mono_of_nonneg
    (.of_forall fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (integrable_const _) (.of_forall hp)).trans_eq ?_
  rw [setIntegral_const,Scheme.box_ball hD hR.le hs,smul_eq_mul,bandPeak]
  ring

theorem VelocityBounds.localBox_linear (h : VelocityBounds D d B P Q u)
    (hD : 0 < D) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 < R) (hs : R/D < 1/2) {A : ℝ} (hA : 0 ≤ A) (C : ℝ) :
    A * localBoxMass D (R/D) u + C * (∑ j, localBoxMass D (R/D) (physicalDiff D j u)) ≤
      max A (C/d) * localBandBudget B R d P Q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.localBox_jet hD hd hB hP hQ hR hs)
    (le_max_of_le_left hA))
  rw [mul_add,← mul_assoc _ d]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (localBoxMass_nonneg _ _ _))
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp (le_max_right _ _))
      (Finset.sum_nonneg fun _ _ => localBoxMass_nonneg _ _ _))

end CriticalNS.Damped

end Shard_DampedJointMass

section Shard_DampedLogBudget

/-!
# Logarithmic Constants for Simultaneous Selection

Here D is the total scale selectionP in the simultaneous selection. The L∞ coefficients of the third-order potential and second-order velocity
lose at most (log D)^11, while the L¹ coefficients incur no logarithmic loss. The truncated high-frequency term carries a separate log B.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter
open scoped ENNReal Real

variable {L ℓ D B ρ A U W C cE p c : ℝ}

theorem log_ge_one (hD : 4 ≤ D) : 1 ≤ Real.log D := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [Real.log_inv] at hh
  have he := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ D by linarith)
  rw [Real.log_pow] at he
  norm_num at he
  linarith

theorem log_band_count (hℓ : 0 < ℓ) (hr : L/ℓ ≤ D^2) (hD : 4 ≤ D) :
    (Fintype.card (Bands L ℓ) : ℝ) ≤ 4 / Real.log 2 * Real.log D := by
  have hh : (Fintype.card (Bands L ℓ) : ℝ) ≤ 2 * (selectionDepth D : ℝ) + 1 := by
    rw [Fintype.card_coe]
    exact_mod_cast selection_band_count hℓ hr (by linarith : 0 < D)
  rw [show (4:ℝ) / Real.log 2 = 2 * (2 / Real.log 2) by ring,mul_assoc]
  exact hh.trans ((by linarith : 2 * (selectionDepth D : ℝ) + 1 ≤ 2 * (selectionDepth D + 1 : ℝ)).trans
    (mul_le_mul_of_nonneg_left (selectionDepth_add_one hD) zero_le_two))

private theorem prefixTop_log (hD : 4 ≤ D) (hA : 0 ≤ A) (hp : 0 < p) (hc : c < 1/4)
    (hW : 0 ≤ W) :
    prefixTopConstant (selectionDepth D) 3 (blockCoefficient p hc * A * Real.log D ^ 10) W ≤
      (W/2 * intervalCoefficient p hc) * A * Real.log D ^ 11 := by
  have hx := blockCoefficient_nonneg hp hc
  unfold prefixTopConstant
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (selectionDepth_add_one hD) hW) (by positivity))
      (by positivity)).trans_eq ?_
  unfold intervalCoefficient
  ring

private theorem stepTop_log (hD : 4 ≤ D) (hA : 0 ≤ A) (hp : 0 < p) (hc : c < 1/4)
    (T : Option ℝ) :
    stepTopConstant D A p hc T ≤ intervalCoefficient p hc * A * Real.log D ^ 11 := by
  obtain ⟨hw,hW⟩ := variationFactor_bounds T
  have h := intervalCoefficient_nonneg hp hc
  have h₀ := zero_le_one.trans (log_ge_one hD)
  refine (prefixTop_log hD hA hp hc (zero_le_one.trans hw)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left h (by linarith)) hA) (by positivity)

private theorem prefixOne_log (hB : 1 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hc : c < 1/4) :
    prefixOneConstant B Scale.γ₂ A W hc 3 ≤
      prefixOneConstant 1 Scale.γ₂ 1 W hc 3 * A := by
  have hc' := impulseConstant_pos hc 3
  have he := Real.rpow_le_one_of_one_le_of_nonpos hB
    (by linarith [Scale.γ₂_lt_one_fifteenth] : 2 * Scale.γ₂ - 2 ≤ 0)
  unfold prefixOneConstant
  refine (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by positivity)).trans_eq ?_
  rw [Real.one_rpow]
  ring

@[expose] def topFactor (p : ℝ) (hc : c < 1/4) :=
  max (intervalCoefficient p hc) (shortConstant 1)

@[expose] def oneFactor (hc : c < 1/4) :=
  max (prefixOneConstant 1 Scale.γ₂ 1 1 hc 3) (shortConstant 1)

theorem topFactor_nonneg (p : ℝ) (hc : c < 1/4) : 0 ≤ topFactor p hc :=
  (shortConstant_nonneg zero_le_one).trans (le_max_right _ _)

theorem oneFactor_nonneg (hc : c < 1/4) : 0 ≤ oneFactor hc :=
  (shortConstant_nonneg zero_le_one).trans (le_max_right _ _)

theorem potentialTop_log (hD : 4 ≤ D) (hA : 0 ≤ A) (hU : 0 ≤ U) (hp : 0 < p)
    (hc : c < 1/4) (T : Option ℝ) :
    potentialTop D A p hc T U ≤ topFactor p hc * (A+U) * Real.log D ^ 11 := by
  have h := log_ge_one hD
  have h₀ := zero_le_one.trans h
  have hi := one_le_pow₀ h (n := 11)
  rw [potentialTop,mul_add,add_mul]
  refine add_le_add ((stepTop_log hD hA hp hc T).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)
      (by positivity))) ?_
  refine (le_mul_of_one_le_right (shortConstant_nonneg hU) hi).trans ?_
  have hu : shortConstant U = shortConstant 1 * U := by unfold shortConstant; ring
  rw [hu]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hU) (by positivity)

theorem potentialOne_log (hB : 1 ≤ B) (hA : 0 ≤ A) (hU : 0 ≤ U) (hc : c < 1/4) :
    potentialOne B Scale.γ₂ A hc U ≤ oneFactor hc * (A+U) := by
  have he := Real.rpow_le_one_of_one_le_of_nonpos hB
    (by linarith [Scale.γ₂_lt_one_fifteenth] : 2 * Scale.γ₂ - 2 ≤ 0)
  rw [potentialOne,mul_add]
  refine add_le_add ((prefixOne_log hB hA zero_le_one hc).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)) ?_
  refine (mul_le_of_le_one_right (shortConstant_nonneg hU) he).trans ?_
  rw [show shortConstant U = shortConstant 1 * U by unfold shortConstant; ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hU

end CriticalNS.Damped

end Shard_DampedLogBudget

section Shard_DampedPublic

/-!
# Public Exponents and Margins for the Time Correction

Mass, divergence, pairing, and energy still admit their sharper individual estimates; here they are combined for the iteration.
The quadratic terms retain −99/100 and −49/50; the worst exponent −2/25 comes from the zeroth-order complementary drift term multiplied by the correction gradient.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

variable {L ℓ B ρ P Q K a b : ℝ}

theorem squareMass_margin (hB : 0 < B) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    squareMass B ℓ P Q ≤ P * Q * (sqrtBandFactor 0) ^ 2 * B ^ (-Scale.squareMassDecay) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [one_div, mul_inv, ← Real.rpow_neg_one B]
  exact (mul_le_mul_of_nonneg_left (inv_le_of_cutoff hB hℓ) (by positivity)).trans_eq (by
    rw [← Real.rpow_add hB,
      show -(1 : ℝ) + Scale.γ₂ = -Scale.squareMassDecay by unfold Scale.squareMassDecay; ring])

theorem squareForce_margin (hB : 0 < B) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    squareForce B ℓ P Q ≤ P * Q * sqrtBandFactor 0 * sqrtBandFactor 1 * B ^ (-Scale.squareForceDecay) := by
  have h₀ := sqrtBandFactor_pos 0
  have h₁ := sqrtBandFactor_pos 1
  have hℓ' := (Real.rpow_pos_of_pos hB _).trans_le hℓ
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [one_div, mul_inv, ← inv_pow, ← Real.rpow_neg_one B]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_pos.mpr hℓ').le (inv_le_of_cutoff hB hℓ) 2) (by positivity)).trans_eq
      (by
        rw [← Real.rpow_mul_natCast hB.le, ← Real.rpow_add hB,
          show -(1 : ℝ) + Scale.γ₂ * ↑(2 : ℕ) = -Scale.squareForceDecay by
            unfold Scale.squareForceDecay; push_cast; ring])

@[expose] def publicBandConstant (ρ P Q K : ℝ) :=
  (1 + √2) * K + (4 + √2) * curlPrice ρ P Q + (4 * fineValue + fineSlope) * P

@[expose] def publicErrorConstant (L ℓ ρ P Q K : ℝ) :=
  P * Q * (sqrtBandFactor 0 * sqrtBandFactor 1 + 2 * (sqrtBandFactor 0) ^ 2) +
    Fintype.card (Bands L ℓ) * publicBandConstant ρ P Q K

theorem bandPrice_public (hB : 1 ≤ B) (hρ : 0 ≤ ρ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K) :
    bandForcePrice B ρ P Q K + bandStressPrice B ρ P Q K + bandPairPrice B ρ P Q ≤
      publicBandConstant ρ P Q K * B ^ (-Scale.forceDecay) := by
  have hc := curlPrice_nonneg hρ hP hQ
  have hv := fineValue_nonneg
  have hs := fineSlope_nonneg
  have h₁ : B ^ (-Scale.commutatorForceDecay) ≤ B ^ (-Scale.forceDecay) :=
    Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg Scale.forceDecay_lt_commutatorForceDecay.le)
  have h₂ : B ^ (-Scale.commutatorDecay) ≤ B ^ (-Scale.forceDecay) :=
    Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg Scale.forceDecay_lt_commutatorDecay.le)
  have h₃ : B ^ (-Scale.fineSlopeDecay) ≤ B ^ (-Scale.forceDecay) :=
    Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg Scale.forceDecay_lt_fineSlopeDecay.le)
  have h₄ : B ^ (-Scale.stressDecay) ≤ B ^ (-Scale.forceDecay) :=
    Real.rpow_le_rpow_of_exponent_le hB (neg_le_neg Scale.forceDecay_lt_stressDecay.le)
  have hf := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ fineValue * P)
  have hd := mul_le_mul_of_nonneg_left h₃ hs
  unfold bandForcePrice bandStressPrice bandPairPrice fineDivPrice fineMassPrice
  refine (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) hP))
    (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity))
      (mul_le_mul_of_nonneg_left hf zero_le_two)))
    (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity)) hf)).trans_eq ?_
  unfold publicBandConstant
  ring

private theorem totalErrorPrice_public (hB : 1 ≤ B) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hρ : 0 ≤ ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K) (L : ℝ) :
    totalErrorPrice L ℓ B ρ P Q K ≤ publicErrorConstant L ℓ ρ P Q K * B ^ (-Scale.forceDecay) := by
  have hb := zero_lt_one.trans_le hB
  have h₀ := sqrtBandFactor_pos 0
  have h₁ := sqrtBandFactor_pos 1
  have hf := (squareForce_margin hb hℓ hP hQ).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB
      (neg_le_neg Scale.forceDecay_lt_squareForceDecay.le)) (by positivity))
  have hm := (squareMass_margin hb hℓ hP hQ).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB
      (neg_le_neg Scale.forceDecay_lt_squareMassDecay.le)) (by positivity))
  have hp := mul_le_mul_of_nonneg_left (bandPrice_public hB hρ hP hQ hK)
    (Nat.cast_nonneg (Fintype.card (Bands L ℓ)))
  refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add hf (add_le_add hm hm)) hp).trans_eq ?_)
  · unfold totalErrorPrice totalForcePrice totalMassPrice totalPairPrice
    ring
  unfold publicErrorConstant
  ring

theorem totalErrorPrice_margin {C e : ℝ} (hB : 1 ≤ B) (hℓ : B ^ (-Scale.γ₂) ≤ ℓ)
    (hρ : 0 ≤ ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hc : publicErrorConstant L ℓ ρ P Q K ≤ C * B ^ e) :
    totalErrorPrice L ℓ B ρ P Q K ≤ C * B ^ (e - Scale.forceDecay) := by
  have hb := zero_lt_one.trans_le hB
  refine (totalErrorPrice_public hB hℓ hρ hP hQ hK L).trans
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_)
  rw [mul_assoc, ← Real.rpow_add hb, sub_eq_add_neg]

private theorem TimeCorrection.zerr_public
    {v : Velocity} {F G : ℝ → Residual} {n : ℕ} {hL : 0 < L}
    {V H E : Bands L (wavelength L n) → Velocity}
    (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    (hB : 1 ≤ B) (hℓ : B ^ (-Scale.γ₂) ≤ wavelength L n)
    (hρ : 0 ≤ ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    {C : ℝ} (hc : publicErrorConstant L (wavelength L n) ρ P Q K ≤ C * B ^ Scale.publicErrorDecay)
    {t : ℝ} (ht : t ∈ Icc a b) :
    let z := totalVelocity L V
    forceNorm (h.residual t) + stressNorm L (h.residual t) +
      ENNReal.ofReal |∫ x, ⟪v t x, z t x⟫ ∂boxVolume L⁻¹| + ENNReal.ofReal (physicalEnergy L (z t)) ≤
      ENNReal.ofReal (C * B ^ (-Scale.publicErrorDecay)) := by
  refine (h.zerr ht).trans (ENNReal.ofReal_le_ofReal ?_)
  have h₀ := totalErrorPrice_margin hB hℓ hρ hP hQ hK hc
  rwa [show Scale.publicErrorDecay - Scale.forceDecay = -Scale.publicErrorDecay by
    unfold Scale.publicErrorDecay; ring] at h₀

end CriticalNS.Damped

end Shard_DampedPublic

section Shard_DampedRescale

/-!
# Physical Prior Velocity in Current Step Units

Here l is the length unit of the current step, with physical box side length D = 1/l. The torus keeps unit-period coordinates:
velocity is divided by U, time is multiplied by timeUnit, and each physical spatial derivative is multiplied by l.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open CriticalNS.Damped CriticalNS.Fourier Chart MeasureTheory Set

@[expose] def rescaledVelocity (B L : ℝ) (u : Velocity) (t : ℝ) : Slice :=
  (U B L)⁻¹ • u (timeUnit B L * t)

variable {B l a b α β t : ℝ} {u : Velocity}

private theorem rescaledVelocity_transport (hu : TransportOn u α β)
    (ht : MapsTo (timeUnit B l * ·) (Icc a b) (Icc α β)) :
    TransportOn (rescaledVelocity B l u) a b := by
  refine ⟨?_,fun t h => (hu.smooth _ (ht h)).smul _,?_⟩
  · let f : ℝ × Torus → ℝ × Torus := fun p => (timeUnit B l * p.1,p.2)
    have hf : Continuous f := (continuous_const.mul continuous_fst).prodMk continuous_snd
    have hm : MapsTo f (Icc a b ×ˢ univ) (Icc α β ×ˢ univ) :=
      fun _ h => ⟨ht h.1,h.2⟩
    exact continuousOn_const.smul (hu.continuous.comp hf.continuousOn hm)
  intro s hs
  rw [rescaledVelocity,divergenceX_smul (hu.smooth _ (ht hs)),hu.div _ (ht hs)]
  ext
  simp

private theorem rescaledVelocity_transport_on (hB : 0 < B) (hl : 0 < l)
    (hu : TransportOn u (timeUnit B l * a) (timeUnit B l * b)) :
    TransportOn (rescaledVelocity B l u) a b :=
  rescaledVelocity_transport hu fun _ hs =>
    ⟨mul_le_mul_of_nonneg_left hs.1 (timeUnit_pos hB hl).le,
      mul_le_mul_of_nonneg_left hs.2 (timeUnit_pos hB hl).le⟩

private theorem rescaledVelocity_mean (hu : (∫ x, u (timeUnit B l * t) x ∂dx) = 0) :
    (∫ x, rescaledVelocity B l u t x ∂dx) = 0 := by
  simp only [rescaledVelocity,Pi.smul_apply,integral_smul,hu,smul_zero]

private theorem rescaledVelocity_partial (hu : SmoothSlice (u (timeUnit B l * t))) (j : List Axis) :
    physicalPartial (1/l) j (rescaledVelocity B l u t) =
      (l^j.length / U B l) • partialsSlice j (u (timeUnit B l * t)) := by
  rw [physicalPartial,one_div,inv_pow,inv_inv,rescaledVelocity,partialsSlice_smul hu,smul_smul,
    div_eq_mul_inv]

private theorem rescaledVelocity_laplace_eq (hB : 0 < B) (hl : 0 < l)
    (hu : SmoothSlice (u (timeUnit B l * t))) :
    (1/l) * (∫ x, ‖laplacianSlice (rescaledVelocity B l u t) x‖ ∂dx) =
      (∫ x, ‖laplacianSlice (u (timeUnit B l * t)) x‖ ∂dx) / √B := by
  simp only [rescaledVelocity,laplacianSlice_smul hu,Pi.smul_apply,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr (U_pos hB hl)).le,integral_const_mul]
  rw [U]
  field_simp

theorem rescaledVelocity_laplace (hB : 0 < B) (hl : 0 < l)
    (hu : SmoothSlice (u (timeUnit B l * t)))
    (hΔ : (∫ x, ‖laplacianSlice (u (timeUnit B l * t)) x‖ ∂dx) ≤ B) :
    (1/l) * (∫ x, ‖laplacianSlice (rescaledVelocity B l u t) x‖ ∂dx) ≤ √B := by
  rw [rescaledVelocity_laplace_eq hB hl hu,div_le_iff₀ (Real.sqrt_pos.mpr hB),
    Real.mul_self_sqrt hB.le]
  exact hΔ

theorem rescaledVelocity_energy (hB : 0 < B) (hl : 0 < l) (u : Velocity) (t : ℝ) :
    physicalEnergy (1/l) (rescaledVelocity B l u t) =
      (∫ x, ‖u (timeUnit B l * t) x‖^2 ∂dx) / (B*l) := by
  rw [physicalEnergy,one_div,inv_inv,integral_boxVolume hl]
  simp only [rescaledVelocity,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr
    (U_pos hB hl)).le,mul_pow,integral_const_mul,inv_pow]
  rw [← U_energy hB hl,div_eq_mul_inv,mul_inv,← mul_assoc]
  ac_rfl

end CriticalNS.Scale

end Shard_DampedRescale

section Shard_DampedRotate

/-!
# Signed Rotations and the Time Correction

Apply rotations to the constructed bands. Ordered partial derivatives of any order undergo only sign changes and permutations,
so the full sliceNorm is rotation-invariant and orbit averaging does not increase it. No drift or damping equivariance is needed here.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter Rotations
open scoped ENNReal NNReal RealInnerProductSpace

variable {L d B P Q : ℝ} {u f : Slice} {q : ℝ≥0∞}

@[expose] def axisSign (g : Gamma) : List Axis → ℝ
  | [] => 1
  | j::l => axisSign g l * ((g.ε j : ℤ) : ℝ)

theorem norm_axisSign (g : Gamma) (l : List Axis) : ‖axisSign g l‖ = 1 := by
  induction l with
  | nil => simp [axisSign]
  | cons j l ih =>
    rw [axisSign,norm_mul,ih]
    rcases Int.units_eq_one_or (g.ε j) with h | h <;> simp [h]

private theorem partialsSlice_push (hu : SmoothSlice u) (g : Gamma) (l : List Axis) :
    partialsSlice l (push g u) = axisSign g l • push g (partialsSlice (l.map g.perm) u) := by
  induction l with
  | nil => simp [axisSign]
  | cons j l ih =>
    rw [partialsSlice_cons,ih,partialSlice_smul (smooth_push (smooth_partialsSlice hu _) _),
      List.map_cons,partialsSlice_cons,axisSign,mul_smul]
    funext x
    rw [Pi.smul_apply,partialSlice_push (smooth_partialsSlice hu _)]
    rfl

private theorem physicalPartial_push (hu : SmoothSlice u) (g : Gamma) (L : ℝ) (l : List Axis) :
    physicalPartial L l (push g u) = axisSign g l • push g (physicalPartial L (l.map g.perm) u) := by
  simp only [physicalPartial,partialsSlice_push hu,List.length_map]
  rw [smul_comm]
  funext x
  simp only [Pi.smul_apply,push,map_smul]

private theorem eLpNorm_push (hu : SmoothSlice u) (g : Gamma) (L : ℝ) (q : ℝ≥0∞) :
    eLpNorm (push g u) q (boxVolume L⁻¹) = eLpNorm u q (boxVolume L⁻¹) := by
  rw [← eLpNorm_comp_measurePreserving hu.continuous.aestronglyMeasurable
    (measurePreserving_box_act L g⁻¹)]
  exact eLpNorm_congr_norm_ae (smooth_push hu g).continuous.aestronglyMeasurable
    (hu.continuous.comp (continuous_act g⁻¹)).aestronglyMeasurable
    (ae_of_all _ fun _ => (rotate g).norm_map _)

private theorem sliceNorm_push (hu : SmoothSlice u) (g : Gamma) (L d : ℝ) (k : ℕ) (q : ℝ≥0∞) :
    sliceNorm L d k q (push g u) = sliceNorm L d k q u := by
  rw [sliceNorm_eq,sliceNorm_eq]
  refine Finset.sum_bij' (fun l _ => l.map g.perm) (fun l _ => l.map g.perm.symm)
    (by simp) (by simp) (by simp [Function.comp_def]) (by simp [Function.comp_def]) ?_
  intro l _
  rw [physicalPartial_push hu,eLpNorm_const_smul,← ofReal_norm,norm_axisSign,ENNReal.ofReal_one,
    one_mul,eLpNorm_push (show SmoothSlice (physicalPartial L (l.map g.perm) u) from
      (smooth_partialsSlice hu _).smul _),List.length_map]

private theorem smooth_average (hu : SmoothSlice u) : SmoothSlice (average u) :=
  (smooth_orbit hu).smul _

private theorem sliceNorm_average (hu : SmoothSlice u) (L d : ℝ) (k : ℕ) (hq : 1 ≤ q) :
    sliceNorm L d k q (average u) ≤ sliceNorm L d k q u := by
  rw [Rotations.average,sliceNorm_smul _ _ _ _ (smooth_orbit hu),orbit_eq_sum]
  refine (mul_le_mul_right (sliceNorm_sum_le L d k hq
    (J := Finset.univ) (fun g _ => smooth_push hu g)) _).trans_eq ?_
  simp only [sliceNorm_push hu,Finset.sum_const,Finset.card_univ,card_gamma,nsmul_eq_mul,
    abs_of_pos (by positivity : (0:ℝ) < (24:ℝ)⁻¹),
    ENNReal.ofReal_inv_of_pos (by positivity : (0:ℝ) < 24)]
  norm_num [← mul_assoc,ENNReal.inv_mul_cancel]

theorem PotentialBounds.average (h : PotentialBounds L d B P Q u) :
    PotentialBounds L d B P Q (Rotations.average u) :=
  ⟨smooth_average h.smooth,(sliceNorm_average h.smooth L d 3 le_top).trans h.top,
    (sliceNorm_average h.smooth L d 3 le_rfl).trans h.one⟩

@[expose] def averageVelocity (V : Velocity) (t : ℝ) : Slice := Rotations.average (V t)

theorem partialsSlice_average (hu : SmoothSlice u) (l : List Axis) (x : Torus) :
    partialsSlice l (Rotations.average u) x =
      (24 : ℝ)⁻¹ • ∑ g : Gamma,
        axisSign g l • rotate g (partialsSlice (l.map g.perm) u (act g⁻¹ x)) := by
  rw [Rotations.average,partialsSlice_smul (smooth_orbit hu),orbit_eq_sum,
    partialsSlice_sum (fun g => smooth_push hu g),Pi.smul_apply,Finset.sum_apply]
  simp only [partialsSlice_push hu,Pi.smul_apply,push]

variable {a b : ℝ} {V H : Velocity}

private theorem timePrimitive_average (hV : ∀ t ∈ Icc a b, SmoothSlice (V t))
    (hH : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t))
    (h : ∀ l x, TimePrimitive (fun t => partialsSlice l (V t) x)
      (fun t => partialsSlice l (H t) x) a b) (l : List Axis) (x : Torus) :
    TimePrimitive (fun t => partialsSlice l (averageVelocity V t) x)
      (fun t => partialsSlice l (averageVelocity H t) x) a b := by
  have hp (g : Gamma) := ((h (l.map g.perm) (act g⁻¹ x)).map
    (rotate g).toContinuousLinearEquiv.toContinuousLinearMap).smul (axisSign g l)
  refine ((TimePrimitive.sum (I := Finset.univ) (fun g _ => hp g)).smul (24 : ℝ)⁻¹).congr ?_ ?_
  · exact fun t ht => (partialsSlice_average (hV t ht) l x).symm
  exact hH.mono fun _ ht => (partialsSlice_average ht l x).symm

theorem TimeLipschitzOn.average (h : TimeLipschitzOn V a b)
    (hs : ∀ t ∈ Icc a b, SmoothSlice (V t)) :
    TimeLipschitzOn (averageVelocity V) a b := by
  intro k
  obtain ⟨C,hC⟩ := h k
  refine ⟨C,fun l hl x => lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro t ht r hr
  rw [averageVelocity,averageVelocity,partialsSlice_average (hs t ht),partialsSlice_average (hs r hr),
    dist_eq_norm_sub,← smul_sub,← Finset.sum_sub_distrib,norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  have he (g : Gamma) := (hC (l.map g.perm) (by simpa) (act g⁻¹ x)).dist_le_mul t ht r hr
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    (g := fun _ => (C : ℝ) * dist t r) (fun g _ => ?_))
    (norm_nonneg _)).trans_eq ?_
  · rw [← smul_sub,← map_sub,norm_smul,norm_axisSign,one_mul,LinearIsometryEquiv.norm_map,
      ← dist_eq_norm_sub]
    exact he g
  simp only [Finset.sum_const,Finset.card_univ,card_gamma,nsmul_eq_mul,Real.norm_eq_abs,
    abs_of_pos (by positivity : (0:ℝ) < (24:ℝ)⁻¹)]
  norm_num [← mul_assoc]

end CriticalNS.Damped

end Shard_DampedRotate

section Shard_DampedSpatialTest

/-!
# Spatial Integration by Parts in Physical Coordinates

Preserve the component ordering of the time slope and nonlinear terms. Divergence-free test fields may carry a constant vector,
which is annihilated by the zero-mean property of the slope without imposing a zero-mean assumption on the test.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open CriticalNS.Fourier Damped Chart MeasureTheory
open scoped RealInnerProductSpace

variable {u X ψ : Slice} {f g : Torus → ℝ} {R : TensorField} {F : Residual}

theorem solenoidal_spatial_test (hu : SmoothSlice u) (hd : divergenceX u = 0)
    {ψ : Torus → ℝ} (hψ : SmoothScalar ψ) :
    (∫ x, ∑ i, u x i * partialX i ψ x ∂dx) = 0 := by
  have hi := integral_inner_gradientX hψ hu
  rw [hd] at hi
  simp only [Pi.zero_apply,mul_zero,integral_zero,neg_zero] at hi
  simp_rw [real_inner_comm _ (gradientX ψ _),Hill.inner_sum] at hi
  exact hi

private theorem spatialProduct_integrable (hf : SmoothScalar f) (hg : SmoothScalar g) :
    Integrable (fun x => f x * g x) dx :=
  (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem laplacianX_pair (hf : SmoothScalar f) (hg : SmoothScalar g) :
    (∫ x, laplacianX f x * g x ∂dx) = ∫ x, f x * laplacianX g x ∂dx := by
  simp only [laplacianX,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => spatialProduct_integrable ((hf.partialX j).partialX j) hg,
    integral_finsetSum _ fun j _ => spatialProduct_integrable hf ((hg.partialX j).partialX j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_partialX_mul (hf.partialX j) hg,integral_partialX_mul hf (hg.partialX j),neg_neg]

private theorem tensorDiv_pair (hR : SmoothTensor R) (hs : SmoothSlice ψ) :
    (∫ x, ⟪ψ x,tensorDiv R x⟫ ∂dx) =
      -(∫ x, ∑ i, ∑ j, R i j x * partialX j (fun y => ψ y i) x ∂dx) := by
  have hf (i j) := spatialProduct_integrable ((hR i j).partialX j) (hs i)
  have hg (i j) := spatialProduct_integrable (hR i j) ((hs i).partialX j)
  simp_rw [real_inner_comm _ (ψ _),Hill.inner_sum,tensorDiv_apply,Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hf i j,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hg i j,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hf i j,integral_finsetSum _ fun j _ => hg i j,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => integral_partialX_mul (hR i j) (hs i) j

private theorem diffusion_pair (hu : SmoothSlice u) (hs : SmoothSlice ψ) :
    (∫ x, ⟪ψ x,laplacianSlice u x⟫ ∂dx) =
      ∫ x, ∑ i, u x i * laplacianX (fun y => ψ y i) x ∂dx := by
  simp_rw [real_inner_comm _ (ψ _),Hill.inner_sum,laplacianSlice_apply]
  rw [integral_finsetSum _ fun i _ => spatialProduct_integrable (smooth_laplacianX (hu i)) (hs i),
    integral_finsetSum _ fun i _ => spatialProduct_integrable (hu i) (smooth_laplacianX (hs i))]
  exact Finset.sum_congr rfl fun i _ => laplacianX_pair (hu i) (hs i)

theorem spatial_test_integrable (hu : SmoothSlice u) (hs : SmoothSlice ψ) :
    Integrable (fun x => ∑ i, (u x i * laplacianX (fun y => ψ y i) x +
      ∑ j, u x i * u x j * partialX j (fun y => ψ y i) x)) dx :=
  integrable_finsetSum _ fun i _ =>
    (spatialProduct_integrable (hu i) (smooth_laplacianX (hs i))).add
      (integrable_finsetSum _ fun j _ =>
        spatialProduct_integrable (smooth_outerTensor hu hu i j) ((hs i).partialX j))

private theorem StepEquation.spatial_test (h : StepEquation 1 1 u X F)
    (hu : SmoothSlice u) (hX : SmoothSlice X) (φ : SpatialTest) :
    F φ = (∫ x, ∑ i, X x i * φ.val x i ∂dx) -
      ∫ x, ∑ i, (u x i * laplacianX (fun y => φ.val y i) x +
        ∑ j, u x i * u x j * partialX j (fun y => φ.val y i) x) ∂dx := by
  have hs := test_smooth φ
  have hi := smooth_outerTensor hu hu
  rw [h φ,momentum,physicalLaplace,physicalDiv,one_pow,inv_one,one_smul,one_smul,one_smul,
    boxPair_add _ _ (hX.sub (smooth_laplacianSlice hu)) hi.div,
    boxPair_sub _ _ hX (smooth_laplacianSlice hu)]
  simp only [boxPair,inv_one,integral_boxVolume zero_lt_one,one_pow,one_mul]
  rw [diffusion_pair hu hs,tensorDiv_pair hi hs]
  simp_rw [Finset.sum_add_distrib]
  have hij (i j : Axis) : Integrable (fun x => u x i * u x j * partialX j (fun y => φ.val y i) x) dx :=
    spatialProduct_integrable (hi i j) ((hs i).partialX j)
  rw [integral_add
    (integrable_finsetSum _ fun i _ => spatialProduct_integrable (hu i) (smooth_laplacianX (hs i)))
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j)]
  simp_rw [real_inner_comm _ (φ.val _),Hill.inner_sum,outerTensor]
  ring

private theorem project_solenoidal (hs : SmoothSlice ψ) (hd : divergenceX ψ = 0) :
    (projectTest ψ hs).val = fun x => ψ x - ∫ y, ψ y ∂dx := by
  change leray ψ = _
  funext x
  simp only [leray,hd,solvePoisson_zero,gradientX_zero,Pi.zero_apply,sub_zero]

theorem spatialGradient_project_solenoidal (hs : SmoothSlice ψ) (hd : divergenceX ψ = 0) :
    spatialGradient 1 (projectTest ψ hs).val = spatialGradient 1 ψ := by
  ext x i j
  simp only [spatialGradient,inv_one,one_smul,partialSlice,project_solenoidal hs hd,
    PiLp.sub_apply,partialX_sub_const]

private theorem pair_project_solenoidal (hX : SmoothSlice X) (hXm : (∫ x, X x ∂dx) = 0)
    (hs : SmoothSlice ψ) (hd : divergenceX ψ = 0) :
    (∫ x, ∑ i, X x i * (projectTest ψ hs).val x i ∂dx) =
      ∫ x, ∑ i, X x i * ψ x i ∂dx := by
  have hc : SmoothSlice (fun _ => ∫ y, ψ y ∂dx) := fun _ => contDiff_const
  simp_rw [← Hill.inner_sum,real_inner_comm _ (X _),project_solenoidal hs hd,inner_sub_left]
  rw [integral_sub (integrable_inner_slice hs hX) (integrable_inner_slice hc hX),
    integral_inner hX.integrable,hXm,inner_zero_right,sub_zero]

theorem StepEquation.solenoidal_test (h : StepEquation 1 1 u X F)
    (hu : SmoothSlice u) (hX : SmoothSlice X) (hXm : (∫ x, X x ∂dx) = 0)
    (hs : SmoothSlice ψ) (hd : divergenceX ψ = 0) :
    F (projectTest ψ hs) = (∫ x, ∑ i, X x i * ψ x i ∂dx) -
      ∫ x, ∑ i, (u x i * laplacianX (fun y => ψ y i) x +
        ∑ j, u x i * u x j * partialX j (fun y => ψ y i) x) ∂dx := by
  rw [h.spatial_test hu hX, pair_project_solenoidal hX hXm hs hd]
  simp only [project_solenoidal hs hd,PiLp.sub_apply,laplacianX,partialX_sub_const]

end CriticalNS.Scheme

end Shard_DampedSpatialTest

section Shard_DampedLongBudget

/-!
# Logarithmic Dependence of Long-Time Terms

The eleventh-power logarithmic loss in the L∞ coefficient becomes (log D)^(22/3) under 2/3-interpolation.
Constants for cross terms, commutators, and damping are listed separately here without combining A + U into the long-time term.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter
open scoped ENNReal Real

variable {D B ρ A U P Q p c X Y : ℝ}

private theorem mixed_log (hD : 4 ≤ D) (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h₀ : P ≤ X * A * Real.log D ^ 11) (h₁ : Q ≤ Y * A) :
    P ^ (2/3 : ℝ) * Q ^ (1/3 : ℝ) ≤
      (X ^ (2/3 : ℝ) * Y ^ (1/3 : ℝ)) * A * Real.log D ^ (22/3 : ℝ) := by
  have hl := zero_le_one.trans (log_ge_one hD)
  refine (mul_le_mul (Real.rpow_le_rpow hP h₀ (by norm_num : (0:ℝ) ≤ 2/3))
    (Real.rpow_le_rpow hQ h₁ (by norm_num : (0:ℝ) ≤ 1/3)) (by positivity) (by positivity)).trans_eq ?_
  have he : (Real.log D ^ 11) ^ (2/3 : ℝ) = Real.log D ^ (22/3 : ℝ) := by
    rw [← Real.rpow_natCast_mul hl]
    norm_num
  have ha : A ^ (2/3 : ℝ) * A ^ (1/3 : ℝ) = A := by
    rw [← Real.rpow_add_of_nonneg hA (by norm_num) (by norm_num),
      show (2/3 : ℝ) + 1/3 = 1 by norm_num,Real.rpow_one]
  rw [Real.mul_rpow (mul_nonneg hX hA) (pow_nonneg hl 11),Real.mul_rpow hX hA,
    Real.mul_rpow hY hA,he]
  calc
    _ = (X ^ (2/3 : ℝ) * Y ^ (1/3 : ℝ)) * (A ^ (2/3 : ℝ) * A ^ (1/3 : ℝ)) *
        Real.log D ^ (22/3 : ℝ) := by ring
    _ = _ := by rw [ha]

private theorem balanced_log (hD : 4 ≤ D) (hρ : 0 ≤ ρ)
    (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h₀ : P ≤ X * A * Real.log D ^ 11) (h₁ : Q ≤ Y * A) :
    balancedConstant ρ P Q ≤ balancedConstant ρ X Y * A * Real.log D ^ (22/3 : ℝ) := by
  have hm := midConstant_nonneg
  have hf := farConstant_nonneg
  unfold balancedConstant
  exact (mul_le_mul_of_nonneg_left (mixed_log hD hA hX hY hP hQ h₀ h₁)
    (by positivity)).trans_eq (by ring)

private theorem curlPrice_log (hD : 4 ≤ D) (hρ : 0 ≤ ρ) (hB : 1 ≤ B)
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (T : Option ℝ) :
    curlPrice ρ (potentialTop D A p hc T U) (potentialOne B Scale.γ₂ A hc U) ≤
      curlPrice ρ (topFactor p hc) (oneFactor hc) * (A+U) * Real.log D ^ (22/3 : ℝ) := by
  have hd := driftCost_nonneg
  unfold curlPrice
  refine (mul_le_mul_of_nonneg_left (balanced_log hD hρ (add_nonneg hA hU)
    (topFactor_nonneg p hc) (oneFactor_nonneg hc) (potentialTop_nonneg D hA hp hc T hU)
    (potentialOne_nonneg (zero_lt_one.trans_le hB) _ hA hc₀ hc hU)
    (potentialTop_log hD hA hU hp hc T) (potentialOne_log hB hA hU hc))
      (by positivity)).trans_eq ?_
  ring

private theorem dampingProductCost_one (hB : 1 ≤ B) :
    dampingProductCost 1 (coarseRadius B 1) ≤ dampingProductCost 1 1 := by
  have hf := fixedDamping_pos
  have hx := envelopeCosts_nonneg 36 4 0
  unfold dampingProductCost
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le zero_lt_one (coarseRadius_ge hB zero_lt_one)) hx)
      (by norm_num))) hf.le

@[expose] def longFactor (p : ℝ) (hc : c < 1/4) (ρ : ℝ) :=
  let X := intervalCoefficient p hc
  let Y := prefixOneConstant 1 Scale.γ₂ 1 1 hc 3
  commutatorConstant 1 ρ * (X ^ (2/3 : ℝ) * Y ^ (1/3 : ℝ)) * ((2*p+c)/3)⁻¹ +
    dampingProductCost 1 1 * balancedConstant ρ X Y

theorem longFactor_nonneg (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (hρ : 0 ≤ ρ) :
    0 ≤ longFactor p hc ρ := by
  have hx := intervalCoefficient_nonneg hp hc
  have hy := prefixOneConstant_nonneg zero_lt_one zero_le_one zero_le_one hc₀ hc Scale.γ₂ 3
  have h₁ := commutatorConstant_nonneg 1 hρ
  have h₂ := dampingProductCost_nonneg zero_le_one zero_lt_one
  have h₃ := balancedConstant_nonneg hρ hx hy
  unfold longFactor
  dsimp only
  positivity

private theorem longConstant_log (hD : 4 ≤ D) (hρ : 0 ≤ ρ) (hB : 1 ≤ B) (hA : 0 ≤ A)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (T : Option ℝ) :
    longConstant B D A p hc T ρ ≤ longFactor p hc ρ * A * Real.log D ^ (22/3 : ℝ) := by
  have hx := intervalCoefficient_nonneg hp hc
  have hy := prefixOneConstant_nonneg zero_lt_one zero_le_one zero_le_one hc₀ hc Scale.γ₂ 3
  have hP := stepTopConstant_nonneg D hA hp hc T
  have hQ := prefixOneConstant_nonneg (zero_lt_one.trans_le hB) hA zero_le_one hc₀ hc Scale.γ₂ 3
  have h₀ := stepTop_log hD hA hp hc T
  have h₁ := prefixOne_log hB hA zero_le_one hc
  have hh := mixed_log hD hA hx hy hP hQ h₀ h₁
  have hi := balanced_log hD hρ hA hx hy hP hQ h₀ h₁
  refine (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (commutatorConstant_nonneg 1 hρ))
      (by positivity : 0 ≤ ((2*p+c)/3)⁻¹))
    (mul_le_mul (dampingProductCost_one hB) hi (balancedConstant_nonneg hρ hP hQ)
      (dampingProductCost_nonneg zero_le_one zero_lt_one))).trans_eq ?_
  unfold longFactor
  dsimp only
  ring

end CriticalNS.Damped

end Shard_DampedLongBudget

section Shard_DampedRotatePDE

/-!
# Rotational Averaging and the Physical Transport Term

When the prior velocity is already equivariant, averaging commutes with the truncated physical transport operator.
The proof requires only orientation-preserving signed coordinate permutations and the rotational invariance of each band symbol.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter Rotations
open scoped ENNReal NNReal RealInnerProductSpace

variable {L r B : ℝ} {u v f : Slice}

@[expose] def pushSlice (g : Gamma) : Slice →ₗ[ℝ] Slice where
  toFun := push g
  map_add' _ _ := by funext x; simp [push]
  map_smul' _ _ := by funext x; simp [push]

@[expose] def averageSlice : Slice →ₗ[ℝ] Slice where
  toFun := Rotations.average
  map_add' f h := by
    funext x
    simp only [Rotations.average,orbit,Pi.smul_apply,Pi.add_apply,push,map_add,
      Finset.sum_add_distrib,smul_add]
  map_smul' z f := by
    funext x
    simp only [Rotations.average,orbit,Pi.smul_apply,push,map_smul,RingHom.id_apply,
      ← Finset.smul_sum,smul_comm (24:ℝ)⁻¹ z]

theorem push_sum {ι : Type} (g : Gamma) (V : ι → Slice) (I : Finset ι) :
    push g (∑ j ∈ I, V j) = ∑ j ∈ I, push g (V j) :=
  map_sum (pushSlice g) _ _

theorem push_smul (g : Gamma) (a : ℝ) (u : Slice) :
    push g (a • u) = a • push g u := map_smul (pushSlice g) a u

private theorem push_add (g : Gamma) (u f : Slice) :
    push g (u + f) = push g u + push g f := map_add (pushSlice g) u f

private theorem push_sub (g : Gamma) (u f : Slice) :
    push g (u - f) = push g u - push g f := map_sub (pushSlice g) u f

private theorem coarseVelocity_push (hL : 0 < L) (g : Gamma) (r : ℝ) (v : Slice) :
    coarseVelocity L r (push g v) = push g (coarseVelocity L r v) := by
  rw [coarseVelocity,coarseVelocity,push_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (finite_bandSymbol (div_pos (wavelength_pos hL i) hL)).vector_push g (bandSymbol_act _ g) _

private theorem equivariant_coarse (hL : 0 < L) (hv : Equivariant v) (r : ℝ) :
    Equivariant (coarseVelocity L r v) := by
  rw [equivariant_iff_push]
  intro g
  rw [← coarseVelocity_push hL,(equivariant_iff_push _).mp hv]

private theorem physicalCurl_push (hf : SmoothSlice f) (g : Gamma) (L : ℝ) :
    physicalCurl L (push g f) = push g (physicalCurl L f) := by
  rw [physicalCurl,curlX_push hf,physicalCurl,push_smul]

private theorem physicalCurl_average (hf : SmoothSlice f) (L : ℝ) :
    physicalCurl L (Rotations.average f) = Rotations.average (physicalCurl L f) := by
  rw [Rotations.average,physicalCurl_smul (smooth_orbit hf),physicalCurl,
    orbit_eq_sum,curlX_sum (fun g => smooth_push hf g),Finset.smul_sum,
    Rotations.average,orbit_eq_sum]
  simp only [curlX_push hf,physicalCurl,push_smul]

private theorem laplacianSlice_push (hf : SmoothSlice f) (g : Gamma) :
    laplacianSlice (push g f) = push g (laplacianSlice f) := by
  rw [laplacianSlice,laplacianSlice,push_sum]
  rw [← Equiv.sum_comp g.perm (fun j => push g (partialSlice j (partialSlice j f)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hh : axisSign g [j,j] = 1 := by
    rcases Int.units_eq_one_or (g.ε j) with h|h <;> simp [axisSign,h]
  simpa only [hh,one_smul,List.map_cons,List.map_nil,partialsSlice_cons,partialsSlice_nil] using
    partialsSlice_push hf g [j,j]

theorem physicalLaplace_push (hf : SmoothSlice f) (g : Gamma) (L : ℝ) :
    physicalLaplace L (push g f) = push g (physicalLaplace L f) := by
  rw [physicalLaplace,laplacianSlice_push hf,physicalLaplace,push_smul]

private theorem physicalLaplace_average (hf : SmoothSlice f) (L : ℝ) :
    physicalLaplace L (Rotations.average f) = Rotations.average (physicalLaplace L f) := by
  have hs (a : ℝ) : physicalLaplace L (a • orbit f) = a • physicalLaplace L (orbit f) := by
    rw [physicalLaplace,laplacianSlice_smul (smooth_orbit hf),physicalLaplace,smul_comm]
  rw [Rotations.average,hs,orbit_eq_sum,physicalLaplace_sum (fun g => smooth_push hf g),
    Rotations.average,orbit_eq_sum]
  simp only [physicalLaplace_push hf]

private theorem physicalAdvection_push (hf : SmoothSlice f) (g : Gamma) (L : ℝ) (u : Slice) :
    physicalAdvection L (push g u) (push g f) = push g (physicalAdvection L u f) := by
  funext x
  change _ = rotate g (physicalAdvection L u f (act g⁻¹ x))
  rw [physicalAdvection_apply,physicalAdvection_apply,map_sum]
  rw [← Equiv.sum_comp g.perm (fun j =>
    rotate g (u (act g⁻¹ x) j • physicalDiff L j f (act g⁻¹ x)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [physicalDiff,Pi.smul_apply]
  rw [partialSlice_push hf,push,rotate_apply]
  rcases Int.units_eq_one_or (g.ε j) with h | h <;> simp [h,map_smul]

private theorem physicalAdvection_sum {ι : Type} [Fintype ι] {V : ι → Slice}
    (hV : ∀ j, SmoothSlice (V j)) (L : ℝ) (u : Slice) :
    physicalAdvection L u (∑ j, V j) = ∑ j, physicalAdvection L u (V j) := by
  simp only [physicalAdvection,physicalDiff,partialSlice_sum hV,Finset.smul_sum]
  rw [Finset.sum_comm]

theorem physicalAdvection_smul (hf : SmoothSlice f) (L : ℝ) (u : Slice) (a : ℝ) :
    physicalAdvection L u (a • f) = a • physicalAdvection L u f := by
  simp only [physicalAdvection,physicalDiff,partialSlice_smul hf,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_comm L⁻¹,smul_comm]

private theorem physicalAdvection_average (hf : SmoothSlice f) (hu : Equivariant u) (L : ℝ) :
    physicalAdvection L u (Rotations.average f) =
      Rotations.average (physicalAdvection L u f) := by
  rw [Rotations.average,physicalAdvection_smul (smooth_orbit hf),orbit_eq_sum,
    physicalAdvection_sum (fun g => smooth_push hf g),Rotations.average,orbit_eq_sum]
  exact congrArg ((24:ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun g _ => by
    rw [← physicalAdvection_push hf,(equivariant_iff_push _).mp hu])

private theorem transportPart_average (hf : SmoothSlice f) (hu : Equivariant u) (L ν : ℝ) :
    transportPart L ν u (Rotations.average f) =
      Rotations.average (transportPart L ν u f) := by
  rw [transportPart,physicalAdvection_average hf hu,physicalLaplace_average hf,transportPart]
  exact (congrArg (_ - ·) (map_smul averageSlice ν _).symm).trans (map_sub averageSlice _ _).symm

private theorem equivariant_physicalAdvection (hf : SmoothSlice f) (hu : Equivariant u)
    (he : Equivariant f) (L : ℝ) : Equivariant (physicalAdvection L u f) := by
  rw [equivariant_iff_push]
  intro g
  rw [← physicalAdvection_push hf,(equivariant_iff_push _).mp hu,(equivariant_iff_push _).mp he]

private theorem equivariant_physicalCurl (hf : SmoothSlice f) (he : Equivariant f) (L : ℝ) :
    Equivariant (physicalCurl L f) := by
  rw [equivariant_iff_push]
  intro g
  rw [← physicalCurl_push hf,(equivariant_iff_push _).mp he]

private theorem equivariant_advective_div (hu : SmoothSlice u) (hf : SmoothSlice f)
    (hu₀ : divergenceX u = 0) (hf₀ : divergenceX f = 0)
    (he : Equivariant u) (hg : Equivariant f) (L : ℝ) :
    Equivariant (physicalDiv L (advectiveStress u f)) := by
  rw [physicalDiv_advectiveStress hu hf hu₀ hf₀,equivariant_iff_push]
  intro g
  rw [push_add,(equivariant_iff_push _).mp (equivariant_physicalAdvection hf he hg L),
    (equivariant_iff_push _).mp (equivariant_physicalAdvection hu hg he L)]

variable {E H : Slice}

/-! Reduce the original velocity equation directly to a curl; E and H are not required to come from the actual evolution. -/
private theorem correction_balance (hL : 0 < L) (hv : SmoothSlice v) (hz : divergenceX v = 0)
    (hf : SmoothSlice f) (hH : SmoothSlice H) (hE : SmoothSlice E) (r ν : ℝ) :
    let z := physicalCurl L f
    physicalCurl L H - ν • physicalLaplace L z + physicalDiv L (advectiveStress v z) =
      physicalDiv L (correctionStress L r v f E) -
        physicalCurl L (E - (H + transportPart L ν (coarseVelocity L r v) f)) :=
  velocity_equation hL hv hz hf hH hE
    (hE.sub (hH.add (smooth_transportPart (smooth_coarse hL r v) hf L ν)))
    (sub_sub_cancel _ _).symm

private theorem corrected_div (hL : 0 < L) (hv : SmoothSlice v) (hz : divergenceX v = 0)
    (hf : SmoothSlice f) (hE : SmoothSlice E) (r : ℝ) :
    physicalDiv L (correctionStress L r v f E) =
      physicalDiv L (advectiveStress v (physicalCurl L f)) +
        physicalCurl L (E - physicalAdvection L (coarseVelocity L r v) f) := by
  have h := correction_balance hL hv hz hf (H := 0) (fun _ => contDiff_const) hE r 0
  have he : physicalCurl L 0 = 0 := by
    simpa using physicalCurl_smul hf L 0
  simp only [he,transportPart,zero_smul,sub_zero,zero_add] at h
  exact (eq_sub_iff_add_eq.mp h).symm

private theorem equivariant_correction_div (hL : 0 < L) (hv : SmoothSlice v) (hz : divergenceX v = 0)
    (hf : SmoothSlice f) (hE : SmoothSlice E) (hve : Equivariant v)
    (hfe : Equivariant f) (hEe : Equivariant E) (r : ℝ) :
    Equivariant (physicalDiv L (correctionStress L r v f E)) := by
  have hc := equivariant_advective_div hv (smooth_physicalCurl hf L) hz
    (physicalCurl_divergence hf L) hve (equivariant_physicalCurl hf hfe L) L
  have ha := equivariant_physicalAdvection hf (equivariant_coarse hL hve r) hfe L
  have hm : Equivariant (E - physicalAdvection L (coarseVelocity L r v) f) := by
    rw [equivariant_iff_push]
    intro g
    rw [push_sub,(equivariant_iff_push _).mp hEe,(equivariant_iff_push _).mp ha]
  have hq := equivariant_physicalCurl
    (hE.sub (smooth_physicalAdvection (smooth_coarse hL r v) hf L)) hm L
  rw [corrected_div hL hv hz hf hE,equivariant_iff_push]
  intro g
  rw [push_add,(equivariant_iff_push _).mp hc,(equivariant_iff_push _).mp hq]

end CriticalNS.Damped

end Shard_DampedRotatePDE

section Shard_DampedPriceBudget

/-!
# Explicit Total Budget for Bandwise and Quadratic Costs

Here H and J bound the two truncation coefficients and vanish when untruncated; J may include an extra log B.
Quadratic terms incur no band-count loss, while linear terms count bands via log D with D = selectionP.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter
open scoped ENNReal Real

variable {L ℓ B D ρ A U P Q M N H J p c : ℝ}

@[expose] def shortErrorFactor := shortConstant 1 * (16*(3/π)^3+1)

theorem shortErrorFactor_nonneg : 0 ≤ shortErrorFactor :=
  mul_nonneg (shortConstant_nonneg zero_le_one) (by positivity)

@[expose] def errorFactor (p : ℝ) (hc : c < 1/4) (ρ H J : ℝ) :=
  max H J + longFactor p hc ρ + shortErrorFactor

private theorem errorFactor_nonneg (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4)
    (hρ : 0 ≤ ρ) (hH : 0 ≤ H) (J : ℝ) : 0 ≤ errorFactor p hc ρ H J :=
  add_nonneg (add_nonneg (hH.trans (le_max_left _ _)) (longFactor_nonneg hp hc₀ hc hρ))
    shortErrorFactor_nonneg

private theorem power_log_le (hD : 4 ≤ D) : Real.log D ^ (22/3 : ℝ) ≤ Real.log D ^ 11 := by
  rw [← Real.rpow_natCast _ 11]
  exact Real.rpow_le_rpow_of_exponent_le (log_ge_one hD) (by norm_num)

private theorem errorConstant_log (hD : 4 ≤ D) (hB : 1 ≤ B) (hρ : 0 ≤ ρ)
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hM : M ≤ H * A)
    (hN : N ≤ J * A * Real.log D ^ 11) (T : Option ℝ) :
    errorConstant U M N (longConstant B D A p hc T ρ) ≤
      errorFactor p hc ρ H J * (A+U) * Real.log D ^ 11 := by
  have hl := zero_le_one.trans (log_ge_one hD)
  have he : 1 ≤ Real.log D ^ 11 := one_le_pow₀ (log_ge_one hD)
  have hm := le_add_of_nonneg_right hU (a := A)
  have hj := le_add_of_nonneg_left hA (a := U)
  have h₀ := longFactor_nonneg hp hc₀ hc hρ
  have hc₁ := shortErrorFactor_nonneg
  rw [errorConstant,errorFactor,add_mul,add_mul,add_mul,add_mul]
  refine add_le_add (add_le_add (max_le ?_ ?_) ?_) ?_
  · exact hM.trans ((le_mul_of_one_le_right (mul_nonneg hH hA) he).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) hm hA (hH.trans (le_max_left _ _)))
        (by positivity)))
  · exact hN.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right _ _) hm hA (hJ.trans (le_max_right _ _))) (by positivity))
  · exact (longConstant_log hD hρ hB hA hp hc₀ hc T).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hm h₀) (power_log_le hD) (by positivity) (by positivity))
  · have hu : shortConstant U * (16*(3/π)^3+1) = shortErrorFactor * U := by
      unfold shortErrorFactor shortConstant
      ring
    rw [hu]
    exact (le_mul_of_one_le_right (mul_nonneg hc₁ hU) he).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hc₁) (by positivity))

@[expose] def bandFactor (p : ℝ) (hc : c < 1/4) (ρ H J : ℝ) :=
  publicBandConstant ρ (topFactor p hc) (oneFactor hc) (errorFactor p hc ρ H J)

theorem bandFactor_nonneg (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4)
    (hρ : 0 ≤ ρ) (hH : 0 ≤ H) (J : ℝ) : 0 ≤ bandFactor p hc ρ H J := by
  have he := errorFactor_nonneg hp hc₀ hc hρ hH J
  have ht := topFactor_nonneg p hc
  have hh := curlPrice_nonneg hρ ht (oneFactor_nonneg hc)
  have hs := fineSlope_nonneg
  have hv := fineValue_nonneg
  unfold bandFactor publicBandConstant
  positivity

theorem publicBandConstant_log (hD : 4 ≤ D) (hB : 1 ≤ B) (hρ : 0 ≤ ρ)
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hM : M ≤ H * A)
    (hN : N ≤ J * A * Real.log D ^ 11) (T : Option ℝ) :
    let P := potentialTop D A p hc T U
    let Q := potentialOne B Scale.γ₂ A hc U
    let K := errorConstant U M N (longConstant B D A p hc T ρ)
    publicBandConstant ρ P Q K ≤ bandFactor p hc ρ H J * (A+U) * Real.log D ^ 11 := by
  have hx := curlPrice_nonneg hρ (topFactor_nonneg p hc) (oneFactor_nonneg hc)
  have hy := (curlPrice_log hD hρ hB hA hU hp hc₀ hc T).trans
    (mul_le_mul_of_nonneg_left (power_log_le hD) (by positivity))
  have hv := fineValue_nonneg
  have hs := fineSlope_nonneg
  dsimp only
  unfold publicBandConstant
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (errorConstant_log hD hB hρ hA hU hp hc₀ hc hH hJ hM hN T)
      (by positivity))
    (mul_le_mul_of_nonneg_left hy (by positivity)))
    (mul_le_mul_of_nonneg_left (potentialTop_log hD hA hU hp hc T) (by positivity))).trans_eq ?_
  unfold bandFactor publicBandConstant
  ring

@[expose] def squareFactor (p : ℝ) (hc : c < 1/4) :=
  topFactor p hc * oneFactor hc * (sqrtBandFactor 0 * sqrtBandFactor 1 + 2 * (sqrtBandFactor 0)^2)

theorem squareFactor_nonneg (p : ℝ) (hc : c < 1/4) : 0 ≤ squareFactor p hc := by
  have ht := topFactor_nonneg p hc
  have ho := oneFactor_nonneg hc
  have hs := sqrtBandFactor_pos 0
  have hr := sqrtBandFactor_pos 1
  unfold squareFactor
  positivity

@[expose] def errorBudget (D A U p : ℝ) (hc : c < 1/4) (ρ H J : ℝ) :=
  squareFactor p hc * (A+U)^2 * Real.log D ^ 11 +
    (4/Real.log 2 * bandFactor p hc ρ H J) * (A+U) * Real.log D ^ 12

theorem publicErrorConstant_log (hℓ : 0 < ℓ) (hr : L / ℓ ≤ D^2) (hD : 4 ≤ D)
    (hB : 1 ≤ B) (hρ : 0 ≤ ρ)
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hM : M ≤ H * A)
    (hN : N ≤ J * A * Real.log D ^ 11) (T : Option ℝ) :
    let P := potentialTop D A p hc T U
    let Q := potentialOne B Scale.γ₂ A hc U
    let K := errorConstant U M N (longConstant B D A p hc T ρ)
    publicErrorConstant L ℓ ρ P Q K ≤ errorBudget D A U p hc ρ H J := by
  have hl := zero_le_one.trans (log_ge_one hD)
  have hs := sqrtBandFactor_pos 0
  have hr' := sqrtBandFactor_pos 1
  have ht := topFactor_nonneg p hc
  have hf := bandFactor_nonneg hp hc₀ hc hρ hH J
  dsimp only
  rw [publicErrorConstant,errorBudget]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_right
      (mul_le_mul (potentialTop_log hD hA hU hp hc T) (potentialOne_log hB hA hU hc)
        (potentialOne_nonneg (zero_lt_one.trans_le hB) _ hA hc₀ hc hU) (by positivity))
      (by positivity)).trans_eq ?_
    unfold squareFactor
    ring
  refine (mul_le_mul_of_nonneg_left
    (publicBandConstant_log hD hB hρ hA hU hp hc₀ hc hH hJ hM hN T)
    (Nat.cast_nonneg _)).trans ?_
  exact (mul_le_mul_of_nonneg_right (log_band_count hℓ hr hD) (by positivity)).trans_eq (by ring)

end CriticalNS.Damped

end Shard_DampedPriceBudget

section Shard_DampedAverage

/-!
# Equivariant Selection of the Time Correction

Group-average the potential, its time derivative, and the potential error on each band. Equivariance of the prior velocity commutes transport with averaging.
The final quadratic stress is formed directly from the averaged velocity, preserving the same quantitative constants.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.Scheme Chart MeasureTheory Set Filter Rotations
open scoped ENNReal NNReal RealInnerProductSpace

variable {a b L r ν B ℓ ρ P Q K : ℝ} {v V H E J : Velocity}

theorem BandEvolution.average (h : BandEvolution L ν r a b v V H E J)
    (hL : 0 < L) (hv : TransportOn v a b)
    (he : ∀ t ∈ Icc a b, Equivariant (v t))
    (hj : ∀ᵐ t ∂volume.restrict (Icc a b), Equivariant (J t)) :
    BandEvolution L ν r a b v (averageVelocity V) (averageVelocity H) (averageVelocity E) J := by
  refine ⟨fun t ht => smooth_average (h.smooth t ht),
    h.slope.mono fun _ ht => smooth_average ht,fun t ht => smooth_average (h.error t ht),
    timePrimitive_average h.smooth h.slope h.primitive,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,h.slope,h.equation,hj] with t ht hH hq hJ
  have hV := h.smooth t ht
  have hE := h.error t ht
  have hu := hv.smooth t ht
  have hz := hv.div t ht
  have hx := smooth_transportPart (smooth_coarse hL r (v t)) hV L ν
  have hd := hE.sub (hH.add hx)
  have h₀ : physicalCurl L (E t - (H t + transportPart L ν (coarseVelocity L r (v t)) (V t))) =
      J t := sub_right_inj.mp ((correction_balance hL hu hz hV hH hE r ν).symm.trans hq)
  have ha : averageVelocity E t - (averageVelocity H t +
      transportPart L ν (coarseVelocity L r (v t)) (averageVelocity V t)) =
      Rotations.average (E t - (H t + transportPart L ν (coarseVelocity L r (v t)) (V t))) := by
    rw [averageVelocity,averageVelocity,averageVelocity,
      transportPart_average hV (equivariant_coarse hL (he t ht) r)]
    change averageSlice (E t) - (averageSlice (H t) + averageSlice _) = averageSlice _
    rw [map_sub,map_add]
  dsimp only
  rw [correction_balance hL hu hz (show SmoothSlice (averageVelocity V t) from smooth_average hV)
    (show SmoothSlice (averageVelocity H t) from smooth_average hH)
    (show SmoothSlice (averageVelocity E t) from smooth_average hE),
    ha,physicalCurl_average hd,h₀,hJ.average_eq_self]

theorem BandPrices.average {V E : Bands L ℓ → Velocity} {t : ℝ}
    (h : BandPrices L ℓ B P Q K V E t) :
    BandPrices L ℓ B P Q K (fun w => averageVelocity (V w)) (fun w => averageVelocity (E w)) t := by
  refine ⟨fun w => (h.potential w).average, fun w => smooth_average (h.smooth w), fun w => ?_⟩
  have hs := sliceNorm_average (h.smooth w) L (wavelength L w) 1 le_rfl
  exact ⟨hs.trans (h.error w).1,(mul_le_mul_right hs _).trans (h.error w).2⟩

variable {ι : Type} [Fintype ι] {F G : ℝ → Residual}

private theorem totalVelocity_average {V : ι → Velocity} {t : ℝ}
    (h : ∀ i, SmoothSlice (V i t)) (L : ℝ) :
    totalVelocity L (fun i => averageVelocity (V i)) t =
      averageVelocity (totalVelocity L V) t := by
  simp only [totalVelocity,averageVelocity,physicalCurl_average (h _)]
  exact (map_sum averageSlice (fun i => physicalCurl L (V i t)) Finset.univ).symm

private theorem equivariant_velocitySource (hL : 0 < L) {t : ℝ}
    (hF : EquivariantResidual (F t)) (hG : EquivariantResidual (G t))
    (ℓ : ℝ) (w : Bands L ℓ) : Equivariant (velocitySource hL F G ℓ w t) := by
  rw [velocitySource,equivariant_iff_push]
  intro g
  rw [push_add,(equivariant_iff_push _).mp (hF.band (wavelength_pos hL w) hL),
    (equivariant_iff_push _).mp (hG.band (wavelength_pos hL w) hL)]

theorem equivariant_sum {U : ι → Slice} (h : ∀ j, Equivariant (U j)) :
    Equivariant (∑ j, U j) := by
  rw [equivariant_iff_push]
  intro g
  rw [push_sum]
  exact Finset.sum_congr rfl fun j _ => (equivariant_iff_push _).mp (h j) g

private theorem equivariant_totalVelocity {V : ι → Velocity} {t : ℝ}
    (h : ∀ i, SmoothSlice (V i t)) (he : ∀ i, Equivariant (V i t)) (L : ℝ) :
    Equivariant (totalVelocity L V t) :=
  equivariant_sum fun i => equivariant_physicalCurl (h i) (he i) L

private theorem equivariant_totalDiv {V E : ι → Velocity} {t : ℝ}
    (hL : 0 < L) (hv : SmoothSlice (v t)) (hz : divergenceX (v t) = 0)
    (hu : Equivariant (v t)) (hf : ∀ i, SmoothSlice (V i t)) (hE : ∀ i, SmoothSlice (E i t))
    (he : ∀ i, Equivariant (V i t)) (hg : ∀ i, Equivariant (E i t)) (r : ι → ℝ) :
    Equivariant (physicalDiv L (totalStress L r v V E t)) := by
  have ht := smooth_totalVelocity L hf
  have hs (i) := smooth_correctionStress hL hv (hf i) (hE i) (r i)
  have h₀ := equivariant_totalVelocity hf he L
  have h₁ := equivariant_physicalAdvection ht h₀ h₀ L
  have h₂ := equivariant_sum fun i => equivariant_correction_div hL hv hz
    (hf i) (hE i) hu (he i) (hg i) (r i)
  rw [totalStress,physicalDiv_add (smooth_outerTensor ht ht) (smoothTensor_sum hs),
    physicalDiv_outer ht ht (totalVelocity_solenoidal L hf),physicalDiv_sum hs,equivariant_iff_push]
  intro g
  rw [push_add,(equivariant_iff_push _).mp h₁,(equivariant_iff_push _).mp h₂]


private theorem equivariant_stressResidual {R : TensorField}
    (hL : 0 < L) (hR : SmoothTensor R) (he : Equivariant (physicalDiv L R)) :
    EquivariantResidual (stressResidual L hR) := by
  intro g
  rw [stressResidual,pushResidual_force_box hL (hR.div.smul L⁻¹)]
  ext φ
  change (∫ x, ⟪φ.val x,push g (physicalDiv L R) x⟫ ∂boxVolume L⁻¹) =
    ∫ x, ⟪φ.val x,physicalDiv L R x⟫ ∂boxVolume L⁻¹
  rw [(equivariant_iff_push _).mp he]

section Correction

variable {n : ℕ} {hL : 0 < L}
  {V H E : Bands L (wavelength L n) → Velocity}

theorem TimeCorrection.average
    (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    (hv : TransportOn v a b) (he : ∀ t ∈ Icc a b, Equivariant (v t))
    (hB : 1 ≤ B) (hℓ : B ^ (-Scale.γ₂) ≤ wavelength L n)
    (hρ : 0 < ρ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hm : ∀ t ∈ Icc a b, (∫ x, v t x ∂dx) = 0)
    (hΔ : ∀ t ∈ Icc a b, L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √B)
    (hF : ∀ᵐ t, forceNorm (F t) ≠ ∞) (hG : ∀ᵐ t, forceNorm (G t) ≠ ∞)
    (heF : ∀ᵐ t ∂volume.restrict (Icc a b), EquivariantResidual (F t))
    (heG : ∀ᵐ t ∂volume.restrict (Icc a b), EquivariantResidual (G t)) :
    TimeCorrection hL n B ρ P Q K a b v F G
      (fun i => averageVelocity (V i)) (fun i => averageVelocity (H i))
      (fun i => averageVelocity (E i)) := by
  refine TimeCorrection.of_prices hv hL hB hℓ hρ hP hQ hK hm hΔ hF hG
    (fun w => (h.evolution w).average hL hv he ?_) (fun t ht => (h.bands t ht).average)
  filter_upwards [heF,heG] with t ht hu
  exact equivariant_velocitySource hL ht hu _ w

theorem TimeCorrection.equivariant
    (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    (hv : TransportOn v a b) (hu : ∀ t ∈ Icc a b, Equivariant (v t))
    (he : ∀ t ∈ Icc a b, ∀ w, Equivariant (V w t))
    (hg : ∀ t ∈ Icc a b, ∀ w, Equivariant (E w t)) :
    (∀ t ∈ Icc a b, (∀ w, Equivariant (physicalCurl L (V w t))) ∧
      Equivariant (totalVelocity L V t) ∧
      Equivariant (physicalDiv L (totalStress L (radii L (wavelength L n) B) v V E t))) ∧
    (∀ t, EquivariantResidual (h.residual t)) := by
  have hf (t) (ht : t ∈ Icc a b) (w) := (h.evolution w).smooth t ht
  have h₀ (t) (ht : t ∈ Icc a b) := equivariant_totalDiv hL (hv.smooth t ht) (hv.div t ht)
    (hu t ht) (hf t ht) (fun w => (h.evolution w).error t ht) (he t ht) (hg t ht)
    (radii L (wavelength L n) B)
  refine ⟨fun t ht => ⟨fun w => equivariant_physicalCurl (hf t ht w) (he t ht w) L,
    equivariant_totalVelocity (hf t ht) (he t ht) L,h₀ t ht⟩,fun t => ?_⟩
  by_cases ht : t ∈ Icc a b
  · rw [h.residual_eq ht]
    exact equivariant_stressResidual hL _ (h₀ t ht)
  intro g
  simp [residual,ht]

theorem TimeCorrection.average_equivariant
    (h : TimeCorrection hL n B ρ P Q K a b v F G
      (fun i => averageVelocity (V i)) (fun i => averageVelocity (H i))
      (fun i => averageVelocity (E i)))
    (hv : TransportOn v a b) (hu : ∀ t ∈ Icc a b, Equivariant (v t)) :
    (∀ t ∈ Icc a b, (∀ w, Equivariant (physicalCurl L (averageVelocity (V w) t))) ∧
      Equivariant (totalVelocity L (fun i => averageVelocity (V i)) t)) ∧
    (∀ t, EquivariantResidual (h.residual t)) := by
  have he := h.equivariant hv hu (fun _ _ _ => Rotations.average_equivariant _)
    (fun _ _ _ => Rotations.average_equivariant _)
  exact ⟨fun t ht => ⟨(he.1 t ht).1,(he.1 t ht).2.1⟩,he.2⟩

end Correction
end CriticalNS.Damped

end Shard_DampedAverage

section Shard_RawSupport

/-! Time derivative of the pre-projected input on the moving support and quiet times. Remove at most countably many right-isolated points of the quiet set; the resulting null set is uniform across all spatial points. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Radial

private theorem ae_unique_epochs (s : Set ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ s → UniqueDiffWithinAt ℝ s t := by
  have hc : {t : ℝ | t ∈ s ∧ 𝓝[s ∩ Ioi t] t = ⊥}.Countable :=
    countable_setOfPred_isolated_right_within
  refine (hc.ae_notMem volume).mono fun t ht hts => ?_
  rw [uniqueDiffWithinAt_iff_accPt, accPt_principal_iff_nhdsWithin]
  have hne : (𝓝[s ∩ Ioi t] t).NeBot :=
    neBot_iff.mpr fun hbot => ht ⟨hts, hbot⟩
  refine hne.mono (nhdsWithin_mono t fun x hx => ⟨hx.1, ?_⟩)
  exact ne_of_gt hx.2

theorem ae_zero_epochs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ s →
      ∀ (f : ℝ → E) (v : E), (∀ r ∈ s, f r = 0) → HasDerivAt f v t → v = 0 := by
  refine (ae_unique_epochs s).mono fun t ht hts f v hfs hdf => ?_
  have h0 : HasDerivWithinAt f 0 s t :=
    (hasDerivWithinAt_const t s (0 : E)).congr hfs (hfs t hts)
  exact (ht hts).eq_deriv s hdf.hasDerivWithinAt h0

variable {F : Residual} {D ν r t : ℝ} {u X : Slice} {W : Velocity}

private theorem slope_off {R : ℝ → ℝ} (hc : ContinuousAt R t)
    (hs : ∀ s x, R s < flatDist x 0 → W s x = 0)
    (hd : ∀ x, HasDerivAt (fun s => W s x) (X x) t)
    (x : Torus) (hx : R t < flatDist x 0) : X x = 0 := by
  have he : (fun s => W s x) =ᶠ[𝓝 t] fun _ => (0:Vec) :=
    (hc.eventually (gt_mem_nhds hx)).mono fun s h => hs s x h
  exact (hd x).unique ((hasDerivAt_const t (0:Vec)).congr_of_eventuallyEq he)

theorem slope_equivariant (he : ∀ s, Equivariant (W s))
    (hd : ∀ x, HasDerivAt (fun s => W s x) (X x) t) : Equivariant X := by
  intro g x
  let L : Vec →L[ℝ] Vec := (rotate g).toContinuousLinearEquiv.toContinuousLinearMap
  have hl := L.hasFDerivAt.comp_hasDerivAt t (hd x)
  refine (hd (act g x)).unique (hl.congr_of_eventuallyEq ?_)
  exact Eventually.of_forall fun s => he s g x

private theorem momentum_equivariant (hu : SmoothSlice u) (hd : divergenceX u = 0)
    (he : Equivariant u) (hx : Equivariant X) (D ν : ℝ) : Equivariant (momentum D ν u X) := by
  apply (equivariant_iff_push _).mpr
  intro g
  have h := (equivariant_iff_push _).mp he g
  rw [momentum,physicalDiv_outer hu hu hd,push_add,push_sub,push_smul,
    ← physicalLaplace_push hu,← physicalAdvection_push hu,h,(equivariant_iff_push _).mp hx g]

theorem StepEquation.equivariant (h : StepEquation D ν u X F)
    (hD : 0 < D) (hu : SmoothSlice u) (hX : SmoothSlice X)
    (hd : divergenceX u = 0) (he : Equivariant u) (hx : Equivariant X) :
    EquivariantResidual F := by
  have hm := momentum_smooth hu hX D ν
  have hf : F = forceAction (boxVolume D⁻¹) _ (smooth_integrable_finite hm) := by
    ext φ
    exact h φ
  intro g
  rw [hf,pushResidual_force_box hD hm]
  ext φ
  change boxPair D φ (push g (momentum D ν u X)) = boxPair D φ (momentum D ν u X)
  rw [(equivariant_iff_push _).mp (momentum_equivariant hu hd he hx D ν) g]


theorem LocalSource.of_input {n : ℕ} {E : ℝ → ℝ} {c b a : ℝ}
    {F : ℝ → Residual} {Y : Velocity}
    (hE : Continuous E) (hD : 0 < D)
    (hw : ∀ t, SmoothSlice (W t)) (he : ∀ t, Equivariant (W t))
    (hs : ∀ t x, beta n * shellRadius E c b a t / D < flatDist x 0 → W t x = 0)
    (hq : ∀ t, energyTime E b a t ≤ 2 → W t = 0)
    (hd : ∀ᵐ t, SmoothSlice (Y t) ∧ ∀ x, HasDerivAt (fun s => W s x) (Y t x) t)
    (hf : ∀ᵐ t, StepEquation D ν (leray (W t)) (leray (Y t)) (F t))
    (hm : ∀ φ, AEStronglyMeasurable (fun t => F t φ) volume)
    (hb : ∀ᵐ t, forceNorm (F t) + stressNorm D (F t) ≤ ENNReal.ofReal r) :
    LocalSource n E c b a D r F := by
  have hr : Continuous (fun t => beta n * shellRadius E c b a t / D) := by
    unfold shellRadius
    exact (continuous_const.mul (continuous_const.mul
      (hE.comp (continuous_const.mul continuous_id)).sqrt)).div_const _
  refine ⟨hm,hb,?_,?_,?_⟩
  · filter_upwards [hd,hf] with t h ht
    exact ht.equivariant hD (smooth_leray (hw t)) (smooth_leray h.1) (divergenceX_leray (hw t))
      (equivariant_leray (hw t) (he t)) (equivariant_leray h.1 (slope_equivariant he h.2))
  · filter_upwards [hd,hf] with t h ht
    exact ht.localAt hD (hw t) h.1 (hs t) (slope_off (R := fun t => beta n * shellRadius E c b a t / D)
      (t := t) hr.continuousAt hs h.2)
  filter_upwards [hd,hf,ae_zero_epochs (E := Vec) {s | energyTime E b a s ≤ 2}] with t h ht hz
  intro hq'
  apply ht.zero hD (hw t) h.1 (hq t hq')
  funext x
  exact hz hq' (fun s => W s x) (Y t x) (fun s hs => congrFun (hq s hs) x) (h.2 x)


end CriticalNS.Scheme

end Shard_RawSupport
