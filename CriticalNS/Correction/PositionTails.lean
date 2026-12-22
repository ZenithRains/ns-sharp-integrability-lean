module

public import CriticalNS.Scales.Regimes
public import CriticalNS.Transport.DampedTorus
public import CriticalNS.Transport.HillAveraging
public import CriticalNS.Vortex.BandStress
public import CriticalNS.Vortex.DampedHeat
public import CriticalNS.Vortex.ImpulsePaths
public import CriticalNS.Vortex.OrbitGeometry
public import CriticalNS.Vortex.PrimaryWindows
public import CriticalNS.Vortex.ResidualRotation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orbit Probability Laws, Convolution Tails, Prior Interactions, and Radius Windows

Monograph chapter `CriticalNS.Correction.PositionTails` consolidating 15 topological layer sections.
-/

public section
noncomputable section

open MeasureTheory Set Filter CriticalNS.Fourier
open scoped Real FourierTransform Topology NNReal

private theorem continuous_integrable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {f : X → E} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

namespace CriticalNS.Scheme

/-!
## Orbit Law

A single option uses all 24 rotated copies simultaneously; the selection probability is divided by 24, with the remaining mass assigned to the empty primary option.
Compensatory directions are sampled after choosing the primary type, and the empty primary option samples according to its own compensatory amplitude.
-/

open Chart Rotations Damped Directions ChoiceSpace
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

@[expose] def orbitLaw (μ : Measure X) (o : X) := completeLaw ((24 : ℝ≥0∞)⁻¹ • μ) o

instance orbit_probability (μ : Measure X) [IsProbabilityMeasure μ] (o : X) :
    IsProbabilityMeasure (orbitLaw μ o) := by
  apply completeLaw_probability
  rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.inv_le_one.mpr (by norm_num)

omit [MeasurableSpace X] in
private theorem continuous_orbit [TopologicalSpace X] {q : X → Residual}
    (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ) (φ : SpatialTest) :
    Continuous fun x => residualOrbit (q x) φ := by
  simp only [residualOrbit_apply, LinearMap.sum_apply, pushResidual_apply]
  exact continuous_finsetSum _ fun _ _ => hc _

end CriticalNS.Scheme

namespace CriticalNS.Fourier

/-!
## Position Tail

Spatial tail terms for initial-position multipliers. Weight transfer requires only that the two sets be separated by at least ρ,
retaining d⁻ᵏ and (1 + ρ/d)⁻ᵖ for arbitrary coordinate derivatives and integer decay orders.
-/

open Chart Damped

variable {D d₀ ρ : ℝ} {s : Set Torus} {F : TensorField}

@[expose] def positionMoment (p : ℕ) (js : List Axis) : ℝ :=
  max (kernelMoment (derivsProfile js lowProfile) p) (kernelMoment (derivsProfile js bandProfile) p)

theorem positionMoment_nonneg (p : ℕ) (js : List Axis) : 0 ≤ positionMoment p js :=
  (kernelMoment_nonneg _ _).trans (le_max_left _ _)

private theorem tensorMass_restrict_box (hD : 0 < D) (s : Set Torus) (F : TensorField) :
    tensorMass ((boxVolume D⁻¹).restrict s) F = D ^ 3 * tensorMass (dx.restrict s) F := by
  rw [tensorMass, boxVolume, inv_pow, inv_inv, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, tensorMass]

private theorem positionBand_tail (hD : 0 < D) (h₀ : 0 < d₀) (hρ : 0 ≤ ρ)
    (hF : Integrable (tensorValue F) dx) (hs : MeasurableSet s)
    (hg : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → ρ ≤ D * flatDist x y) (j p : ℕ) :
    tensorMass ((boxVolume D⁻¹).restrict s) (positionBand D d₀ j F) ≤
      positionMoment p [] / (1 + ρ / wavelength d₀ j) ^ p * tensorMass (boxVolume D⁻¹) F := by
  have hd := wavelength_pos h₀ j
  have hm := finite_positionSymbol hD h₀ j
  let K := kernel (positionSymbol D d₀ j)
  let w : Torus → ℝ := fun x => (1 + flatDist x 0 / (wavelength d₀ j / D)) ^ p
  let B := (1 + ρ / wavelength d₀ j) ^ p
  have hK : Continuous K := hm.smooth_kernel.continuous
  have hw : Continuous w := (continuous_const.add ((continuous_flatDist 0).div_const _)).pow _
  have hwp : ∀ x, 0 ≤ w x := fun _ => by have := div_pos hd hD; positivity
  have hb : (∫ x, |K x| * w x ∂dx) ≤ positionMoment p [] := by
    cases j with
    | zero =>
      simpa only [K, w, positionSymbol_zero, wavelength, pow_zero, div_one, partials_nil, List.length_nil]
        using (weighted_partialXs_low (div_pos h₀ hD) p []).trans (by simp [positionMoment])
    | succ j =>
      simpa only [K, w, positionSymbol_succ, partials_nil, List.length_nil, pow_zero, div_one]
        using (weighted_partialXs_band (div_pos (wavelength_pos h₀ (j + 1)) hD) p []).trans
          (by simp [positionMoment])
  have hconv : (∫ x in s, ‖∫ y, K (x - y) • tensorValue F y ∂dx‖ ∂dx) * B ≤
      (∫ z, |K z| * w z ∂dx) * tensorMass dx F := by
    have hi := (integrable_smul_prod (hK.mul hw) hF).norm.integral_prod_left
    have he := integral_norm_smul_prod (hK.mul hw) hF
    simp only [Pi.mul_apply, abs_mul, abs_of_nonneg (hwp _)] at he
    rw [← integral_mul_const, tensorMass, ← he]
    refine le_trans ?_ (setIntegral_le_integral (s := s) hi
      (ae_of_all _ fun _ => integral_nonneg fun _ => norm_nonneg _))
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) hi.integrableOn ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    refine (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (by positivity)).trans ?_
    rw [← integral_mul_const]
    refine integral_mono ((integrable_smul_convolution hK hF x).norm.mul_const _)
      (integrable_smul_convolution (hK.mul hw) hF x).norm fun y => ?_
    by_cases hy : tensorValue F y = 0
    · simp [hy]
    simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwp _)]
    rw [mul_right_comm]
    gcongr
    have hxy : flatDist (x - y) 0 = flatDist x y := by simpa only [sub_self] using flatDist_sub x y y
    dsimp only [B, w]
    rw [div_div_eq_mul_div, mul_comm (flatDist (x - y) 0), hxy]
    gcongr
    exact hg x hx y hy
  have ht : (∫ x in s, ‖∫ y, K (x - y) • tensorValue F y ∂dx‖ ∂dx) ≤
      positionMoment p [] / B * tensorMass dx F := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact hconv.trans (mul_le_mul_of_nonneg_right hb (tensorMass_nonneg dx F))
  rw [tensorMass_restrict_box hD, positionBand, tensorMass_box hD]
  simp only [tensorMass, hm.tensor_eq_integral hF]
  calc D ^ 3 * (∫ x in s, ‖∫ y, K (x - y) • tensorValue F y ∂dx‖ ∂dx)
      ≤ D ^ 3 * (positionMoment p [] / B * tensorMass dx F) := by gcongr
    _ = positionMoment p [] / B * (D ^ 3 * tensorMass dx F) := by ring

end CriticalNS.Fourier

namespace CriticalNS.Pulse

/-!
## Prior Interaction

Product of the old small kernel and the new impulse: differentiate first, then select a controlled factor at each point.
-/

open Scale

variable {μ : Measure Torus} [IsFiniteMeasure μ] {u w : Torus → ℝ}
    {i : Axis} {x y : Torus} {a b d l F G M N P Q H J : ℝ}

@[expose] def NearBound (u : Torus → ℝ) (x : Torus) (l d a : ℝ) : Prop :=
  ∀ t, flatDist t x / l ≤ d/2 → |u t| ≤ a

theorem near_of_separated (hl : 0 < l) (hxy : l*d ≤ flatDist x y)
    (hu : FarBound u y l d a) : NearBound u x l d a := fun t ht =>
  hu t (far_of_separated hl hxy (by linarith [(div_le_iff₀ hl).mp ht]))

private theorem contact_mass (hu : Continuous u) (hw : Continuous w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hnear : NearBound u x l d a) (hfar : FarBound w x l d b)
    (hM : mass μ u ≤ M) (hN : mass μ w ≤ N) :
    mass μ (u * w) ≤ a * N + b * M :=
  (mass_mul_le hu hw ha hb fun t => (le_total (flatDist t x / l) (d / 2)).imp (hnear t) (hfar t)).trans
    (by gcongr)

section
variable [CriticalNS.Scale.Exponents]

@[expose] def priorScale (b H J F G M N P Q : ℝ) :=
  (H*P + F*M)*b^(-smallPriorVelDecay) +
    ((J*P*b^(-smallPriorGradDecay) + F*N*b^(-smallPriorSlopeDecay)) +
    (H*Q*b^(-smallPriorDecay) + G*M*b^(-smallPriorGradDecay)))

/-! The first two terms estimate the zeroth order, while the last four record separately the contributions where derivatives hit the old kernel or the new impulse. -/
theorem prior_integral (hu : SmoothScalar u) (hw : SmoothScalar w) (hb : 0 < b)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (h₁ : NearBound u x l (separation b) (H*b^smallCoreExp))
    (h₂ : NearBound (spatialD l i u) x l (separation b) (J*b^smallCoreGradExp))
    (h₃ : FarBound w x l (separation b) (F*(τ b / separation b^3)))
    (h₄ : FarBound (spatialD l i w) x l (separation b) (G*(τ b / separation b^4)))
    (hM : mass μ u ≤ M*b^(-smallMassDecay)) (hN : mass μ (spatialD l i u) ≤ N*b^smallSlopeExp)
    (hP : mass μ w ≤ P*τ b) (hQ : mass μ (spatialD l i w) ≤ Q*b^(-(1/2:ℝ))) :
    mass μ (u*w) + mass μ (spatialD l i (u*w)) ≤ priorScale b H J F G M N P Q := by
  have hd := separation_pos hb
  have hdu := spatialD_continuous hu l i
  have hdw := spatialD_continuous hw l i
  have hsum : mass μ (u * w) + mass μ (spatialD l i (u * w)) ≤
      (H * b ^ smallCoreExp * (P * τ b) + F * (τ b / separation b ^ 3) * (M * b ^ (-smallMassDecay))) +
      ((J * b ^ smallCoreGradExp * (P * τ b) + F * (τ b / separation b ^ 3) * (N * b ^ smallSlopeExp)) +
      (H * b ^ smallCoreExp * (Q * b ^ (-(1 / 2 : ℝ))) + G * (τ b / separation b ^ 4) * (M * b ^ (-smallMassDecay)))) := by
    rw [spatialD_mul hu hw]
    linarith [contact_mass hu.continuous hw.continuous (by positivity) (by positivity) h₁ h₃ hM hP,
      contact_mass hdu hw.continuous (by positivity) (by positivity) h₂ h₃ hN hP,
      contact_mass hu.continuous hdw (by positivity) (by positivity) h₁ h₄ hM hQ,
      mass_add_le (hdu.mul hw.continuous) (hu.continuous.mul hdw) μ]
  refine hsum.trans_eq ?_
  have ⟨h₁', h₂', h₃', h₄', h₅', h₆'⟩ := prior_new_exponents hb
  simp only [priorScale, mul_mul_mul_comm, h₁', h₃', h₅']
  simp only [mul_comm (τ b / _), h₂', h₄', h₆']
  ring

theorem priorScale_le (hb : 1 ≤ b)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hP : 0 ≤ P) :
    priorScale b H J F G M N P Q ≤
      (H*P + F*M + ((J*P + F*N) + (H*Q + G*M))) * b^(-smallPriorDecay) := by
  unfold priorScale
  rw [add_mul (H * P + F * M), add_mul (J * P + F * N), add_mul (J * P), add_mul (H * Q)]
  gcongr <;> scale_lp

end

/-- Uses only the uniform bound 1 on the correction field; derivatives falling on the impulse carry no extra power margin. -/
theorem correction_integral (hu : SmoothScalar u) (hw : SmoothScalar w) (hb : 1 ≤ b)
    (hP : 0 ≤ P) (hu₀ : ∀ t, |u t| ≤ 1) (hu₁ : ∀ t, |spatialD l i u t| ≤ 1)
    (hw₀ : mass μ w ≤ P*τ b) (hw₁ : mass μ (spatialD l i w) ≤ Q*b^(-(1/2:ℝ))) :
    mass μ (w*u) + mass μ (spatialD l i (w*u)) ≤
      (2*P + Q)*b^(-(1/2:ℝ)) := by
  have ht : τ b ≤ b ^ (-(1 / 2 : ℝ)) := by rw [τ_rpow (by linarith)]; scale_rpow_le hb
  linarith [bounded_partner hw hu hu₀ hu₁ zero_le_one zero_le_one hw₀ hw₁,
    mul_le_mul_of_nonneg_left ht hP]

theorem drift_exponents [CriticalNS.Scale.Exponents] (hb : 0 < b) :
    b^driftVelExp*τ b = b^(-driftEnergyDecay) ∧
    b^driftGradExp*τ b = b^(-driftForceDecay) ∧
    b^driftVelExp*τ b / separation b = b^(-driftSepDecay) := by
  rw [τ_rpow hb, separation, ← Real.rpow_add hb, ← Real.rpow_add hb, ← Real.rpow_sub hb]
  refine ⟨?_, ?_, ?_⟩ <;> (congr 1; simp only [driftVelExp, driftGradExp, driftEnergyDecay,
    driftForceDecay, driftSepDecay, separationExp, timeStepExp]; ring)

end CriticalNS.Pulse

namespace CriticalNS.Scheme

open Chart Rotations Damped

/-!
## Product Tail

Tail mass of the product weight: integrate in one dimension first and slice by coordinates, avoiding a coarse three-dimensional isotropic bound.
-/

@[expose] def powerWeight (x : ℝ) := ((1+x^2)^6)⁻¹

private theorem powerWeight_integrable : Integrable powerWeight := by
  have he (x : ℝ) : ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(12 : ℝ) / 2) = powerWeight x := by
    rw [Real.norm_eq_abs, sq_abs, show -(12 : ℝ) / 2 = -((6 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast]; rfl
  simpa only [he] using integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 12) (by norm_num)

private theorem powerWeight_tail {r : ℝ} (hr : 0 < r) :
    (∫ x in {x : ℝ | r ≤ |x|}, powerWeight x) ≤ 2 / (11 * r ^ 11) := by
  have hle : (∫ x in Ioi r, powerWeight x) ≤ 1 / (11 * r ^ 11) :=
    calc (∫ x in Ioi r, powerWeight x)
        ≤ ∫ x in Ioi r, x ^ (-12 : ℝ) :=
          setIntegral_mono_on powerWeight_integrable.integrableOn
            (integrableOn_Ioi_rpow_of_lt (by norm_num) hr) measurableSet_Ioi fun x hx => by
            have h := hr.trans hx
            rw [show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg h.le, Real.rpow_natCast,
              show x ^ 12 = (x ^ 2) ^ 6 by ring]
            unfold powerWeight; gcongr; linarith
      _ = 1 / (11 * r ^ 11) := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) hr,
            show (-12 : ℝ) + 1 = -((11 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
          push_cast; field_simp
  rw [show {x : ℝ | r ≤ |x|} = Iic (-r) ∪ Ici r by
        ext x; simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs, le_neg, or_comm],
    setIntegral_union (Set.disjoint_left.mpr fun _ hx hy => by linarith [mem_Iic.mp hx, mem_Ici.mp hy])
      measurableSet_Ici powerWeight_integrable.integrableOn powerWeight_integrable.integrableOn,
    show (∫ x in Iic (-r), powerWeight x) = ∫ x in Ioi r, powerWeight x by
      simpa [powerWeight] using integral_comp_neg_Iic (-r) powerWeight,
    integral_Ici_eq_integral_Ioi]
  exact (add_le_add hle hle).trans_eq (by ring)

private theorem slab_integral {w : ℝ → ℝ} (i : Axis) {S : Set ℝ} (hs : MeasurableSet S) :
    (∫ x in {x : Vec | x i ∈ S}, ∏ j, w (x j)) = (∫ t in S, w t) * (∫ t, w t) ^ 2 := by
  let e : Vec ≃ᵐ (Axis → ℝ) := (PiLp.homeomorph 2 (fun _ : Axis => ℝ)).toMeasurableEquiv
  have h1 : (∫ x in {x : Vec | x i ∈ S}, ∏ j, w (x j)) =
      ∫ y : Axis → ℝ in {y | y i ∈ S}, ∏ j, w (y j) :=
    (PiLp.volume_preserving_ofLp Axis).setIntegral_preimage_emb e.measurableEmbedding
      (fun y : Axis → ℝ => ∏ j, w (y j)) {y : Axis → ℝ | y i ∈ S}
  let f : Axis → ℝ → ℝ := fun j => if j = i then S.indicator w else w
  have h2 : ({y : Axis → ℝ | y i ∈ S}).indicator (fun y => ∏ j, w (y j)) = fun y => ∏ j, f j (y j) := by
    ext y
    by_cases hy : y i ∈ S
    · rw [indicator_of_mem (show y ∈ {y | y i ∈ S} from hy)]
      exact Finset.prod_congr rfl fun j _ => by dsimp [f]; split_ifs with hji <;> simp [hji, hy]
    · rw [indicator_of_notMem (show y ∉ {y | y i ∈ S} from hy)]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, indicator_of_notMem hy])).symm
  have hms : MeasurableSet {y : Axis → ℝ | y i ∈ S} := hs.preimage (measurable_pi_apply i)
  rw [h1, ← integral_indicator hms, h2, integral_fintype_prod_volume_eq_prod, Fin.prod_univ_three]
  fin_cases i <;> simp [f, integral_indicator hs] <;> ring

private theorem radial_union {r : ℝ} (hr : 0 < r) {f : Vec → ℝ} (hf : Integrable f)
    (hp : ∀ x, 0 ≤ f x) :
    (∫ x in {x : Vec | Real.sqrt 3 * r ≤ ‖x‖}, f x) ≤
      ∑ i : Axis, ∫ x in {x : Vec | r ≤ |x i|}, f x := by
  let B (i : Axis) := {x : Vec | r ≤ |x i|}
  have hsub : {x : Vec | Real.sqrt 3 * r ≤ ‖x‖} ⊆ B 0 ∪ (B 1 ∪ B 2) := by
    intro x hx
    by_contra h
    simp only [mem_union, not_or, B, mem_ofPred_eq, not_le] at h
    obtain ⟨h0, h1, h2⟩ := h
    have ht : ∑ i, ‖x i‖ ^ 2 < ∑ _ : Axis, r ^ 2 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
        pow_lt_pow_left₀ (by rw [Real.norm_eq_abs]; fin_cases i <;> assumption) (norm_nonneg _) two_ne_zero
    rw [← EuclideanSpace.norm_sq_eq, Finset.sum_const, Finset.card_univ] at ht
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt 3 * r) hx 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    exact ht.not_ge (by simpa [Axis] using hsq)
  have hm : volume.restrict {x : Vec | Real.sqrt 3 * r ≤ ‖x‖} ≤
      volume.restrict (B 0) + (volume.restrict (B 1) + volume.restrict (B 2)) :=
    (Measure.restrict_mono hsub le_rfl).trans ((Measure.restrict_union_le _ _).trans
      (add_le_add le_rfl (Measure.restrict_union_le _ _)))
  have hi : Integrable f (volume.restrict (B 1) + volume.restrict (B 2)) :=
    Integrable.add_measure hf.integrableOn hf.integrableOn
  refine (integral_mono_measure hm (ae_of_all _ hp) (Integrable.add_measure hf.integrableOn hi)).trans_eq ?_
  rw [integral_add_measure hf.integrableOn hi, integral_add_measure hf.integrableOn hf.integrableOn,
    Fin.sum_univ_three, add_assoc]

@[expose] def tailCost : ℝ := 3*(2/11)*(Real.sqrt 3)^11*(∫ t, powerWeight t)^2

theorem tailCost_nonneg : 0 ≤ tailCost := by unfold tailCost; positivity

theorem upperMass_nonneg : 0 ≤ upperMass := integral_nonneg fun y =>
  mul_nonneg (seed_nonneg y) (by positivity)

private theorem positiveKernel_tail {r : ℝ} (hr : 0 < r) :
    (∫ x in {x : Vec | r ≤ ‖x‖}, positiveKernel x) ≤ upperMass * tailCost / r ^ 11 := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hdw := decayWeight_integrable (by decide : 3 < 2 * 6)
  have hs : MeasurableSet {x : ℝ | r / Real.sqrt 3 ≤ |x|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have he (i : Axis) : (∫ x in {x : Vec | r / Real.sqrt 3 ≤ |x i|}, decayWeight x 6) =
      (∫ t in {x : ℝ | r / Real.sqrt 3 ≤ |x|}, powerWeight t) * (∫ t, powerWeight t) ^ 2 := by
    simpa only [decayWeight, one_div, powerWeight] using! slab_integral (w := powerWeight) i hs
  have hrad := radial_union (div_pos hr h3) hdw fun x => (decayWeight_pos x 6).le
  rw [mul_div_cancel₀ _ h3.ne'] at hrad
  have hum := upperMass_nonneg
  calc (∫ x in {x : Vec | r ≤ ‖x‖}, positiveKernel x)
      ≤ ∫ x in {x : Vec | r ≤ ‖x‖}, upperMass * decayWeight x 6 :=
        integral_mono kernel_integrable.integrableOn (hdw.const_mul upperMass).integrableOn
          fun x => (kernel_comparison x).2.2.2
    _ = upperMass * ∫ x in {x : Vec | r ≤ ‖x‖}, decayWeight x 6 := integral_const_mul _ _
    _ ≤ upperMass * ∑ i : Axis, ∫ x in {x : Vec | r / Real.sqrt 3 ≤ |x i|}, decayWeight x 6 := by gcongr
    _ = upperMass * (3 * ((∫ t in {x : ℝ | r / Real.sqrt 3 ≤ |x|}, powerWeight t) *
          (∫ t, powerWeight t) ^ 2)) := by simp [he, Axis]
    _ ≤ upperMass * (3 * (2 / (11 * (r / Real.sqrt 3) ^ 11) * (∫ t, powerWeight t) ^ 2)) := by
          gcongr; exact powerWeight_tail (div_pos hr h3)
    _ = upperMass * tailCost / r ^ 11 := by unfold tailCost; field_simp

/-!
## Orbit Options

Full options in §5. The compensatory amplitude depends only on the discrete primary type; position and continuous orientation do not enter amplitude selection.
-/

section

open Directions ChoiceSpace
open scoped ENNReal
variable {ι : Type*} {a b : ℝ} {A : Unit ⊕ ι → ℝ → ℝ}

@[expose] def kind : Primary ι → Unit ⊕ ι := value (Sum.inl ()) fun p _ => Sum.inr p.1

theorem kind_continuous [TopologicalSpace ι] [DiscreteTopology ι] :
    Continuous (kind (ι := ι)) := value_continuous _ fun _ => continuous_const

abbrev OptionSpace (ι : Type*) := Primary ι × UnitVector

@[expose] def compensation (hab : a ≤ b) (hA : ∀ i, Continuous (A i))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b) (D R : ℝ) (o : OptionSpace ι) : Residual :=
  radialImpulse hab (hA (kind o.1)) (hac (kind o.1)) D R o.2

@[expose] def orbitOption (hab : a ≤ b) (hA : ∀ i, Continuous (A i))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b) (D γ Q τ R : ℝ) (d : ι → ℝ)
    (o : OptionSpace ι) : Residual :=
  residualOrbit (primarySource D γ Q τ d o.1 + compensation hab hA hac D R o)

variable [TopologicalSpace ι] [DiscreteTopology ι]
    (hab : a ≤ b) (hA : ∀ i, Continuous (A i)) (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b)
    (ha : ∀ i, A i a = 0) (hb : ∀ i, A i b = 0)

include ha hb in
private theorem compensation_continuous (D R : ℝ) (φ : SpatialTest) :
    Continuous fun o => compensation hab hA hac D R o φ :=
  ((continuous_prod_of_discrete_left (f := fun p : (Unit ⊕ ι) × UnitVector =>
    radialImpulse hab (hA p.1) (hac p.1) D R p.2 φ)).mpr fun i =>
    radialImpulse_continuous hab (hA i) (hac i) (ha i) (hb i) D R φ).comp
    ((kind_continuous.comp continuous_fst).prodMk continuous_snd)

include ha hb in
theorem option_continuous (D γ Q τ R : ℝ) (d : ι → ℝ) (φ : SpatialTest) :
    Continuous fun o => orbitOption hab hA hac D γ Q τ R d o φ :=
  continuous_orbit (fun ψ => ((primarySource_continuous D γ Q τ d ψ).comp continuous_fst).add
    (compensation_continuous hab hA hac ha hb D R ψ)) φ

variable [MeasurableSpace ι] [Fintype ι] [BorelSpace ι]

@[expose] def optionLaw (μ : Measure (Primary ι)) : Measure (OptionSpace ι) :=
  (orbitLaw μ blank).prod sphereLaw

instance option_probability (μ : Measure (Primary ι)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (optionLaw μ) :=
  inferInstanceAs (IsProbabilityMeasure ((orbitLaw μ blank).prod sphereLaw))

include ha hb in
theorem option_mean (μ : Measure (Primary ι)) [IsProbabilityMeasure μ]
    (D γ Q τ R : ℝ) (d : ι → ℝ) (φ : SpatialTest) :
    (∫ o, orbitOption hab hA hac D γ Q τ R d o φ ∂optionLaw μ) =
      residualAverage (meanResidual μ (primarySource D γ Q τ d)
        (primarySource_continuous D γ Q τ d)) φ := by
  have hc := primarySource_continuous D γ Q τ d
  have hu := compensation_continuous hab hA hac ha hb D R
  have h1 : Integrable (fun p : OptionSpace ι => residualOrbit (primarySource D γ Q τ d p.1) φ)
      ((orbitLaw μ blank).prod sphereLaw) := continuous_integrable ((continuous_orbit hc φ).comp continuous_fst)
  have h2 : Integrable (fun p : OptionSpace ι => residualOrbit (compensation hab hA hac D R p) φ)
      ((orbitLaw μ blank).prod sphereLaw) := continuous_integrable (continuous_orbit hu φ)
  have hz (o : Primary ι) :
      (∫ y, residualOrbit (compensation hab hA hac D R (o, y)) φ ∂sphereLaw) = 0 := by
    simp only [residualOrbit_apply, LinearMap.sum_apply, pushResidual_apply]
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun _ _ => radialImpulse_zero hab (hA (kind o)) (hac (kind o)) D R _
    · exact fun _ _ => continuous_integrable ((hu _).comp (continuous_const.prodMk continuous_id))
  simp only [orbitOption, map_add, LinearMap.add_apply, optionLaw]
  rw [integral_add h1 h2, integral_prod _ h1, integral_prod _ h2]
  simp only [hz, integral_zero, add_zero, integral_const, probReal_univ, one_smul]
  rw [orbitLaw, completeLaw_integral blank (continuous_orbit hc φ).stronglyMeasurable
    ((continuous_integrable (continuous_orbit hc φ)).smul_measure (by simp)),
    show primarySource D γ Q τ d blank = 0 from rfl, map_zero, LinearMap.zero_apply, smul_zero,
    add_zero, integral_smul_measure, ENNReal.toReal_inv, residualAverage,
    LinearMap.smul_apply, LinearMap.smul_apply]
  simp only [residualOrbit_apply, LinearMap.sum_apply, pushResidual_apply, mean_apply]
  rw [integral_finsetSum _ fun _ _ => continuous_integrable (hc _)]
  norm_num

end

end CriticalNS.Scheme

namespace CriticalNS.Pulse

/-!
## Placement Scale

Exact exponents for orbit placement, using only the lower bound on dyadic cell length and retaining the relative travel of the old orbit.
-/

open Scale

variable {H C : ℝ} [CriticalNS.Scale.Exponents] (pace : Pace)

theorem drift_small (hC : 0 ≤ C) (k : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      C * m N n ^ k * (pace.B N n)^driftVelExp * τ (pace.B N n) < separation (pace.B N n) := by
  filter_upwards [pace.polynomial_rpow_lt Scale.driftSepDecay_pos hC k zero_lt_one] with N hN n
  rw [mul_assoc, ← div_lt_one (separation_pos (pace.B_pos N n)), mul_div_assoc,
    (drift_exponents (pace.B_pos N n)).2.2]
  exact hN n

/-! Any strictly positive power margin uniformly absorbs any fixed real power of m. -/
/-- Counted with 5 new neighbors and at most 6n old neighbors per window;
H corresponds to the sum of the two velocity norms times τ in normalized time. -/
theorem window_cost_small (hC : 0 ≤ C) (hH : 0 ≤ H) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ : ℝ, (pace.B N n)^(-γ₂) ≤ ℓ →
      Rotations.uniformCost C 5 (6*n) (4*H/3) ℓ
        (3*separation (pace.B N n)) (3*separation (pace.B N n)) < 1 := by
  filter_upwards [
    pace.polynomial_rpow_lt pairExclusionDecay_pos (by positivity : 0 ≤ 729 * 6 * (4 * H / 3)) 1 (by norm_num : (0 : ℝ) < 1 / 3),
    pace.polynomial_rpow_lt tripleExclusionDecay_pos (by norm_num : (0 : ℝ) ≤ 2187 * 6) 1 (by norm_num : (0 : ℝ) < 1 / 3),
    pace.polynomial_rpow_lt placementStressDecay_pos (by positivity : 0 ≤ 3 * (C + 384 * 5)) 0 (by norm_num : (0 : ℝ) < 1 / 3)]
    with N h₁ h₂ h₃ n ℓ hℓ
  have hb := pace.B_pos N n
  have hsep : 0 < separation (pace.B N n) := separation_pos hb
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  have hn : (n : ℝ) ≤ m N n ^ (1 : ℝ) := by
    rw [Real.rpow_one]; unfold m; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hpow (j k : ℕ) (e : ℝ) (he : -separationExp * j + γ₂ * k = -e) :
      separation (pace.B N n) ^ j / ℓ ^ k ≤ pace.B N n ^ (-e) := by
    calc separation (pace.B N n) ^ j / ℓ ^ k
        ≤ (pace.B N n ^ (-separationExp)) ^ j / (pace.B N n ^ (-γ₂)) ^ k := by unfold separation; gcongr
      _ = pace.B N n ^ (-e) := by
          rw [← Real.rpow_mul_natCast hb.le, ← Real.rpow_mul_natCast hb.le, ← Real.rpow_sub hb, ← he]
          congr 1; ring
  have h3' := h₃ n
  rw [Real.rpow_zero, mul_one] at h3'
  calc Rotations.uniformCost C 5 (6 * n) (4 * H / 3) ℓ
        (3 * separation (pace.B N n)) (3 * separation (pace.B N n))
      = 729 * 6 * (4 * H / 3) * (n : ℝ) * (separation (pace.B N n) ^ 2 / ℓ ^ 3) +
        2187 * 6 * (n : ℝ) * (separation (pace.B N n) ^ 3 / ℓ ^ 3) +
        3 * (C + 384 * 5) * (separation (pace.B N n) / ℓ) := by
          unfold Rotations.uniformCost; ring
    _ ≤ 729 * 6 * (4 * H / 3) * m N n ^ (1 : ℝ) * pace.B N n ^ (-pairExclusionDecay) +
        2187 * 6 * m N n ^ (1 : ℝ) * pace.B N n ^ (-tripleExclusionDecay) +
        3 * (C + 384 * 5) * pace.B N n ^ (-placementStressDecay) := by
          gcongr
          · exact hpow 2 3 _ (by simp only [pairExclusionDecay, separationExp]; push_cast; ring)
          · exact hpow 3 3 _ (by simp only [tripleExclusionDecay, separationExp]; push_cast; ring)
          · simpa only [pow_one] using
              hpow 1 1 _ (by simp only [placementStressDecay, separationExp]; push_cast; ring)
    _ < 1 / 3 + 1 / 3 + 1 / 3 := by linarith [h₁ n, h₂ n]
    _ = 1 := by norm_num

end CriticalNS.Pulse

namespace CriticalNS.Scheme

/-!
## Kernel Tail

The Euclidean pushforward of a positive kernel equals the torus kernel measure; tail bounds hold for arbitrary measurable sets.
-/

open Chart Rotations Damped

variable {h r : ℝ}

private theorem positive_tail (hh : 0 < h) (hr : 0 < r) {s : Set Torus} (hs : MeasurableSet s)
    (hsep : ∀ x ∈ s, h * r ≤ flatDist x 0) :
    (∫ x in s, kernel (positiveSymbol h) x ∂dx) ≤ upperMass * tailCost / r ^ 11 := by
  have hm : FiniteSymbol (positiveSymbol h) := actual_kernel.finite hh
  have hp : ∀ x, 0 ≤ kernel (positiveSymbol h) x := actual_kernel.kernel_nonneg hh
  have hw : Measurable (scaledWrap h) :=
    (wrap_continuous.comp (continuous_id.const_smul h)).measurable
  have hpush : weightedLaw dx (kernel (positiveSymbol h)) =
      (weightedLaw volume positiveKernel).map (scaledWrap h) := by
    let _ : IsFiniteMeasure (weightedLaw dx (kernel (positiveSymbol h))) :=
      ⟨by rw [weightedLaw_univ ((hm.smooth_kernel.memLp 1).integrable le_rfl) hp]; exact ENNReal.ofReal_lt_top⟩
    let _ : IsFiniteMeasure (weightedLaw volume positiveKernel) :=
      ⟨by rw [weightedLaw_univ kernel_integrable fun z => (kernel_pos z).le]; exact ENNReal.ofReal_lt_top⟩
    have hkm : Measurable positiveKernel :=
      ((seed_continuous.comp continuous_snd).mul
        ((decayWeight_smooth 6).continuous.comp (continuous_fst.sub continuous_snd))).stronglyMeasurable.integral_prod_right.measurable
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map hw.aemeasurable f.continuous.aestronglyMeasurable,
      integral_weightedLaw hm.smooth_kernel.continuous.measurable hp,
      integral_weightedLaw hkm fun z => (kernel_pos z).le]
    exact hm.real_transfer kernel_integrable (a := h) (fun _ => rfl) f.continuous
  have hi {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {A : Set X}
      (hf : Integrable f μ) (hfn : ∀ x, 0 ≤ f x) (hA : MeasurableSet A) :
      (weightedLaw μ f A).toReal = ∫ x in A, f x ∂μ := by
    rw [weightedLaw, withDensity_apply _ hA,
      ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_of_all _ hfn),
      ENNReal.toReal_ofReal (integral_nonneg hfn)]
  have he := congrArg (fun μ : Measure Torus => μ s) hpush
  rw [Measure.map_apply hw hs] at he
  rw [← hi ((hm.smooth_kernel.memLp 1).integrable le_rfl) hp hs, he,
    hi kernel_integrable (fun z => (kernel_pos z).le) (hw hs)]
  refine (integral_mono_measure (Measure.restrict_mono (fun z hz => ?_) le_rfl)
    (ae_of_all _ fun z => (kernel_pos z).le) kernel_integrable.integrableOn).trans
    (positiveKernel_tail hr)
  have hle := flatDist_scaledWrap_le hh z 0
  rw [show scaledWrap h 0 = 0 by simp [scaledWrap, wrap_zero], dist_zero_right] at hle
  exact le_of_mul_le_mul_left ((hsep _ hz).trans hle) hh

end CriticalNS.Scheme

namespace CriticalNS.Scale

/-!
## Radius Window

Windows of length 4τ. Since the squared radius is proportional to e, c and the spatial scaling cancel completely in the relative error,
retaining the step parameter δ; an active threshold of 2η loses a factor of 2, whereas 6η reduces it to 2/3.
-/

open Radial
variable {E : ℝ → ℝ} {K : ℝ≥0} {b a c d g s t : ℝ}

@[expose] def windowRate (K b a g : ℝ) := K * a * b^(-(4-g))

private theorem energy_window (hK : LipschitzWith K E) (hb : 0 < b) (ha : 0 < a)
    (hst : |s - t| ≤ 4 * τ b) (g : ℝ) :
    |energyTime E b a s - energyTime E b a t| ≤ 4 * windowRate K b a g * η b g := by
  have hdiv : |s - t| / τ b ≤ 4 := (div_le_iff₀ (τ_pos hb)).mpr hst
  have hpow : b ^ (-(4 - g)) * b ^ (-g) = (b ^ (4 : ℕ))⁻¹ := by
    rw [← Real.rpow_add hb, show -(4 - g) + -g = -((4 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hb.le, Real.rpow_natCast]
  calc |energyTime E b a s - energyTime E b a t|
      ≤ K * a / b ^ 4 * (|s - t| / τ b) := energyTime_lip hK hb ha s t
    _ ≤ K * a / b ^ 4 * 4 := by gcongr
    _ = 4 * windowRate K b a g * η b g := by
        rw [windowRate, η, div_eq_mul_inv, ← hpow]; ring

variable [CriticalNS.Scale.Exponents]
variable (pace : Pace)

theorem zeta_small (n : ℕ) : zeta n ≤ 1/160 := Radial.zeta_small_base n

theorem inv_zeta_le_sharp {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    (zeta n)⁻¹ ≤ zetaInvScale * m N n ^ shellExp := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn2 : (n + 2 : ℝ) ≤ 2 * m N n := by unfold m; linarith [Nat.cast_nonneg (α := ℝ) n]
  calc (zeta n)⁻¹
      ≤ zetaFactor * (n + 2 : ℝ) ^ shellExp := Radial.inv_zeta_rpow n
    _ ≤ zetaFactor * (2 * m N n) ^ shellExp := by gcongr
    _ = zetaFactor * ((2 : ℝ) ^ shellExp * m N n ^ shellExp) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ zetaFactor * ((2 : ℝ) ^ (2 : ℝ) * m N n ^ shellExp) := by gcongr <;> scale_lp
    _ = zetaInvScale * m N n ^ shellExp := by unfold zetaFactor zetaInvScale; norm_num; ring

theorem inv_zeta_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ) : (zeta n)⁻¹ ≤ zetaInvScale * m N n ^ 2 := by
  have hm : (1 : ℝ) ≤ m N n := by
    unfold m; linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN, Nat.cast_nonneg (α := ℝ) n]
  calc (zeta n)⁻¹ ≤ zetaInvScale * m N n ^ shellExp := inv_zeta_le_sharp hN n
    _ ≤ zetaInvScale * m N n ^ (2 : ℝ) := by gcongr; scale_lp
    _ = zetaInvScale * m N n ^ 2 := by rw [Real.rpow_two]

private theorem eventually_shell_power {C p ε : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * pace.B N n ^ (-p) < ε * zeta n := by
  filter_upwards [eventually_ge_atTop 1,
    pace.polynomial_rpow_lt hp (by positivity : 0 ≤ zetaInvScale * C) 2 hε] with N hN h n
  rw [← div_lt_iff₀ (zeta_pos n), div_eq_mul_inv]
  calc C * pace.B N n ^ (-p) * (zeta n)⁻¹
      ≤ C * pace.B N n ^ (-p) * (zetaInvScale * m N n ^ 2) := by gcongr; exact inv_zeta_le hN n
    _ = zetaInvScale * C * m N n ^ (2 : ℝ) * pace.B N n ^ (-p) := by rw [Real.rpow_two]; ring
    _ < ε := h n

theorem eventually_window_rate (K : ℝ≥0) (hd : 0 < d) (hg : 0 ≤ g) (h4 : g < 4) :
    ∀ᶠ N in atTop, ∀ n : ℕ, windowRate K (pace.B N n) (pace.δ d g N n) g < zeta n / 20 := by
  filter_upwards [eventually_shell_power (pace := pace) (by positivity : 0 ≤ (K : ℝ) * d)
    (sub_pos.mpr h4) (by norm_num : (0 : ℝ) < 1 / 20)] with N hN n
  calc windowRate K (pace.B N n) (pace.δ d g N n) g
      ≤ (K : ℝ) * d * pace.B N n ^ (-(4 - g)) := by
        unfold windowRate; gcongr; exact pace.δ_le_start hd hg N n
    _ < 1 / 20 * zeta n := hN n
    _ = zeta n / 20 := by ring

theorem active_window (he : ∀ t, 0 ≤ E t) (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) {n : ℕ}
    (h : windowRate K b a g < zeta n/20)
    {I : Set ℝ} (hlen : ∀ s ∈ I, ∀ t ∈ I, |s-t| ≤ 4 * τ b)
    (hact : ∃ t ∈ I, 6 * η b g ≤ energyTime E b a t) :
    (∀ s ∈ I, 2 * η b g < energyTime E b a s) ∧
      ∀ s ∈ I, ∀ t ∈ I,
        |shellRadius E c b a s - shellRadius E c b a t| / shellRadius E c b a t < zeta n/10 := by
  obtain ⟨u, hu, he'⟩ := hact
  have hwr : windowRate K b a g < 1 := by linarith [zeta_small n]
  have hp (s) (hs : s ∈ I) : 2 * η b g < energyTime E b a s := by
    have hm := (abs_le.mp (energy_window hK hb ha (hlen s hs u hu) g)).1
    have : windowRate K b a g * η b g < 1 * η b g := by gcongr
    linarith
  refine ⟨hp, fun s hs t ht => ?_⟩
  set R := shellRadius E c b a
  have hR_nonneg (x) : 0 ≤ R x := shellRadius_nonneg hc.le hb ha E x
  have hRt_sq : 0 < R t ^ 2 := by
    rw [shellRadius_sq_energy he ha]
    exact mul_pos (by positivity) ((by positivity : 0 < 2 * η b g).trans (hp t ht))
  have hRt : 0 < R t := by nlinarith [hR_nonneg t]
  have hq : 0 ≤ windowRate K b a g := by unfold windowRate; positivity
  have hrel : |R s - R t| / R t ≤ 2 * windowRate K b a g := by
    rw [div_le_iff₀ hRt]
    refine le_of_mul_le_mul_right ?_ hRt
    calc |R s - R t| * R t
        ≤ |R s - R t| * (R s + R t) := by gcongr; linarith [hR_nonneg s]
      _ = |R s ^ 2 - R t ^ 2| := by
          rw [sq_sub_sq, abs_mul, abs_of_pos (add_pos_of_nonneg_of_pos (hR_nonneg s) hRt), mul_comm]
      _ = c ^ 2 * b ^ 2 / a * |energyTime E b a s - energyTime E b a t| := by
          rw [shellRadius_sq_energy he ha, shellRadius_sq_energy he ha, ← mul_sub, abs_mul,
            abs_of_pos (by positivity : 0 < c ^ 2 * b ^ 2 / a)]
      _ ≤ c ^ 2 * b ^ 2 / a * (4 * windowRate K b a g * η b g) := by
          gcongr; exact energy_window hK hb ha (hlen s hs t ht) g
      _ = c ^ 2 * b ^ 2 / a * (2 * windowRate K b a g * (2 * η b g)) := by ring
      _ ≤ c ^ 2 * b ^ 2 / a * (2 * windowRate K b a g * energyTime E b a t) := by
          gcongr; exact (hp t ht).le
      _ = 2 * windowRate K b a g * R t * R t := by
          rw [mul_assoc (2 * windowRate K b a g), ← sq, shellRadius_sq_energy he ha]; ring
  linarith

theorem eventually_radius_gain (he : ∀ t, 0 ≤ E t) (hc : 0 < c) (hd : 0 < d)
    (hg : 0 ≤ g) {p A : ℝ} (hp : p < 1 - g/2) (hA : 0 ≤ A) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ t,
      2 * η (pace.B N n) g ≤ energyTime E (pace.B N n) (pace.δ d g N n) t →
      A * pace.B N n ^ p < zeta n * shellRadius E c (pace.B N n) (pace.δ d g N n) t := by
  filter_upwards [eventually_shell_power (pace := pace) hA (sub_pos.mpr hp)
    (by positivity : 0 < √(2 * c ^ 2 / d))] with N hN n t ht
  have hb := pace.B_pos N n
  calc A * pace.B N n ^ p
      = A * pace.B N n ^ (-(1 - g / 2 - p)) * pace.B N n ^ (1 - g / 2) := by
        rw [mul_assoc, ← Real.rpow_add hb]; congr 2; ring
    _ < √(2 * c ^ 2 / d) * zeta n * pace.B N n ^ (1 - g / 2) :=
        mul_lt_mul_of_pos_right (hN n) (by positivity)
    _ = zeta n * (√(2 * c ^ 2 / d) * pace.B N n ^ (1 - g / 2)) := by ring
    _ ≤ zeta n * shellRadius E c (pace.B N n) (pace.δ d g N n) t := by
        gcongr; exact shellRadius_floor he hc hb (pace.δ_pos hd g N n) (pace.δ_le_start hd hg N n) ht

theorem eventually_radius_min (he : ∀ t, 0 ≤ E t) (hc : 0 < c) (hd : 0 < d) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ t,
      2 * η (pace.B N n) γ₁ ≤ energyTime E (pace.B N n) (pace.δ d γ₁ N n) t →
      pace.B N n ^ driftVelExp ≤ shellRadius E c (pace.B N n) (pace.δ d γ₁ N n) t := by
  filter_upwards [eventually_radius_gain (pace := pace) he hc hd γ₁_pos.le
    driftVelExp_lt_radiusExp zero_le_one] with N hN n t ht
  exact (show pace.B N n ^ driftVelExp ≤ _ by simpa using (hN n t ht).le).trans
    (mul_le_of_le_one_left (shellRadius_nonneg hc.le (pace.B_pos N n) (pace.δ_pos hd γ₁ N n) E t)
      (by linarith [zeta_small n]))

end CriticalNS.Scale

namespace CriticalNS.Scheme

/-!
## Convolution Tail

Separate the two tail terms on the preimage under addition, keeping the respective decays of the positive kernel and the band kernel.
-/

open Chart Rotations Damped

variable {D d₀ ρ : ℝ} {s : Set Torus} {F : TensorField}

private theorem convolution_set {f g : Torus → ℝ} (hf : Continuous f) (hg : Continuous g)
    {S : Set Torus} (hs : MeasurableSet S) :
    (∫ x in S, ∫ y, f (x - y) * g y ∂dx ∂dx) =
      ∫ p in {p : Torus × Torus | p.1 + p.2 ∈ S}, f p.1 * g p.2 ∂dx.prod dx := by
  have hT : MeasurableSet {p : Torus × Torus | p.1 + p.2 ∈ S} :=
    (continuous_fst.add continuous_snd).measurable hs
  let F : Torus × Torus → ℝ := (S ×ˢ univ).indicator fun p => f (p.1 - p.2) * g p.2
  let G : Torus × Torus → ℝ := {p | p.1 + p.2 ∈ S}.indicator fun p => f p.1 * g p.2
  have hF : Integrable F (dx.prod dx) :=
    (continuous_integrable ((hf.comp (continuous_fst.sub continuous_snd)).mul (hg.comp continuous_snd))).indicator
      (hs.prod MeasurableSet.univ)
  have hG : Integrable G (dx.prod dx) :=
    (continuous_integrable ((hf.comp continuous_fst).mul (hg.comp continuous_snd))).indicator hT
  calc (∫ x in S, ∫ y, f (x - y) * g y ∂dx ∂dx)
      = ∫ x, ∫ y, F (x, y) ∂dx ∂dx := by
        rw [← integral_indicator hs]; congr 1 with x; by_cases hx : x ∈ S <;> simp [F, hx]
    _ = ∫ y, ∫ x, F (x, y) ∂dx ∂dx := (integral_prod F hF).symm.trans (integral_prod_symm F hF)
    _ = ∫ y, ∫ x, G (x, y) ∂dx ∂dx := by
        congr 1 with y; rw [← integral_add_right_eq_self (fun x => F (x, y)) y]
        congr 1 with x; by_cases hxy : x + y ∈ S <;> simp [F, G, hxy]
    _ = ∫ p in {p : Torus × Torus | p.1 + p.2 ∈ S}, f p.1 * g p.2 ∂dx.prod dx :=
        (integral_prod_symm G hG).symm.trans (integral_indicator hT)

private theorem positionAverage_tail (hD : 0 < D) (h₀ : 0 < d₀) (hr : 0 < ρ)
    (hF : Integrable (tensorValue F) dx) (hs : MeasurableSet s)
    (hsep : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → 2 * ρ ≤ D * flatDist x y) (j p : ℕ) :
    (∫ x in s, positiveAverage (wavelength d₀ j / D) (positionBand D d₀ j F) x ∂boxVolume D⁻¹) ≤
      upperMass * tailCost / (ρ / wavelength d₀ j) ^ 11 *
        tensorMass (boxVolume D⁻¹) (positionBand D d₀ j F) +
      (∫ z, positiveKernel z) * (positionMoment p [] / (1 + ρ / wavelength d₀ j) ^ p *
        tensorMass (boxVolume D⁻¹) F) := by
  set d := wavelength d₀ j
  set G := positionBand D d₀ j F
  have hd : 0 < d := wavelength_pos h₀ j
  have hh := div_pos hd hD
  have hm : FiniteSymbol (positiveSymbol (d / D)) := actual_kernel.finite hh
  have hf : Continuous fun x => ‖tensorValue G x‖ :=
    (continuous_tensorValue (positionBand_smooth hD h₀ j F)).norm
  have hi : Integrable (fun x => ‖tensorValue G x‖) dx := continuous_integrable hf
  let A := {z : Torus | ρ / D ≤ flatDist z 0}
  let t := {z : Torus | ∀ y, tensorValue F y ≠ 0 → ρ ≤ D * flatDist z y}
  have hA : MeasurableSet A := measurableSet_le measurable_const (continuous_flatDist 0).measurable
  have ht_closed : IsClosed t := by
    simp only [t, ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.mul (continuous_flatDist y))
  have ht := positive_tail hh (div_pos hr hd) hA (by
    rw [show d / D * (ρ / d) = ρ / D by field_simp]; exact fun _ hz => hz)
  have hsub : {p : Torus × Torus | p.1 + p.2 ∈ s} ⊆ A ×ˢ univ ∪ univ ×ˢ t := by
    rintro ⟨z, y⟩ hz
    by_cases hy : y ∈ t
    · exact Or.inr ⟨trivial, hy⟩
    refine Or.inl ⟨?_, trivial⟩
    have hxz : ρ ≤ D * flatDist (z + y) y := by
      by_contra! hlt
      exact hy fun w hw => by
        linarith [hsep (z + y) hz w hw, mul_le_mul_of_nonneg_left (flatDist_triangle (z + y) y w) hD.le]
    rw [← flatDist_sub (z + y) y y, add_sub_cancel_right, sub_self, mul_comm] at hxz
    exact (div_le_iff₀ hD).mpr hxz
  have hprod_int : Integrable (fun p : Torus × Torus =>
      kernel (positiveSymbol (d / D)) p.1 * ‖tensorValue G p.2‖) (dx.prod dx) :=
    ((hm.smooth_kernel.memLp 1).integrable le_rfl).mul_prod hi
  have hkn : ∀ x, 0 ≤ kernel (positiveSymbol (d / D)) x := actual_kernel.kernel_nonneg hh
  have he : (∫ p in {p : Torus × Torus | p.1 + p.2 ∈ s},
        kernel (positiveSymbol (d / D)) p.1 * ‖tensorValue G p.2‖ ∂dx.prod dx) ≤
      (∫ x in A, kernel (positiveSymbol (d / D)) x ∂dx) * tensorMass dx G +
        (∫ z, positiveKernel z) * tensorMass (dx.restrict t) G := by
    refine (integral_mono_measure ((Measure.restrict_mono hsub le_rfl).trans (Measure.restrict_union_le _ _))
      (ae_of_all _ fun p => mul_nonneg (hkn p.1) (norm_nonneg _))
      (Integrable.add_measure hprod_int.integrableOn hprod_int.integrableOn)).trans_eq ?_
    rw [integral_add_measure hprod_int.integrableOn hprod_int.integrableOn,
      setIntegral_prod_mul (f := kernel (positiveSymbol (d / D))) (g := fun y => ‖tensorValue G y‖),
      setIntegral_prod_mul (f := kernel (positiveSymbol (d / D))) (g := fun y => ‖tensorValue G y‖),
      Measure.restrict_univ,
      show (∫ z, kernel (positiveSymbol (d / D)) z ∂dx) = ∫ z, positiveKernel z from
        actual_kernel.kernel_mass hh]; rfl
  have hM := tensorMass_nonneg dx G
  have hk : 0 ≤ ∫ z, positiveKernel z := integral_nonneg fun z => (kernel_pos z).le
  calc (∫ x in s, positiveAverage (d / D) G x ∂boxVolume D⁻¹)
      = D ^ 3 * (∫ p in {p : Torus × Torus | p.1 + p.2 ∈ s},
          kernel (positiveSymbol (d / D)) p.1 * ‖tensorValue G p.2‖ ∂dx.prod dx) := by
        rw [boxVolume, inv_pow, inv_inv, Measure.restrict_smul, integral_smul_measure,
          ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        simp only [positiveAverage, hm.scalar_eq_integral hi]
        rw [convolution_set hm.smooth_kernel.continuous hf hs]
    _ ≤ D ^ 3 * (upperMass * tailCost / (ρ / d) ^ 11 * tensorMass dx G +
          (∫ z, positiveKernel z) * tensorMass (dx.restrict t) G) := by
        gcongr; exact he.trans (by gcongr)
    _ = upperMass * tailCost / (ρ / d) ^ 11 * tensorMass (boxVolume D⁻¹) G +
          (∫ z, positiveKernel z) * tensorMass ((boxVolume D⁻¹).restrict t) G := by
        rw [tensorMass_box hD, tensorMass_restrict_box hD]; ring
    _ ≤ upperMass * tailCost / (ρ / d) ^ 11 * tensorMass (boxVolume D⁻¹) G +
          (∫ z, positiveKernel z) * (positionMoment p [] / (1 + ρ / d) ^ p *
            tensorMass (boxVolume D⁻¹) F) := by
        gcongr
        exact positionBand_tail hD h₀ hr.le hF ht_closed.measurableSet (fun _ hz => hz) j p

end CriticalNS.Scheme

namespace CriticalNS.Scale

/-!
## Local Numbers

Scalar weights for the §5 localized correction. Retain both bandwise sources first, then eliminate d via three mass bounds
and one pointwise bound; terms where derivatives fall on the band use a mass bound without losing the minimum wavelength.
-/

open Damped
variable {b d R X : ℝ}

@[expose] def bandPeak (b d : ℝ) := τ b / d^3
@[expose] def bandMass (b d : ℝ) := √b * d^2 * sigma d
@[expose] def localMass (b R d : ℝ) := min (bandMass b d) (R^3 * bandPeak b d)
@[expose] def linearStress (b R d : ℝ) := (√b)⁻¹ * localMass b R d / R
@[expose] def linearForce (b R d : ℝ) := (√b)⁻¹ * localMass b R d * (R⁻¹^2 + R⁻¹*d⁻¹)

theorem bandPeak_pos (hb : 0 < b) (hd : 0 < d) : 0 < bandPeak b d := by unfold bandPeak; positivity

theorem bandMass_pos (hb : 0 < b) (hd : 0 < d) : 0 < bandMass b d := by unfold bandMass; positivity

theorem localMass_pos (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) : 0 < localMass b R d :=
  lt_min (bandMass_pos hb hd) (mul_pos (pow_pos hr _) (bandPeak_pos hb hd))

theorem bandMass_le (hb : 0 < b) (hd : 0 < d) : bandMass b d ≤ √b * d := by
  calc bandMass b d = √b * d * (d * sigma d) := by unfold bandMass; ring
    _ ≤ √b * d * 1 := by gcongr; exact mul_sigma_le_one hd
    _ = √b * d := mul_one _

theorem linearStress_pos (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) : 0 < linearStress b R d :=
  div_pos (mul_pos (by positivity) (localMass_pos hb hr hd)) hr

theorem linearStress_mass (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearStress b R d ≤ d^2 * sigma d / R := by
  calc linearStress b R d
      ≤ (√b)⁻¹ * bandMass b d / R := by unfold linearStress localMass; gcongr; exact min_le_left _ _
    _ = d ^ 2 * sigma d / R := by unfold bandMass; field_simp

theorem linearStress_le (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearStress b R d ≤ d / R := by
  calc linearStress b R d
      ≤ d * (d * sigma d) / R := by rw [← mul_assoc, ← sq]; exact linearStress_mass hb hr hd
    _ ≤ d * 1 / R := by gcongr; exact mul_sigma_le_one hd
    _ = d / R := by rw [mul_one]

theorem linearStress_peak (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearStress b R d ≤ R^2 / (b^2 * d^3) := by
  calc linearStress b R d
      ≤ (√b)⁻¹ * (R ^ 3 * bandPeak b d) / R := by
        unfold linearStress localMass; gcongr; exact min_le_right _ _
    _ = R ^ 2 / (b ^ 2 * d ^ 3) := by unfold bandPeak τ; field_simp; rw [Real.sq_sqrt hb.le]

theorem linearStress_fourth (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearStress b R d ^ 4 ≤ 1 / (b^2 * R) := by
  have hp := (linearStress_pos hb hr hd).le
  calc linearStress b R d ^ 4
      = linearStress b R d ^ 3 * linearStress b R d := by ring
    _ ≤ (d / R) ^ 3 * (R ^ 2 / (b ^ 2 * d ^ 3)) := by
        gcongr; exact linearStress_le hb hr hd; exact linearStress_peak hb hr hd
    _ = 1 / (b ^ 2 * R) := by field_simp

theorem linearForce_eq (b R d : ℝ) :
    linearForce b R d = linearStress b R d * (R⁻¹ + d⁻¹) := by
  unfold linearForce linearStress; simp only [div_eq_mul_inv]; ring

theorem linearForce_le (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearForce b R d ≤ (linearStress b R d + 1) / R := by
  calc linearForce b R d
      = linearStress b R d / R + linearStress b R d / d := by rw [linearForce_eq]; ring
    _ ≤ linearStress b R d / R + (d / R) / d := by gcongr; exact linearStress_le hb hr hd
    _ = (linearStress b R d + 1) / R := by field_simp

end CriticalNS.Scale

namespace CriticalNS.Scheme

/-!
## Position Cost

Mass of the position cutoff and its quotient by min(d, 1), requiring only finite integral of the compactly supported input.
Summing in (d/d₀)¹⁰ gives a cost free of both the band count and the reciprocal of the minimum wavelength.
-/

open Chart Rotations Damped

variable {D d₀ ρ : ℝ} {s : Set Torus} {F : TensorField}

@[expose] def positionCost (d₀ ρ : ℝ) :=
  upperMass * tailCost * positionMoment 0 [] * (d₀/ρ)^11 +
    (∫ z, positiveKernel z) * positionMoment 12 [] * (d₀/ρ)^12

theorem positionCost_nonneg (h₀ : 0 ≤ d₀) (hr : 0 < ρ) : 0 ≤ positionCost d₀ ρ := by
  have := upperMass_nonneg; have := tailCost_nonneg
  have := positionMoment_nonneg 0 []; have := positionMoment_nonneg 12 []
  have : 0 ≤ ∫ z, positiveKernel z := integral_nonneg fun z => (kernel_pos z).le
  unfold positionCost; positivity

private theorem positionBand_L1 (hD : 0 < D) (h₀ : 0 < d₀)
    (hF : Integrable (tensorValue F) dx) (j : ℕ) :
    tensorMass (boxVolume D⁻¹) (positionBand D d₀ j F) ≤
      positionMoment 0 [] * tensorMass (boxVolume D⁻¹) F := by
  simpa only [Measure.restrict_univ,pow_zero,div_one] using
    positionBand_tail hD h₀ (le_refl 0) hF MeasurableSet.univ
      (fun x _ y _ => mul_nonneg hD.le (flatDist_nonneg x y)) j 0

private theorem positionCost_band (hD : 0 < D) (h₀ : 0 < d₀) (hr : 0 < ρ)
    (hF : Integrable (tensorValue F) dx) (hs : MeasurableSet s)
    (hsep : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → 2 * ρ ≤ D * flatDist x y) (j : ℕ) :
    (∫ x in s, positiveAverage (wavelength d₀ j / D) (positionBand D d₀ j F) x ∂boxVolume D⁻¹) ≤
      positionCost d₀ ρ * tensorMass (boxVolume D⁻¹) F * (wavelength d₀ j / d₀) ^ 11 := by
  let d := wavelength d₀ j
  have hd : 0 < d := wavelength_pos h₀ j
  have ha := upperMass_nonneg; have hb := tailCost_nonneg
  have hp := positionMoment_nonneg 12 []
  have hm := tensorMass_nonneg (boxVolume D⁻¹) F
  have hk : 0 ≤ ∫ z, positiveKernel z := integral_nonneg fun z => (kernel_pos z).le
  calc (∫ x in s, positiveAverage (d / D) (positionBand D d₀ j F) x ∂boxVolume D⁻¹)
      ≤ upperMass * tailCost / (ρ / d) ^ 11 * tensorMass (boxVolume D⁻¹) (positionBand D d₀ j F) +
          (∫ z, positiveKernel z) * (positionMoment 12 [] / (1 + ρ / d) ^ 12 *
            tensorMass (boxVolume D⁻¹) F) := positionAverage_tail hD h₀ hr hF hs hsep j 12
    _ ≤ upperMass * tailCost / (ρ / d) ^ 11 * (positionMoment 0 [] * tensorMass (boxVolume D⁻¹) F) +
          (∫ z, positiveKernel z) * (positionMoment 12 [] * (d₀ / ρ) ^ 12 * (d / d₀) ^ 11 *
            tensorMass (boxVolume D⁻¹) F) := by
        gcongr
        · exact positionBand_L1 hD h₀ hF j
        · calc positionMoment 12 [] / (1 + ρ / d) ^ 12
              ≤ positionMoment 12 [] / (ρ / d) ^ 12 := by gcongr; linarith
            _ = positionMoment 12 [] * (d / ρ) ^ 11 * (d / ρ) := by field_simp
            _ ≤ positionMoment 12 [] * (d / ρ) ^ 11 * (d₀ / ρ) := by gcongr; exact wavelength_le h₀.le j
            _ = positionMoment 12 [] * (d₀ / ρ) ^ 12 * (d / d₀) ^ 11 := by field_simp
    _ = positionCost d₀ ρ * tensorMass (boxVolume D⁻¹) F * (d / d₀) ^ 11 := by
        unfold positionCost; field_simp

private theorem sum_ratio (h₀ : 0 < d₀) (n : ℕ) :
    (∑ j : Fin (n + 1), (wavelength d₀ j.val / d₀) ^ 10) ≤ 1024 / 1023 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (wavelength d₀ i / d₀) ^ 10)]
  have h := sum_geometric_falling (f := fun i => (wavelength d₀ i / d₀) ^ 10)
    (by norm_num : (1 : ℝ) < 1024)
    (fun i => by have := wavelength_pos h₀ i; positivity)
    (fun i => by rw [wavelength_succ]; ring) zero_le_one (J := Finset.range (n + 1))
    (fun i _ => pow_le_one₀ (by have := wavelength_pos h₀ i; positivity)
      ((div_le_one h₀).mpr (wavelength_le h₀.le i)))
  norm_num at h ⊢
  exact h

end CriticalNS.Scheme

namespace CriticalNS.Scale

/-!
## Local Mass

The localized mass retains its original σ(d) decay at h = min d R. When the wavelength exceeds R,
bound by volume times peak, retaining (R/d)³ and two additional negative powers of b.
-/

open Damped
variable {b R d : ℝ}

private theorem localMass_clipped (hb : 1 ≤ b) (hr : 1 ≤ R) (hd : 0 < d) :
    localMass b R d ≤ √b * (min d R) ^ 2 * sigma d := by
  have hb' := zero_lt_one.trans_le hb
  have hr' := zero_lt_one.trans_le hr
  rcases le_total d R with h | h
  · rw [min_eq_left h]; exact min_le_left _ _
  rw [min_eq_right h, sigma, min_eq_right (inv_le_one_of_one_le₀ (hr.trans h))]
  have h1 : R ≤ b ^ 2 * d ^ 2 := by nlinarith [one_le_pow₀ hb (n := 2)]
  calc localMass b R d ≤ R ^ 3 * bandPeak b d := min_le_right _ _
    _ = R ^ 2 * R / (b * √b * d ^ 3) := by unfold bandPeak τ; ring
    _ ≤ R ^ 2 * (b ^ 2 * d ^ 2) / (b * √b * d ^ 3) := by gcongr
    _ = √b * R ^ 2 * d⁻¹ := by field_simp; rw [Real.sq_sqrt hb'.le]

theorem localMass_derivatives (hb : 1 ≤ b) (hr : 1 ≤ R) (hd : 0 < d) :
    localMass b R d / min d R ≤ √b ∧ localMass b R d / (min d R)^2 ≤ √b := by
  have hh : 0 < min d R := lt_min hd (zero_lt_one.trans_le hr)
  have hm := localMass_clipped hb hr hd
  have h1 : min d R * sigma d ≤ 1 :=
    (by gcongr; exact min_le_left _ _ : min d R * sigma d ≤ d * sigma d).trans (mul_sigma_le_one hd)
  exact ⟨(div_le_iff₀ hh).mpr ((hm.trans_eq (by ring)).trans (mul_le_of_le_one_right (by positivity) h1)),
    (div_le_iff₀ (sq_pos_of_pos hh)).mpr (hm.trans (mul_le_of_le_one_right (by positivity) (sigma_le_one _)))⟩

theorem localMass_energy (hb : 1 ≤ b) (hr : 1 ≤ R) (hd : 0 < d) :
    let V := bandPeak b d * localMass b R d
    V ≤ 1/(b*d) ∧ V / (min d R)^2 ≤ 1/(b*d^3) := by
  have hb' := zero_lt_one.trans_le hb
  have hh : 0 < min d R := lt_min hd (zero_lt_one.trans_le hr)
  have hv : bandPeak b d * localMass b R d ≤ (min d R / d) ^ 2 * sigma d / (b * d) :=
    (by have := bandPeak_pos hb' hd; gcongr; exact localMass_clipped hb hr hd :
      _ ≤ bandPeak b d * (√b * (min d R) ^ 2 * sigma d)).trans_eq (by unfold bandPeak τ; field_simp)
  exact ⟨calc _ ≤ (min d R / d) ^ 2 * sigma d / (b * d) := hv
        _ ≤ (d / d) ^ 2 * 1 / (b * d) := by gcongr; exact min_le_left _ _; exact sigma_le_one _
        _ = 1 / (b * d) := by field_simp,
    calc _ ≤ ((min d R / d) ^ 2 * sigma d / (b * d)) / (min d R) ^ 2 := by gcongr
        _ = sigma d / (b * d ^ 3) := by field_simp
        _ ≤ 1 / (b * d ^ 3) := by gcongr; exact sigma_le_one _⟩

end CriticalNS.Scale

namespace CriticalNS.Scheme

open Chart Rotations Damped Pulse ChoiceSpace

/-!
## Position Loss

Loss from cutting off starting points in physical coordinates, allowing a continuous [0, 1] cutoff that equals 1 in the near region.
-/

section

variable {D d₀ ρ : ℝ} {s : Set Torus} {F : TensorField} {χ : Torus → ℝ} {w : Dir → Torus → ℝ}

def clip (χ : Torus → ℝ) (w : Dir → Torus → ℝ) (e : Dir) (x : Torus) := χ x * w e x

def removed (D : ℝ) (χ : Torus → ℝ) (w : Dir → Torus → ℝ) :=
  ∑ e, ∫ x, |w e x - clip χ w e x| ∂boxVolume D⁻¹

private theorem removed_nonneg (D : ℝ) (χ : Torus → ℝ) (w : Dir → Torus → ℝ) :
    0 ≤ removed D χ w :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _

private theorem clip_mass (D : ℝ) (hχ : Continuous χ) (hc : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hw : ∀ e, Continuous (w e)) :
    (∑ e, ∫ x, |clip χ w e x| ∂boxVolume D⁻¹) ≤ ∑ e, ∫ x, |w e x| ∂boxVolume D⁻¹ :=
  Finset.sum_le_sum fun e _ =>
    integral_mono (continuous_integrable (hχ.mul (hw e)).abs) (continuous_integrable (hw e).abs) fun x => by
      simp only [clip, abs_mul, abs_of_nonneg (hc x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hc x).2

variable {n : ℕ} {m : Fin (n+1) → Dir → Torus → ℝ}

@[expose] def lossRate (d₀ ρ : ℝ) :=
  54 * lowCost (2*π/2) * positionCost d₀ ρ * (1024/1023)

def weightedLoss (D : ℝ) {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (χ : Torus → ℝ) (m : ι → Dir → Torus → ℝ) :=
  ∑ b, removed D χ (m b) / min (d b) 1

private theorem weightedLoss_le (hD : 0 < D) (h₀ : 1 ≤ d₀) (hr : 0 < ρ)
    (hF : Integrable (tensorValue F) dx) (hχ : Continuous χ) (hc : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hs : MeasurableSet s) (hone : ∀ x ∉ s, χ x = 1)
    (hsep : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → 2 * ρ ≤ D * flatDist x y)
    (hw : ∀ b e, Continuous (m b e)) (hb : ∀ b e x, 0 ≤ m b e x ∧
      m b e x ≤ 6 * lowCost (2 * π / 2) *
        positiveAverage (gridBand d₀ n b / D) (positionBand D d₀ b.val F) x) :
    weightedLoss D (gridBand d₀ n) χ m ≤ lossRate d₀ ρ * tensorMass (boxVolume D⁻¹) F := by
  have h := zero_lt_one.trans_le h₀
  have hl := lowCost_nonneg (by positivity : 0 ≤ 2 * π / 2)
  have hp := positionCost_nonneg h.le hr
  have hm := tensorMass_nonneg (boxVolume D⁻¹) F
  have hband (b : Fin (n + 1)) :
      removed D χ (m b) / min (wavelength d₀ b.val) 1 ≤
        54 * lowCost (2 * π / 2) * (positionCost d₀ ρ * tensorMass (boxVolume D⁻¹) F) *
          (wavelength d₀ b.val / d₀) ^ 10 := by
    have hd := wavelength_pos h b.val
    let g := fun x => 6 * lowCost (2 * π / 2) *
      positiveAverage (wavelength d₀ b.val / D) (positionBand D d₀ b.val F) x
    have hi : Integrable g (boxVolume D⁻¹) :=
      continuous_integrable (continuous_const.mul (positiveAverage_mem (div_pos hd hD) 2 _).1.continuous)
    have hrem : removed D χ (m b) ≤ 54 * lowCost (2 * π / 2) * ∫ x in s,
        positiveAverage (wavelength d₀ b.val / D) (positionBand D d₀ b.val F) x ∂boxVolume D⁻¹ := by
      have hle (e : Dir) : (∫ x, |m b e x - clip χ (m b) e x| ∂boxVolume D⁻¹) ≤ ∫ x in s, g x ∂boxVolume D⁻¹ := by
        rw [← integral_indicator hs]
        refine integral_mono (continuous_integrable ((hw b e).sub (hχ.mul (hw b e))).abs)
          (hi.indicator hs) fun x => ?_
        unfold clip
        by_cases hx : x ∈ s
        · rw [indicator_of_mem hx, abs_of_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left (hb b e x).1 (hc x).2))]
          exact (sub_le_self _ (mul_nonneg (hc x).1 (hb b e x).1)).trans (hb b e x).2
        · simp [hx, hone x hx]
      refine (Finset.sum_le_sum fun e _ => hle e).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, card_dir, nsmul_eq_mul, g, integral_const_mul]; ring
    rw [div_le_iff₀ (lt_min hd zero_lt_one)]
    calc removed D χ (m b)
        ≤ 54 * lowCost (2 * π / 2) * ∫ x in s,
            positiveAverage (wavelength d₀ b.val / D) (positionBand D d₀ b.val F) x ∂boxVolume D⁻¹ := hrem
      _ ≤ 54 * lowCost (2 * π / 2) * (positionCost d₀ ρ * tensorMass (boxVolume D⁻¹) F *
            (wavelength d₀ b.val / d₀) ^ 11) := by
          gcongr; exact positionCost_band hD h hr hF hs hsep b.val
      _ = 54 * lowCost (2 * π / 2) * (positionCost d₀ ρ * tensorMass (boxVolume D⁻¹) F) *
            ((wavelength d₀ b.val / d₀) ^ 10 * (wavelength d₀ b.val / d₀)) := by ring
      _ ≤ 54 * lowCost (2 * π / 2) * (positionCost d₀ ρ * tensorMass (boxVolume D⁻¹) F) *
            ((wavelength d₀ b.val / d₀) ^ 10 * min (wavelength d₀ b.val) 1) := by
          gcongr
          exact le_min (div_le_self hd.le h₀) ((div_le_one h).mpr (wavelength_le h.le b.val))
      _ = _ := by ring
  calc weightedLoss D (gridBand d₀ n) χ m
      ≤ ∑ b : Fin (n + 1), 54 * lowCost (2 * π / 2) *
          (positionCost d₀ ρ * tensorMass (boxVolume D⁻¹) F) * (wavelength d₀ b.val / d₀) ^ 10 :=
        Finset.sum_le_sum fun b _ => hband b
    _ = 54 * lowCost (2 * π / 2) * (positionCost d₀ ρ * tensorMass (boxVolume D⁻¹) F) *
          ∑ b : Fin (n + 1), (wavelength d₀ b.val / d₀) ^ 10 := (Finset.mul_sum ..).symm
    _ ≤ 54 * lowCost (2 * π / 2) * (positionCost d₀ ρ * tensorMass (boxVolume D⁻¹) F) *
          (1024 / 1023) := by gcongr; exact sum_ratio h n
    _ = lossRate d₀ ρ * tensorMass (boxVolume D⁻¹) F := by unfold lossRate; ring

end

/-!
## Start Change

After modifying the starting-point density, the expectation difference over the whole window is controlled by the removed mass; the empty option evaluates to zero.
-/

section

open scoped ENNReal

variable {D γ Q τ : ℝ} {ι : Type*} [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
    [DiscreteTopology ι] [BorelSpace ι] {d : ι → ℝ} {w : ι → Dir → Torus → ℝ} {χ : Torus → ℝ}

def primaryMean (D γ Q τ : ℝ) (d : ι → ℝ) (w : ι → Dir → Torus → ℝ)
    [IsFiniteMeasure (primaryLaw D γ Q d w)] : Residual :=
  meanResidual (primaryLaw D γ Q d w) (primarySource D γ Q τ d)
    (primarySource_continuous D γ Q τ d)

@[expose] def variationRate (Q : ℝ) := primaryVariation / (c₂ * travel Q)

theorem variationRate_nonneg (Q : ℝ) : 0 ≤ variationRate Q :=
  div_nonneg primaryVariation_nonneg (mul_nonneg c₂_pos.le (travel_pos Q).le)

variable [IsFiniteMeasure (primaryLaw D γ Q d w)]
  [IsFiniteMeasure (primaryLaw D γ Q d (fun b => clip χ (w b)))]

def removedResidual (D γ Q τ : ℝ) (d : ι → ℝ) (χ : Torus → ℝ) (w : ι → Dir → Torus → ℝ)
    [IsFiniteMeasure (primaryLaw D γ Q d w)]
    [IsFiniteMeasure (primaryLaw D γ Q d (fun b => clip χ (w b)))] : Residual :=
  τ⁻¹ • (primaryMean D γ Q τ d w - primaryMean D γ Q τ d (fun b => clip χ (w b)))

private theorem removedResidual_bound (hγ : 0 < γ) (hτ : 0 < τ) (hd : ∀ b, 0 < d b)
    (hw : ∀ b e, Continuous (w b e)) (hp : ∀ b e x, 0 ≤ w b e x)
    (hχ : Continuous χ) (hc : ∀ x, 0 ≤ χ x) (φ : SpatialTest) (C : ι → ℝ)
    (hb : ∀ b e y, |singleSource D γ (travelLength Q (d b)) τ e y φ| ≤
      τ * C b * (2 * π * γ * c₂ * travelLength Q (d b))) :
    |removedResidual D γ Q τ d χ w φ| ≤ ∑ b, C b * removed D χ (w b) := by
  have hfc (a : ι × Dir) : Continuous fun y => primarySource D γ Q τ d (place a y) φ :=
    (primarySource_continuous D γ Q τ d φ).comp (continuous_inr.comp (continuous_const.prodMk continuous_id))
  have hexp {v : ι → Dir → Torus → ℝ} (hv : ∀ b e, Continuous (v b e)) (hvp : ∀ b e x, 0 ≤ v b e x) :
      (∫ o, primarySource D γ Q τ d o φ ∂primaryLaw D γ Q d v) =
        ∑ b, ∑ e, ∫ y, primarySource D γ Q τ d (place (b, e) y) φ
          ∂startWeight D γ (travelLength Q (d b)) (v b e) := by
    have hi (a : ι × Dir) :
        Integrable (fun y => primarySource D γ Q τ d (place a y) φ) (starts D γ Q d v a) := by
      have : IsFiniteMeasure (starts D γ Q d v a) :=
        startWeight_finite D hγ (travelLength_pos Q (hd _)) (hv _ _) (hvp _ _)
      exact continuous_integrable (hfc a)
    rw [primaryLaw, law_integral (primarySource_continuous D γ Q τ d φ).stronglyMeasurable hi,
      show primarySource D γ Q τ d blank φ = 0 from rfl, smul_zero, add_zero, Fintype.sum_prod_type]
    rfl
  rw [removedResidual, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hτ),
    inv_mul_le_iff₀ hτ, LinearMap.sub_apply, primaryMean, primaryMean, mean_apply, mean_apply,
    hexp hw hp, hexp (v := fun b => clip χ (w b)) (fun b e => hχ.mul (hw b e))
      (fun b e x => mul_nonneg (hc x) (hp b e x)),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [← Finset.sum_sub_distrib, removed, ← mul_assoc, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  let K := 2 * π * γ * c₂ * travelLength Q (d b)
  have hK : 0 < K := by have := c₂_pos; have := travelLength_pos Q (hd b); unfold K; positivity
  have hclip_c : Continuous (clip χ (w b) e) := hχ.mul (hw b e)
  have hi {u : Torus → ℝ} (hu : Continuous u) :
      Integrable (fun x => u x / K * primarySource D γ Q τ d (place (b, e) x) φ) (boxVolume D⁻¹) :=
    continuous_integrable ((hu.div_const K).mul (hfc (b, e)))
  rw [startWeight, startWeight,
    integral_weightedLaw ((hw b e).div_const _).measurable fun x => div_nonneg (hp b e x) hK.le,
    integral_weightedLaw (hclip_c.div_const _).measurable fun x =>
      div_nonneg (mul_nonneg (hc x) (hp b e x)) hK.le]
  simp only [smul_eq_mul]
  rw [← integral_sub (hi (hw b e)) (hi hclip_c), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono ((hi (hw b e)).sub (hi hclip_c)).abs
    ((continuous_integrable ((hw b e).sub hclip_c).abs).const_mul _) fun x => ?_)
  calc |w b e x / K * primarySource D γ Q τ d (place (b, e) x) φ -
          clip χ (w b) e x / K * primarySource D γ Q τ d (place (b, e) x) φ|
      = |w b e x - clip χ (w b) e x| / K * |singleSource D γ (travelLength Q (d b)) τ e x φ| := by
        rw [← sub_mul, ← sub_div, abs_mul, abs_div, abs_of_pos hK]; rfl
    _ ≤ |w b e x - clip χ (w b) e x| / K * (τ * C b * K) := by gcongr; exact hb b e x
    _ = τ * C b * |w b e x - clip χ (w b) e x| := by field_simp

end

/-!
## Position Law

Position bands including the zero mode in the local construction. Choose the starting-point density first so the expectation identity holds for all cell widths;
the truncated weight need not remain band-limited.
-/

section

open scoped ENNReal
variable {D d₀ γ M ρ : ℝ} {s : Set Torus} {F : TensorField} {n : ℕ} {χ : Torus → ℝ}

@[expose] def positionBudget (γ M : ℝ) (n : ℕ) :=
  ((n:ℝ) + 1) * (bandCost 2 γ * (max lowMass bandMoment * M))

theorem position_law (hD : 0 < D) (h₀ : 1 ≤ d₀) (h₂ : d₀ < 2) (hr : 0 < ρ)
    (hg : 0 < γ) (hF : SmoothTensor F) (hsym : ∀ x i j, F i j x = F j i x)
    (hM : tensorMass (boxVolume D⁻¹) F ≤ M) (hG : tensorGradientMass D F ≤ M)
    (hsmall : positionBudget γ M n ≤ 1) (hχ : Continuous χ)
    (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1) (hs : MeasurableSet s) (hone : ∀ x ∉ s, χ x = 1)
    (hsep : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → 2*ρ ≤ D * flatDist x y) :
    ∃ m : Fin (n+1) → Dir → Torus → ℝ,
      let d := gridBand d₀ n
      let μ := primaryLaw D γ 2 d m
      let B := lossRate d₀ ρ * tensorMass (boxVolume D⁻¹) F
      IsProbabilityMeasure μ ∧ (∀ b e, Continuous (m b e)) ∧ (∀ b e x, 0 ≤ m b e x) ∧
      (∀ b e x, χ x = 0 → m b e x = 0) ∧
      (tensorMass (boxVolume D⁻¹) F = 0 → μ = Measure.dirac blank) ∧
      ∀ τ : ℝ, 0 < τ → ∃ E : Residual,
        forceNorm E ≤ ENNReal.ofReal (variationRate 2 * B) ∧
        stressNorm D E ≤ ENNReal.ofReal B ∧
        ∀ φ : SpatialTest, τ⁻¹ * (∫ o, primarySource D γ 2 τ d o φ ∂μ) =
          (lowResidual (div_pos (wavelength_pos (zero_lt_one.trans_le h₀) n) hD)
            (stressResidual D hF) - E) φ := by
  have h := zero_lt_one.trans_le h₀
  have hd := gridBand_pos h n
  have hQ : (0 : ℝ) < 2 := by norm_num
  have hh (b : Fin (n + 1)) := lemma_2_5 hQ (hd b) hD (positionBand_mem hD h b.val F)
    (positionBand_symmetric D d₀ b.val hsym)
  choose w hw hp he hm _ using fun b => (hh b).2.2
  have hpos (b e x) := (hp b e x).1
  have hwc (b e) := (hw b e).1.continuous
  have hclip (b e) : Continuous (clip χ (w b) e) := hχ.mul (hwc b e)
  have hn (b e x) : 0 ≤ clip χ (w b) e x := mul_nonneg (hc x).1 (hpos b e x)
  have hmass (b : Fin (n + 1)) := positionBand_mass hD h₀ h₂ hF hM hG b.val
  have hB : Fintype.card (Fin (n + 1)) * (bandCost 2 γ * (max lowMass bandMoment * M)) ≤ 1 := by
    simpa only [positionBudget, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hsmall
  have hM' : 0 ≤ max lowMass bandMoment * M :=
    mul_nonneg (lowMass_pos.le.trans (le_max_left lowMass bandMoment)) ((tensorMass_nonneg _ _).trans hM)
  have : IsProbabilityMeasure (primaryLaw D γ 2 (gridBand d₀ n) w) :=
    primaryLaw_probability D hg hQ hd hM' hB hwc hpos hm hmass
  have hν : IsProbabilityMeasure (primaryLaw D γ 2 (gridBand d₀ n) fun b => clip χ (w b)) :=
    primaryLaw_probability D hg hQ hd hM' hB hclip hn
      (fun b => (clip_mass D hχ hc (hwc b)).trans (hm b)) hmass
  have hi : Integrable (tensorValue F) dx := continuous_integrable (continuous_tensorValue hF)
  refine ⟨fun b => clip χ (w b), hν, hclip, hn, fun b e x hx => by simp [clip, hx], ?_, ?_⟩
  · intro hz
    have hH (b : Fin (n + 1)) : tensorMass (boxVolume D⁻¹) (positionBand D d₀ b.val F) ≤
        0 * min (gridBand d₀ n b) 1 := by
      simpa only [hz, mul_zero, zero_mul] using positionBand_L1 hD h hi b.val
    have hzero : occupied (starts D γ 2 (gridBand d₀ n) fun b => clip χ (w b)) = 0 := by
      apply Measure.measure_univ_eq_zero.mp; rw [occupied_mass]
      simpa using totalWeight D hg hQ hd le_rfl hclip hn
        (fun b => (clip_mass D hχ hc (hwc b)).trans (hm b)) hH
    simp [primaryLaw, law, completeLaw, hzero]
  · intro τ ht
    have hl := weightedLoss_le hD h₀ hr hi hχ hc hs hone hsep hwc hp
    have htot : (∑ b, removed D χ (w b)) ≤ weightedLoss D (gridBand d₀ n) χ w :=
      Finset.sum_le_sum fun b _ =>
        le_div_self (removed_nonneg _ _ _) (lt_min (hd b) zero_lt_one) (min_le_right _ _)
    have hwl : 0 ≤ weightedLoss D (gridBand d₀ n) χ w :=
      (Finset.sum_nonneg fun _ _ => removed_nonneg _ _ _).trans htot
    have hc2 := c₂_pos; have htr := travel_pos 2; have hpv := primaryVariation_nonneg
    refine ⟨removedResidual D γ 2 τ (gridBand d₀ n) χ w, ?_, ?_, fun φ => ?_⟩
    · refine (forceNorm_le_iff (mul_nonneg (variationRate_nonneg 2) (hwl.trans hl))).mpr fun φ hφ => ?_
      refine (removedResidual_bound hg ht hd hwc hpos hχ (fun x => (hc x).1) φ
        (fun b => variationRate 2 / min (gridBand d₀ n b) 1) fun b e y => ?_).trans ?_
      · have := lt_min (hd b) zero_lt_one
        refine ((forceNorm_le_iff (by positivity : 0 ≤ 2 * π * γ * τ * primaryVariation)).mp
          (single_bounds hD hg (travelLength_pos 2 (hd b)) ht e y).1 φ hφ).trans_eq ?_
        unfold travelLength variationRate; field_simp
      · calc ∑ b, variationRate 2 / min (gridBand d₀ n b) 1 * removed D χ (w b)
            = variationRate 2 * weightedLoss D (gridBand d₀ n) χ w := by
              rw [weightedLoss, Finset.mul_sum]; simp_rw [← mul_div_assoc, mul_div_right_comm]
          _ ≤ variationRate 2 * (lossRate d₀ ρ * tensorMass (boxVolume D⁻¹) F) := by
              have := variationRate_nonneg 2; gcongr
    · refine (stressNorm_le_iff (hwl.trans hl)).mpr fun φ hφ => ?_
      refine (removedResidual_bound (D := D) (Q := 2) hg ht hd hwc hpos hχ (fun x => (hc x).1) φ
        (fun _ => 1) fun b e y => ?_).trans (by simpa using htot.trans hl)
      have := travelLength_pos 2 (hd b)
      exact ((stressNorm_le_iff (by positivity : 0 ≤ 2 * π * γ * travelLength 2 (gridBand d₀ n b) * τ * c₂)).mp
        (single_bounds hD hg (travelLength_pos 2 (hd b)) ht e y).2 φ hφ).trans_eq (by ring)
    · have hmean : (∫ o, primarySource D γ 2 τ (gridBand d₀ n) o φ ∂primaryLaw D γ 2 (gridBand d₀ n) w) =
          τ * lowResidual (div_pos (wavelength_pos h n) hD) (stressResidual D hF) φ := by
        rw [primarySource_mean hD hg 2 τ hd hw hpos he (fun b => positionBand_smooth hD h b.val F)
            (fun b => (hh b).2.1.1) φ, ← positionBand_residual_sum hD h hF n, LinearMap.sum_apply]; rfl
      simp only [removedResidual, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        primaryMean, mean_apply, hmean]
      rw [mul_sub, inv_mul_cancel_left₀ ht.ne', sub_sub_cancel]

end

end CriticalNS.Scheme
