module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Scales.Exponents
public import CriticalNS.Transport.DampedTorus
public import CriticalNS.Transport.PulseInteraction
public import CriticalNS.Transport.ResidualRiesz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-Dependent Transport Commutators, Jet Norms, and Torus Flow Couplings

Monograph chapter `CriticalNS.Vortex.TransportCommutator` consolidating 10 topological layer sections.
-/

public section
noncomputable section

section Shard_DampedTimeSum

/-!
# Heat-Decay Sums under Spaced Sampling

Impulses need not be indexed by consecutive integers; distinct starting times
need only be separated by at least τ. Absolute summation retains the full heat
decay rate and is used solely for the L¹ endpoint and time-cutoff tails.
-/

namespace CriticalNS.Damped

open Set

variable {ι : Type*} {I : Finset ι} {s : ι → ℝ} {τ a t σ c T : ℝ}

/-! Imposes the spacing condition only on atoms that actually appear. -/
@[expose] def Spaced (I : Finset ι) (s : ι → ℝ) (τ : ℝ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → τ ≤ |s i - s j|

theorem Spaced.mono (hs : Spaced I s τ) {J : Finset ι} (h : J ⊆ I) : Spaced J s τ :=
  fun i hi j hj hij => hs i (h hi) j (h hj) hij

theorem spaced_integer (hτ : 0 ≤ τ) (I : Finset ℤ) :
    Spaced I (fun j => (j : ℝ) * τ) τ := by
  intro i _ j _ hij
  have h : 1 ≤ |(i : ℝ) - j| := by
    exact_mod_cast (show (1 : ℤ) ≤ |i-j| from Int.one_le_abs (sub_ne_zero.mpr hij))
  rw [← sub_mul, abs_mul, abs_of_nonneg hτ]
  exact le_mul_of_one_le_left hτ h

theorem exp_tail_mono (ha : 0 ≤ a) (t : ℝ) {s σ : ℝ} (hs : s ≤ σ) :
    Real.exp (-(a * (t-s))) ≤ Real.exp (-(a * (t-σ))) :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (sub_le_sub_left hs t) ha))

/-- Exact denominator, allowing the intermediate time to equal the final starting time. -/
private theorem Spaced.sum_exp (h : Spaced I s τ) (hτ : 0 < τ) (ha : 0 < a)
    (hs : ∀ j ∈ I, s j ≤ σ) (t : ℝ) :
    (∑ j ∈ I, Real.exp (-(a * (t-s j)))) ≤
      Real.exp (-(a * (t-σ))) / (1 - Real.exp (-(a*τ))) := by
  classical
  have hden : 0 < 1 - Real.exp (-(a*τ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ha hτ)))
  induction I using Finset.strongInductionOn generalizing σ with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | hI
    · rw [Finset.sum_empty]; positivity
    obtain ⟨j, hj, hmax⟩ := I.exists_max_image s hI
    have hsub := Finset.erase_subset j I
    have he (i : ι) (hi : i ∈ I.erase j) : s i ≤ s j - τ := by
      have hle := hmax i (hsub hi)
      have hsep := h j hj i (hsub hi) (Finset.mem_erase.mp hi).1.symm
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsep
      exact le_sub_comm.mp hsep
    have hind := ih (I.erase j) (Finset.erase_ssubset hj) (h.mono hsub) he
    rw [← Finset.add_sum_erase _ _ hj]
    refine (add_le_add le_rfl hind).trans ?_
    have heq : Real.exp (-(a * (t - (s j - τ)))) =
        Real.exp (-(a * (t - s j))) * Real.exp (-(a * τ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    refine le_trans (le_of_eq ?_)
      (div_le_div_of_nonneg_right (exp_tail_mono ha.le t (hs _ hj)) hden.le)
    field_simp
    ring

/-- Lossless discrete correction in the denominator without assuming τ is shorter than the heat time. -/
private theorem exp_gap_le (hτ : 0 < τ) (ha : 0 < a) :
    τ / (1 - Real.exp (-(a*τ))) ≤ τ + a⁻¹ := by
  have hden : 0 < 1 - Real.exp (-(a*τ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ha hτ)))
  rw [div_le_iff₀ hden, Real.exp_neg]
  have h := Real.add_one_le_exp (a * τ)
  field_simp
  rw [mul_comm a τ] at h
  linarith

private theorem Spaced.weighted_sum_exp (h : Spaced I s τ) (hτ : 0 < τ) (ha : 0 < a)
    (hs : ∀ j ∈ I, s j ≤ σ) (t : ℝ) :
    (∑ j ∈ I, τ * Real.exp (-(a * (t-s j)))) ≤
      (τ + a⁻¹) * Real.exp (-(a * (t-σ))) := by
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (h.sum_exp hτ ha hs t) hτ.le).trans ?_
  rw [← mul_div_assoc, mul_comm τ, mul_div_assoc, mul_comm (τ + a⁻¹)]
  exact mul_le_mul_of_nonneg_left (exp_gap_le hτ ha) (Real.exp_pos _).le

/-- Here T is the physical heat time; if τ ≤ T, the constant can be unified further. -/
private theorem Spaced.heat_tail (h : Spaced I s τ) (hτ : 0 < τ) (hc : 0 < c)
    (hτT : τ ≤ T) (hs : ∀ j ∈ I, s j ≤ σ) (t : ℝ) :
    (∑ j ∈ I, τ * Real.exp (-(c * ((t-s j)/T)))) ≤
      (1 + c⁻¹) * T * Real.exp (-(c * ((t-σ)/T))) := by
  have hT := hτ.trans_le hτT
  have h₁ := h.weighted_sum_exp hτ (div_pos hc hT) hs t
  simp_rw [div_mul_eq_mul_div] at h₁
  simp_rw [← mul_div_assoc]
  apply h₁.trans
  rw [inv_div, div_eq_mul_inv T, add_mul 1 c⁻¹ T, one_mul, mul_comm T]
  exact mul_le_mul_of_nonneg_right (add_le_add hτT le_rfl) (Real.exp_pos _).le

/-- When the cutoff derivative is supported where the heat age is at least D, retains the larger decay distance between t − σ and D. -/
theorem Spaced.weighted_prefix {D W : ℝ} {ω : ι → ℝ}
    (h : Spaced I s τ) (hτ : 0 < τ) (ha : 0 < a) (hW : 0 ≤ W)
    (hb : ∀ j ∈ I, s j ≤ σ → |ω j| ≤ W)
    (hs : ∀ j ∈ I, s j ≤ σ → ω j ≠ 0 → D ≤ t - s j) :
    (∑ j ∈ I.filter (fun j => s j ≤ σ), |ω j| * (τ * Real.exp (-(a * (t-s j))))) ≤
      W * ((τ + a⁻¹) * Real.exp (-(a * max (t-σ) D))) := by
  classical
  let J := I.filter (fun j => s j ≤ σ)
  let J' := J.filter (fun j => ω j ≠ 0)
  have hJ : J ⊆ I := Finset.filter_subset _ _
  have hJ' : J' ⊆ J := Finset.filter_subset _ _
  have hmax (j : ι) (hj : j ∈ J') : s j ≤ min σ (t-D) := by
    obtain ⟨hj', hω⟩ := Finset.mem_filter.mp hj
    obtain ⟨hi, hσ⟩ := Finset.mem_filter.mp hj'
    exact le_min hσ (le_sub_comm.mp (hs j hi hσ hω))
  have he : t - min σ (t-D) = max (t-σ) D := by
    rcases le_total σ (t-D) with hle | hle
    · rw [min_eq_left hle, max_eq_left (by linarith)]
    · rw [min_eq_right hle, max_eq_right (by linarith), sub_sub_cancel]
  have hsum := (h.mono (hJ'.trans hJ)).weighted_sum_exp hτ ha hmax t
  rw [he] at hsum
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hW)
  rw [Finset.mul_sum]
  have hr (j : ι) (hj : j ∈ J) (hj' : j ∉ J') :
      |ω j| * (τ * Real.exp (-(a * (t-s j)))) = 0 := by
    have h0 : ω j = 0 := by_contra fun hne => hj' (Finset.mem_filter.mpr ⟨hj, hne⟩)
    rw [h0, abs_zero, zero_mul]
  rw [← Finset.sum_subset hJ' hr]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
    (hb j (hJ (hJ' hj)) (Finset.mem_filter.mp (hJ' hj)).2) (by positivity)

end CriticalNS.Damped

end Shard_DampedTimeSum

section Shard_DensityLaw

/-! Pushforward of a finite nonnegative density, preserving total mass first and normalizing to a probability measure when the mass is positive. -/

namespace CriticalNS

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {w : X → ℝ} {S : X → Y} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] def weightedLaw (μ : Measure X) (w : X → ℝ) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal (w x))

theorem weightedLaw_univ (hw : Integrable w μ) (hp : ∀ x, 0 ≤ w x) :
    weightedLaw μ w univ = ENNReal.ofReal (∫ x, w x ∂μ) := by
  rw [weightedLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hw (ae_of_all _ hp)]

theorem integral_weightedLaw (hm : Measurable w) (hp : ∀ x, 0 ≤ w x) (f : X → F) :
    (∫ x, f x ∂weightedLaw μ w) = ∫ x, w x • f x ∂μ := by
  rw [weightedLaw, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hp _)]

@[expose] def densityLaw (μ : Measure X) (w : X → ℝ) (S : X → Y) : Measure Y :=
  (ENNReal.ofReal (∫ x, w x ∂μ))⁻¹ • (weightedLaw μ w).map S

theorem densityLaw_probability (hS : Measurable S) (hw : Integrable w μ)
    (hp : ∀ x, 0 ≤ w x) (hm : 0 < ∫ x, w x ∂μ) :
    IsProbabilityMeasure (densityLaw μ w S) := by
  constructor
  rw [densityLaw, smul_apply, Measure.map_apply hS MeasurableSet.univ, preimage_univ,
    weightedLaw_univ hw hp, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top]

theorem integral_densityLaw (hS : Measurable S) (hw : Measurable w)
    (hp : ∀ x, 0 ≤ w x) (hm : 0 < ∫ x, w x ∂μ) {f : Y → F} (hf : StronglyMeasurable f) :
    (∫ y, f y ∂densityLaw μ w S) =
      (∫ x, w x ∂μ)⁻¹ • ∫ x, w x • f (S x) ∂μ := by
  rw [densityLaw, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hm.le,
    integral_map hS.aemeasurable hf.aestronglyMeasurable, integral_weightedLaw hw hp]

theorem ae_densityLaw (μ : Measure X) (w : X → ℝ) (hS : Measurable S)
    {P : Y → Prop} (hm : MeasurableSet {y | P y}) (h : ∀ x, P (S x)) :
    ∀ᵐ y ∂densityLaw μ w S, P y := by
  exact Measure.ae_smul_measure ((ae_map_iff hS.aemeasurable hm).mpr (ae_of_all _ h)) _


end CriticalNS

end Shard_DensityLaw

section Shard_DirectionLaw

/-! Radial projection of normalized volume on the three-dimensional unit ball onto the sphere, proving invariance under all orthogonal transformations in the ambient space before passing to the compact option space. -/

namespace CriticalNS.Directions

open MeasureTheory Set Filter Metric CriticalNS.Fourier Chart Rotations
open scoped Real RealInnerProductSpace Topology ContDiff ENNReal

@[expose] def unitDirection (x : Vec) : Vec := ‖x‖⁻¹ • x

@[expose] def law : Measure Vec :=
  (volume (ball (0:Vec) 1))⁻¹ • (volume.restrict (ball (0:Vec) 1)).map unitDirection

theorem sphere_probability : IsProbabilityMeasure law ∧ ∀ᵐ x ∂law, ‖x‖ = 1 := by
  have hmeas : Measurable unitDirection := measurable_norm.inv.smul measurable_id
  have hpos : volume (ball (0 : Vec) 1) ≠ 0 := (measure_ball_pos volume (0 : Vec) zero_lt_one).ne'
  have htop : volume (ball (0 : Vec) 1) ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨⟨?_⟩, ?_⟩
  · rw [law, smul_apply,smul_eq_mul,Measure.map_apply hmeas MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ,ENNReal.inv_mul_cancel hpos htop]
  · have hae_vol : ∀ᵐ x : Vec ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simp
    have hae_rest : ∀ᵐ x ∂volume.restrict (ball (0 : Vec) 1), ‖unitDirection x‖ = 1 := by
      filter_upwards [ae_restrict_of_ae hae_vol] with x hx
      simp [unitDirection, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hset : MeasurableSet {x : Vec | ‖x‖ = 1} :=
      (isClosed_eq continuous_norm continuous_const).measurableSet
    have hae_map : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec) 1)).map unitDirection, ‖x‖ = 1 :=
      (ae_map_iff hmeas.aemeasurable hset).mpr hae_rest
    rw [ae_iff] at hae_map ⊢
    simp [law, hae_map]

instance law_probability : IsProbabilityMeasure law := sphere_probability.1

theorem direction_invariant (R : Vec ≃ₗᵢ[ℝ] Vec) : MeasurePreserving R law law := by
  have hR_meas : Measurable R := R.continuous.measurable
  have hu_meas : Measurable unitDirection := measurable_id.norm.inv.smul measurable_id
  refine ⟨hR_meas, ?_⟩
  unfold law
  rw [Measure.map_smul, Measure.map_map hR_meas hu_meas]
  · have hcomm : (R : Vec → Vec) ∘ unitDirection = unitDirection ∘ R := by
      ext x
      simp [unitDirection, map_smul, R.norm_map]
    rw [hcomm, ← Measure.map_map hu_meas hR_meas]
    have hpre : R ⁻¹' ball (0 : Vec) 1 = ball (0 : Vec) 1 := by
      ext x
      simp
    have hrest : (volume.restrict (ball (0 : Vec) 1)).map R = volume.restrict (ball (0 : Vec) 1) := by
      nth_rw 1 [← hpre]
      exact (R.measurePreserving.restrict_preimage_emb R.toHomeomorph.measurableEmbedding (ball (0 : Vec) 1)).map_eq
    rw [hrest]
  · exact hR_meas.aemeasurable

private theorem restrict_probability {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {S : Set X} (hs : MeasurableSet S) (ha : ∀ᵐ x ∂μ, x ∈ S) :
    IsProbabilityMeasure (μ.comap (Subtype.val : S → X)) ∧
    (μ.comap (Subtype.val : S → X)).map (Subtype.val : S → X) = μ := by
  have hmap : (μ.comap (Subtype.val : S → X)).map (Subtype.val : S → X) = μ := by
    rw [(MeasurableEmbedding.subtype_coe hs).map_comap, Subtype.range_coe,
      Measure.restrict_eq_self_of_ae_mem ha]
  refine ⟨⟨?_⟩, hmap⟩
  calc
    (μ.comap (Subtype.val : S → X)) univ
      = (μ.comap (Subtype.val : S → X)) ((Subtype.val : S → X) ⁻¹' univ) := by rw [preimage_univ]
    _ = ((μ.comap (Subtype.val : S → X)).map (Subtype.val : S → X)) univ := by
        rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
    _ = μ univ := by rw [hmap]
    _ = 1 := measure_univ

abbrev UnitVector := ↥(sphere (0:Vec) 1)

@[expose] def sphereLaw : Measure UnitVector := law.comap Subtype.val

theorem sphereLaw_spec : IsProbabilityMeasure sphereLaw ∧
    sphereLaw.map (Subtype.val : UnitVector → Vec) = law := by
  apply restrict_probability isClosed_sphere.measurableSet
  simpa only [mem_sphere,dist_zero_right] using sphere_probability.2

instance sphereLaw_probability : IsProbabilityMeasure sphereLaw := sphereLaw_spec.1

theorem vector_norm (x : UnitVector) : ‖(x : Vec)‖ = 1 := by
  simpa only [mem_sphere,dist_zero_right] using x.property

theorem integral_sphereLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Vec → E) :
    (∫ x, f x.val ∂sphereLaw) = ∫ x, f x ∂law := by
  have h := (MeasurableEmbedding.subtype_coe
    (show MeasurableSet (sphere (0:Vec) 1) from isClosed_sphere.measurableSet)).integral_map (μ := sphereLaw) f
  rw [sphereLaw_spec.2] at h
  exact h.symm


end CriticalNS.Directions

end Shard_DirectionLaw

section Shard_TransportTime

/-! Section 3: two-time derivatives of damped transport on closed time intervals retaining both endpoints. -/

namespace CriticalNS.Damped

open Set Filter PDE.Analysis PDE.Analysis.ODE
open scoped ContDiff NNReal Topology

variable {I : Set ℝ} {a b r s t : ℝ} {K : ℝ≥0}
  {u : ℝ → Vec → Vec} {Du : ℝ → Vec → Vec →L[ℝ] Vec} {κ : ℝ → Vec → ℝ}

section Chain

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! Scalar-valued spatial mean value theorem, explicitly retaining the distance between the intermediate point and the basepoint. -/
private theorem exists_spatial_slope {f : E → ℝ} (hf : Differentiable ℝ f) (x y : E) :
    ∃ z : E, ‖z - x‖ ≤ ‖y - x‖ ∧ f y - f x = fderiv ℝ f z (y - x) := by
  let g (r : ℝ) := x + r • (y - x)
  have hg (r : ℝ) : HasDerivAt g (y - x) r := by
    simpa only [one_smul] using (((hasDerivAt_id' r).smul_const (y - x)).const_add x)
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (fun r => f (g r))
    (fun r => fderiv ℝ f (g r) (y - x)) zero_lt_one
    (hf.continuous.comp (show Continuous g by unfold g; fun_prop)).continuousOn
    (fun r _ => (hf (g r)).hasFDerivAt.comp_hasDerivAt r (hg r))
  refine ⟨g c, ?_, ?_⟩
  · rw [show g c - x = c • (y - x) by simp [g], norm_smul, Real.norm_of_nonneg hc.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hc.2.le
  · simpa only [g, one_smul, zero_smul, add_sub_cancel, add_zero, sub_zero, div_one] using he.symm

/-- Differentiates once in space only; the time parameter may be merely continuous. -/
private theorem spatial_motion {Y : ℝ → E → ℝ} (hY : IsSmoothFamilyOn 1 Y I)
    {γ : ℝ → E} {v : E} (hγ : HasDerivWithinAt γ v I t) (ht : t ∈ I) :
    HasDerivWithinAt (fun r => Y r (γ r) - Y r (γ t))
      (fderiv ℝ (Y t) (γ t) v) I t := by
  have h₁ := isSmoothFamilyOn_succ_iff.mp hY
  have hex (r : ℝ) : ∃ z : E, r ∈ I → ‖z - γ t‖ ≤ ‖γ r - γ t‖ ∧
      Y r (γ r) - Y r (γ t) = fderiv ℝ (Y r) z (γ r - γ t) := by
    by_cases hr : r ∈ I
    · obtain ⟨z, h⟩ := exists_spatial_slope (h₁.1 r hr) (γ t) (γ r)
      exact ⟨z, fun _ => h⟩
    · exact ⟨γ t, fun h => (hr h).elim⟩
  choose z hz using hex
  have hlim : Tendsto z (𝓝[I] t) (𝓝 (γ t)) := by
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun r hr => (hz r hr).1) ?_
    simpa only [sub_self, norm_zero] using
      (hγ.continuousWithinAt.tendsto.sub (tendsto_const_nhds (x := γ t))).norm
  have hp : Tendsto (fun r => (r, z r)) (𝓝[I] t) (𝓝[I ×ˢ univ] (t, γ t)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hlim,
        eventually_mem_nhdsWithin.mono fun _ hr => ⟨hr, mem_univ _⟩⟩
  have hd := (h₁.2.2.continuousOn (t, γ t) ⟨ht, mem_univ _⟩).tendsto.comp hp
  have hA : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  rw [hasDerivWithinAt_iff_tendsto_slope] at hγ ⊢
  refine ((hA.tendsto _).comp
    ((hd.mono_left (nhdsWithin_mono t sdiff_subset)).prodMk_nhds hγ)).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  change fderiv ℝ (Y r) (z r) (slope γ t r) = _
  simp only [slope_def_module, sub_self, sub_zero, (hz r hr.1).2, map_smul]

end Chain

/-- Backward representation with terminal time fixed; fixing the lower integration limit at t facilitates differentiation with respect to s. -/
private theorem transport_backward (hv : IsLipschitzFieldOn u a b K) (κ : ℝ → Vec → ℝ)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (f : Vec → ℝ) (x : Vec) :
    transport u κ a b t s f x =
      Real.exp (∫ z in t..s, κ z (flowOn u a b z t x)) * f (flowOn u a b s t x) := by
  unfold transport attenuation
  dsimp only
  rw [← intervalIntegral.integral_symm]
  congr 2
  exact intervalIntegral.integral_congr fun z hz => by
    rw [hv.flowOn_flowOn (uIcc_subset_Icc ht hs hz) hs ht]

/-- Composition from s through r to t without ordering constraints on the three times. -/
private theorem transport_comp (hv : IsLipschitzFieldOn u a b K)
    (hκ : ContinuousOn (Function.uncurry κ) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) (f : Vec → ℝ) :
    transport u κ a b t r (transport u κ a b r s f) = transport u κ a b t s f := by
  funext x
  have hc : ContinuousOn (fun z => κ z (flowOn u a b z t x)) (Icc a b) :=
    hκ.comp (continuousOn_id.prodMk (hv.continuousOn_flowOn_time ht x))
      fun _ hz => ⟨hz, mem_univ _⟩
  have hi : (∫ z in r..s, κ z (flowOn u a b z r (flowOn u a b r t x))) =
      ∫ z in r..s, κ z (flowOn u a b z t x) :=
    intervalIntegral.integral_congr fun z hz => by
      rw [hv.flowOn_flowOn (uIcc_subset_Icc hr hs hz) hr ht]
  rw [transport_backward hv κ ht hr, transport_backward hv κ hr hs,
    transport_backward hv κ ht hs, hv.flowOn_flowOn hs hr ht, hi, ← mul_assoc, ← Real.exp_add,
    intervalIntegral.integral_add_adjacent_intervals
      (hc.mono (uIcc_subset_Icc ht hr)).intervalIntegrable
      (hc.mono (uIcc_subset_Icc hr hs)).intervalIntegrable]

/-- Generator B(t)f = Df[u] + κf. -/
@[expose] def generator (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (t : ℝ) (f : Vec → ℝ) (x : Vec) : ℝ :=
  fderiv ℝ f x (u t x) + κ t x * f x

/-- Terminal time fixed while allowing the input to vary with the initial time; time differentiability is required only at the time under consideration. -/
private theorem transport_initial_varying (hv : IsLipschitzFieldOn u a b K)
    (hκ : ContinuousOn (Function.uncurry κ) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) {Y : ℝ → Vec → ℝ} {G : Vec → ℝ}
    (hY : IsSmoothFamilyOn 1 Y (Icc a b))
    (heq : ∀ x, HasDerivWithinAt (fun r => Y r x) (G x) (Icc a b) s) (x : Vec) :
    HasDerivWithinAt (fun r => transport u κ a b t r (Y r) x)
      (transport u κ a b t s (generator u κ s (Y s) + G) x) (Icc a b) s := by
  have hc : ContinuousOn (fun z => κ z (flowOn u a b z t x)) (Icc a b) :=
    hκ.comp (continuousOn_id.prodMk (hv.continuousOn_flowOn_time ht x))
      fun _ hz => ⟨hz, mem_univ _⟩
  have h := (spatial_motion hY (hv.hasDerivWithinAt_flowOn hs ht x) hs).add
    (heq (flowOn u a b s t x))
  have hd := ((primitive_deriv hc ht hs).exp).mul h
  refine (hd.congr_of_mem (fun r hr => ?_) hs).congr_deriv ?_
  · rw [transport_backward hv κ ht hr]
    simp only [Pi.mul_apply, Pi.add_apply, sub_add_cancel]
  · rw [transport_backward hv κ ht hs]
    simp only [generator, Pi.add_apply, sub_add_cancel]
    ring

private theorem transport_initial (hv : IsLipschitzFieldOn u a b K)
    (hκ : ContinuousOn (Function.uncurry κ) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) {f : Vec → ℝ} (hf : ContDiff ℝ 1 f) (x : Vec) :
    HasDerivWithinAt (fun r => transport u κ a b t r f x)
      (transport u κ a b t s (generator u κ s f) x) (Icc a b) s := by
  have hY : IsSmoothFamilyOn 1 (fun _ => f) (Icc a b) := isSmoothFamilyOn_const hf
  simpa only [add_zero] using transport_initial_varying hv hκ ht hs (G := 0) hY
    (fun y => hasDerivWithinAt_const s _ (f y)) x

/-- Transfers the orbital derivative back to a fixed point using only jointly continuous first-order spatial derivatives. -/
theorem fixed_deriv_of_material (hv : IsLipschitzFieldOn u a b K)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {Y : ℝ → Vec → ℝ} {G : Vec → ℝ}
    (hY : IsSmoothFamilyOn 1 Y (Icc a b))
    (heq : ∀ y, HasDerivWithinAt (fun r => Y r (flowOn u a b r s y))
      (G (flowOn u a b t s y)) (Icc a b) t) (x : Vec) :
    HasDerivWithinAt (fun r => Y r x) (G x - fderiv ℝ (Y t) x (u t x)) (Icc a b) t := by
  have h := (heq (flowOn u a b s t x)).sub
    (spatial_motion hY (hv.hasDerivWithinAt_flowOn ht hs (flowOn u a b s t x)) ht)
  rw [hv.flowOn_flowOn_self hs ht] at h
  exact h.congr_of_mem (fun _ _ => by simp) ht

/-- Eulerian time derivative with initial time fixed, deduced from the material equation and first-order spatial regularity. -/
private theorem transport_final (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hκ : SpatiallySmooth κ (Icc a b)) (ht : t ∈ Icc a b) (hs : s ∈ Icc a b)
    {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f) (x : Vec) :
    HasDerivWithinAt (fun r => transport u κ a b r s f x)
      (-(generator u κ t (transport u κ a b t s f) x)) (Icc a b) t := by
  have h := fixed_deriv_of_material hv.isLipschitzFieldOn hs ht
    (G := fun y => -(κ t y * transport u κ a b t s f y))
    (smooth_transport hv hu hκ hs hf 1)
    (fun y => transport_deriv hv.isLipschitzFieldOn (hκ 0).continuousOn hs f y ht) x
  exact h.congr_deriv (by unfold generator; ring)

variable {Y G : ℝ → Vec → ℝ}

theorem SpatiallySmooth.generator (hu : SpatiallySmooth u I) (hκ : SpatiallySmooth κ I)
    (hY : SpatiallySmooth Y I) :
    SpatiallySmooth (fun r => Damped.generator u κ r (Y r)) I := by
  intro n
  have hD := (isSmoothFamilyOn_succ_iff.mp (hY (n + 1))).2.2
  exact (IsSmoothFamilyOn.bilinear (ContinuousLinearMap.apply ℝ ℝ) (hu n) hD).add
    (hκ.mul hY n)

/-- Backward family with terminal time fixed, allowing the input to vary with the initial time. -/
theorem smooth_transport_initial (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (ht : t ∈ Icc a b) (hY : SpatiallySmooth Y (Icc a b)) :
    SpatiallySmooth (fun s => transport u κ a b t s (Y s)) (Icc a b) := by
  intro n
  have hX := hv.isSmoothFamilyOn_flowOn (hu n) ht
  have hI := smooth_primitive ((hκ n).comp hX) ht
  have hE : IsSmoothFamilyOn n (fun _ => Real.exp) (Icc a b) :=
    isSmoothFamilyOn_const Real.contDiff_exp
  refine (IsSmoothFamilyOn.bilinear (ContinuousLinearMap.mul ℝ ℝ) (hE.comp hI)
    ((hY n).comp hX)).congr fun s hs => ?_
  exact funext fun x => (transport_backward hv.isLipschitzFieldOn κ ht hs (Y s) x).symm

/-- Fixed-point time derivative commutes with arbitrary ordered weighted partial derivatives. -/
theorem time_deriv_jet (hY : SpatiallySmooth Y (Icc a b)) (hG : SpatiallySmooth G (Icc a b))
    (heq : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => Y z x) (G r x) (Icc a b) r)
    (w : ℝ) (l : List Axis) (x : Vec) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => jet w l (Y r) x) (jet w l (G t) x) (Icc a b) t := by
  induction l generalizing t x with
  | nil => exact heq x t ht
  | cons i l ih =>
    have hd := time_deriv_fderiv (H := fun r => jet w l (Y r)) (hG.jet w l 1)
      (fun _ hr => ((hY.jet w l).slice hr).differentiable (by simp))
      (fun y _ hr => ih y hr) ht x
    have h := (hd.clm_apply (hasDerivWithinAt_const t (Icc a b) (Hill.axis i))).const_mul w
    exact h.congr_deriv (by rw [map_zero, add_zero]; rfl)

/-- Time difference quotients of each ordered spatial derivative converge
uniformly on compact spatial sets and across the whole time interval; for
finitely many derivatives it suffices to take the minimum of the respective δ. -/
@[expose] def UniformTimeDerivativeOn (Y G : ℝ → Vec → ℝ) (I : Set ℝ) : Prop :=
  ∀ (w : ℝ) (l : List Axis) (S : Set Vec), IsCompact S → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ I, ∀ t ∈ I, |r - t| < δ → ∀ x ∈ S,
      |jet w l (Y r) x - jet w l (Y t) x - (r - t) * jet w l (G t) x| ≤ ε * |r - t|

private theorem uniform_time_derivative (hY : SpatiallySmooth Y (Icc a b))
    (hG : SpatiallySmooth G (Icc a b))
    (heq : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => Y z x) (G r x) (Icc a b) r) :
    UniformTimeDerivativeOn Y G (Icc a b) := by
  intro w l S hS ε hε
  have hc := (isCompact_Icc (a := a) (b := b)).prod hS
  have hU := hc.uniformContinuousOn_of_continuous
    ((hG.jet w l 0).continuousOn.mono (Set.prod_mono subset_rfl (subset_univ S)))
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
  refine ⟨δ, hδ, fun r hr t ht hrt x hx => ?_⟩
  let F (z : ℝ) := jet w l (Y z) x - jet w l (Y t) x - (z - t) * jet w l (G t) x
  let D (z : ℝ) := jet w l (G z) x - jet w l (G t) x
  have hD (z : ℝ) (hz : z ∈ uIcc r t) : HasDerivWithinAt F (D z) (uIcc r t) z := by
    have h₁ := ((time_deriv_jet hY hG heq w l x (uIcc_subset_Icc hr ht hz)).mono
      (uIcc_subset_Icc hr ht)).sub_const (jet w l (Y t) x)
    have h₂ := (((hasDerivAt_id' z).sub_const t).mul_const
      (jet w l (G t) x)).hasDerivWithinAt (s := uIcc r t)
    rw [one_mul] at h₂
    exact h₁.sub h₂
  have hb (z : ℝ) (hz : z ∈ uIcc r t) : ‖D z‖ ≤ ε := by
    have hzt : dist z t < δ := (Real.dist_le_of_mem_uIcc hz right_mem_uIcc).trans_lt
      (by rwa [Real.dist_eq])
    have hh := h (z, x) ⟨uIcc_subset_Icc hr ht hz, hx⟩ (t, x) ⟨ht, hx⟩
      (by simpa only [Prod.dist_eq, dist_self] using (max_lt hzt hδ))
    exact le_of_lt (by rw [← dist_eq_norm]; exact hh)
  have hB := (convex_uIcc r t).norm_image_sub_le_of_norm_hasDerivWithin_le
    hD hb right_mem_uIcc left_mem_uIcc
  simpa only [F, sub_self, zero_mul, sub_zero, Real.norm_eq_abs] using hB

/-- Acting on smooth time-dependent initial data, ∂ₛU = UB holds in every spatial Cᵏ norm. -/
private theorem transport_initial_uniform (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (ht : t ∈ Icc a b) (hY : SpatiallySmooth Y (Icc a b)) (hG : SpatiallySmooth G (Icc a b))
    (heq : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => Y z x) (G r x) (Icc a b) r) :
    UniformTimeDerivativeOn (fun s => transport u κ a b t s (Y s))
      (fun s => transport u κ a b t s (generator u κ s (Y s) + G s)) (Icc a b) := by
  have h₁ := smooth_transport_initial hv hu hκ ht hY
  have h₂ := smooth_transport_initial hv hu hκ ht
    (Y := fun s => generator u κ s (Y s) + G s)
    (fun n => (hu.generator hκ hY n).add (hG n))
  exact uniform_time_derivative h₁ h₂ fun x _ hs =>
    transport_initial_varying hv.isLipschitzFieldOn (hκ 0).continuousOn ht hs
      (hY 1) (fun y => heq y _ hs) x

/-- In every spatial Cᵏ norm, ∂ₜU = −BU holds. -/
private theorem transport_final_uniform (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hs : s ∈ Icc a b) {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f) :
    UniformTimeDerivativeOn (fun t => transport u κ a b t s f)
      (fun t => -(generator u κ t (transport u κ a b t s f))) (Icc a b) := by
  have hY := smooth_transport hv hu hκ hs hf
  refine uniform_time_derivative hY ?_ fun x _ ht => transport_final hv hu hκ ht hs hf x
  intro n
  refine ((hu.generator hκ hY).scaled (-1) n).congr fun _ _ => ?_
  funext x
  simp

end CriticalNS.Damped

end Shard_TransportTime

section Shard_WindowMass

/-! The squared mass of the primary pulse is computed exactly from the complementary identity, with the primitive integrated from −∞. -/

namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff

open MeasureTheory

private theorem window_mass : (∫ t, window t ^ 2) = 1 := by
  let f (t : ℝ) := window t ^ 2
  have hc : Continuous f := window_smooth.continuous.pow 2
  have hp : (∫ t in (0:ℝ)..1, f t + f (t-1)) = 1 := by
    calc
      _ = ∫ _ in (0:ℝ)..1, (1:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        exact window_pair ht.1 ht.2
      _ = 1 := by simp
  have hc' : Continuous (fun t => f (t-1)) := hc.comp (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_right f, sub_self, zero_sub, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hp
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (f := f) (s := Ioc (-1) 1) ?_).symm.trans hp
  intro t ht
  have h : 5/8 ≤ |t| := by
    by_contra! h
    exact ht ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
  simp [f, window_zero h]

@[expose] def primarySq (t : ℝ) := primaryWindow t ^ 2

@[expose] def c₂ := ∫ t, primarySq t

private theorem c₂_eq : c₂ = 1/3 := by
  have h := Measure.integral_comp_smul_of_nonneg volume (fun t => window t ^ 2) 3
    (hR := by norm_num)
  rw [window_mass] at h
  simpa [c₂, primarySq, primaryWindow, smul_eq_mul, one_div] using h

theorem c₂_pos : 0 < c₂ := by rw [c₂_eq]; norm_num

private theorem primary_int : Integrable primaryWindow :=
  primaryWindow_smooth.continuous.integrable_of_hasCompactSupport primaryWindow_compact

theorem primarySq_int : Integrable primarySq :=
  (show Continuous primarySq from primaryWindow_smooth.continuous.pow 2).integrable_of_hasCompactSupport
    (primaryWindow_compact.comp_left (g := fun x : ℝ => x^2) (by norm_num))

theorem primarySq_measurable : Measurable primarySq :=
  (primaryWindow_smooth.continuous.pow 2).measurable

theorem primarySq_nonneg (t : ℝ) : 0 ≤ primarySq t := sq_nonneg _

@[expose] def primitive (s : ℝ) := ∫ t in Iic s, primaryWindow t

theorem primitive_deriv (s : ℝ) : HasDerivAt primitive (primaryWindow s) s := by
  have he : primitive = fun t => (∫ x in (0:ℝ)..t, primaryWindow x) + primitive 0 := by
    funext t
    exact sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic
      (primary_int.integrableOn (s := Iic 0)) (primary_int.integrableOn (s := Iic t)))
  rw [he]
  have hc := primaryWindow_smooth.continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

theorem primitive_continuous : Continuous primitive :=
  continuous_iff_continuousAt.mpr fun s => (primitive_deriv s).continuousAt

theorem primitive_bounds (s : ℝ) : primitive s ∈ Icc 0 (5/12) := by
  have hpos : ∀ t, 0 ≤ primaryWindow t := fun _ => window_nonneg _
  refine ⟨integral_nonneg hpos, (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ hpos) primary_int).trans ?_⟩
  have hz : ∀ t ∉ Icc (-(5/24:ℝ)) (5/24), primaryWindow t = 0 := by
    intro t ht
    exact not_ne_iff.mp fun h => ht (primaryWindow_support (subset_tsupport _ h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (setIntegral_mono_on primary_int.integrableOn
    (integrableOn_const (measure_Icc_lt_top (μ := volume) (a := -(5/24:ℝ)) (b := 5/24)).ne)
    measurableSet_Icc (fun t _ => window_le_one (3*t))).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
  ring

theorem primitive_zero {s : ℝ} (hs : s ≤ -(1/4:ℝ)) : primitive s = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero (fun t (ht : t ≤ s) => ?_)
  exact primaryWindow_zero (le_abs.mpr (Or.inr (by linarith)))


end CriticalNS.Pulse

end Shard_WindowMass

section Shard_TransportCommutator

/-! Section 3: Duhamel formula and diffusion commutator under arbitrary weighted spatial partial derivatives. -/

namespace CriticalNS.Damped

open Set Filter PDE.Analysis PDE.Analysis.ODE
open scoped ContDiff NNReal Topology

variable {a b r s t : ℝ} {K : ℝ≥0}
  {u : ℝ → Vec → Vec} {Du : ℝ → Vec → Vec →L[ℝ] Vec}
  {κ Y G : ℝ → Vec → ℝ}

/-! Directly integrates the intermediate-time identity after spatial differentiation; all three times may lie at endpoints of the closed interval. -/
private theorem transport_duhamel (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b)
    (hY : SpatiallySmooth Y (Icc a b)) (hG : SpatiallySmooth G (Icc a b))
    (heq : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => Y z x) (G r x) (Icc a b) r)
    (w : ℝ) (l : List Axis) (x : Vec) :
    jet w l (Y t) x - jet w l (transport u κ a b t s (Y s)) x =
      ∫ r in s..t, jet w l (transport u κ a b t r (generator u κ r (Y r) + G r)) x := by
  let Z (r : ℝ) := transport u κ a b t r (Y r)
  let H (r : ℝ) := transport u κ a b t r (generator u κ r (Y r) + G r)
  have hZ : SpatiallySmooth Z (Icc a b) := smooth_transport_initial hv hu hκ ht hY
  have hH : SpatiallySmooth H (Icc a b) :=
    smooth_transport_initial hv hu hκ ht (fun n => (hu.generator hκ hY n).add (hG n))
  have he (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt (fun z => jet w l (Z z) x) (jet w l (H r) x) (Icc a b) r :=
    time_deriv_jet hZ hH (fun y _ hq =>
      transport_initial_varying hv.isLipschitzFieldOn (hκ 0).continuousOn ht hq
        (hY 1) (fun p => heq p _ hq) y) w l x hr
  have hsub := uIcc_subset_Icc hs ht
  have hint : IntervalIntegrable (fun r => jet w l (H r) x) MeasureTheory.volume s t :=
    ((continuousOn_slice (hH.jet w l 0) x).mono hsub).intervalIntegrable
  have hf := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    ((continuousOn_slice (hZ.jet w l 0) x).mono hsub) (f' := fun r => jet w l (H r) x)
    (fun r hr => (((he r (hsub (mem_Icc_of_Ioo hr))).mono hsub).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)).hasDerivWithinAt) hint
  simpa only [Z, H, transport_self hv.isLipschitzFieldOn κ ht] using hf.symm

/-- Three-dimensional Euclidean Laplacian expressed in terms of ordered partial derivatives. -/
@[expose] def laplace (f : Vec → ℝ) : Vec → ℝ :=
  ∑ i : Axis, jet 1 [i, i] f

theorem SpatiallySmooth.laplace (hY : SpatiallySmooth Y (Icc a b)) :
    SpatiallySmooth (fun r => Damped.laplace (Y r)) (Icc a b) :=
  SpatiallySmooth.sum (S := Finset.univ)
    (Z := fun i r => Damped.jet 1 [i, i] (Y r)) fun i _ => hY.jet 1 [i, i]

private theorem time_deriv_laplace (hY : SpatiallySmooth Y (Icc a b)) (hG : SpatiallySmooth G (Icc a b))
    (heq : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => Y z x) (G r x) (Icc a b) r)
    (x : Vec) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => laplace (Y r) x) (laplace (G t) x) (Icc a b) t := by
  simp only [laplace, Finset.sum_apply]
  exact HasDerivWithinAt.fun_sum fun i _ => time_deriv_jet hY hG heq 1 [i, i] x ht

private theorem laplace_neg {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f) : laplace (-f) = -laplace f := by
  unfold laplace
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa [Pi.neg_def] using jet_const_mul hf 1 [i, i] (-1)

/-- Exact integral formula for ordered spatial derivatives acting on [Δ, U(t, s)], expressed on the right-hand side via [B, Δ] while retaining both initial and terminal times. -/
private theorem transport_laplace_commutator (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f)
    (w : ℝ) (l : List Axis) (x : Vec) :
    jet w l (laplace (transport u κ a b t s f)) x -
        jet w l (transport u κ a b t s (laplace f)) x =
      ∫ r in s..t, jet w l (transport u κ a b t r
        (generator u κ r (laplace (transport u κ a b r s f)) -
          laplace (generator u κ r (transport u κ a b r s f)))) x := by
  let Z (r : ℝ) := transport u κ a b r s f
  let H (r : ℝ) := generator u κ r (Z r)
  have hZ : SpatiallySmooth Z (Icc a b) := smooth_transport hv hu hκ hs hf
  have hH : SpatiallySmooth H (Icc a b) := hu.generator hκ hZ
  have hn {F : ℝ → Vec → ℝ} (h : SpatiallySmooth F (Icc a b)) :
      SpatiallySmooth (fun r => -(F r)) (Icc a b) := by
    intro n
    refine (h.scaled (-1) n).congr fun _ _ => ?_
    funext y
    simp
  have hd (y : Vec) (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt (fun z => laplace (Z z) y) (-(laplace (H r)) y) (Icc a b) r := by
    have h := time_deriv_laplace hZ (hn hH) (fun q _ hq =>
      transport_final hv hu hκ hq hs hf q) y hr
    rwa [laplace_neg (hH.slice hr)] at h
  have he := transport_duhamel hv hu hκ ht hs hZ.laplace (hn hH.laplace) hd w l x
  simpa only [Z, H, transport_self hv.isLipschitzFieldOn κ hs, sub_eq_add_neg] using he

end CriticalNS.Damped

end Shard_TransportCommutator

section Shard_TransportTorus

/-! Section 3: returns the two-time derivatives of U and the diffusion commutator to the unit torus. -/

namespace CriticalNS.Damped

open Chart Flow Fourier Set PDE.Analysis PDE.Analysis.ODE
open scoped NNReal ContDiff

variable {a b r s t : ℝ} {K : ℝ≥0}
  {u : ℝ → Vec → Vec} {Du : ℝ → Vec → Vec →L[ℝ] Vec}
  {κ : ℝ → Vec → ℝ} {f : Slice}

/-! Generator B(t) on the unit torus; for physical period L, the input drift is the physical velocity divided by L. -/
@[expose] def generatorSlice (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (t : ℝ) (f : Slice) : Slice :=
  fun x => WithLp.toLp 2 fun i =>
    (∑ j : Axis, u t (rep x) j * partialX j (fun z => f z i) x) + κ t (rep x) * f x i

theorem generatorSlice_apply (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ)
    (t : ℝ) (f : Slice) (x : Torus) (i : Axis) :
    generatorSlice u κ t f x i =
      (∑ j : Axis, u t (rep x) j * partialX j (fun z => f z i) x) + κ t (rep x) * f x i := rfl

theorem generatorSlice_lift (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) (i : Axis) {G : Vec → ℝ} (h : ∀ x, f (wrap x) i = G x)
    (hG : Differentiable ℝ G) (x : Vec) :
    generatorSlice u κ t f (wrap x) i = generator u κ t G x := by
  rw [generatorSlice_apply, periodic_rep (hp t ht), periodic_rep (hq t ht), h, generator]
  congr 1
  calc
    _ = ∑ j : Axis, fderiv ℝ G x (u t x j • Hill.axis j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [partialX_lift (g := fun z => f z i) h hG, map_smul, smul_eq_mul]
    _ = _ := by rw [← map_sum, axes_sum]

theorem laplacianSlice_lift (i : Axis) {G : Vec → ℝ} (h : ∀ x, f (wrap x) i = G x)
    (hG : ContDiff ℝ ∞ G) (x : Vec) : laplacianSlice f (wrap x) i = laplace G x := by
  rw [laplacianSlice_apply, laplacianX, laplace, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [one_pow, one_mul, partials_cons, partials_nil] using
    (jet_wrap (g := fun z => f z i) h hG 1 [j, j] x).symm

private theorem smooth_generator {G : Vec → ℝ} (hu : ContDiff ℝ ∞ (u t))
    (hκ : ContDiff ℝ ∞ (κ t)) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (generator u κ t G) :=
  ((hG.fderiv_right (by simp)).clm_apply hu).add (hκ.mul hG)

private theorem smooth_laplace {G : Vec → ℝ} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (laplace G) :=
  smooth_sum fun i _ => smooth_jet hG 1 [i, i]

theorem smooth_generatorSlice (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) (hf : SmoothSlice f) :
    SmoothSlice (generatorSlice u κ t f) := by
  intro i
  have hG : ContDiff ℝ ∞ (fun z => f (wrap z) i) := smooth_wrap (hf i)
  exact contDiff_of_lift (f := fun y => generatorSlice u κ t f y i)
    (generatorSlice_lift hp hq ht i (G := fun z => f (wrap z) i) (fun _ => rfl)
      (hG.differentiable (by simp))) (smooth_generator (hu.slice ht) (hκ.slice ht) hG)

private theorem advect_comp (hv : IsLipschitzFieldOn u a b K)
    (hκ : ContinuousOn (Function.uncurry κ) (Icc a b ×ˢ univ))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) (f : Slice) :
    advect u κ a b t r (advect u κ a b r s f) = advect u κ a b t s f := by
  funext x
  ext i
  obtain ⟨y, rfl⟩ : ∃ y, wrap y = x := ⟨rep x, wrap_rep x⟩
  rw [advect_wrap hv hp hq hr ht, advect_wrap hv hp hq hs ht,
    funext (advect_wrap hv hp hq hs hr f i), transport_comp hv hκ ht hr hs]

theorem hasDerivWithinAt_vec {F : ℝ → Vec} {v : Vec} {I : Set ℝ}
    (h : ∀ i, HasDerivWithinAt (fun z => F z i) (v i) I t) : HasDerivWithinAt F v I t := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.toContinuousLinearMap
  have hp : HasDerivWithinAt (fun z => (F z).ofLp) v.ofLp I t := hasDerivWithinAt_pi.mpr h
  exact L.hasFDerivAt.comp_hasDerivWithinAt t hp

private theorem advect_initial (hv : IsLipschitzFieldOn u a b K)
    (hκ : ContinuousOn (Function.uncurry κ) (Icc a b ×ˢ univ))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hf : SmoothSlice f) (x : Torus) :
    HasDerivWithinAt (fun r => advect u κ a b t r f x)
      (advect u κ a b t s (generatorSlice u κ s f) x) (Icc a b) s := by
  obtain ⟨y, rfl⟩ : ∃ y, wrap y = x := ⟨rep x, wrap_rep x⟩
  apply hasDerivWithinAt_vec
  intro i
  have hG : ContDiff ℝ ∞ (fun z => f (wrap z) i) := smooth_wrap (hf i)
  have hd := transport_initial hv hκ ht hs (hG.of_le (by simp)) y
  rw [advect_wrap hv hp hq hs ht, funext (generatorSlice_lift (f := f) hp hq hs i
    (fun _ => rfl) (hG.differentiable (by simp)))]
  exact hd.congr_of_mem (fun _ hr => advect_wrap hv hp hq hr ht f i y) hs

private theorem advect_final (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hκ : SpatiallySmooth κ (Icc a b)) (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hf : SmoothSlice f) (x : Torus) :
    HasDerivWithinAt (fun r => advect u κ a b r s f x)
      (-(generatorSlice u κ t (advect u κ a b t s f) x)) (Icc a b) t := by
  obtain ⟨y, rfl⟩ : ∃ y, wrap y = x := ⟨rep x, wrap_rep x⟩
  apply hasDerivWithinAt_vec
  intro i
  have hG : ContDiff ℝ ∞ (fun z => f (wrap z) i) := smooth_wrap (hf i)
  have hsmooth := (smooth_transport hv hu hκ hs hG).slice ht
  rw [PiLp.neg_apply, generatorSlice_lift hp hq ht i
    (advect_wrap hv.isLipschitzFieldOn hp hq hs ht f i)
    (hsmooth.differentiable (by simp))]
  exact (transport_final hv hu hκ ht hs hG y).congr_of_mem
    (fun _ hr => advect_wrap hv.isLipschitzFieldOn hp hq hs hr f i y) ht

/-- Adopts the manuscript's commutator order [Δ, B]; at physical period L, an overall factor of L⁻² applies. -/
@[expose] def diffusionCommutator (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ)
    (t : ℝ) (f : Slice) : Slice :=
  laplacianSlice (generatorSlice u κ t f) - generatorSlice u κ t (laplacianSlice f)

theorem diffusionCommutator_lift (hu : ContDiff ℝ ∞ (u t))
    (hκ : ContDiff ℝ ∞ (κ t)) (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) (i : Axis) {G : Vec → ℝ} (h : ∀ x, f (wrap x) i = G x)
    (hG : ContDiff ℝ ∞ G) (x : Vec) :
    diffusionCommutator u κ t f (wrap x) i =
      laplace (generator u κ t G) x - generator u κ t (laplace G) x := by
  rw [diffusionCommutator, Pi.sub_apply, PiLp.sub_apply,
    laplacianSlice_lift i (generatorSlice_lift hp hq ht i h (hG.differentiable (by simp)))
      (smooth_generator hu hκ hG),
    generatorSlice_lift hp hq ht i (laplacianSlice_lift i h hG)
      ((smooth_laplace hG).differentiable (by simp))]

theorem smooth_diffusionCommutator (hu : SpatiallySmooth u (Icc a b))
    (hκ : SpatiallySmooth κ (Icc a b)) (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) (hf : SmoothSlice f) : SmoothSlice (diffusionCommutator u κ t f) := by
  intro i
  have hG : ContDiff ℝ ∞ (fun z => f (wrap z) i) := smooth_wrap (hf i)
  have h := diffusionCommutator_lift (f := f) (hu.slice ht) (hκ.slice ht) hp hq ht i
    (fun _ => rfl) hG
  exact contDiff_of_lift (f := fun z => diffusionCommutator u κ t f z i) h
    ((smooth_laplace (smooth_generator (hu.slice ht) (hκ.slice ht) hG)).sub
      (smooth_generator (hu.slice ht) (hκ.slice ht) (smooth_laplace hG)))

theorem partialsSlice_lift (i : Axis) {G : Vec → ℝ} (h : ∀ x, f (wrap x) i = G x)
    (hG : ContDiff ℝ ∞ G) (l : List Axis) (x : Vec) :
    partialsSlice l f (wrap x) i = jet 1 l G x := by
  rw [partialsSlice_apply, jet_wrap (g := fun z => f z i) h hG, one_pow, one_mul]

/-- Gives [Δ, U] = −∫ U[Δ, B]U on the unit torus for arbitrary ordered partial derivatives, retaining both characteristic evolutions inside the integral. -/
theorem advect_laplacian_commutator (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hf : SmoothSlice f)
    (l : List Axis) (x : Torus) (i : Axis) :
    partialsSlice l (laplacianSlice (advect u κ a b t s f)) x i -
        partialsSlice l (advect u κ a b t s (laplacianSlice f)) x i =
      -(∫ r in s..t, partialsSlice l (advect u κ a b t r
        (diffusionCommutator u κ r (advect u κ a b r s f))) x i) := by
  obtain ⟨y, rfl⟩ : ∃ y, wrap y = x := ⟨rep x, wrap_rep x⟩
  let g := fun z => f (wrap z) i
  have hg : ContDiff ℝ ∞ g := smooth_wrap (hf i)
  have hX (r : ℝ) (hr : r ∈ Icc a b) :
      ∀ z, advect u κ a b r s f (wrap z) i = transport u κ a b r s g z :=
    advect_wrap hv.isLipschitzFieldOn hp hq hs hr f i
  have hY := smooth_transport hv hu hκ hs hg
  have hA (z : Vec) : advect u κ a b t s (laplacianSlice f) (wrap z) i =
      transport u κ a b t s (laplace g) z := by
    rw [advect_wrap hv.isLipschitzFieldOn hp hq hs ht,
      funext (laplacianSlice_lift (f := f) i (fun _ => rfl) hg)]
  rw [partialsSlice_lift i (laplacianSlice_lift i (hX t ht) (hY.slice ht))
      (smooth_laplace (hY.slice ht)),
    partialsSlice_lift i hA ((smooth_transport hv hu hκ hs (smooth_laplace hg)).slice ht),
    transport_laplace_commutator hv hu hκ ht hs hg, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun r hr => ?_
  have hr' := uIcc_subset_Icc hs ht hr
  let D := generator u κ r (laplace (transport u κ a b r s g)) -
    laplace (generator u κ r (transport u κ a b r s g))
  have hY' := hY.slice hr'
  have hD : ContDiff ℝ ∞ D :=
    (smooth_generator (hu.slice hr') (hκ.slice hr') (smooth_laplace hY')).sub
      (smooth_laplace (smooth_generator (hu.slice hr') (hκ.slice hr') hY'))
  have hT := (smooth_transport hv hu hκ hr' hD).slice ht
  have hF (z : Vec) :
      advect u κ a b t r (diffusionCommutator u κ r (advect u κ a b r s f)) (wrap z) i =
        (-1 : ℝ) * transport u κ a b t r D z := by
    rw [advect_wrap hv.isLipschitzFieldOn hp hq hr' ht,
      funext (diffusionCommutator_lift (hu.slice hr') (hκ.slice hr') hp hq hr' i
        (hX r hr') hY')]
    simp only [transport, D, Pi.sub_apply, neg_one_mul, ← mul_neg, neg_sub]
  rw [partialsSlice_lift i hF (contDiff_const.mul hT), jet_const_mul hT]
  simp only [neg_one_mul, neg_neg, D]

/-- After ordered spatial differentiation, time difference quotients converge uniformly across the entire unit torus. -/
@[expose] def UniformSliceDerivativeOn (F G : Velocity) (I : Set ℝ) : Prop :=
  ∀ (i : Axis) (l : List Axis) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ r ∈ I, ∀ t ∈ I, |r - t| < δ → ∀ x : Torus,
      |partialsSlice l (F r) x i - partialsSlice l (F t) x i -
        (r - t) * partialsSlice l (G t) x i| ≤ ε * |r - t|

private theorem uniform_partials_lift {F G : Velocity} {Y Z : ℝ → Vec → ℝ} {I : Set ℝ}
    (i : Axis) (hF : ∀ r ∈ I, ∀ x, F r (wrap x) i = Y r x)
    (hG : ∀ r ∈ I, ∀ x, G r (wrap x) i = Z r x)
    (hY : SpatiallySmooth Y I) (hZ : SpatiallySmooth Z I) (hd : UniformTimeDerivativeOn Y Z I)
    (l : List Axis) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ I, ∀ t ∈ I, |r - t| < δ → ∀ x : Torus,
      |partialsSlice l (F r) x i - partialsSlice l (F t) x i -
        (r - t) * partialsSlice l (G t) x i| ≤ ε * |r - t| := by
  obtain ⟨δ, hδ, h⟩ := hd 1 l _ (isCompact_closedBall 0 1) ε hε
  refine ⟨δ, hδ, fun r hr t ht hrt x => ?_⟩
  have hrep : rep x ∈ Metric.closedBall 0 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using cube_norm_le (rep_mem x)
  have hh := h r hr t ht hrt (rep x) hrep
  rwa [← partialsSlice_lift i (hF r hr) (hY.slice hr),
    ← partialsSlice_lift i (hF t ht) (hY.slice ht),
    ← partialsSlice_lift i (hG t ht) (hZ.slice ht), wrap_rep] at hh

private theorem advect_initial_uniform (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) {F G : Velocity}
    (hF : ∀ i, SpatiallySmooth (fun r y => F r (wrap y) i) (Icc a b))
    (hG : ∀ i, SpatiallySmooth (fun r y => G r (wrap y) i) (Icc a b))
    (heq : ∀ x, ∀ i, ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => F z x i) (G r x i) (Icc a b) r) :
    UniformSliceDerivativeOn (fun s => advect u κ a b t s (F s))
      (fun s => advect u κ a b t s (generatorSlice u κ s (F s) + G s)) (Icc a b) := by
  intro i
  let Y := fun r y => F r (wrap y) i
  let Z := fun r y => G r (wrap y) i
  have hB : SpatiallySmooth (fun r => generator u κ r (Y r) + Z r) (Icc a b) :=
    fun n => (hu.generator hκ (hF i) n).add (hG i n)
  have he (r : ℝ) (hr : r ∈ Icc a b) (y : Vec) :
      advect u κ a b t r (generatorSlice u κ r (F r) + G r) (wrap y) i =
        transport u κ a b t r (generator u κ r (Y r) + Z r) y := by
    rw [advect_wrap hv.isLipschitzFieldOn hp hq hr ht]
    congr 2
    funext z
    rw [Pi.add_apply, PiLp.add_apply, generatorSlice_lift hp hq hr i
      (G := Y r) (fun _ => rfl) (((hF i).slice hr).differentiable (by simp))]
    rfl
  exact uniform_partials_lift i (fun r hr => advect_wrap hv.isLipschitzFieldOn hp hq hr ht (F r) i)
    he (smooth_transport_initial hv hu hκ ht (hF i)) (smooth_transport_initial hv hu hκ ht hB)
    (transport_initial_uniform hv hu hκ ht (hF i) (hG i) (fun z => heq (wrap z) i))

private theorem advect_final_uniform (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (hs : s ∈ Icc a b) (hf : SmoothSlice f) :
    UniformSliceDerivativeOn (fun t => advect u κ a b t s f)
      (fun t => -(generatorSlice u κ t (advect u κ a b t s f))) (Icc a b) := by
  intro i
  have hg : ContDiff ℝ ∞ (fun y => f (wrap y) i) := smooth_wrap (hf i)
  have hY := smooth_transport hv hu hκ hs hg
  have he (r : ℝ) (hr : r ∈ Icc a b) :=
    advect_wrap hv.isLipschitzFieldOn hp hq hs hr f i
  refine uniform_partials_lift i he ?_ hY ?_ (transport_final_uniform hv hu hκ hs hg)
  · intro r hr y
    rw [Pi.neg_apply, PiLp.neg_apply, generatorSlice_lift hp hq hr i (he r hr)
      ((hY.slice hr).differentiable (by simp))]
    rfl
  · intro n
    refine ((hu.generator hκ hY).scaled (-1) n).congr fun _ _ => ?_
    funext y
    simp

end CriticalNS.Damped

end Shard_TransportTorus

section Shard_DampedPrefix

/-!
# Prefix Sums Using Two Evolution Times

The intermediate time σ determines which atoms enter the sum and sets the
transport terminal time, while the final time t remains inside the weights and
heat-evolution inputs. Signs and finite summation precede any norm estimates.
-/

namespace CriticalNS.Damped

open Chart CriticalNS.Fourier CriticalNS.Scheme Set PDE.Analysis.ODE

variable {ι δ : Type}

@[expose] def prefixSolution (L r₀ : ℝ) (v : Velocity) (a b : ℝ) (I : Finset ι)
    (s : ι → ℝ) (ω : ι → ℝ → ℝ) (Y : ι → ℝ → Slice) (σ t : ℝ) : Slice :=
  -(∑ j ∈ I.filter (fun j => s j ≤ σ),
    ω j t • solution L (retained L r₀) (wavelength L) v a b σ (s j) (Y j t))

section Linear

variable (L : ℝ) (J : Finset ι) (ρ : ι → ℝ) (v : Velocity) (a b t s : ℝ)

@[expose] def solutionLinear : Slice →ₗ[ℝ] Slice where
  toFun := solution L J ρ v a b t s
  map_add' f g := by
    funext x
    unfold solution evolve
    simp only [advect_apply, Pi.add_apply, smul_add]
  map_smul' z f := by
    funext x
    unfold solution evolve
    simp only [advect_apply, Pi.smul_apply, RingHom.id_apply, smul_comm z]

theorem solution_add (f g : Slice) :
    solution L J ρ v a b t s (f + g) =
      solution L J ρ v a b t s f + solution L J ρ v a b t s g :=
  (solutionLinear L J ρ v a b t s).map_add f g

theorem solution_smul (z : ℝ) (f : Slice) :
    solution L J ρ v a b t s (z • f) = z • solution L J ρ v a b t s f :=
  (solutionLinear L J ρ v a b t s).map_smul z f

theorem solution_sum (I : Finset δ) (g : δ → Slice) :
    solution L J ρ v a b t s (∑ j ∈ I, g j) = ∑ j ∈ I, solution L J ρ v a b t s (g j) :=
  map_sum (solutionLinear L J ρ v a b t s) g I

theorem solution_neg (f : Slice) :
    solution L J ρ v a b t s (-f) = -solution L J ρ v a b t s f :=
  map_neg (solutionLinear L J ρ v a b t s) f

end Linear

variable {L r₀ a b σ t s : ℝ} {J : Finset ι} {ρ : ι → ℝ} {v : Velocity}

/-! Both time directions allow endpoints; the evolution law itself does not require divergence-freeness. -/
private theorem solution_comp (hL : 0 < L) (hρ : ∀ i ∈ J, 0 < ρ i)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hσ : σ ∈ Icc a b) (hs : s ∈ Icc a b) (f : Slice) :
    solution L J ρ v a b t σ (solution L J ρ v a b σ s f) = solution L J ρ v a b t s f := by
  have hu : SpatiallySmooth (coarseDrift L J ρ v) (Icc a b) :=
    smooth_family_sum (F := fun i => drift L (velocityBand L (ρ i) v))
      (fun i hi => smooth_drift L
        (smooth_multiplier_of_continuous (finite_bandSymbol (div_pos (hρ i hi) hL)) hv))
  have hpu : PeriodicOn (coarseDrift L J ρ v) (Icc a b) := by
    rw [coarseDrift, bandDrift_eq]
    exact periodic_drift _ _ _
  have hm : SpatiallySmooth (totalEnvelope positiveKernel L J ρ v) (Icc a b) :=
    smooth_family_sum (F := fun i t => physicalEnvelope positiveKernel L (ρ i) v t ∘ wrap)
      (fun i hi => actual_kernel.band_smooth hL (hρ i hi) hv)
  have hpm : PeriodicOn (totalEnvelope positiveKernel L J ρ v) (Icc a b) :=
    periodic_bandEnvelope _ _ _
  obtain ⟨K, hK⟩ := exists_C1_periodic hu hpu
  exact advect_comp (κ := fun r x => fixedDamping * totalEnvelope positiveKernel L J ρ v r x)
    hK.isLipschitzFieldOn (hm.scaled fixedDamping 0).continuousOn hpu
    (hpm.scaled fixedDamping) ht hσ hs f

/-- Transports the same block first to the common time s and then to σ, keeping the heat terminal time t in Y unchanged. -/
theorem block_transfer (hL : 0 < L) (hρ : ∀ i ∈ J, 0 < ρ i)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hσ : σ ∈ Icc a b) (hs : s ∈ Icc a b) (I : Finset δ)
    {r : δ → ℝ} (hr : ∀ i ∈ I, r i ∈ Icc a b)
    (ω : δ → ℝ → ℝ) (Y : δ → ℝ → Slice) (t : ℝ) :
    (∑ i ∈ I, ω i t • solution L J ρ v a b σ (r i) (Y i t)) =
      solution L J ρ v a b σ s
        (∑ i ∈ I, ω i t • solution L J ρ v a b s (r i) (Y i t)) := by
  rw [solution_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [solution_smul, solution_comp hL hρ hv hσ hs (hr i hi)]

end CriticalNS.Damped

end Shard_DampedPrefix

section Shard_JetCommutator

/-! Section 3: controls [Δ, B] via the same ordered-derivative commutation remainder, retaining constants at every order. -/

namespace CriticalNS.Damped

open Set Chart Fourier Hill ContinuousLinearMap
open scoped ContDiff NNReal

variable {u : ℝ → Vec → Vec} {κ : ℝ → Vec → ℝ} {t : ℝ} {f : Vec → ℝ}

private theorem step_generator (hu : ContDiff ℝ ∞ (u t)) (hκ : ContDiff ℝ ∞ (κ t))
    (hf : ContDiff ℝ ∞ f) (w : ℝ) (i : Axis) :
    step w i (generator u κ t f) =
      generator u κ t (step w i f) + step w i (κ t) * f +
        ∑ j : Axis, step 1 i (fun y => u t y j) * step w j f := by
  funext x
  let A := fun y => fderiv ℝ f y (u t y)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (show ContDiff ℝ ∞ (fderiv ℝ f) from hf.fderiv_right (by simp)).differentiable (by simp) x
  have hu' := hu.differentiable (by simp) x
  have hA : ContDiff ℝ ∞ A := (hf.fderiv_right (by simp)).clm_apply hu
  have hM := (hκ.mul hf)
  have hsym := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have ha : step w i A x =
      fderiv ℝ (step w i f) x (u t x) +
        ∑ j : Axis, step 1 i (fun y => u t y j) x * step w j f x := by
    rw [← coordinate_contraction hu'.hasFDerivAt f w i]
    unfold step A
    have hconst : DifferentiableAt ℝ (fun _ : Vec => axis i) x := differentiableAt_const _
    rw [fderiv_clm_apply hD hu', fderiv_const_mul (hD.clm_apply hconst),
      fderiv_clm_apply hD hconst]
    simp only [add_apply, comp_apply, flip_apply, fderiv_const_apply, zero_apply, map_zero,
      zero_add, smul_apply, smul_eq_mul, hsym.eq (axis i) (u t x)]
    ring
  have hgen : generator u κ t f = A + (κ t * f) := rfl
  rw [hgen, show step w i (A + (κ t * f)) = step w i A + step w i (κ t * f) from
      jet_add (f := A) (g := κ t * f) hA hM w [i],
    step_mul hκ hf]
  simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, ha, generator]
  ring

/-! The remainder equals the exact commutator of B with weighted spatial derivatives, without assuming f solves a transport equation. -/
private theorem remainder_eq_commutator (hu : ContDiff ℝ ∞ (u t)) (hκ : ContDiff ℝ ∞ (κ t))
    (hf : ContDiff ℝ ∞ f) (w : ℝ) (l : List Axis) :
    remainder w (u t) (κ t) f l =
      generator u κ t (jet w l f) - jet w l (generator u κ t f) := by
  induction l with
  | nil => simp [remainder]
  | cons i l ih =>
    have h₁ := smooth_generator hu hκ (smooth_jet hf w l)
    have h₂ := smooth_jet (smooth_generator hu hκ hf) w l
    have hs : step w i (generator u κ t (jet w l f) - jet w l (generator u κ t f)) =
        step w i (generator u κ t (jet w l f)) - step w i (jet w l (generator u κ t f)) :=
      jet_sub h₁ h₂ w [i]
    rw [remainder, ih, hs, step_generator hu hκ (smooth_jet hf w l)]
    simp only [jet_cons]
    abel

private theorem generator_const_mul (hf : ContDiff ℝ ∞ f) (u : ℝ → Vec → Vec)
    (κ : ℝ → Vec → ℝ) (t c : ℝ) :
    generator u κ t (fun y => c * f y) = fun x => c * generator u κ t f x := by
  funext x
  rw [generator, generator, fderiv_const_mul (hf.differentiable (by simp) x),
    smul_apply, smul_eq_mul]
  ring

private theorem generator_sum {ι : Type*} {p : Finset ι} {F : ι → Vec → ℝ}
    (hF : ∀ j ∈ p, ContDiff ℝ ∞ (F j)) (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (t : ℝ) :
    generator u κ t (∑ j ∈ p, F j) = ∑ j ∈ p, generator u κ t (F j) := by
  funext x
  simp only [generator, fderiv_sum (fun j hj => (hF j hj).differentiable (by simp) x),
    sum_apply, Finset.sum_apply, Finset.mul_sum, Finset.sum_add_distrib]

/-- The sum of the three second-order remainders equals −w²[Δ, B] exactly. -/
private theorem sum_second_remainder (hu : ContDiff ℝ ∞ (u t)) (hκ : ContDiff ℝ ∞ (κ t))
    (hf : ContDiff ℝ ∞ f) (w : ℝ) :
    (∑ i : Axis, remainder w (u t) (κ t) f [i, i]) =
      fun x => -(w ^ 2) * ((laplace (generator u κ t f) - generator u κ t (laplace f)) x) := by
  have hs (g : Vec → ℝ) (hg : ContDiff ℝ ∞ g) (i : Axis) :
      jet w [i, i] g = fun x => w ^ 2 * jet 1 [i, i] g x := by
    simpa only [mul_one, List.length_cons, List.length_nil] using jet_scale hg w 1 [i, i]
  funext x
  simp only [laplace, generator_sum (F := fun i : Axis => jet 1 [i, i] f)
    (fun i _ => smooth_jet hf 1 [i, i]), Finset.sum_apply, Pi.sub_apply,
    remainder_eq_commutator hu hκ hf, hs f hf, hs _ (smooth_generator hu hκ hf),
    generator_const_mul (smooth_jet hf _ _), mul_sub, Finset.mul_sum,
    Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib, neg_sub_neg]

/-- Retains the input order 2 + |m| and exact order-by-order coefficients; the weight may be any real number. -/
private theorem jet_diffusion_le {w B : ℝ} {S V : ℕ → ℝ} {x : Vec}
    (hu : ContDiff ℝ ∞ (u t)) (hκ : ContDiff ℝ ∞ (κ t)) (hf : ContDiff ℝ ∞ f) (m : List Axis)
    (hs : ∀ i (p : List Axis), p.length < 2 + m.length →
      |jet w p (step w i (κ t)) x| ≤ S p.length)
    (hv : ∀ i j (p : List Axis), p.length < 2 + m.length →
      |jet w p (step 1 i (fun y => u t y j)) x| ≤ V p.length)
    (hB : ∀ p : List Axis, p.length ≤ 2 + m.length → |jet w p f x| ≤ B) :
    w ^ 2 * |jet w m (laplace (generator u κ t f) - generator u κ t (laplace f)) x| ≤
      3 * loss S V 2 m.length * B := by
  let R (i : Axis) := remainder w (u t) (κ t) f [i, i]
  have hR (i : Axis) (_ : i ∈ Finset.univ) : ContDiff ℝ ∞ (R i) :=
    smooth_remainder hu hκ hf w [i, i]
  have he := congrArg (fun g => jet w m g x) (sum_second_remainder hu hκ hf w)
  have hD : ContDiff ℝ ∞ (laplace (generator u κ t f) - generator u κ t (laplace f)) :=
    (smooth_laplace (smooth_generator hu hκ hf)).sub (smooth_generator hu hκ (smooth_laplace hf))
  change jet w m (∑ i, R i) x = jet w m (fun z => -(w ^ 2) * _) x at he
  rw [jet_sum hR, Finset.sum_apply, jet_const_mul hD] at he
  have hb (i : Axis) (_ : i ∈ Finset.univ) : |jet w m (R i) x| ≤ loss S V 2 m.length * B :=
    jet_remainder_le hu hκ hf [i, i] m hs hv hB
  have h := (Finset.abs_sum_le_sum_abs (fun i => jet w m (R i) x) Finset.univ).trans
    (Finset.sum_le_sum hb)
  rw [he] at h
  simpa only [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg w), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, Nat.cast_ofNat, mul_assoc] using h

/-- Sums the commutation remainders of the second coordinate derivatives before applying m weighted spatial derivatives. -/
@[expose] def diffusionLoss (c : ℝ) (S V : ℕ → ℝ) (m : ℕ) : ℝ :=
  3 * loss (fun j => c * S j) V 2 m

private theorem diffusionLoss_zero (c : ℝ) (S V : ℕ → ℝ) :
    diffusionLoss c S V 0 =
      3 * (c * (S 1 + 2 * S 0) + 3 * (V 1 + 2 * V 0)) := by
  simp only [diffusionLoss, loss, binomial]
  ring

private theorem diffusionLoss_one (c : ℝ) (S V : ℕ → ℝ) :
    diffusionLoss c S V 1 =
      3 * (c * (S 2 + 3 * S 1 + 2 * S 0) + 3 * (V 2 + 3 * V 1 + 2 * V 0)) := by
  simp only [diffusionLoss, loss, binomial]
  ring

private theorem diffusionLoss_nonneg {c : ℝ} {S V : ℕ → ℝ} (hc : 0 ≤ c)
    (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j) (n : ℕ) : 0 ≤ diffusionLoss c S V n := by
  have h := loss_mono (S := fun j => c * S j) (fun j => mul_nonneg hc (hS j)) hV n
    (show 0 ≤ (2 : ℕ) by decide)
  exact mul_nonneg (by norm_num) (by simpa only [loss] using h)

variable {d c B : ℝ} {S V : ℕ → ℝ} {M : ℝ → Vec → ℝ} {x : Vec} {k : ℕ}

/-- Pointwise estimate for the two-time error in Section 3: for |m| = 0 or 1,
inputs are needed only up to order 2 or 3. The weight d may incorporate the
period factor converting physical coordinates to the unit torus. -/
private theorem MajorizedAt.jet_diffusion (h : MajorizedAt d k S V (u t) (M t) x)
    (hu : ContDiff ℝ ∞ (u t)) (hM : ContDiff ℝ ∞ (M t)) (hf : ContDiff ℝ ∞ f) (hc : 0 ≤ c)
    (m : List Axis) (hm : 2 + m.length ≤ k)
    (hB : ∀ p : List Axis, p.length ≤ 2 + m.length → |jet d p f x| ≤ B) :
    d ^ 2 * |jet d m (laplace (generator u (fun r y => c * M r y) t f) -
      generator u (fun r y => c * M r y) t (laplace f)) x| ≤
      diffusionLoss c S V m.length * M t x * B := by
  have hκ : ContDiff ℝ ∞ (fun y => c * M t y) := contDiff_const.mul hM
  rw [diffusionLoss, mul_assoc (3 : ℝ) _ (M t x), ← loss_scale]
  refine jet_diffusion_le hu hκ hf m ?_ (fun i j p hp => h.drift i j p (hp.trans_le hm)) hB
  intro i p hp
  have hs : step d i (fun y => c * M t y) = fun y => c * step d i (M t) y := by
    funext z
    rw [step, step, fderiv_const_mul (hM.differentiable (by simp) z), smul_apply, smul_eq_mul]
    ring
  rw [hs, jet_const_mul (smooth_step hM d i), abs_mul, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.envelope i p (hp.trans_le hm)) hc

end CriticalNS.Damped

end Shard_JetCommutator

section Shard_CommutatorNorm

/-! Section 3: diffusion commutator bound for individual ordered partial derivatives, preserving physical volume and derivative scaling. -/

namespace CriticalNS.Damped

open Set MeasureTheory Chart Fourier
open scoped ContDiff ENNReal NNReal

variable {u : ℝ → Vec → Vec} {M : ℝ → Vec → ℝ} {a b t d c : ℝ}
  {f : Slice} {S V : ℕ → ℝ} {k : ℕ} {p : ℝ≥0∞}

/-- Estimating coordinatewise before applying the finite-dimensional triangle inequality avoids extra velocity-dimension factors. -/
private theorem diffusion_pointwise (hu : ContDiff ℝ ∞ (u t)) (hM : ContDiff ℝ ∞ (M t))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn M (Icc a b)) (ht : t ∈ Icc a b)
    (hf : SmoothSlice f) (hd : 0 ≤ d) (hc : 0 ≤ c) (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j)
    (x : Torus) (hmaj : MajorizedAt d k S V (u t) (M t) (rep x))
    {l : List Axis} (hl : 2 + l.length ≤ k) :
    (d ^ 2 * d ^ l.length) *
      ‖partialsSlice l (diffusionCommutator u (fun r y => c * M r y) t f) x‖ ≤
      diffusionLoss c S V l.length *
        ∑ j ∈ words (2 + l.length), d ^ j.length * ‖M t (rep x) • partialsSlice j f x‖ := by
  let κ (r : ℝ) (y : Vec) := c * M r y
  let C := diffusionLoss c S V l.length
  have hC : 0 ≤ C := diffusionLoss_nonneg hc hS hV _
  have hκ : ContDiff ℝ ∞ (κ t) := contDiff_const.mul hM
  let U (j : List Axis) := d ^ j.length • partialsSlice j f x
  let Z := diffusionCommutator u κ t f
  let z := (d ^ 2 * d ^ l.length) • partialsSlice l Z x
  let W (j : List Axis) := C • (M t (rep x) • U j)
  have h (i : Axis) : |z i| ≤ ∑ j ∈ words (2 + l.length), |W j i| := by
    let F (y : Vec) := f (wrap y) i
    have hF : ContDiff ℝ ∞ F := smooth_wrap (hf i)
    have hB (p : List Axis) (hp' : p.length ≤ 2 + l.length) :
        |jet d p F (rep x)| ≤ ∑ j ∈ words (2 + l.length), |U j i| := by
      rw [jet_wrap (g := fun y => f y i) (fun _ => rfl) hF, wrap_rep]
      refine le_trans (b := |U p i|) ?_
        (Finset.single_le_sum (fun j _ => abs_nonneg (U j i)) (mem_words.mpr hp'))
      simp only [U, PiLp.smul_apply, smul_eq_mul, partialsSlice_apply, le_refl]
    have hD : ContDiff ℝ ∞ (laplace (generator u κ t F) - generator u κ t (laplace F)) :=
      (smooth_laplace (smooth_generator hu hκ hF)).sub (smooth_generator hu hκ (smooth_laplace hF))
    have hb := hmaj.jet_diffusion hu hM hF hc l hl hB
    rw [jet_wrap (g := fun y => Z y i)
      (G := laplace (generator u (fun r y => c * M r y) t F) -
        generator u (fun r y => c * M r y) t (laplace F))
      (diffusionCommutator_lift (f := f) hu hκ hp (hq.scaled c) ht i (fun _ => rfl) hF)
      hD, wrap_rep] at hb
    change |((d ^ 2 * d ^ l.length) • partialsSlice l Z x) i| ≤ _
    rw [PiLp.smul_apply, smul_eq_mul, partialsSlice_apply, mul_assoc, abs_mul,
      abs_of_nonneg (sq_nonneg d)]
    refine hb.trans_eq ?_
    simp only [W, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hC,
      abs_of_nonneg hmaj.nonneg, mul_assoc, Finset.mul_sum, C]
  have hb := norm_le_sum_of_coords (U := W) (z := z) h
  simpa only [z, W, U, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC,
    abs_of_nonneg (pow_nonneg hd _), abs_of_nonneg (mul_nonneg (sq_nonneg d) (pow_nonneg hd _)),
    mul_assoc, mul_left_comm (|M t (rep x)|), ← Finset.mul_sum] using hb

/-- Retains the specific derivative l being estimated, requiring inputs only up to order 2 + |l|. -/
private theorem diffusion_order_bound (hu : SpatiallySmooth u (Icc a b))
    (hM : SpatiallySmooth M (Icc a b)) (hp : PeriodicOn u (Icc a b))
    (hq : PeriodicOn M (Icc a b)) (ht : t ∈ Icc a b)
    (hf : SmoothSlice f) (hd : 0 ≤ d) (hc : 0 ≤ c) (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j)
    (hmaj : ∀ x, MajorizedAt d k S V (u t) (M t) x)
    {l : List Axis} (hl : 2 + l.length ≤ k) (hp' : 1 ≤ p) :
    ENNReal.ofReal d ^ 2 * (ENNReal.ofReal d ^ l.length *
      eLpNorm (partialsSlice l (diffusionCommutator u (fun r y => c * M r y) t f)) p dx) ≤
      ENNReal.ofReal (diffusionLoss c S V l.length) *
        weightedNorm d (2 + l.length) p (fun j x => M t (rep x) • partialsSlice j f x) := by
  have hD := smooth_diffusionCommutator hu (hM.scaled c) hp (hq.scaled c) ht hf
  have hg (j : List Axis) :
      AEStronglyMeasurable (fun x => M t (rep x) • partialsSlice j f x) dx :=
    (((hM.slice ht).continuous.measurable.comp rep_preserving.measurable).aestronglyMeasurable).smul
      (smooth_partialsSlice hf j).continuous.aestronglyMeasurable
  have h := transfer_bound hp' (MeasurePreserving.id dx)
    (smooth_partialsSlice hD l).continuous.aestronglyMeasurable
    (J := words (2 + l.length)) (g := fun j x => M t (rep x) • partialsSlice j f x)
    (fun j _ => hg j) (mul_nonneg (sq_nonneg d) (pow_nonneg hd l.length))
    (diffusionLoss_nonneg hc hS hV l.length) (C := fun j => d ^ j.length)
    (fun _ _ => pow_nonneg hd _) (.of_forall fun x =>
      diffusion_pointwise (hu.slice ht) (hM.slice ht) hp hq ht hf hd hc hS hV x (hmaj _) hl)
  simpa only [ENNReal.ofReal_mul (sq_nonneg d), ENNReal.ofReal_pow hd, mul_assoc, weightedNorm]
    using h

/-- Sums over all ordered partial derivatives of length at most n, with constants independent of p and the time window. -/
theorem diffusion_weighted_bound (hu : SpatiallySmooth u (Icc a b))
    (hM : SpatiallySmooth M (Icc a b)) (hp : PeriodicOn u (Icc a b))
    (hq : PeriodicOn M (Icc a b)) (ht : t ∈ Icc a b)
    (hf : SmoothSlice f) (hd : 0 ≤ d) (hc : 0 ≤ c) (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j)
    (hmaj : ∀ x, MajorizedAt d k S V (u t) (M t) x)
    {n : ℕ} (hn : 2 + n ≤ k) (hp' : 1 ≤ p) :
    ENNReal.ofReal d ^ 2 * weightedNorm d n p
      (fun l => partialsSlice l (diffusionCommutator u (fun r y => c * M r y) t f)) ≤
      (∑ l ∈ words n, ENNReal.ofReal (diffusionLoss c S V l.length)) *
        weightedNorm d (2 + n) p (fun j x => M t (rep x) • partialsSlice j f x) := by
  rw [weightedNorm, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  have he := Nat.add_le_add_left (mem_words.mp hl) 2
  exact (diffusion_order_bound hu hM hp hq ht hf hd hc hS hV hmaj
    (l := l) (he.trans hn) hp').trans (mul_le_mul_right (weightedNorm_mono le_rfl he) _)

/-- Termwise L¹ norm in physical coordinates: functions live on the unit torus and L³ restores physical volume. -/
theorem weighted_order_physical {g : Slice} (hg : Integrable g dx)
    {L : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ d) (m : ℕ) :
    ENNReal.ofReal L ^ 3 * (ENNReal.ofReal d ^ m * eLpNorm g 1 dx) =
      ENNReal.ofReal (L ^ 3 * ∫ y, ‖d ^ m • g y‖ ∂dx) := by
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hd _), integral_const_mul,
    ENNReal.ofReal_mul (pow_nonneg hL 3), ENNReal.ofReal_mul (pow_nonneg hd _),
    ENNReal.ofReal_pow hL, ENNReal.ofReal_pow hd,
    eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
    ofReal_integral_norm_eq_lintegral_eNorm hg]

/-- Directly accepts termwise real upper bounds from physical pairings; M does not include the damping coefficient c. -/
private theorem weightedNorm_pairing {L : ℝ} {m : Torus → ℝ} (hm : Continuous m)
    (hf : SmoothSlice f) (hL : 0 ≤ L) (hd : 0 ≤ d)
    {A : List Axis → ℝ}
    (hp : ∀ l : List Axis, l.length ≤ k →
      L ^ 3 * (∫ x, ‖m x • (d ^ l.length • partialsSlice l f x)‖ ∂dx) ≤ A l) :
    ENNReal.ofReal L ^ 3 * weightedNorm d k 1 (fun l x => m x • partialsSlice l f x) ≤
      ∑ l ∈ words k, ENNReal.ofReal (A l) := by
  rw [weightedNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hg : Integrable (fun x => m x • partialsSlice l f x) dx :=
    (hm.smul (smooth_partialsSlice hf l).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [weighted_order_physical hg hL hd]
  apply ENNReal.ofReal_le_ofReal
  simpa only [smul_comm (m _) (d ^ l.length)] using hp l (mem_words.mp hl)

private theorem sum_integral_pairing {ι : Type*} {J : Finset ι} {A : ι → ℝ}
    {g : Torus → ℝ} {F : ι → Torus → ℝ} {L R C : ℝ}
    (hg : Integrable g dx) (hF : ∀ j ∈ J, Integrable (F j) dx)
    (hpt : ∀ x, R * g x ≤ C * ∑ j ∈ J, F j x)
    (hpair : ∀ j ∈ J, L * (∫ x, F j x ∂dx) ≤ A j) (hL : 0 ≤ L) (hC : 0 ≤ C) :
    R * (L * ∫ x, g x ∂dx) ≤ C * ∑ j ∈ J, A j := by
  have hi := integral_mono (hg.const_mul R) ((integrable_finsetSum _ hF).const_mul C) hpt
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ hF] at hi
  have hb := mul_le_mul_of_nonneg_left hi hL
  rw [mul_left_comm L R, mul_left_comm L C, Finset.mul_sum] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpair) hC)

/-- Physical scale d and period L: the factor (d/L)² on the left equals d²
times the physical Laplacian scaling L⁻², while the right-hand side retains
termwise pairing costs up to order 2 + |l| without taking extra suprema over
bands or time. -/
private theorem diffusion_order_pairing {L : ℝ} (hL : 0 < L) (hd : 0 ≤ d)
    (hu : SpatiallySmooth u (Icc a b)) (hM : SpatiallySmooth M (Icc a b))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn M (Icc a b)) (ht : t ∈ Icc a b)
    (hf : SmoothSlice f) (hc : 0 ≤ c) (hS : ∀ j, 0 ≤ S j) (hV : ∀ j, 0 ≤ V j)
    (hmaj : ∀ x, MajorizedAt (d / L) k S V (u t) (M t) x)
    {l : List Axis} (hl : 2 + l.length ≤ k) {A : List Axis → ℝ}
    (hpair : ∀ j : List Axis, j.length ≤ 2 + l.length →
      L ^ 3 * (∫ x, ‖M t (rep x) • ((d / L) ^ j.length • partialsSlice j f x)‖ ∂dx) ≤ A j) :
    (d / L) ^ 2 * (L ^ 3 * (∫ x, ‖(d / L) ^ l.length •
      partialsSlice l (diffusionCommutator u (fun r y => c * M r y) t f) x‖ ∂dx)) ≤
      diffusionLoss c S V l.length * ∑ j ∈ words (2 + l.length), A j := by
  let D := diffusionCommutator u (fun r y => c * M r y) t f
  let g (x : Torus) := ‖(d / L) ^ l.length • partialsSlice l D x‖
  let F (j : List Axis) (x : Torus) :=
    ‖M t (rep x) • ((d / L) ^ j.length • partialsSlice j f x)‖
  let C := diffusionLoss c S V l.length
  have hr := div_nonneg hd hL.le
  have hD : SmoothSlice D := smooth_diffusionCommutator hu (hM.scaled c) hp (hq.scaled c) ht hf
  have hmc : SmoothScalar (fun x => M t (rep x)) :=
    contDiff_of_lift (f := fun x => M t (rep x)) (fun z => periodic_rep (hq t ht) z) (hM.slice ht)
  have hg : Integrable g dx :=
    ((smooth_partialsSlice hD l).continuous.const_smul ((d / L) ^ l.length)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF (j : List Axis) (_ : j ∈ words (2 + l.length)) : Integrable (F j) dx :=
    (hmc.continuous.smul ((smooth_partialsSlice hf j).continuous.const_smul ((d / L)^j.length))).norm
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt (x : Torus) :
      (d / L) ^ 2 * g x ≤ C * ∑ j ∈ words (2 + l.length), F j x := by
    have h := diffusion_pointwise (hu.slice ht) (hM.slice ht) hp hq ht hf hr hc hS hV x (hmaj _) hl
    simpa only [g, C, D, F, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr _), mul_assoc,
      mul_left_comm (|M t (rep x)|)] using h
  exact sum_integral_pairing (J := words (2 + l.length)) (A := A) hg hF hpt
    (fun j hj => hpair j (mem_words.mp hj)) (pow_nonneg hL.le 3) (diffusionLoss_nonneg hc hS hV _)

end CriticalNS.Damped

end Shard_CommutatorNorm
