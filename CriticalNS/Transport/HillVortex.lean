module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Foundation.TorusFourier
public import CriticalNS.Transport.DampedJets
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hill's Spherical Vortex, Travel Derivatives, Spatial Decay, and Torus Periodization

Monograph chapter `CriticalNS.Transport.HillVortex` consolidating 10 topological layer sections.
-/

public section
noncomputable section

section Shard_Period

/-! Defines periodization via lattice sums of integrable functions, changing variables cell by cell while preserving exact integral constants. -/

namespace CriticalNS.Chart

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff RealInnerProductSpace


@[expose] def latticeEquiv : Index ≃ lattice.range := Equiv.ofInjective lattice lattice_injective

theorem fundamental : IsAddFundamentalDomain lattice.range cube volume := by
  apply IsAddFundamentalDomain.mk' cube_measurable.nullMeasurableSet
  intro x
  obtain ⟨k,hk,hu⟩ := unique_representative x
  refine ⟨latticeEquiv k, ?_, ?_⟩
  · change lattice k + x ∈ cube
    rw [add_comm]; exact hk
  · intro g hg
    obtain ⟨j,rfl⟩ := latticeEquiv.surjective g
    change lattice j + x ∈ cube at hg
    rw [add_comm] at hg
    exact congrArg latticeEquiv (hu j hg)

private theorem unfold_lintegral (f : Vec → ℝ≥0∞) :
    (∫⁻ y, f y) = ∑' k : Index, ∫⁻ x in cube, f (x + lattice k) := by
  let _ : Countable lattice.range := Countable.of_equiv _ latticeEquiv
  rw [fundamental.lintegral_eq_tsum'' f, ← latticeEquiv.tsum_eq]
  exact tsum_congr fun k => by
    change (∫⁻ x in cube, f (lattice k + x)) = _
    simp_rw [add_comm (lattice k)]

variable {F : Type*} [NormedAddCommGroup F] {f : Vec → F}

@[expose] def periodSum (f : Vec → F) (x : Vec) := ∑' k : Index, f (x + lattice k)
@[expose] def period (f : Vec → F) (x : Torus) := periodSum f (rep x)

private theorem periodSum_shift (f : Vec → F) (x : Vec) (h : Index) :
    periodSum f (x + lattice h) = periodSum f x := by
  unfold periodSum
  rw [← (Equiv.addLeft h).tsum_eq (fun k => f (x + lattice k))]
  exact tsum_congr fun k => by
    change f (x + lattice h + lattice k) = f (x + lattice (h+k))
    rw [map_add, add_assoc]

theorem period_wrap (f : Vec → F) (x : Vec) : period f (wrap x) = periodSum f x :=
  periodic_rep (periodSum_shift f) _

theorem period_lintegral_norm (hf : Integrable f) :
    (∑' k : Index, ∫⁻ x in cube, ‖f (x + lattice k)‖ₑ) ≠ ⊤ := by
  rw [← unfold_lintegral (fun x => ‖f x‖ₑ)]
  exact hf.hasFiniteIntegral.ne

theorem integrable_period [CompleteSpace F] (hf : Integrable f) : Integrable (period f) dx := by
  have hm (k : Index) :
      AEStronglyMeasurable (fun x => f (x + lattice k)) (volume.restrict cube) :=
    (hf.comp_add_right (lattice k)).restrict.aestronglyMeasurable
  refine integrable_rep.mpr ⟨?_, ?_⟩
  · exact AEStronglyMeasurable.tsum hm
  · rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono (g := fun x => ∑' k : Index, ‖f (x + lattice k)‖ₑ)
      (fun x => eNorm_tsum_le_tsum_eNorm)) ?_
    rw [lintegral_tsum (fun k => (hm k).eNorm)]
    exact lt_top_iff_ne_top.mpr (period_lintegral_norm hf)

variable [NormedSpace ℝ F]

private theorem unfold_integral (hf : Integrable f) :
    (∫ y, f y) = ∑' k : Index, ∫ x in cube, f (x + lattice k) := by
  let _ : Countable lattice.range := Countable.of_equiv _ latticeEquiv
  rw [fundamental.integral_eq_tsum'' f hf, ← latticeEquiv.tsum_eq]
  exact tsum_congr fun k => by
    change (∫ x in cube, f (lattice k + x)) = _
    simp_rw [add_comm (lattice k)]

theorem integral_period (hf : Integrable f) : (∫ x, period f x ∂dx) = ∫ y, f y := by
  unfold period
  rw [integral_rep, unfold_integral hf]
  exact integral_tsum (fun k => (hf.comp_add_right (lattice k)).restrict.aestronglyMeasurable)
    (period_lintegral_norm hf)

@[expose] def scaled (a : ℝ) (f : Vec → F) (x : Vec) := f (a⁻¹ • x)

theorem integral_scaled {a : ℝ} (ha : 0 < a) (f : Vec → F) :
    (∫ x, scaled a f x) = a^3 • ∫ y, f y := by
  simpa [Vec, Axis, scaled] using Measure.integral_comp_inv_smul_of_nonneg volume f ha.le

theorem integral_period_scaled {a : ℝ} (ha : 0 < a) (hf : Integrable f) :
    (∫ x, period (scaled a f) x ∂dx) = a^3 • ∫ y, f y :=
  (integral_period (hf.comp_smul (inv_ne_zero ha.ne'))).trans (integral_scaled ha f)


end CriticalNS.Chart

end Shard_Period

section Shard_HillDerivative

/-! Directional derivatives of the Hill vortex; the coefficients dk and db yield the directional derivative upon multiplication by ⟪x, h⟫. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

@[expose] def dk (x : Vec) : ℝ := if ‖x‖ ≤ 1 then -(15 / 2) else 0
@[expose] def db (x : Vec) : ℝ := if ‖x‖ ≤ 1 then 0 else -(15 / (2 * R x ^ 7))

@[expose] def dV (ξ x h : Vec) : Vec :=
  ((dk x + b x) * ⟪x, h⟫) • ξ +
  ((b x * z ξ x) • h + (db x * ⟪x, h⟫ * z ξ x + b x * ⟪h, ξ⟫) • x)

@[expose] def dq (ξ x h : Vec) : ℝ :=
  ⟪V ξ x, dV ξ x h⟫ - dk x * ⟪x, h⟫ +
  3 / 2 * (dk x * ⟪x, h⟫) * s ξ x +
  3 / 2 * k x * (2 * ⟪x, h⟫ - 2 * z ξ x * ⟪h, ξ⟫)

@[expose] def dflux (ξ : Vec) (i j : Axis) (x h : Vec) : ℝ :=
  dV ξ x h i * V ξ x j + V ξ x i * dV ξ x h j -
    dk x * ⟪x, h⟫ * ξ i * ξ j - dq ξ x h * axis i j

variable {u : ℝ → Vec} {h : Vec} {t : ℝ}

theorem deriv_coord (hu : HasDerivAt u h t) (i : Axis) :
    HasDerivAt (fun r => u r i) (h i) t :=
  (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ hu

private theorem deriv_z (hu : HasDerivAt u h t) (ξ : Vec) :
    HasDerivAt (fun r => z ξ (u r)) ⟪h, ξ⟫ t := by
  simpa only [inner_zero_right, zero_add, z] using
    hu.inner ℝ (hasDerivAt_const t ξ)

private theorem deriv_s (hu : HasDerivAt u h t) (ξ : Vec) :
    HasDerivAt (fun r => s ξ (u r)) (2 * ⟪u t, h⟫ - 2 * z ξ (u t) * ⟪h, ξ⟫) t := by
  simpa [s] using! hu.norm_sq.sub ((deriv_z hu ξ).pow 2)

private theorem deriv_radius (hu : HasDerivAt u h t) (hx : 0 < ‖u t‖) :
    HasDerivAt (fun r => ‖u r‖) (⟪u t, h⟫ / ‖u t‖) t := by
  have ht := hu.norm_sq.sqrt (pow_ne_zero 2 hx.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at ht
  convert ht using 1
  field_simp

private theorem deriv_k (hu : HasDerivAt u h t) (hx : ‖u t‖ ≠ 1) :
    HasDerivAt (fun r => k (u r)) (dk (u t) * ⟪u t, h⟫) t := by
  rcases hx.lt_or_gt with h₁ | h₁
  · rw [dk, ite_eq_left h₁.le]
    have hd := (hu.norm_sq.const_sub 1).const_mul (15 / 4 : ℝ)
    convert hd.congr_of_eventuallyEq (f₁ := fun r => k (u r)) ?_ using 1
    · ring
    filter_upwards [hu.continuousAt.norm.eventually (gt_mem_nhds h₁)] with r hr
    exact congrArg ((15 / 4 : ℝ) * ·) (cut_inside (le_of_lt hr))
  · rw [dk, ite_eq_right h₁.not_ge, zero_mul]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hu.continuousAt.norm.eventually (lt_mem_nhds h₁)] with r hr
    rw [k, cut_outside (le_of_lt hr), mul_zero]

private theorem deriv_a (hu : HasDerivAt u h t) (hx : ‖u t‖ ≠ 1) :
    HasDerivAt (fun r => a (u r)) ((dk (u t) + b (u t)) * ⟪u t, h⟫) t := by
  rcases hx.lt_or_gt with h₁ | h₁
  · rw [dk, ite_eq_left h₁.le, b_inside h₁.le]
    have hd := (hu.norm_sq.const_mul 3).const_sub (5 / 2 : ℝ)
    convert hd.congr_of_eventuallyEq (f₁ := fun r => a (u r)) ?_ using 1
    · ring
    filter_upwards [hu.continuousAt.norm.eventually (gt_mem_nhds h₁)] with r hr
    exact a_inside (le_of_lt hr)
  · have hp := zero_lt_one.trans h₁
    rw [dk, ite_eq_right h₁.not_ge, zero_add, b, R_outside h₁.le]
    have hd := ((hasDerivAt_const t (1 : ℝ)).div
      (((deriv_radius hu hp).pow 3).const_mul 2) (by simp only [Pi.pow_apply]; positivity)).neg
    convert hd.congr_of_eventuallyEq (f₁ := fun r => a (u r)) ?_ using 1
    · norm_num
      field_simp
    filter_upwards [hu.continuousAt.norm.eventually (lt_mem_nhds h₁)] with r hr
    rw [a, cut_outside (le_of_lt hr), R_outside (le_of_lt hr), mul_zero, zero_sub]
    rfl

private theorem deriv_b (hu : HasDerivAt u h t) (hx : ‖u t‖ ≠ 1) :
    HasDerivAt (fun r => b (u r)) (db (u t) * ⟪u t, h⟫) t := by
  rcases hx.lt_or_gt with h₁ | h₁
  · rw [db, ite_eq_left h₁.le, zero_mul]
    refine (hasDerivAt_const t (3 / 2 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hu.continuousAt.norm.eventually (gt_mem_nhds h₁)] with r hr
    exact b_inside (le_of_lt hr)
  · have hp := zero_lt_one.trans h₁
    rw [db, ite_eq_right h₁.not_ge, R_outside h₁.le]
    have hd := (hasDerivAt_const t (3 : ℝ)).div
      (((deriv_radius hu hp).pow 5).const_mul 2) (by simp only [Pi.pow_apply]; positivity)
    convert hd.congr_of_eventuallyEq (f₁ := fun r => b (u r)) ?_ using 1
    · norm_num
      field_simp
      ring
    filter_upwards [hu.continuousAt.norm.eventually (lt_mem_nhds h₁)] with r hr
    rw [b, R_outside (le_of_lt hr)]
    rfl

theorem deriv_V (hu : HasDerivAt u h t) (hx : ‖u t‖ ≠ 1) (ξ : Vec) :
    HasDerivAt (fun r => V ξ (u r)) (dV ξ (u t) h) t :=
  ((deriv_a hu hx).smul_const ξ).add (((deriv_b hu hx).mul (deriv_z hu ξ)).smul hu)

private theorem deriv_input (hu : HasDerivAt u h t) (hx : ‖u t‖ ≠ 1) (ξ : Vec) :
    HasDerivAt (fun r => input ξ (u r)) ((dk (u t) * ⟪u t, h⟫) • ξ) t :=
  (deriv_k hu hx).smul_const ξ

private theorem deriv_pot (hu : HasDerivAt u h t) (hx : ‖u t‖ ≠ 1) (ξ : Vec) :
    HasDerivAt (fun r => pot ξ (u r)) ⟪input ξ (u t) - V ξ (u t), h⟫ t := by
  convert ((deriv_k hu hx).sub (deriv_a hu hx)).mul (deriv_z hu ξ) using 1
  · rfl
  simp only [Pi.sub_apply, input, V, inner_sub_left, inner_add_left,
    real_inner_smul_left, real_inner_comm ξ h]
  ring

private theorem deriv_q (hu : HasDerivAt u h t) (hx : ‖u t‖ ≠ 1) (ξ : Vec) :
    HasDerivAt (fun r => q ξ (u r)) (dq ξ (u t) h) t := by
  have hk := deriv_k hu hx
  convert (((deriv_V hu hx ξ).norm_sq.div_const 2).sub hk).add
    ((hk.const_mul (3 / 2 : ℝ)).mul (deriv_s hu ξ)) using 1
  · rfl
  unfold dq
  ring

private theorem deriv_flux (hu : HasDerivAt u h t) (hx : ‖u t‖ ≠ 1) (ξ : Vec) (i j : Axis) :
    HasDerivAt (fun r => flux ξ i j (u r)) (dflux ξ i j (u t) h) t := by
  have hv := deriv_V hu hx ξ
  have hi := deriv_coord (deriv_input hu hx ξ) i
  exact (((deriv_coord hv i).mul (deriv_coord hv j)).sub (hi.mul_const (ξ j))).sub
    ((deriv_q hu hx ξ).mul_const (axis i j))


end CriticalNS.Hill

end Shard_HillDerivative

section Shard_HillLines

/-! Sphere intersections along lines and integration by parts. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

private theorem norm_line_sq (x : Vec) {u : Vec} (hu : ‖u‖ = 1) (t : ℝ) :
    ‖x + t • u‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪x, u⟫ + t ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hu, mul_one,
    Real.norm_eq_abs, sq_abs]
  ring

theorem unit_line_finite (x : Vec) {u : Vec} (hu : ‖u‖ = 1) :
    {t : ℝ | ‖x + t • u‖ = 1}.Finite := by
  let r := Real.sqrt (1 - ‖x‖ ^ 2 + ⟪x, u⟫ ^ 2)
  apply ((Set.finite_singleton (-⟪x, u⟫ - r)).insert (-⟪x, u⟫ + r)).subset
  intro t ht
  change ‖x + t • u‖ = 1 at ht
  have he : (t + ⟪x, u⟫) ^ 2 = 1 - ‖x‖ ^ 2 + ⟪x, u⟫ ^ 2 := by
    nlinarith [norm_line_sq x hu t]
  have hr : r ^ 2 = (t + ⟪x, u⟫) ^ 2 := by
    unfold r
    rw [← he, Real.sq_sqrt (sq_nonneg _)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (show t = _ by linarith)

private theorem norm_axis_line_sq (x : Vec) (j : Axis) (t : ℝ) :
    ‖x + t • axis j‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * x j + t ^ 2 := by
  rw [norm_line_sq x (axis_norm j), inner_axis]

private theorem sphere_finite (x : Vec) (j : Axis) :
    {t : ℝ | ‖x + t • axis j‖ = 1}.Finite := unit_line_finite x (axis_norm j)

theorem line_deriv (x h : Vec) (t : ℝ) : HasDerivAt (fun r : ℝ => x + r • h) h t := by
  simpa using! ((hasDerivAt_id' t).smul_const h).const_add x

/-! Across the interface, only continuity of the primitive function is required; derivative values on the sphere may be extended from either side. -/
private theorem integral_axis_zero {f g : Vec → ℝ} (j : Axis)
    (hf : Continuous f) (hi : Integrable f) (hg : Integrable g) (hm : Measurable g)
    (hd : ∀ (u : ℝ → Vec) (t : ℝ), HasDerivAt u (axis j) t → ‖u t‖ ≠ 1 →
      HasDerivAt (fun r => f (u r)) (g (u t)) t) :
    (∫ x, g x) = 0 := by
  have hp : Continuous (fun t : ℝ => t • axis j) := continuous_id.smul continuous_const
  refine integral_translation_deriv_zero hp.measurable hi hg hm
    (fun x => hf.comp (continuous_const.add hp)) (fun x => ?_)
  exact ⟨_, sphere_finite x j, fun t ht => hd _ t (line_deriv x (axis j) t) ht⟩

end CriticalNS.Hill

end Shard_HillLines

section Shard_FlowTorus

/-!
# Measure-Preserving Torus Maps from Euclidean Measure-Preserving Maps

The preimage of a fundamental domain is again a fundamental domain. Comparing
the measures of a periodic measurable set on two fundamental domains avoids
requiring the map to send the central cube to itself.
-/

namespace CriticalNS.Chart

open MeasureTheory Set

variable {F : Vec → Vec}

theorem wrap_map_rep (hF : ∀ x k, F (x + lattice k) = F x + lattice k) (x : Vec) :
    wrap (F (rep (wrap x))) = wrap (F x) := by
  exact periodic_rep (f := fun y => wrap (F y)) (by intro y k; rw [hF, wrap_shift]) x

private theorem measurePreserving_wrap_map (hF : ∀ x k, F (x + lattice k) = F x + lattice k)
    (hvol : MeasurePreserving F volume volume) :
    MeasurePreserving (fun x => wrap (F x)) (volume.restrict cube) dx := by
  let _ : Countable lattice.range := Countable.of_equiv _ latticeEquiv
  have hdom : IsAddFundamentalDomain lattice.range (F ⁻¹' cube) volume := by
    refine fundamental.preimage_of_equiv hvol.quasiMeasurePreserving Function.bijective_id ?_
    intro g x
    obtain ⟨k, rfl⟩ := latticeEquiv.surjective g
    change F (lattice k + x) = lattice k + F x
    rw [add_comm, hF, add_comm]
  have hm : Measurable (fun x => wrap (F x)) := wrap_continuous.measurable.comp hvol.measurable
  refine ⟨hm, Measure.ext fun A hA => ?_⟩
  have hpre : MeasurableSet (wrap ⁻¹' A) := wrap_continuous.measurable hA
  have hinv (g : lattice.range) :
      (fun x : Vec => g +ᵥ x) ⁻¹' (F ⁻¹' (wrap ⁻¹' A)) = F ⁻¹' (wrap ⁻¹' A) := by
    obtain ⟨k, rfl⟩ := latticeEquiv.surjective g
    ext x
    change wrap (F (lattice k + x)) ∈ A ↔ wrap (F x) ∈ A
    rw [add_comm, hF, wrap_shift]
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA)]
  change volume ((F ⁻¹' (wrap ⁻¹' A)) ∩ cube) = dx A
  rw [fundamental.measure_set_eq hdom (hvol.measurable hpre) hinv, ← preimage_inter,
    hvol.measure_preimage (hpre.inter cube_measurable).nullMeasurableSet,
    ← Measure.restrict_apply hpre]
  exact wrap_preserving.measure_preimage hA.nullMeasurableSet

theorem measurePreserving_torus_map (hF : ∀ x k, F (x + lattice k) = F x + lattice k)
    (hvol : MeasurePreserving F volume volume) :
    MeasurePreserving (fun y => wrap (F (rep y))) dx dx :=
  (measurePreserving_wrap_map hF hvol).comp rep_preserving

end CriticalNS.Chart

end Shard_FlowTorus

section Shard_PeriodConvolution

/-! Periodization commutes with convolution when the kernel is compactly supported within half a period and the smoothed function is integrable on ℝ³. -/

namespace CriticalNS.Chart

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff RealInnerProductSpace

open ContinuousLinearMap Metric
open scoped Convolution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Vec → F} {K : Vec → ℝ}

omit [NormedSpace ℝ F] in
private theorem local_periodSum (hf : Integrable f) : LocallyIntegrable (periodSum f) := by
  intro x
  refine ⟨ball x (1/2), ball_mem_nhds x (by norm_num), ?_⟩
  apply ((measurePreserving_add_left volume x).integrableOn_comp_preimage
    (Homeomorph.addLeft x).measurableEmbedding).mp
  have hi : IntegrableOn (periodSum (fun y => f (x+y))) cube :=
    integrable_rep.mp (integrable_period (hf.comp_add_left x))
  have he : periodSum f ∘ (fun y => x+y) = periodSum (fun y => f (x+y)) := by
    funext y
    simp only [Function.comp_apply, periodSum, add_assoc]
  rw [he]
  apply hi.mono_set
  intro y hy
  apply cube_of_norm_lt
  simpa [mem_ball, dist_eq_norm] using (show x+y ∈ ball x (1/2) from hy)

omit [CompleteSpace F] in
private theorem kernel_sum_bound (hf : Integrable f) (hc : Continuous K)
    (hs : HasCompactSupport K) (hv : ∀ y, 1/2 ≤ ‖y‖ → K y = 0) (x : Vec) :
    (∑' k : Index, ∫⁻ y, ‖K y • f (x + lattice k - y)‖ₑ) ≠ ⊤ := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hc
  have hi := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C))
    (period_lintegral_norm (hf.comp_add_left x))
  rw [← ENNReal.tsum_mul_left] at hi
  refine ne_top_of_le_ne_top hi (tsum_le_tsum fun k => ?_)
  rw [← lintegral_neg_eq_self, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (le_of_eq (setLIntegral_eq_of_support_subset
    (s := cube) (f := fun y => ‖K (-y) • f (x + lattice k - -y)‖ₑ) ?_).symm) ?_
  · intro y hy
    apply cube_of_norm_lt
    by_contra! hh
    exact hy (by dsimp only; rw [hv (-y) (by rwa [norm_neg]), zero_smul, eNorm_zero])
  · apply lintegral_mono
    intro y
    dsimp only
    rw [sub_neg_eq_add, add_assoc, add_comm (lattice k), eNorm_smul]
    exact mul_le_mul_left (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC _)) _

omit [CompleteSpace F] in
private theorem convolution_periodSum (hf : Integrable f) (hc : Continuous K)
    (hs : HasCompactSupport K) (hv : ∀ y, 1/2 ≤ ‖y‖ → K y = 0) (x : Vec) :
    (K ⋆[lsmul ℝ ℝ, volume] (periodSum f)) x =
      periodSum (K ⋆[lsmul ℝ ℝ, volume] f) x := by
  let G (k : Index) (y : Vec) := K y • f (x + lattice k - y)
  have hm (k : Index) : AEStronglyMeasurable (G k) volume := by
    have hi := (hf.comp_add_left (x+lattice k)).comp_neg
    exact hc.aestronglyMeasurable.smul (by simpa only [sub_eq_add_neg] using hi.aestronglyMeasurable)
  refine Eq.trans (b := ∫ y, ∑' k, G k y) (integral_congr_ae (ae_of_all _ fun y => ?_))
    (integral_tsum hm (kernel_sum_bound hf hc hs hv x))
  change K y • ∑' k : Index, f (x - y + lattice k) = _
  rw [← tsum_const_smul'']
  exact tsum_congr fun k => by rw [sub_add_eq_add_sub]

theorem smooth_period_convolution (hf : Integrable f) (hc : ContDiff ℝ ∞ K)
    (hs : HasCompactSupport K) (hv : ∀ y, 1/2 ≤ ‖y‖ → K y = 0) :
    ContDiff ℝ ∞ (periodSum (K ⋆[lsmul ℝ ℝ, volume] f)) := by
  rw [← funext (convolution_periodSum hf hc.continuous hs hv)]
  exact hs.contDiff_convolution_left (lsmul ℝ ℝ) hc (local_periodSum hf)

omit [CompleteSpace F] in
private theorem convolution_kernel_deriv (hf : LocallyIntegrable f) (hc : ContDiff ℝ 1 K)
    (hs : HasCompactSupport K) (x h : Vec) :
    fderiv ℝ (K ⋆[lsmul ℝ ℝ, volume] f) x h =
      ((fun y => fderiv ℝ K y h) ⋆[lsmul ℝ ℝ, volume] f) x := by
  let L : ℝ →L[ℝ] F →L[ℝ] F := lsmul ℝ ℝ
  have hd := hs.hasFDerivAt_convolution_left L hc hf x
  have hi := ((hs.fderiv ℝ).convolutionExists_left (L.precompL Vec)
    (hc.continuous_fderiv one_ne_zero) hf x).integrable_swap
  rw [hd.fderiv, convolution_eq_swap, ContinuousLinearMap.integral_apply hi, convolution_eq_swap]
  rfl

private theorem exterior_kernel_deriv {r : ℝ} (hr : r < 1/2) (hv : ∀ y, r ≤ ‖y‖ → K y = 0)
    (h y : Vec) (hy : 1/2 ≤ ‖y‖) : fderiv ℝ K y h = 0 := by
  have hloc : K =ᶠ[𝓝 y] (0 : Vec → ℝ) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (hr.trans_le hy))]
      with z hz
    exact hv z (le_of_lt hz)
  rw [hloc.fderiv_eq]
  simp

theorem period_convolution_deriv {r : ℝ} (hf : Integrable f) (hc : ContDiff ℝ 1 K)
    (hs : HasCompactSupport K) (hr : r < 1/2) (hv : ∀ y, r ≤ ‖y‖ → K y = 0) (x h : Vec) :
    fderiv ℝ (periodSum (K ⋆[lsmul ℝ ℝ, volume] f)) x h =
      periodSum (fun y => fderiv ℝ (K ⋆[lsmul ℝ ℝ, volume] f) y h) x := by
  have h₀ (y : Vec) (hy : 1/2 ≤ ‖y‖) : K y = 0 := hv y (hr.le.trans hy)
  have h₁ := exterior_kernel_deriv hr hv h
  have hcs : HasCompactSupport (fun y => fderiv ℝ K y h) :=
    (hs.fderiv ℝ).comp_left (g := fun A : Vec →L[ℝ] ℝ => A h) rfl
  have hcc : Continuous (fun y => fderiv ℝ K y h) :=
    (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [← funext (convolution_periodSum hf hc.continuous hs h₀),
    convolution_kernel_deriv (local_periodSum hf) hc hs, convolution_periodSum hf hcc hcs h₁]
  exact congrArg (fun g : Vec → F => periodSum g x)
    (funext fun y => (convolution_kernel_deriv hf.locallyIntegrable hc hs y h).symm)

theorem summable_period_convolution (hf : Integrable f) (hc : Continuous K)
    (hs : HasCompactSupport K) (hv : ∀ y, 1/2 ≤ ‖y‖ → K y = 0) (x : Vec) :
    Summable (fun k : Index => (K ⋆[lsmul ℝ ℝ, volume] f) (x + lattice k)) := by
  apply (ENNReal.summable_toReal (kernel_sum_bound hf hc hs hv x)).of_norm_bounded
  intro k
  simpa only [ofReal_norm] using! (norm_integral_le_lintegral_norm
    (fun y => K y • f (x + lattice k - y)))

theorem summable_period_convolution_deriv {r : ℝ} (hf : Integrable f) (hc : ContDiff ℝ 1 K)
    (hs : HasCompactSupport K) (hr : r < 1/2) (hv : ∀ y, r ≤ ‖y‖ → K y = 0) (x h : Vec) :
    Summable (fun k : Index => fderiv ℝ (K ⋆[lsmul ℝ ℝ, volume] f) (x + lattice k) h) := by
  have h₁ := exterior_kernel_deriv hr hv h
  simp_rw [convolution_kernel_deriv hf.locallyIntegrable hc hs]
  exact summable_period_convolution hf
    ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    ((hs.fderiv ℝ).comp_left (g := fun A : Vec →L[ℝ] ℝ => A h) rfl) h₁ x


end CriticalNS.Chart

end Shard_PeriodConvolution

section Shard_HillTravel

/-! Pointwise cancellation in Lemma 2.3, treating the interior and exterior of the sphere uniformly via the antisymmetric part of the Jacobian. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

variable {ξ : Vec}

private theorem radial_div (x : Vec) :
    dk x + 5 * b x + db x * ‖x‖ ^ 2 = 0 := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [dk, ite_eq_left hx, db, ite_eq_left hx, b_inside hx]
    norm_num
  · have hh := le_of_not_ge hx
    have hp : 0 < ‖x‖ := zero_lt_one.trans_le hh
    rw [dk, ite_eq_right hx, db, ite_eq_right hx, b, R_outside hh]
    field_simp
    ring

private theorem radial_travel (x : Vec) :
    dk x * (a x - 1 + b x * ‖x‖ ^ 2) = -3 * k x ∧
    dk x * b x = 3 / 2 * dk x := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [dk, ite_eq_left hx, a_inside hx, b_inside hx, k, cut_inside hx]
    constructor <;> ring
  · rw [dk, ite_eq_right hx, k, cut_outside (le_of_not_ge hx)]
    constructor <;> ring

private theorem dV_apply (ξ x h : Vec) (i : Axis) :
    dV ξ x h i = (dk x + b x) * ⟪x, h⟫ * ξ i +
      (b x * z ξ x * h i + (db x * ⟪x, h⟫ * z ξ x + b x * ⟪h, ξ⟫) * x i) := rfl

private theorem div_V (ξ x : Vec) : ∑ j, dV ξ x (axis j) j = 0 := by
  calc
    _ = ∑ j : Axis, ((dk x + 2 * b x) * (x j * ξ j) + b x * z ξ x +
        db x * z ξ x * x j ^ 2) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dV_apply, inner_axis, axis_inner, axis_apply, ite_eq_left rfl]
      ring
    _ = (dk x + 5 * b x + db x * ‖x‖ ^ 2) * z ξ x := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
        ← Finset.mul_sum, ← inner_sum, ← EuclideanSpace.real_norm_sq_eq]
      simp only [Finset.card_univ, Axis, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat, z]
      ring
    _ = 0 := by rw [radial_div, zero_mul]

private theorem dV_contract (ξ x y : Vec) (i : Axis) :
    ∑ j, dV ξ x (axis j) i * y j = dV ξ x y i := by
  calc
    _ = ∑ j : Axis, ((dk x + b x) * ξ i * (x j * y j) + b x * z ξ x * (axis j i * y j) +
        (db x * z ξ x * x i * (x j * y j) + b x * x i * (y j * ξ j))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dV_apply, inner_axis, axis_inner]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum, dV_apply,
        axis_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      ring

private theorem skew_dV (ξ x y h : Vec) :
    ⟪dV ξ x y, h⟫ - ⟪y, dV ξ x h⟫ =
      dk x * (⟪x, y⟫ * ⟪h, ξ⟫ - ⟪x, h⟫ * ⟪y, ξ⟫) := by
  simp only [dV, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm h ξ, real_inner_comm x y]
  ring

private theorem travel_direction (hξ : ‖ξ‖ = 1) (x h : Vec) :
    ⟪dV ξ x (V ξ x), h⟫ - dk x * z ξ x * ⟪h, ξ⟫ = dq ξ x h := by
  obtain ⟨h₁, h₂⟩ := radial_travel x
  have he := skew_dV ξ x (V ξ x) h
  rw [real_inner_comm (V ξ x) x, inner_V_x, inner_V_ξ hξ] at he
  rw [dq, s]
  linear_combination he + (z ξ x * ⟪h, ξ⟫ - ⟪x, h⟫) * h₁ +
    ((‖x‖ ^ 2 - z ξ x ^ 2) * ⟪x, h⟫) * h₂

private theorem div_flux (hξ : ‖ξ‖ = 1) (x : Vec) (i : Axis) :
    ∑ j, dflux ξ i j x (axis j) = 0 := by
  have hs : ∑ j, (dk x * ⟪x, axis j⟫ * ξ i * ξ j) = dk x * z ξ x * ξ i := by
    rw [z, inner_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_axis]
    ring
  have hq : ∑ j, dq ξ x (axis j) * axis i j = dq ξ x (axis i) := by
    simp [mul_ite]
  unfold dflux
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    dV_contract, ← Finset.mul_sum, div_V, hs, hq, mul_zero, add_zero]
  exact sub_eq_zero.mpr (by simpa only [inner_axis, axis_inner] using travel_direction hξ x (axis i))

end CriticalNS.Hill

end Shard_HillTravel

section Shard_HillDecay

/-! Pointwise decay at infinity in Lemma 2.3; the explicit constant C below is used solely to establish integrability. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

variable {x h ξ : Vec}

private theorem cut_decay (x : Vec) (n : ℕ) : cut x ≤ 1 / R x ^ n := by
  rcases le_total ‖x‖ 1 with hx | hx
  · rw [cut_inside hx, R_inside hx, one_pow, div_one]
    exact sub_le_self _ (sq_nonneg _)
  · rw [cut_outside hx]
    exact one_div_nonneg.mpr (pow_nonneg (R_pos _).le _)

private theorem k_decay (x : Vec) (n : ℕ) : |k x| ≤ 4 / R x ^ n := by
  rw [abs_of_nonneg (k_nonneg x), k]
  have h := cut_decay x n
  have := R_pos x
  field_simp at h ⊢
  linarith

private theorem dk_decay (x : Vec) (n : ℕ) : |dk x| ≤ 8 / R x ^ n := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [dk, ite_eq_left hx, R_inside hx]
    norm_num
  · rw [dk, ite_eq_right hx, abs_zero]
    have := R_pos x
    positivity

private theorem a_decay (x : Vec) : |a x| ≤ 4 / R x ^ 3 := by
  have h := cut_decay x 3
  have h0 : 0 ≤ cut x := le_max_left _ _
  have := R_pos x
  rw [a, abs_le]
  field_simp at h
  have h₁ := mul_nonneg h0 (pow_nonneg this.le 3)
  constructor <;> field_simp <;> linarith

private theorem b_decay (x : Vec) : |b x| ≤ 2 / R x ^ 5 := by
  have := R_pos x
  rw [b, abs_of_pos (by positivity)]
  field_simp
  norm_num

private theorem db_decay (x : Vec) : |db x| ≤ 8 / R x ^ 7 := by
  have := R_pos x
  unfold db
  split
  · rw [abs_zero]; positivity
  · rw [abs_neg, abs_of_pos (by positivity)]
    field_simp
    norm_num

private theorem z_le_R (hξ : ‖ξ‖ = 1) (x : Vec) : |z ξ x| ≤ R x :=
  (z_bound hξ x).trans (norm_le_R x)

private theorem s_le_R_sq (hξ : ‖ξ‖ = 1) (x : Vec) : |s ξ x| ≤ R x ^ 2 := by
  have hs : 0 ≤ s ξ x := by rw [s_eq hξ]; exact sq_nonneg _
  rw [abs_of_nonneg hs, s]
  exact (sub_le_self _ (sq_nonneg _)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_R x) _)

theorem V_decay (hξ : ‖ξ‖ = 1) (x : Vec) : ‖V ξ x‖ ≤ 6 / R x ^ 3 := by
  have hp := R_pos x
  have hz := z_le_R hξ x
  have hr := norm_le_R x
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hξ]
  calc
    _ ≤ 4 / R x ^ 3 * 1 + 2 / R x ^ 5 * R x * R x := by
      have ha := a_decay x
      have hb := b_decay x
      gcongr
    _ = _ := by field_simp; ring

theorem dV_decay (hξ : ‖ξ‖ = 1) (x : Vec) (hh : ‖h‖ = 1) :
    ‖dV ξ x h‖ ≤ 22 / R x ^ 4 := by
  have hp := R_pos x
  have hz := z_le_R hξ x
  have hr := norm_le_R x
  have h₁ : |⟪x, h⟫| ≤ R x := z_le_R hh x
  have h₂ : |⟪h, ξ⟫| ≤ 1 := by simpa only [z, hh] using z_bound hξ h
  have hk := dk_decay x 5
  have hb := b_decay x
  have hb' := db_decay x
  unfold dV
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, hξ, hh]
  have h₃ := abs_add_le (dk x) (b x)
  have h₄ := abs_add_le (db x * ⟪x, h⟫ * z ξ x) (b x * ⟪h, ξ⟫)
  simp only [abs_mul] at h₄
  calc
    _ ≤ (8 / R x ^ 5 + 2 / R x ^ 5) * R x * 1 +
        (2 / R x ^ 5 * R x * 1 +
        (8 / R x ^ 7 * R x * R x + 2 / R x ^ 5 * 1) * R x) := by
      have h₅ := h₃.trans (add_le_add hk hb)
      have h₆ : |db x * ⟪x, h⟫ * z ξ x + b x * ⟪h, ξ⟫| ≤
          8 / R x ^ 7 * R x * R x + 2 / R x ^ 5 * 1 := by
        refine h₄.trans ?_
        gcongr
      gcongr
    _ = _ := by field_simp; ring

private theorem unit_coord (hξ : ‖ξ‖ = 1) (i : Axis) : |ξ i| ≤ 1 :=
  (coord_le ξ i).trans hξ.le

private theorem q_decay (hξ : ‖ξ‖ = 1) (x : Vec) :
    |q ξ x| ≤ 28 / R x ^ 6 := by
  have hp := R_pos x
  have hv := V_decay hξ x
  have hk := k_decay x 6
  have hk' := k_decay x 8
  have hs := s_le_R_sq hξ x
  unfold q
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num)), abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  calc
    _ ≤ (6 / R x ^ 3) ^ 2 / 2 + 4 / R x ^ 6 +
        3 / 2 * (4 / R x ^ 8) * R x ^ 2 := by gcongr
    _ = _ := by field_simp; ring

private theorem dq_decay (hξ : ‖ξ‖ = 1) (x : Vec) (hh : ‖h‖ = 1) :
    |dq ξ x h| ≤ 176 / R x ^ 7 := by
  have hp := R_pos x
  have h1 := (abs_real_inner_le_norm (V ξ x) (dV ξ x h)).trans
    (mul_le_mul (V_decay hξ x) (dV_decay hξ x hh) (norm_nonneg _) (by positivity))
  have hk := dk_decay x 8
  have hk' := dk_decay x 10
  have hk'' := k_decay x 8
  have hs := s_le_R_sq hξ x
  have hz := z_le_R hξ x
  have hx : |⟪x, h⟫| ≤ R x := z_le_R hh x
  have hu : |⟪h, ξ⟫| ≤ 1 := (z_bound hξ h).trans hh.le
  have hw : |2 * ⟪x, h⟫ - 2 * z ξ x * ⟪h, ξ⟫| ≤ 4 * R x := by
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    calc
      _ ≤ 2 * R x + 2 * R x * 1 := by gcongr
      _ = _ := by ring
  unfold dq
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_))
  simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)]
  calc
    _ ≤ 6 / R x ^ 3 * (22 / R x ^ 4) + 8 / R x ^ 8 * R x +
        3 / 2 * (8 / R x ^ 10 * R x) * R x ^ 2 +
        3 / 2 * (4 / R x ^ 8) * (4 * R x) := by gcongr
    _ = _ := by field_simp; ring

private theorem flux_decay (hξ : ‖ξ‖ = 1) (i j : Axis) (x : Vec) :
    |flux ξ i j x| ≤ 68 / R x ^ 6 := by
  have hp := R_pos x
  have hv (l : Axis) := (coord_le (V ξ x) l).trans (V_decay hξ x)
  have hi : |input ξ x i| ≤ 4 / R x ^ 6 := by
    refine (coord_le (input ξ x) i).trans ?_
    rw [norm_input hξ]
    exact (le_abs_self _).trans (k_decay x 6)
  have h1 := hv i
  have h2 := hv j
  have h3 := unit_coord hξ j
  have h4 := q_decay hξ x
  have h5 := unit_coord (axis_norm i) j
  unfold flux
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  simp only [abs_mul]
  calc
    _ ≤ 6 / R x ^ 3 * (6 / R x ^ 3) + 4 / R x ^ 6 * 1 + 28 / R x ^ 6 * 1 := by gcongr
    _ = _ := by field_simp; ring

private theorem dflux_decay (hξ : ‖ξ‖ = 1) (i j : Axis) (x : Vec) (hh : ‖h‖ = 1) :
    |dflux ξ i j x h| ≤ 448 / R x ^ 7 := by
  have hp := R_pos x
  have hv (l : Axis) := (coord_le (V ξ x) l).trans (V_decay hξ x)
  have hd (l : Axis) := (coord_le (dV ξ x h) l).trans (dV_decay hξ x hh)
  have h1 := hv i
  have h2 := hv j
  have h3 := hd i
  have h4 := hd j
  have h5 := unit_coord (axis_norm i) j
  have h6 := unit_coord hξ i
  have h7 := unit_coord hξ j
  have h8 := dk_decay x 8
  have h9 : |⟪x, h⟫| ≤ R x := z_le_R hh x
  have h10 := dq_decay hξ x hh
  unfold dflux
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans
    ((add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_))
  simp only [abs_mul]
  calc
    _ ≤ 22 / R x ^ 4 * (6 / R x ^ 3) + 6 / R x ^ 3 * (22 / R x ^ 4) +
        8 / R x ^ 8 * R x * 1 * 1 + 176 / R x ^ 7 * 1 := by gcongr
    _ = _ := by field_simp; ring


theorem integrable_decay {F : Type*} [NormedAddCommGroup F] {f : Vec → F} {C : ℝ} {n : ℕ}
    (hn : 3 < n) (hc : 0 ≤ C) (hm : AEStronglyMeasurable f)
    (hf : ∀ x, ‖f x‖ ≤ C / R x ^ n) : Integrable f := by
  have hd : (Module.finrank ℝ Vec : ℝ) < (n : ℝ) := by
    simpa [Vec, Axis] using hn
  have hi : Integrable (fun x : Vec => (1 + ‖x‖) ^ (-(n : ℝ))) := integrable_one_add_norm hd
  refine (hi.const_mul (C * 2 ^ n)).mono' hm (ae_of_all _ fun x => (hf x).trans ?_)
  have h₀ : 0 < 1 + ‖x‖ := by positivity
  have he : 1 + ‖x‖ ≤ 2 * R x := by linarith [R_one x, norm_le_R x]
  rw [Real.rpow_neg h₀.le, Real.rpow_natCast, ← div_eq_mul_inv,
    div_le_div_iff₀ (pow_pos (R_pos _) _) (pow_pos h₀ _)]
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀.le he n) hc

private theorem dk_measurable : Measurable dk :=
  Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
    measurable_const measurable_const

private theorem db_measurable : Measurable db := by
  refine Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
    measurable_const ?_
  exact (measurable_const.div (measurable_const.mul (R_continuous.measurable.pow_const 7))).neg

theorem dV_measurable (ξ h : Vec) : Measurable (fun x => dV ξ x h) := by
  have h1 := dk_measurable
  have h2 := db_measurable
  have h3 := b_continuous.measurable
  have h4 := (z_continuous ξ).measurable
  unfold dV
  fun_prop

private theorem dq_measurable (ξ h : Vec) : Measurable (fun x => dq ξ x h) := by
  have h1 := dk_measurable
  have h2 := k_continuous.measurable
  have h3 := dV_measurable ξ h
  have h4 := (z_continuous ξ).measurable
  have h5 := (s_continuous ξ).measurable
  have h6 := (V_continuous ξ).measurable
  unfold dq
  fun_prop

private theorem dflux_measurable (ξ h : Vec) (i j : Axis) : Measurable (fun x => dflux ξ i j x h) := by
  have h1 := dk_measurable
  have h2 (l : Axis) : Measurable (fun x => V ξ x l) :=
    (EuclideanSpace.proj l : Vec →L[ℝ] ℝ).continuous.measurable.comp (V_continuous ξ).measurable
  have h3 (l : Axis) : Measurable (fun x => dV ξ x h l) :=
    (EuclideanSpace.proj l : Vec →L[ℝ] ℝ).continuous.measurable.comp (dV_measurable ξ h)
  have h4 := dq_measurable ξ h
  have h5 : Measurable (fun x : Vec => ⟪x, h⟫) := (z_continuous h).measurable
  exact ((((h3 i).mul (h2 j)).add ((h2 i).mul (h3 j))).sub
    (((h1.mul h5).mul measurable_const).mul measurable_const)).sub (h4.mul measurable_const)

theorem input_integrable (ξ : Vec) : Integrable (input ξ) :=
  (input_continuous ξ).integrable_of_hasCompactSupport (input_compact ξ)

private theorem V_sq_integrable (hξ : ‖ξ‖ = 1) : Integrable (fun x => ‖V ξ x‖ ^ 2) := by
  refine integrable_decay (n := 6) (C := 36) (by decide) (by norm_num)
    (((V_continuous ξ).norm.pow 2).aestronglyMeasurable) (fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (V_decay hξ x) 2).trans ?_
  rw [div_pow, ← pow_mul]
  norm_num

private theorem V_memLp_two (hξ : ‖ξ‖ = 1) : MemLp (V ξ) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (V_continuous ξ).aestronglyMeasurable).mpr
    (V_sq_integrable hξ)

theorem q_integrable (hξ : ‖ξ‖ = 1) : Integrable (q ξ) :=
  integrable_decay (n := 6) (by decide) (by norm_num : (0 : ℝ) ≤ 28)
    (q_continuous ξ).aestronglyMeasurable (q_decay hξ)

theorem dV_integrable (hξ : ‖ξ‖ = 1) (hh : ‖h‖ = 1) : Integrable (fun x => dV ξ x h) :=
  integrable_decay (n := 4) (by decide) (by norm_num : (0 : ℝ) ≤ 22)
    (dV_measurable ξ h).aestronglyMeasurable (fun x => dV_decay hξ x hh)

theorem flux_integrable (hξ : ‖ξ‖ = 1) (i j : Axis) : Integrable (flux ξ i j) :=
  integrable_decay (n := 6) (by decide) (by norm_num : (0 : ℝ) ≤ 68)
    (flux_continuous ξ i j).aestronglyMeasurable (flux_decay hξ i j)

private theorem dflux_integrable (hξ : ‖ξ‖ = 1) (hh : ‖h‖ = 1) (i j : Axis) :
    Integrable (fun x => dflux ξ i j x h) :=
  integrable_decay (n := 7) (by decide) (by norm_num : (0 : ℝ) ≤ 448)
    (dflux_measurable ξ h i j).aestronglyMeasurable (fun x => dflux_decay hξ i j x hh)


end CriticalNS.Hill

end Shard_HillDecay

section Shard_HillDistribution

/-! Distributional identity and tensor integrals of Lemma 2.3, integrating by parts along coordinate lines and allowing linear-moment test functions. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

variable {ξ : Vec} {f g ψ : Vec → ℝ}

/-! Componentwise weak partial derivatives; continuity across the sphere is used in piecewise integration. -/
theorem weak_axis (j : Axis) (hc : Continuous f) (hi : Integrable g) (hm : Measurable g)
    (hd : ∀ (u : ℝ → Vec) (t : ℝ), HasDerivAt u (axis j) t → ‖u t‖ ≠ 1 →
      HasDerivAt (fun r => f (u r)) (g (u t)) t)
    (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    (∫ x, f x * fderiv ℝ ψ x (axis j)) = -(∫ x, g x * ψ x) := by
  have h1 : Integrable (fun x => f x * ψ x) :=
    (hc.mul hψ.continuous).integrable_of_hasCompactSupport hs.mul_left
  have h2 : Integrable (fun x => g x * ψ x) :=
    (memLp_one_iff_integrable.mpr hi).integrable_mul
      (hψ.continuous.memLp_of_hasCompactSupport (p := ∞) hs)
  have h3 : Continuous (fun x => f x * fderiv ℝ ψ x (axis j)) :=
    hc.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have h4 := h3.integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.mul_left (f := f) (hs.fderiv_apply ℝ (axis j)))
  have h5 := integral_axis_zero j (hc.mul hψ.continuous) h1 (h2.add h4)
    ((hm.mul hψ.continuous.measurable).add h3.measurable)
    (fun u t hu hx => (hd u t hu hx).mul
      (((hψ.differentiable one_ne_zero) (u t)).hasFDerivAt.comp_hasDerivAt t hu))
  simp only [Pi.add_apply, integral_add h2 h4] at h5
  exact eq_neg_of_add_eq_zero_right h5

theorem V_weak_partial (hξ : ‖ξ‖ = 1) (i j : Axis)
    (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    (∫ x, V ξ x i * fderiv ℝ ψ x (axis j)) =
      -(∫ x, dV ξ x (axis j) i * ψ x) := by
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  exact weak_axis j (L.continuous.comp (V_continuous ξ))
    (L.integrable_comp (dV_integrable hξ (axis_norm j)))
    (L.continuous.measurable.comp (dV_measurable ξ (axis j)))
    (fun _ _ hu hx => deriv_coord (deriv_V hu hx ξ) i) hψ hs

theorem V_weak_div (hξ : ‖ξ‖ = 1) (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    (∑ j, ∫ x, V ξ x j * fderiv ℝ ψ x (axis j)) = 0 := by
  have hi (j : Axis) : Integrable (fun x => dV ξ x (axis j) j * ψ x) := by
    have h := (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).integrable_comp
      (dV_integrable hξ (axis_norm j))
    exact (memLp_one_iff_integrable.mpr h).integrable_mul
      (hψ.continuous.memLp_of_hasCompactSupport (p := ∞) hs)
  simp_rw [fun j => V_weak_partial hξ j j hψ hs]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun j _ => hi j)]
  simp only [← Finset.sum_mul, div_V, zero_mul, integral_zero, neg_zero]

/-- For each row, ψ may be a nonconstant linear function provided the three products are integrable. -/
private theorem flux_test (hξ : ‖ξ‖ = 1) (i : Axis) (hψ : Continuous ψ)
    {D : Axis → Vec → ℝ} (hm : ∀ j, Measurable (D j))
    (hd : ∀ j (u : ℝ → Vec) (t : ℝ), HasDerivAt u (axis j) t → ‖u t‖ ≠ 1 →
      HasDerivAt (fun r => ψ (u r)) (D j (u t)) t)
    (hi : ∀ j, Integrable (fun x => flux ξ i j x * ψ x))
    (hi' : ∀ j, Integrable (fun x => dflux ξ i j x (axis j) * ψ x))
    (hi'' : ∀ j, Integrable (fun x => flux ξ i j x * D j x)) :
    (∑ j, ∫ x, flux ξ i j x * D j x) = 0 := by
  have he (j : Axis) : (∫ x, flux ξ i j x * D j x) =
      -(∫ x, dflux ξ i j x (axis j) * ψ x) := by
    have hf := flux_continuous ξ i j
    have hz := integral_axis_zero j (hf.mul hψ) (hi j) ((hi' j).add (hi'' j))
      (((dflux_measurable ξ (axis j) i j).mul hψ.measurable).add
        (hf.measurable.mul (hm j)))
      (fun u t hu hx => (deriv_flux hu hx ξ i j).mul (hd j u t hu hx))
    simp only [Pi.add_apply, integral_add (hi' j) (hi'' j)] at hz
    exact eq_neg_of_add_eq_zero_right hz
  simp_rw [he]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun j _ => hi' j)]
  simp only [← Finset.sum_mul, div_flux hξ, zero_mul, integral_zero, neg_zero]

/-- Distributional form of (2.32); the gradient of q has been absorbed into the diagonal entries of flux. -/
theorem traveling (hξ : ‖ξ‖ = 1) (i : Axis)
    (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    (∑ j, ∫ x, flux ξ i j x * fderiv ℝ ψ x (axis j)) = 0 := by
  have hD (j : Axis) : Continuous (fun x => fderiv ℝ ψ x (axis j)) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact flux_test (D := fun j x => fderiv ℝ ψ x (axis j)) hξ i hψ.continuous
    (fun j => (hD j).measurable)
    (fun _ _ t hu _ => ((hψ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t hu)
    (fun j => ((flux_continuous ξ i j).mul hψ.continuous).integrable_of_hasCompactSupport
      hs.mul_left)
    (fun j => (memLp_one_iff_integrable.mpr
      (dflux_integrable hξ (axis_norm j) i j)).integrable_mul
        (hψ.continuous.memLp_of_hasCompactSupport (p := ∞) hs))
    (fun j => ((flux_continuous ξ i j).mul (hD j)).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ (axis j)).mul_left)

private theorem flux_moment_integrable (hξ : ‖ξ‖ = 1) (i j l : Axis) :
    Integrable (fun x => flux ξ i j x * x l) := by
  have hc := (EuclideanSpace.proj l : Vec →L[ℝ] ℝ).continuous
  refine integrable_decay (n := 5) (C := 68) (by decide) (by norm_num)
    (((flux_continuous ξ i j).mul hc).aestronglyMeasurable) (fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have := R_pos x
  refine (mul_le_mul (flux_decay hξ i j x) ((coord_le x l).trans (norm_le_R x))
    (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

private theorem dflux_moment_integrable (hξ : ‖ξ‖ = 1) (i j l : Axis) :
    Integrable (fun x => dflux ξ i j x (axis j) * x l) := by
  have hc := (EuclideanSpace.proj l : Vec →L[ℝ] ℝ).continuous
  refine integrable_decay (n := 6) (C := 448) (by decide) (by norm_num)
    (((dflux_measurable ξ (axis j) i j).mul hc.measurable).aestronglyMeasurable) (fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have := R_pos x
  refine (mul_le_mul (dflux_decay hξ i j x (axis_norm j)) ((coord_le x l).trans (norm_le_R x))
    (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

/-- Tested directly against coordinate functions without truncation at infinity. -/
private theorem integral_flux (hξ : ‖ξ‖ = 1) (i l : Axis) : (∫ x, flux ξ i l x) = 0 := by
  have hz := flux_test (ψ := fun x => x l) (D := fun j _ => axis j l) hξ i
    (EuclideanSpace.proj l : Vec →L[ℝ] ℝ).continuous (fun _ => measurable_const)
    (fun _ _ _ hu _ => deriv_coord hu l)
    (fun j => flux_moment_integrable hξ i j l) (fun j => dflux_moment_integrable hξ i j l)
    (fun j => (flux_integrable hξ i j).mul_const _)
  simp_rw [integral_mul_const] at hz
  simpa [mul_ite] using hz


end CriticalNS.Hill

end Shard_HillDistribution

section Shard_HillMass

/-! Input mass and radial moments of the Hill vortex. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Real

theorem ball_volume : volume.real (Metric.ball (0 : Vec) 1) = π * 4 / 3 := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity)]

theorem radial_integral (f : ℝ → ℝ) :
    (∫ x : Vec, f ‖x‖) = 4 * π * (∫ r in Ioi (0 : ℝ), r ^ 2 * f r) := by
  rw [integral_fun_norm_addHaar volume f, ball_volume, show Module.finrank ℝ Vec = 3 by
    simp [Vec, Axis]]
  norm_num [smul_eq_mul]
  ring

private theorem cut_power_integral (n : ℕ) (hn : n ≠ 0) :
    (∫ x, cut x ^ n) = 4 * π * ∫ r in (0 : ℝ)..1, r ^ 2 * (1 - r ^ 2) ^ n := by
  unfold cut
  rw [radial_integral (fun r => max 0 (1 - r ^ 2) ^ n),
    intervalIntegral.integral_of_le zero_le_one, ← Ioi_inter_Iic,
    ← setIntegral_indicator measurableSet_Iic]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  change r ^ 2 * max 0 (1 - r ^ 2) ^ n = _
  by_cases h : r ≤ 1
  · rw [indicator_of_mem (show r ∈ Iic (1 : ℝ) from h), max_eq_right (by nlinarith)]
  · rw [indicator_of_notMem (show r ∉ Iic (1 : ℝ) from h),
      max_eq_left (by nlinarith), zero_pow hn, mul_zero]

private theorem integral_cut : (∫ x, cut x) = 8 * π / 15 := by
  have he := cut_power_integral 1 one_ne_zero
  simp only [pow_one] at he
  rw [he]
  simp_rw [show ∀ r : ℝ, r ^ 2 * (1 - r ^ 2) = r ^ 2 - r ^ 4 from fun r => by ring]
  have h1 : IntervalIntegrable (fun r : ℝ => r ^ 2) volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun r : ℝ => r ^ 4) volume 0 1 :=
    (continuous_id.pow 4).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2, integral_pow, integral_pow]
  norm_num
  ring

theorem integral_cut_sq : (∫ x, cut x ^ 2) = 32 * π / 105 := by
  rw [cut_power_integral 2 (by decide)]
  simp_rw [show ∀ r : ℝ, r ^ 2 * (1 - r ^ 2) ^ 2 = r ^ 2 - 2 * r ^ 4 + r ^ 6
    from fun r => by ring]
  have h1 : IntervalIntegrable (fun r : ℝ => r ^ 2) volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun r : ℝ => 2 * r ^ 4) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 4)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun r : ℝ => r ^ 6) volume 0 1 :=
    (continuous_id.pow 6).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num
  ring

theorem integral_k : (∫ x, k x) = 2 * π := by
  unfold k
  rw [integral_const_mul, integral_cut]
  ring

theorem integral_input (ξ : Vec) : (∫ x, input ξ x) = (2 * π) • ξ := by
  unfold input
  rw [integral_smul_const, integral_k]

private theorem cut_compact : HasCompactSupport cut := by
  refine (isCompact_closedBall (0 : Vec) 1).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal ?_ Metric.isClosed_closedBall)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  exact hx (cut_outside h.le)

theorem cut_sq_integrable : Integrable (fun x => cut x ^ 2) :=
  (cut_continuous.pow 2).integrable_of_hasCompactSupport (by
    simp_rw [pow_two]
    exact HasCompactSupport.mul_left (f := cut) cut_compact)

theorem k_integrable : Integrable k :=
  (cut_continuous.integrable_of_hasCompactSupport cut_compact).const_mul _

/-! Compactly supported vector field with divergence equal to 2 cut² − 4 s cut. -/
@[expose] def transverse (ξ : Vec) (j : Axis) (x : Vec) :=
  (x j - z ξ x * ξ j) * cut x ^ 2

@[expose] def transverseD (ξ : Vec) (j : Axis) (x : Vec) :=
  (1 - ξ j ^ 2) * cut x ^ 2 - (x j - z ξ x * ξ j) * (4 * cut x * x j)

private theorem cut_sq_deriv {u : ℝ → Vec} {h : Vec} {t : ℝ}
    (hu : HasDerivAt u h t) (hx : ‖u t‖ ≠ 1) :
    HasDerivAt (fun r => cut (u r) ^ 2) (-4 * cut (u t) * ⟪u t, h⟫) t := by
  rcases hx.lt_or_gt with hi | ho
  · have hd := (hu.norm_sq.const_sub 1).pow 2
    convert hd.congr_of_eventuallyEq (f₁ := fun r => cut (u r) ^ 2) ?_ using 1
    · rw [cut_inside hi.le]
      norm_num
      ring
    filter_upwards [hu.continuousAt.norm.eventually (gt_mem_nhds hi)] with r hr
    rw [cut_inside (le_of_lt hr)]
    rfl
  · rw [cut_outside ho.le, mul_zero, zero_mul]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hu.continuousAt.norm.eventually (lt_mem_nhds ho)] with r hr
    rw [cut_outside (le_of_lt hr)]
    norm_num

private theorem transverse_deriv (ξ : Vec) (j : Axis) {u : ℝ → Vec} {t : ℝ}
    (hu : HasDerivAt u (axis j) t) (hx : ‖u t‖ ≠ 1) :
    HasDerivAt (fun r => transverse ξ j (u r)) (transverseD ξ j (u t)) t := by
  convert ((deriv_coord hu j).sub ((deriv_z hu ξ).mul_const (ξ j))).mul
    (cut_sq_deriv hu hx) using 1
  · rfl
  simp [transverseD]
  ring

private theorem transverseD_integrable (ξ : Vec) (j : Axis) :
    Continuous (transverseD ξ j) ∧ Integrable (transverseD ξ j) := by
  have hp : Continuous (fun x : Vec => x j) := (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).continuous
  have hc : Continuous (transverseD ξ j) :=
    (continuous_const.mul (cut_continuous.pow 2)).sub
      ((hp.sub ((z_continuous ξ).mul continuous_const)).mul
        ((continuous_const.mul cut_continuous).mul hp))
  refine ⟨hc, hc.integrable_of_hasCompactSupport (cut_compact.mono' ?_)⟩
  intro x hx
  by_contra hn
  exact hx (by simp [transverseD, image_eq_zero_of_notMem_tsupport hn])

private theorem integral_transverseD (ξ : Vec) (j : Axis) :
    (∫ x, transverseD ξ j x) = 0 := by
  have hp : Continuous (fun x : Vec => x j) := (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).continuous
  have hc : Continuous (transverse ξ j) :=
    (hp.sub ((z_continuous ξ).mul continuous_const)).mul (cut_continuous.pow 2)
  have ht : HasCompactSupport (transverse ξ j) := by
    refine cut_compact.mono' ?_
    intro x hx
    by_contra hn
    exact hx (by simp [transverse, image_eq_zero_of_notMem_tsupport hn])
  obtain ⟨hd, hi⟩ := transverseD_integrable ξ j
  exact integral_axis_zero j hc (hc.integrable_of_hasCompactSupport ht) hi hd.measurable
    (fun _ _ hu hx => transverse_deriv ξ j hu hx)

private theorem sum_transverseD {ξ : Vec} (hξ : ‖ξ‖ = 1) (x : Vec) :
    ∑ j, transverseD ξ j x = 2 * cut x ^ 2 - 4 * cut x * s ξ x := by
  calc
    _ = ∑ j, ((1 - ξ j ^ 2) * cut x ^ 2 -
        4 * cut x * (x j ^ 2 - z ξ x * (x j * ξ j))) := by
      exact Finset.sum_congr rfl fun j _ => by unfold transverseD; ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_sum,
        ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, hξ]
      simp [s, z, Axis]
      ring

theorem cut_s_integrable (ξ : Vec) : Integrable (fun x => cut x * s ξ x) :=
  (cut_continuous.mul (s_continuous ξ)).integrable_of_hasCompactSupport cut_compact.mul_right

theorem integral_cut_s {ξ : Vec} (hξ : ‖ξ‖ = 1) :
    (∫ x, cut x * s ξ x) = 16 * π / 105 := by
  have he : (∫ x, ∑ j, transverseD ξ j x) = 0 := by
    rw [integral_finsetSum _ (fun j _ => (transverseD_integrable ξ j).2)]
    simp [integral_transverseD]
  simp_rw [sum_transverseD hξ, mul_assoc (4 : ℝ)] at he
  rw [integral_sub (cut_sq_integrable.const_mul 2) ((cut_s_integrable ξ).const_mul 4),
    integral_const_mul, integral_const_mul, integral_cut_sq] at he
  linarith


variable {ξ : Vec}

private theorem q_from_energy (hξ : ‖ξ‖ = 1) :
    (∫ x, q ξ x) = (∫ x, ‖V ξ x‖ ^ 2) / 2 - 8 * π / 7 := by
  have he (x : Vec) : q ξ x =
      ‖V ξ x‖ ^ 2 / 2 - k x + 45 / 8 * (cut x * s ξ x) := by
    rw [q, k]
    ring
  simp_rw [he]
  rw [integral_add (((V_sq_integrable hξ).div_const 2).sub' k_integrable)
    ((cut_s_integrable ξ).const_mul (45 / 8)),
    integral_sub ((V_sq_integrable hξ).div_const 2) k_integrable, integral_div,
    integral_k, integral_const_mul, integral_cut_s hξ]
  ring

private theorem flux_trace (hξ : ‖ξ‖ = 1) (x : Vec) :
    ∑ i, flux ξ i i x = ‖V ξ x‖ ^ 2 - k x - 3 * q ξ x := by
  have he (i : Axis) : flux ξ i i x = V ξ x i ^ 2 - k x * ξ i ^ 2 - q ξ x := by
    simp [flux, input]
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, hξ]
  simp [Axis]

private theorem energy_from_q (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖V ξ x‖ ^ 2) = 2 * π + 3 * (∫ x, q ξ x) := by
  have he : (∫ x, ∑ i, flux ξ i i x) = 0 := by
    rw [integral_finsetSum _ (fun i _ => flux_integrable hξ i i)]
    simp [integral_flux hξ]
  simp_rw [flux_trace hξ] at he
  rw [integral_sub ((V_sq_integrable hξ).sub' k_integrable) ((q_integrable hξ).const_mul 3),
    integral_sub (V_sq_integrable hξ) k_integrable, integral_k, integral_const_mul] at he
  linarith

theorem integral_q (hξ : ‖ξ‖ = 1) : (∫ x, q ξ x) = 2 * π / 7 := by
  linarith [energy_from_q hξ, q_from_energy hξ]

private theorem kinetic_energy (hξ : ‖ξ‖ = 1) : (∫ x, ‖V ξ x‖ ^ 2) = 20 * π / 7 := by
  rw [energy_from_q hξ, integral_q hξ]
  ring

theorem tensor_integrable (hξ : ‖ξ‖ = 1) (i j : Axis) :
    Integrable (fun x => V ξ x i * V ξ x j) := by
  have hc (l : Axis) : Continuous (fun x => V ξ x l) :=
    (EuclideanSpace.proj l : Vec →L[ℝ] ℝ).continuous.comp (V_continuous ξ)
  refine (V_sq_integrable hξ).mono' ((hc i).mul (hc j)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul (coord_le _ _) (coord_le _ _) (abs_nonneg _) (norm_nonneg _)

theorem integral_tensor (hξ : ‖ξ‖ = 1) (i j : Axis) :
    (∫ x, V ξ x i * V ξ x j) = 2 * π * ξ i * ξ j + (2 * π / 7) * axis i j := by
  have he := integral_flux hξ i j
  have ha : Integrable (fun x => input ξ x i * ξ j) :=
    (k_integrable.mul_const (ξ i)).mul_const (ξ j)
  unfold flux at he
  rw [integral_sub ((tensor_integrable hξ i j).sub' ha) ((q_integrable hξ).mul_const _),
    integral_sub (tensor_integrable hξ i j) ha, integral_mul_const, integral_mul_const,
    integral_q hξ] at he
  have hi : (∫ x, input ξ x i) = 2 * π * ξ i :=
    (integral_mul_const (ξ i) k).trans (by rw [integral_k])
  rw [hi] at he
  linarith

/-- Lemma 2.3: the scalar q is an explicit function, and the diagonal entries of the flux contain −q. -/
private theorem traveling_vortex (hξ : ‖ξ‖ = 1) :
    Integrable (q ξ) ∧
    (∀ i : Axis, ∀ ψ : Vec → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∑ j, ∫ x, flux ξ i j x * fderiv ℝ ψ x (axis j)) = 0) ∧
    (∫ x, input ξ x) = (2 * π) • ξ ∧
    (∀ i j : Axis, (∫ x, V ξ x i * V ξ x j) = 2 * π * ξ i * ξ j + (2 * π / 7) * axis i j) ∧
    (∫ x, ‖V ξ x‖ ^ 2) = 20 * π / 7 :=
  ⟨q_integrable hξ, fun i _ => traveling hξ i, integral_input ξ, integral_tensor hξ,
    kinetic_energy hξ⟩


theorem pot_weak_gradient (ξ : Vec) (j : Axis) {ψ : Vec → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    (∫ x, pot ξ x * fderiv ℝ ψ x (axis j)) =
      -(∫ x, (input ξ x j - V ξ x j) * ψ x) := by
  have hc := pot_continuous ξ
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj j
  have hi : Continuous (fun x => input ξ x j - V ξ x j) :=
    (L.continuous.comp (input_continuous ξ)).sub (L.continuous.comp (V_continuous ξ))
  have h1 : Integrable (fun x => pot ξ x * ψ x) :=
    (hc.mul hψ.continuous).integrable_of_hasCompactSupport hs.mul_left
  have h2 : Continuous (fun x => (input ξ x j - V ξ x j) * ψ x) := hi.mul hψ.continuous
  have h3 : Continuous (fun x => pot ξ x * fderiv ℝ ψ x (axis j)) := hc.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := axis j)))
  have h2i := h2.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.mul_left
    (f := fun x => input ξ x j - V ξ x j) hs)
  have h3i := h3.integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.mul_left (f := pot ξ) (hs.fderiv_apply ℝ (axis j)))
  have h4 := integral_axis_zero j (hc.mul hψ.continuous) h1 (h2i.add h3i)
    ((h2.add h3).measurable) (fun u t hu hx => by
      have he := deriv_pot hu hx ξ
      rw [inner_axis, PiLp.sub_apply] at he
      exact he.mul (((hψ.differentiable one_ne_zero) (u t)).hasFDerivAt.comp_hasDerivAt t hu))
  simp only [Pi.add_apply, integral_add h2i h3i] at h4
  exact eq_neg_of_add_eq_zero_right h4

private theorem pot_decay (hξ : ‖ξ‖ = 1) (x : Vec) : |pot ξ x| ≤ 8 / R x ^ 2 := by
  have hp := R_pos x
  rw [pot, abs_mul]
  refine (mul_le_mul ((abs_sub _ _).trans (add_le_add (k_decay x 3) (a_decay x)))
    (z_le_R hξ x) (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp; ring)

private theorem pot_memLp_two (hξ : ‖ξ‖ = 1) : MemLp (pot ξ) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (pot_continuous ξ).aestronglyMeasurable]
  refine integrable_decay (n := 4) (C := 64) (by decide) (by norm_num)
    ((pot_continuous ξ).norm.pow 2).aestronglyMeasurable (fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (pot_decay hξ x) 2).trans ?_
  rw [div_pow, ← pow_mul]
  norm_num


end CriticalNS.Hill

end Shard_HillMass

section Shard_RadialMass

/-! Radial integrals of the three-dimensional velocity and its first derivatives, retaining the exact logarithmic term and finite-radius corrections. -/

namespace CriticalNS.Chart

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff RealInnerProductSpace

open scoped Real

variable {a r t : ℝ}

@[expose] def tail (a : ℝ) (j : ℕ) (r : ℝ) := a^3 / (a+r)^j

theorem tail_continuous (ha : 0 < a) (j : ℕ) :
    ContinuousOn (tail a j) (Ici 0) := by
  unfold tail
  exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow j)
    (fun x hx => pow_ne_zero _ (add_pos_of_pos_of_nonneg ha hx).ne')

private theorem ratio_deriv (ha : 0 < a) (ht : 0 ≤ t) :
    HasDerivAt (fun s => s/(a+s)) (a/(a+t)^2) t := by
  convert (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add a) (by positivity) using 1
  ring

private theorem mass_primitive (ha : 0 < a) (ht : 0 ≤ t) :
    HasDerivAt (fun s => a^3 * (Real.log (a+s) - s/(a+s) - (s/(a+s))^2/2))
      (t^2 * tail a 3 t) t := by
  have h := ratio_deriv ha ht
  have hl := ((hasDerivAt_id' t).const_add a).log (by positivity)
  convert ((hl.sub h).sub ((h.pow 2).div_const 2)).const_mul (a^3) using 1
  unfold tail
  have hpos := add_pos_of_pos_of_nonneg ha ht
  norm_num
  field_simp
  ring

private theorem grad_primitive (ha : 0 < a) (ht : 0 ≤ t) :
    HasDerivAt (fun s => a^2/3 * (s/(a+s))^3) (t^2 * tail a 4 t) t := by
  convert ((ratio_deriv ha ht).pow 3).const_mul (a^2/3) using 1
  unfold tail
  have hpos := add_pos_of_pos_of_nonneg ha ht
  norm_num
  field_simp

private theorem radial_integrable (ha : 0 < a) (hr : 0 ≤ r) (j : ℕ) :
    IntervalIntegrable (fun t => t^2 * tail a j t) volume 0 r := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hr]
  exact (continuousOn_id.pow _).mul ((tail_continuous ha j).mono Icc_subset_Ici_self)

private theorem radial_mass (ha : 0 < a) (hr : 0 ≤ r) :
    (∫ t in (0:ℝ)..r, t^2 * tail a 3 t) =
      a^3 * (Real.log ((a+r)/a) - r/(a+r) - (r/(a+r))^2/2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => mass_primitive ha ((uIcc_of_le hr ▸ hx : x ∈ Icc 0 r).1))
    (radial_integrable ha hr 3), Real.log_div (by positivity) ha.ne']
  simp only [add_zero, zero_div, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  ring

private theorem radial_gradient (ha : 0 < a) (hr : 0 ≤ r) :
    (∫ t in (0:ℝ)..r, t^2 * tail a 4 t) = a^2/3 * (r/(a+r))^3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => grad_primitive ha ((uIcc_of_le hr ▸ hx : x ∈ Icc 0 r).1))
    (radial_integrable ha hr 4)]
  simp

private theorem radial_closedBall (f : ℝ → ℝ) (hr : 0 ≤ r) :
    (∫ x in Metric.closedBall (0 : Vec) r, f ‖x‖) = 4*π * ∫ t in (0:ℝ)..r, t^2 * f t := by
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet,
    intervalIntegral.integral_of_le hr, ← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
  have he : (Metric.closedBall (0 : Vec) r).indicator (fun x => f ‖x‖) =
      (fun x : Vec => (Iic r).indicator f ‖x‖) := by
    funext x
    simp only [indicator, Metric.mem_closedBall, dist_zero_right, mem_Iic]
  rw [he, Hill.radial_integral ((Iic r).indicator f)]
  refine congrArg (fun z : ℝ => 4*π*z) (setIntegral_congr_fun measurableSet_Ioi ?_)
  intro t _
  by_cases ht : t ∈ Iic r <;> simp [ht]

theorem ball_mass (ha : 0 < a) (hr : 0 ≤ r) :
    (∫ x in Metric.closedBall (0 : Vec) r, tail a 3 ‖x‖) =
    4*π * (a^3 * (Real.log ((a+r)/a) - r/(a+r) - (r/(a+r))^2/2)) := by
  rw [radial_closedBall _ hr, radial_mass ha hr]

theorem ball_gradient (ha : 0 < a) (hr : 0 ≤ r) :
    (∫ x in Metric.closedBall (0 : Vec) r, tail a 4 ‖x‖) =
    4*π * (a^2/3 * (r/(a+r))^3) := by
  rw [radial_closedBall _ hr, radial_gradient ha hr]

private theorem ball_mass_le (ha : 0 < a) (hr : 0 ≤ r) :
    (∫ x in Metric.closedBall (0 : Vec) r, tail a 3 ‖x‖) ≤
    4*π * (a^3 * Real.log ((a+r)/a)) := by
  rw [ball_mass ha hr]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

private theorem ball_gradient_le (ha : 0 < a) (hr : 0 ≤ r) :
    (∫ x in Metric.closedBall (0 : Vec) r, tail a 4 ‖x‖) ≤ 4*π * (a^2/3) := by
  rw [ball_gradient ha hr]
  have h : r/(a+r) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) h)) (by positivity)


end CriticalNS.Chart

end Shard_RadialMass
