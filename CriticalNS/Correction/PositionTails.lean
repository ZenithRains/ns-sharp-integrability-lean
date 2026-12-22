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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orbit Probability Laws, Convolution Tails, Prior Interactions, and Radius Windows

Monograph chapter `CriticalNS.Correction.PositionTails` consolidating 15 topological layer sections.
-/

public section
noncomputable section

section Shard_OrbitLaw

/-! A single option uses all 24 rotated copies simultaneously; the selection probability is divided by 24, with the remaining mass assigned to the empty primary option.
Compensatory directions are sampled after choosing the primary type, and the empty primary option samples according to its own compensatory amplitude. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Directions ChoiceSpace
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

@[expose] def orbitLaw (μ : Measure X) (o : X) := completeLaw ((24 : ℝ≥0∞)⁻¹ • μ) o

instance orbit_probability (μ : Measure X) [IsProbabilityMeasure μ] (o : X) :
    IsProbabilityMeasure (orbitLaw μ o) := by
  apply completeLaw_probability
  rw [smul_apply,smul_eq_mul,measure_univ,mul_one]
  exact ENNReal.inv_le_one.mpr (by norm_num)

section Orbit
variable [TopologicalSpace X] {q : X → Residual}
omit [MeasurableSpace X] in
private theorem continuous_orbit (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (φ : SpatialTest) : Continuous fun x => residualOrbit (q x) φ := by
  simp only [residualOrbit_apply, LinearMap.sum_apply,pushResidual_apply]
  exact continuous_finsetSum _ fun _ _ => hc _

variable [OpensMeasurableSpace X] [CompactSpace X] [IsProbabilityMeasure μ]

private theorem orbit_integral (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ) (φ : SpatialTest) :
    (∫ x, residualOrbit (q x) φ ∂μ) = residualOrbit (meanResidual μ q hc) φ := by
  simp only [residualOrbit_apply,LinearMap.sum_apply,pushResidual_apply,mean_apply]
  rw [integral_finsetSum]
  exact fun _ _ => (hc _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem orbitLaw_mean {o : X} (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (ho : q o = 0) (φ : SpatialTest) :
    (∫ x, residualOrbit (q x) φ ∂orbitLaw μ o) = residualAverage (meanResidual μ q hc) φ := by
  have hi : Integrable (fun x => residualOrbit (q x) φ) μ :=
    (continuous_orbit hc φ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [orbitLaw,completeLaw_integral o (continuous_orbit hc φ).stronglyMeasurable
    (hi.smul_measure (by simp)),ho,map_zero,LinearMap.zero_apply,smul_zero,add_zero,
    integral_smul_measure,orbit_integral hc,ENNReal.toReal_inv,residualAverage,
    LinearMap.smul_apply,LinearMap.smul_apply]
  norm_num

private theorem orbit_zero (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    (hz : ∀ φ : SpatialTest, (∫ x, q x φ ∂μ) = 0) (φ : SpatialTest) :
    (∫ x, residualOrbit (q x) φ ∂μ) = 0 := by
  have h : meanResidual μ q hc = 0 := by ext ψ; exact hz ψ
  rw [orbit_integral hc,h,map_zero, LinearMap.zero_apply]

variable [SecondCountableTopology X] {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y]
    [CompactSpace Y] [SecondCountableTopology Y] [OpensMeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν]

private theorem attach_mean (hc : ∀ φ : SpatialTest, Continuous fun x => q x φ)
    {u : X × Y → Residual} (hu : ∀ φ : SpatialTest, Continuous fun p => u p φ)
    (hz : ∀ x (φ : SpatialTest), (∫ y, u (x,y) φ ∂ν) = 0) (φ : SpatialTest) :
    (∫ p, (q p.1 + u p) φ ∂μ.prod ν) = ∫ x, q x φ ∂μ := by
  have hi : Integrable (fun p : X × Y => u p φ) (μ.prod ν) :=
    (hu φ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun p : X × Y => q p.1 φ) (μ.prod ν) :=
    ((hc φ).comp continuous_fst).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [LinearMap.add_apply]
  rw [integral_add hj hi,integral_prod _ hj,integral_prod _ hi]
  simp [hz]

end Orbit


end CriticalNS.Scheme

end Shard_OrbitLaw

section Shard_PositionTail

/-!
Spatial tail terms for initial-position multipliers. Weight transfer requires only that the two sets be separated by at least ρ,
retaining d⁻ᵏ and (1 + ρ/d)⁻ᵖ for arbitrary coordinate derivatives and integer decay orders.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Damped Set
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Torus} {f : Torus → E} {K w : Torus → ℝ} {B D d d₀ ρ : ℝ}
  {s : Set Torus} {F : TensorField}

private theorem weighted_kernel_tail (hK : Continuous K) (hw : Continuous w) (hp : ∀ x, 0 ≤ w x)
    (hs : MeasurableSet s) (hb : ∀ x ∈ s, B ≤ w x) :
    (∫ x in s, |K x| ∂dx) * B ≤ ∫ x, |K x| * w x ∂dx := by
  have hi := (hK.abs.mul hw).integrable_of_hasCompactSupport (μ := dx) (.of_compactSpace _)
  have hj := (hK.abs.mul continuous_const).integrable_of_hasCompactSupport
    (μ := dx.restrict s) (f := fun x => |K x| * B) (.of_compactSpace _)
  rw [← integral_mul_const]
  exact (setIntegral_mono_on hj hi.integrableOn hs (fun x hx =>
    mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg _))).trans
    (setIntegral_le_integral hi (ae_of_all _ fun x => mul_nonneg (abs_nonneg _) (hp x)))

private theorem weighted_convolution_tail [SFinite μ] (hK : Continuous K)
    (hw : Continuous w) (hp : ∀ x, 0 ≤ w x) (hf : Integrable f μ)
    (hB : 0 ≤ B) (hs : MeasurableSet s) (hb : ∀ x ∈ s, ∀ y, f y ≠ 0 → B ≤ w (x-y)) :
    (∫ x in s, ‖∫ y, K (x-y) • f y ∂μ‖ ∂dx) * B ≤
      (∫ z, |K z| * w z ∂dx) * ∫ y, ‖f y‖ ∂μ := by
  have hi := (integrable_smul_prod (hK.mul hw) hf).norm.integral_prod_left
  have he := integral_norm_smul_prod (hK.mul hw) hf
  simp only [Pi.mul_apply, abs_mul, abs_of_nonneg (hp _)] at he
  rw [← integral_mul_const, ← he]
  refine le_trans ?_ (setIntegral_le_integral (s := s) hi
    (ae_of_all _ fun _ => integral_nonneg fun _ => norm_nonneg _))
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (norm_nonneg _) hB)
    hi.integrableOn ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  refine (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) hB).trans ?_
  rw [← integral_mul_const]
  refine integral_mono ((integrable_smul_convolution hK hf x).norm.mul_const _)
    (integrable_smul_convolution (hK.mul hw) hf x).norm fun y => ?_
  by_cases hy : f y = 0
  · simp [hy]
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp _)]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb x hx y hy) (abs_nonneg _)) (norm_nonneg _)

@[expose] def positionMoment (p : ℕ) (js : List Axis) : ℝ :=
  max (kernelMoment (derivsProfile js lowProfile) p) (kernelMoment (derivsProfile js bandProfile) p)

theorem positionMoment_nonneg (p : ℕ) (js : List Axis) : 0 ≤ positionMoment p js :=
  (kernelMoment_nonneg _ _).trans (le_max_left _ _)

private theorem weighted_position (hD : 0 < D) (h₀ : 0 < d₀) (j p : ℕ) (js : List Axis) :
    (∫ x, |partials js (kernel (positionSymbol D d₀ j)) x| *
      (1 + flatDist x 0 / (wavelength d₀ j / D))^p ∂dx) ≤
      positionMoment p js / (wavelength d₀ j / D)^js.length := by
  cases j with
  | zero =>
    simp only [positionSymbol_zero, wavelength, pow_zero, div_one]
    exact (weighted_partialXs_low (div_pos h₀ hD) p js).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  | succ j =>
    rw [positionSymbol_succ]
    have hd := wavelength_pos h₀ (j+1)
    exact (weighted_partialXs_band (div_pos hd hD) p js).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

private theorem position_weight_le (hd : 0 < d) (hρ : 0 ≤ ρ) {x : Torus}
    (hx : ρ ≤ D * flatDist x 0) (p : ℕ) :
    (1 + ρ/d)^p ≤ (1 + flatDist x 0 / (d/D))^p := by
  rw [div_div_eq_mul_div, mul_comm (flatDist x 0)]
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add_right (div_le_div_of_nonneg_right hx hd.le) _) _

private theorem positionKernel_derivative_tail (hD : 0 < D) (h₀ : 0 < d₀) (hρ : 0 ≤ ρ)
    (j p : ℕ) (js : List Axis) :
    (∫ x in {x | ρ ≤ D * flatDist x 0}, |partials js (kernel (positionSymbol D d₀ j)) x| ∂dx) ≤
      positionMoment p js / (wavelength d₀ j / D)^js.length / (1 + ρ / wavelength d₀ j)^p := by
  have hd := wavelength_pos h₀ j
  have hr := div_pos hd hD
  have hm := finite_positionSymbol hD h₀ j
  have hs : MeasurableSet {x | ρ ≤ D * flatDist x 0} :=
    measurableSet_le measurable_const (measurable_const.mul (continuous_flatDist 0).measurable)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (weighted_position hD h₀ j p js)
  refine weighted_kernel_tail (hm.smooth_kernel.partials js).continuous
    ((continuous_const.add ((continuous_flatDist 0).div_const _)).pow _) ?_ hs
    (fun _ hx => position_weight_le hd hρ hx p)
  exact fun _ => pow_nonneg (add_nonneg zero_le_one (div_nonneg (flatDist_nonneg _ _) hr.le)) _

private theorem positionKernel_tail (hD : 0 < D) (h₀ : 0 < d₀) (hρ : 0 ≤ ρ) (j p : ℕ) :
    (∫ x in {x | ρ ≤ D * flatDist x 0}, |kernel (positionSymbol D d₀ j) x| ∂dx) ≤
      positionMoment p [] / (1 + ρ / wavelength d₀ j)^p := by
  simpa only [partials_nil, List.length_nil, pow_zero, div_one] using
    positionKernel_derivative_tail hD h₀ hρ j p []

private theorem FiniteSymbol.partials_tensor {m : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m)
    (js : List Axis) (F : TensorField) :
    partialsTensor js (tensorMultiplier m F) = tensorMultiplier (derivsSymbol js m) F :=
  funext fun i => funext fun j => hm.partialXs_scalar js (F i j)

private theorem tensorMass_restrict_box (hD : 0 < D) (s : Set Torus) (F : TensorField) :
    tensorMass ((boxVolume D⁻¹).restrict s) F = D^3 * tensorMass (dx.restrict s) F := by
  rw [tensorMass, boxVolume, inv_pow, inv_inv, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, tensorMass]

private theorem positionBand_derivative_tail (hD : 0 < D) (h₀ : 0 < d₀) (hρ : 0 ≤ ρ)
    (hF : Integrable (tensorValue F) dx) (hs : MeasurableSet s)
    (hg : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → ρ ≤ D * flatDist x y)
    (j p : ℕ) (js : List Axis) :
    tensorMass ((boxVolume D⁻¹).restrict s) (physicalTensorPartial D js (positionBand D d₀ j F)) ≤
      positionMoment p js / (wavelength d₀ j)^js.length / (1 + ρ / wavelength d₀ j)^p *
        tensorMass (boxVolume D⁻¹) F := by
  have hd := wavelength_pos h₀ j
  have hr := div_pos hd hD
  have hm := finite_positionSymbol hD h₀ j
  have hb := weighted_position hD h₀ j p js
  rw [hm.partialXs_kernel] at hb
  have hg' (x : Torus) (hx : x ∈ s) (y : Torus) (hy : tensorValue F y ≠ 0) :
      (1 + ρ / wavelength d₀ j)^p ≤ (1 + flatDist (x-y) 0 / (wavelength d₀ j/D))^p :=
    position_weight_le hd hρ (by
      have he : flatDist (x-y) 0 = flatDist x y := by simpa only [sub_self] using flatDist_sub x y y
      rw [he]
      exact hg x hx y hy) _
  have he := weighted_convolution_tail (μ := dx) ((hm.derivs js).smooth_kernel.continuous)
    ((continuous_const.add ((continuous_flatDist 0).div_const _)).pow _)
    (fun _ => pow_nonneg (add_nonneg zero_le_one (div_nonneg (flatDist_nonneg _ _) hr.le)) _)
    hF (by positivity) hs hg'
  have ht := (le_div_iff₀ (by positivity : 0 < (1 + ρ / wavelength d₀ j)^p)).mpr
    (he.trans (mul_le_mul_of_nonneg_right hb (tensorMass_nonneg dx F)))
  rw [tensorMass_restrict_box hD, physicalTensorPartial, tensorMass_smul, positionBand,
    hm.partials_tensor, abs_of_pos (inv_pos.mpr (pow_pos hD _)), tensorMass_box hD]
  simp only [tensorMass, (hm.derivs js).tensor_eq_integral hF]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ (D^js.length)⁻¹)) (by positivity : 0 ≤ D^3)).trans_eq ?_
  rw [div_pow]
  field_simp

private theorem positionBand_tail (hD : 0 < D) (h₀ : 0 < d₀) (hρ : 0 ≤ ρ)
    (hF : Integrable (tensorValue F) dx) (hs : MeasurableSet s)
    (hg : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → ρ ≤ D * flatDist x y) (j p : ℕ) :
    tensorMass ((boxVolume D⁻¹).restrict s) (positionBand D d₀ j F) ≤
      positionMoment p [] / (1 + ρ / wavelength d₀ j)^p * tensorMass (boxVolume D⁻¹) F := by
  simpa only [physicalTensorPartial_nil, List.length_nil, pow_zero, div_one] using
    positionBand_derivative_tail hD h₀ hρ hF hs hg j p []

private theorem position_decay_uniform (h₀ : 0 < d₀) (h₂ : d₀ ≤ 2) (hρ : 0 ≤ ρ) (j p : ℕ) :
    positionMoment p [] / (1 + ρ / wavelength d₀ j)^p ≤
      2^p * positionMoment p [] / (1 + ρ)^p := by
  have hd := wavelength_pos h₀ j
  have h : 1 + ρ ≤ 2 * (1 + ρ / wavelength d₀ j) := by
    linarith [div_le_div_of_nonneg_left hρ hd ((wavelength_le h₀.le j).trans h₂)]
  have hp := positionMoment_nonneg p []
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2^p * positionMoment p [])
    (by positivity) (pow_le_pow_left₀ (by positivity) h p))
  rw [mul_pow, mul_div_mul_left _ _ (by positivity : (2:ℝ)^p ≠ 0)]

private theorem positionKernel_tail_uniform (hD : 0 < D) (h₀ : 0 < d₀) (h₂ : d₀ ≤ 2)
    (hρ : 0 ≤ ρ) (j p : ℕ) :
    (∫ x in {x | ρ ≤ D * flatDist x 0}, |kernel (positionSymbol D d₀ j) x| ∂dx) ≤
      2^p * positionMoment p [] / (1 + ρ)^p :=
  (positionKernel_tail hD h₀ hρ j p).trans (position_decay_uniform h₀ h₂ hρ j p)

private theorem positionBand_tail_uniform (hD : 0 < D) (h₀ : 0 < d₀) (h₂ : d₀ ≤ 2)
    (hρ : 0 ≤ ρ) (hF : Integrable (tensorValue F) dx) (hs : MeasurableSet s)
    (hg : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → ρ ≤ D * flatDist x y) (j p : ℕ) :
    tensorMass ((boxVolume D⁻¹).restrict s) (positionBand D d₀ j F) ≤
      2^p * positionMoment p [] / (1 + ρ)^p * tensorMass (boxVolume D⁻¹) F :=
  (positionBand_tail hD h₀ hρ hF hs hg j p).trans (mul_le_mul_of_nonneg_right
    (position_decay_uniform h₀ h₂ hρ j p) (tensorMass_nonneg _ _))

end CriticalNS.Fourier

end Shard_PositionTail

section Shard_PriorInteraction

/-! Product of the old small kernel and the new impulse: differentiate first, then select a controlled factor at each point. -/

namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff

open MeasureTheory Scale

variable {μ : Measure Torus} [IsFiniteMeasure μ] {u w : Torus → ℝ}
    {i : Axis} {x y : Torus} {a b d l F G M N P Q H J : ℝ}

@[expose] def NearBound (u : Torus → ℝ) (x : Torus) (l d a : ℝ) : Prop :=
  ∀ t, flatDist t x / l ≤ d/2 → |u t| ≤ a

theorem near_of_separated (hl : 0 < l) (hxy : l*d ≤ flatDist x y)
    (hu : FarBound u y l d a) : NearBound u x l d a := by
  intro t ht
  exact hu t (far_of_separated hl hxy (by linarith [(div_le_iff₀ hl).mp ht]))

private theorem contact_mass (hu : Continuous u) (hw : Continuous w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hnear : NearBound u x l d a) (hfar : FarBound w x l d b)
    (hM : mass μ u ≤ M) (hN : mass μ w ≤ N) :
    mass μ (u*w) ≤ a*N + b*M := by
  refine (mass_mul_le hu hw ha hb (fun t => ?_)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hN ha) (mul_le_mul_of_nonneg_left hM hb))
  exact (le_total (flatDist t x/l) (d/2)).imp (hnear t) (hfar t)

/-! The first two terms estimate the zeroth order, while the last four record separately the contributions where derivatives hit the old kernel or the new impulse. -/
private theorem contact_integral (hu : SmoothScalar u) (hw : SmoothScalar w)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (h₁ : NearBound u x l d H) (h₂ : NearBound (spatialD l i u) x l d J)
    (h₃ : FarBound w x l d F) (h₄ : FarBound (spatialD l i w) x l d G)
    (hM : mass μ u ≤ M) (hN : mass μ (spatialD l i u) ≤ N)
    (hP : mass μ w ≤ P) (hQ : mass μ (spatialD l i w) ≤ Q) :
    mass μ (u*w) + mass μ (spatialD l i (u*w)) ≤
      (H*P + F*M) + ((J*P + F*N) + (H*Q + G*M)) := by
  have hdu := spatialD_continuous hu l i
  have hdw := spatialD_continuous hw l i
  rw [spatialD_mul hu hw]
  exact add_le_add (contact_mass hu.continuous hw.continuous hH hF h₁ h₃ hM hP)
    ((mass_add_le (hdu.mul hw.continuous) (hu.continuous.mul hdw) μ).trans
      (add_le_add (contact_mass hdu hw.continuous hJ hF h₂ h₃ hN hP)
        (contact_mass hu.continuous hdw hH hG h₁ h₄ hM hQ)))

section
variable [CriticalNS.Scale.Exponents]

@[expose] def priorScale (b H J F G M N P Q : ℝ) :=
  (H*P + F*M)*b^(-smallPriorVelDecay) +
    ((J*P*b^(-smallPriorGradDecay) + F*N*b^(-smallPriorSlopeDecay)) +
    (H*Q*b^(-smallPriorDecay) + G*M*b^(-smallPriorGradDecay)))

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
  have ht := τ_pos hb
  refine (contact_integral hu hw (by positivity) (by positivity) (by positivity) (by positivity)
    h₁ h₂ h₃ h₄ hM hN hP hQ).trans (le_of_eq ?_)
  have ⟨h₁',h₂',h₃',h₄',h₅',h₆'⟩ := prior_new_exponents hb
  unfold priorScale
  rw [add_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_))
  · rw [← h₁']; ring
  · rw [← h₂']; ring
  · rw [← h₅']; ring
  · rw [← h₆']; ring
  · rw [← h₃']; ring
  · rw [← h₄']; ring

theorem priorScale_le (hb : 1 ≤ b)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hP : 0 ≤ P) :
    priorScale b H J F G M N P Q ≤
      (H*P + F*M + ((J*P + F*N) + (H*Q + G*M))) * b^(-smallPriorDecay) := by
  have aux {a v : ℝ} (ha : 0 ≤ a) (hv : smallPriorDecay ≤ v) :
      a * b^(-v) ≤ a * b^(-smallPriorDecay) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb (neg_le_neg hv)) ha
  unfold priorScale
  rw [add_mul (H*P + F*M), add_mul (J*P + F*N), add_mul (J*P), add_mul (H*Q)]
  exact add_le_add (aux (by positivity) Scale.smallPriorDecay_le_velDecay)
    (add_le_add (add_le_add (aux (by positivity) Scale.smallPriorDecay_le_gradDecay)
      (aux (by positivity) Scale.smallPriorDecay_le_slopeDecay))
      (add_le_add le_rfl (aux (by positivity) Scale.smallPriorDecay_le_gradDecay)))

end

/-- Uses only the uniform bound 1 on the correction field; derivatives falling on the impulse carry no extra power margin. -/
theorem correction_integral (hu : SmoothScalar u) (hw : SmoothScalar w) (hb : 1 ≤ b)
    (hP : 0 ≤ P) (hu₀ : ∀ t, |u t| ≤ 1) (hu₁ : ∀ t, |spatialD l i u t| ≤ 1)
    (hw₀ : mass μ w ≤ P*τ b) (hw₁ : mass μ (spatialD l i w) ≤ Q*b^(-(1/2:ℝ))) :
    mass μ (w*u) + mass μ (spatialD l i (w*u)) ≤
      (2*P + Q)*b^(-(1/2:ℝ)) := by
  have hh := bounded_partner hw hu hu₀ hu₁ zero_le_one zero_le_one hw₀ hw₁
  have ht : τ b ≤ b^(-(1/2:ℝ)) := by
    rw [τ_rpow (by linarith : 0 < b)]
    exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
  linarith [mul_le_mul_of_nonneg_left ht hP]

theorem drift_exponents [CriticalNS.Scale.Exponents] (hb : 0 < b) :
    b^driftVelExp*τ b = b^(-driftEnergyDecay) ∧
    b^driftGradExp*τ b = b^(-driftForceDecay) ∧
    b^driftVelExp*τ b / separation b = b^(-driftSepDecay) := by
  rw [τ_rpow hb, separation, ← Real.rpow_add hb, ← Real.rpow_add hb, ← Real.rpow_sub hb]
  refine ⟨?_, ?_, ?_⟩ <;>
    (congr 1; dsimp only [driftVelExp, driftGradExp, driftEnergyDecay, driftForceDecay,
      driftSepDecay, separationExp, timeStepExp]; ring)


end CriticalNS.Pulse

end Shard_PriorInteraction

section Shard_ProductTail

/-! Tail mass of the product weight: integrate in one dimension first and slice by coordinates, avoiding a coarse three-dimensional isotropic bound. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

@[expose] def powerWeight (x : ℝ) := ((1+x^2)^6)⁻¹

private theorem powerWeight_pos (x : ℝ) : 0 < powerWeight x := by unfold powerWeight; positivity

private theorem powerWeight_integrable : Integrable powerWeight := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
    (r := 12) (by norm_num)
  have he (x : ℝ) : ((1:ℝ) + ‖x‖ ^ 2) ^ (-(12:ℝ) / 2) = powerWeight x := by
    rw [Real.norm_eq_abs, sq_abs, show -(12:ℝ)/2 = -((6:ℕ):ℝ) by norm_num,
      Real.rpow_neg (by positivity),Real.rpow_natCast]
    rfl
  simp_rw [he] at h
  exact h

private theorem powerWeight_tail {r : ℝ} (hr : 0 < r) :
    (∫ x in {x : ℝ | r ≤ |x|}, powerWeight x) ≤ 2 / (11 * r^11) := by
  have hle : (∫ x in Ioi r, powerWeight x) ≤ 1/(11*r^11) := by
    have hg : IntegrableOn (fun x : ℝ => x ^ (-12:ℝ)) (Ioi r) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hr
    calc
      _ ≤ ∫ x in Ioi r, x ^ (-12:ℝ) := by
        apply setIntegral_mono_on powerWeight_integrable.integrableOn hg measurableSet_Ioi
        intro x hx
        have h := hr.trans hx
        rw [show (-12:ℝ) = -((12:ℕ):ℝ) by norm_num,Real.rpow_neg h.le,Real.rpow_natCast]
        refine inv_anti₀ (by positivity) ?_
        rw [show x^12 = (x^2)^6 by ring]
        exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) _
      _ = _ := by
        rw [integral_Ioi_rpow_of_lt (by norm_num) hr,show (-12:ℝ)+1 = -((11:ℕ):ℝ) by norm_num,
          Real.rpow_neg hr.le, Real.rpow_natCast]
        push_cast
        field_simp
  have he : {x : ℝ | r ≤ |x|} = Iic (-r) ∪ Ici r := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs, le_neg, or_comm]
  have hneg : (∫ x in Iic (-r), powerWeight x) = ∫ x in Ioi r, powerWeight x := by
    have h := integral_comp_neg_Iic (-r) powerWeight
    simpa [powerWeight] using h
  have hd : Disjoint (Iic (-r)) (Ici r) := Set.disjoint_left.mpr (fun x hx hy =>
    (show ¬ r ≤ -r by linarith) (le_trans hy hx))
  rw [he, setIntegral_union hd measurableSet_Ici powerWeight_integrable.integrableOn
    powerWeight_integrable.integrableOn,hneg,integral_Ici_eq_integral_Ioi]
  exact (add_le_add hle hle).trans_eq (by ring)

private theorem slab_integral {w : ℝ → ℝ} (i : Axis) {S : Set ℝ} (hs : MeasurableSet S) :
    (∫ x in {x : Vec | x i ∈ S}, ∏ j, w (x j)) = (∫ t in S, w t) * (∫ t, w t)^2 := by
  let e : Vec ≃ᵐ (Axis → ℝ) := (PiLp.homeomorph 2 (fun _ : Axis => ℝ)).toMeasurableEquiv
  have h1 : (∫ x in {x : Vec | x i ∈ S}, ∏ j, w (x j)) =
      ∫ y : Axis → ℝ in {y | y i ∈ S}, ∏ j, w (y j) :=
    (PiLp.volume_preserving_ofLp (Axis)).setIntegral_preimage_emb e.measurableEmbedding
      (fun y : Axis → ℝ => ∏ j, w (y j)) {y : Axis → ℝ | y i ∈ S}
  have hms : MeasurableSet {y : Axis → ℝ | y i ∈ S} := hs.preimage (measurable_pi_apply i)
  rw [h1, ← integral_indicator hms]
  let f : Axis → ℝ → ℝ := fun j => if j = i then S.indicator w else w
  have h2 : ({y : Axis → ℝ | y i ∈ S}).indicator (fun y => ∏ j, w (y j)) =
      fun y => ∏ j, f j (y j) := by
    ext y
    by_cases hy : y i ∈ S
    · rw [indicator_of_mem (show y ∈ {y | y i ∈ S} from hy)]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp [f]
      split_ifs with hji
      · subst hji
        exact (indicator_of_mem hy w).symm
      · rfl
    · rw [indicator_of_notMem (show y ∉ {y | y i ∈ S} from hy)]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [f, indicator_of_notMem hy]
  rw [h2, integral_fintype_prod_volume_eq_prod]
  rw [Fin.prod_univ_three]
  fin_cases i <;> simp [f, integral_indicator hs] <;> ring


private theorem radial_union {r : ℝ} (hr : 0 < r) {f : Vec → ℝ} (hf : Integrable f)
    (hp : ∀ x, 0 ≤ f x) :
    (∫ x in {x : Vec | Real.sqrt 3 * r ≤ ‖x‖}, f x) ≤
      ∑ i : Axis, ∫ x in {x : Vec | r ≤ |x i|}, f x := by
  let A := {x : Vec | Real.sqrt 3 * r ≤ ‖x‖}
  let B (i : Axis) := {x : Vec | r ≤ |x i|}
  have hA : MeasurableSet A := (isClosed_le continuous_const continuous_norm).measurableSet
  have hB (i : Axis) : MeasurableSet (B i) :=
    (isClosed_le continuous_const (continuous_abs.comp (PiLp.continuous_apply 2 _ i))).measurableSet
  have hcover (x : Vec) (hx : x ∈ A) : ∃ i, x ∈ B i := by
    by_contra! hn
    have ht : ∑ i, ‖x i‖^2 < ∑ _ : Axis, r^2 := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
      exact pow_lt_pow_left₀ (by rw [Real.norm_eq_abs]; exact lt_of_not_ge (hn i)) (norm_nonneg _) two_ne_zero
    rw [← EuclideanSpace.norm_sq_eq, Finset.sum_const, Finset.card_univ] at ht
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt 3 * r) hx 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at h
    exact ht.not_ge (by simpa [Axis] using h)
  change (∫ x in A, f x) ≤ ∑ i : Axis, ∫ x in B i, f x
  simp_rw [← integral_indicator hA, ← integral_indicator (hB _)]
  have hi (i) : Integrable ((B i).indicator f) := hf.indicator (hB i)
  rw [← integral_finsetSum _ fun i _ => hi i]
  apply integral_mono (hf.indicator hA) (integrable_finsetSum _ fun i _ => hi i)
  intro x
  have hn (i : Axis) (_ : i ∈ Finset.univ) : 0 ≤ (B i).indicator f x :=
    indicator_nonneg (fun y _ => hp y) x
  by_cases hx : x ∈ A
  · obtain ⟨i,hi'⟩ := hcover x hx
    rw [indicator_of_mem hx, ← indicator_of_mem hi' f]
    exact Finset.single_le_sum hn (Finset.mem_univ i)
  · rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg hn

@[expose] def tailCost : ℝ := 3*(2/11)*(Real.sqrt 3)^11*(∫ t, powerWeight t)^2

theorem tailCost_nonneg : 0 ≤ tailCost := by unfold tailCost; positivity

private theorem product_tail {r : ℝ} (hr : 0 < r) :
    (∫ x in {x : Vec | r ≤ ‖x‖}, decayWeight x 6) ≤ tailCost/r^11 := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have h := radial_union (div_pos hr h3) (decayWeight_integrable (by decide : 3 < 2*6))
    (fun x => (decayWeight_pos x 6).le)
  rw [mul_div_cancel₀ _ h3.ne'] at h
  have hs : MeasurableSet {x : ℝ | r/Real.sqrt 3 ≤ |x|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have he (i : Axis) : (∫ x in {x : Vec | r/Real.sqrt 3 ≤ |x i|}, decayWeight x 6) =
      (∫ t in {x : ℝ | r/Real.sqrt 3 ≤ |x|}, powerWeight t) * (∫ t, powerWeight t)^2 := by
    simpa only [decayWeight,one_div,powerWeight] using! slab_integral (w := powerWeight) i hs
  apply h.trans
  simp_rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (powerWeight_tail (div_pos hr h3)) (sq_nonneg _)) (Nat.cast_nonneg _)).trans_eq
  norm_num [Axis,tailCost]
  field_simp
  ring

theorem upperMass_nonneg : 0 ≤ upperMass := integral_nonneg fun y =>
  mul_nonneg (seed_nonneg y) (by positivity)

private theorem positiveKernel_tail {r : ℝ} (hr : 0 < r) :
    (∫ x in {x : Vec | r ≤ ‖x‖}, positiveKernel x) ≤ upperMass * tailCost/r^11 := by
  have h := decayWeight_integrable (by decide : 3 < 2*6)
  apply (integral_mono kernel_integrable.integrableOn (h.const_mul upperMass).integrableOn
    fun x => (kernel_comparison x).2.2.2).trans
  rw [integral_const_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (product_tail hr) upperMass_nonneg

end CriticalNS.Scheme

end Shard_ProductTail

section Shard_OrbitOptions

/-! Full options in §5. The compensatory amplitude depends only on the discrete primary type; position and continuous orientation do not enter amplitude selection. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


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

private theorem option_equivariant (hab : a ≤ b) (hA : ∀ i, Continuous (A i))
    (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b) (D γ Q τ R : ℝ) (d : ι → ℝ)
    (o : OptionSpace ι) : EquivariantResidual (orbitOption hab hA hac D γ Q τ R d o) :=
  residualOrbit_equivariant _

variable [TopologicalSpace ι] [DiscreteTopology ι]
    (hab : a ≤ b) (hA : ∀ i, Continuous (A i)) (hac : ∀ i, AbsolutelyContinuousOnInterval (A i) a b)
    (ha : ∀ i, A i a = 0) (hb : ∀ i, A i b = 0)

include ha hb in
private theorem compensation_continuous (D R : ℝ) (φ : SpatialTest) :
    Continuous fun o => compensation hab hA hac D R o φ := by
  have hi : Continuous (fun p : (Unit ⊕ ι) × UnitVector =>
      radialImpulse hab (hA p.1) (hac p.1) D R p.2 φ) :=
    continuous_prod_of_discrete_left.mpr fun i =>
      radialImpulse_continuous hab (hA i) (hac i) (ha i) (hb i) D R φ
  exact hi.comp ((kind_continuous.comp continuous_fst).prodMk continuous_snd)

include ha hb in
theorem option_continuous (D γ Q τ R : ℝ) (d : ι → ℝ) (φ : SpatialTest) :
    Continuous fun o => orbitOption hab hA hac D γ Q τ R d o φ := by
  apply continuous_orbit _ φ
  intro ψ
  exact ((primarySource_continuous D γ Q τ d ψ).comp continuous_fst).add
    (compensation_continuous hab hA hac ha hb D R ψ)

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
  have hz (o : Primary ι) (ψ : SpatialTest) :
      (∫ y, residualOrbit (compensation hab hA hac D R (o,y)) ψ ∂sphereLaw) = 0 :=
    orbit_zero (q := fun y => compensation hab hA hac D R (o,y))
      (fun χ => (hu χ).comp (continuous_const.prodMk continuous_id))
      (radialImpulse_zero hab (hA (kind o)) (hac (kind o)) D R) ψ
  simp only [orbitOption,map_add,optionLaw]
  exact (attach_mean (μ := orbitLaw μ blank) (q := fun p => residualOrbit (primarySource D γ Q τ d p))
    (u := fun p => residualOrbit (compensation hab hA hac D R p)) (continuous_orbit hc)
    (continuous_orbit hu) hz φ).trans (orbitLaw_mean hc rfl φ)


end CriticalNS.Scheme

end Shard_OrbitOptions

section Shard_PlacementScale

/-! Exact exponents for orbit placement, using only the lower bound on dyadic cell length and retaining the relative travel of the old orbit. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse

variable (pace : Pace)

open Set Filter
open scoped Topology ContDiff

open Scale

variable {b ℓ α θ σ H C D P Q : ℝ}

private theorem placement_powers (hb : 0 < b) (a c : ℝ) (j k : ℕ) :
    (b^(-a))^j / (b^(-c))^k = b^(-a*j + c*k) := by
  rw [← Real.rpow_mul_natCast hb.le, ← Real.rpow_mul_natCast hb.le, ← Real.rpow_sub hb]
  congr 1
  ring

private theorem placement_constraints (a c : ℝ) :
    (-2*a + 3*c < 0 ∧ -a + c < 0 ∧ -(11/20:ℝ) < -a) ↔
    (3*c < 2*a ∧ c < a ∧ a < 11/20) := by
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

private theorem exclusion_scales (hb : 0 < b) (hℓ : b ^ (-γ₂) ≤ ℓ) :
    separation b ^ 2 / ℓ ^ 3 ≤ b ^ (-pairExclusionDecay) ∧
    separation b ^ 3 / ℓ ^ 3 ≤ b ^ (-tripleExclusionDecay) ∧
    separation b / ℓ ≤ b ^ (-placementStressDecay) ∧
    separation b / ℓ ^ 2 ≤ b ^ (-placementForceDecay) := by
  have aux (j k : ℕ) : separation b ^ j / ℓ ^ k ≤ b ^ (-separationExp * j + γ₂ * k) := by
    rw [← placement_powers hb]
    exact div_le_div_of_nonneg_left (pow_nonneg (separation_pos hb).le _) (by positivity)
      (pow_le_pow_left₀ (by positivity) hℓ _)
  refine ⟨(aux 2 3).trans_eq (by congr 1; unfold pairExclusionDecay separationExp; push_cast; ring),
    (aux 3 3).trans_eq (by congr 1; unfold tripleExclusionDecay separationExp; push_cast; ring),
    ?_, ?_⟩
  · simpa only [pow_one] using
      (aux 1 1).trans_eq (by congr 1; unfold placementStressDecay separationExp; push_cast; ring)
  · simpa only [pow_one] using
      (aux 1 2).trans_eq (by congr 1; unfold placementForceDecay separationExp; push_cast; ring)

@[expose] def commonDistanceCost (ℓ d H C p q : ℝ) :=
  Rotations.uniformCost C p q H ℓ d d

private theorem placementCost_fine (hb : 0 < b) (hℓ : b ^ (-γ₂) ≤ ℓ)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    commonDistanceCost ℓ (3 * separation b) H C P Q ≤
      729 * Q * H * b ^ (-pairExclusionDecay) + 2187 * Q * b ^ (-tripleExclusionDecay) +
      3 * (C + 384 * P) * b ^ (-placementStressDecay) := by
  obtain ⟨h₁, h₂, h₃, _⟩ := exclusion_scales hb hℓ
  have h := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 729 * Q * H))
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2187 * Q)))
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 3 * (C + 384 * P)))
  exact le_trans (le_of_eq (by unfold commonDistanceCost Rotations.uniformCost; ring)) h

/-! Any strictly positive power margin uniformly absorbs any fixed real power of m. -/
private theorem placement_small (hH : 0 ≤ H) (hC : 0 ≤ C) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (k : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ p q : ℝ,
      (pace.B N n) ^ (-γ₂) ≤ ℓ → 0 ≤ p → p ≤ P → 0 ≤ q → q ≤ Q * m N n ^ k →
      commonDistanceCost ℓ (3 * separation (pace.B N n)) H C p q < 1 := by
  have h₁ := pace.polynomial_rpow_lt pairExclusionDecay_pos
    (by positivity : 0 ≤ 729 * Q * H) k (by norm_num : (0 : ℝ) < 1 / 3)
  have h₂ := pace.polynomial_rpow_lt tripleExclusionDecay_pos
    (by positivity : 0 ≤ 2187 * Q) k (by norm_num : (0 : ℝ) < 1 / 3)
  have h₃ := pace.polynomial_rpow_lt placementStressDecay_pos
    (by positivity : 0 ≤ 3 * (C + 384 * P)) 0 (by norm_num : (0 : ℝ) < 1 / 3)
  filter_upwards [h₁, h₂, h₃] with N h₁ h₂ h₃
  intro n ℓ p q hℓ hp hp' hq hq'
  have hb := pace.B_pos N n
  apply lt_of_le_of_lt (placementCost_fine hb hℓ hH hC hp hq)
  have u : 729 * q * H * (pace.B N n) ^ (-pairExclusionDecay) < 1 / 3 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by positivity)) (h₁ n)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' (by norm_num : (0 : ℝ) ≤ 729))
      hH).trans (le_of_eq (by ring))
  have v : 2187 * q * (pace.B N n) ^ (-tripleExclusionDecay) < 1 / 3 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by positivity)) (h₂ n)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hq' (by norm_num)
  have w : 3 * (C + 384 * p) * (pace.B N n) ^ (-placementStressDecay) < 1 / 3 := by
    have hh := h₃ n
    rw [Real.rpow_zero, mul_one] at hh
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hh
  linarith

theorem drift_small (hC : 0 ≤ C) (k : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      C * m N n ^ k * (pace.B N n)^driftVelExp * τ (pace.B N n) < separation (pace.B N n) := by
  filter_upwards [pace.polynomial_rpow_lt Scale.driftSepDecay_pos hC k zero_lt_one] with N hN
  intro n
  rw [mul_assoc, ← div_lt_one (separation_pos (pace.B_pos N n)), mul_div_assoc,
    (drift_exponents (pace.B_pos N n)).2.2]
  exact hN n
/-- Counted with 5 new neighbors and at most 6n old neighbors per window;
H corresponds to the sum of the two velocity norms times τ in normalized time. -/
theorem window_cost_small (hC : 0 ≤ C) (hH : 0 ≤ H) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ : ℝ, (pace.B N n)^(-γ₂) ≤ ℓ →
      Rotations.uniformCost C 5 (6*n) (4*H/3) ℓ
        (3*separation (pace.B N n)) (3*separation (pace.B N n)) < 1 := by
  filter_upwards [placement_small (pace := pace) (by positivity : 0 ≤ 4*H/3) hC
    (by norm_num : (0:ℝ) ≤ 5) (by norm_num : (0:ℝ) ≤ 6) 1] with N hN
  intro n ℓ hℓ
  exact hN n ℓ 5 (6*n) hℓ (by norm_num) le_rfl (by positivity)
    (by rw [Real.rpow_one, m]; linarith [(Nat.cast_nonneg (α := ℝ) N)])

private theorem placement_parameters (hC : 0 ≤ C) (hH : 0 ≤ H) (hD : 0 ≤ D) (k : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ ℓ : ℝ, (pace.B N n)^(-γ₂) ≤ ℓ →
      Rotations.uniformCost C 5 (6*n) (4*H/3) ℓ
        (3*separation (pace.B N n)) (3*separation (pace.B N n)) < 1 ∧
      4 * τ (pace.B N n) / 3 * (D * m N n ^ k * (pace.B N n)^driftVelExp) < separation (pace.B N n) := by
  filter_upwards [window_cost_small (pace := pace) hC hH, drift_small (pace := pace) (by positivity : 0 ≤ 4*D/3) k] with N hN hd
  exact fun n ℓ hℓ => ⟨hN n ℓ hℓ, by linarith [hd n]⟩


end CriticalNS.Pulse

end Shard_PlacementScale

section Shard_KernelTail

/-! The Euclidean pushforward of a positive kernel equals the torus kernel measure; tail bounds hold for arbitrary measurable sets. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

variable {h D d r : ℝ}

private theorem positiveKernel_measurable : Measurable positiveKernel := by
  have hc : Continuous (Function.uncurry (fun x y : Vec => seed y * decayWeight (x-y) 6)) :=
    (seed_continuous.comp continuous_snd).mul
      ((decayWeight_smooth 6).continuous.comp (continuous_fst.sub continuous_snd))
  exact hc.stronglyMeasurable.integral_prod_right.measurable

private theorem actual_push (hh : 0 < h) :
    weightedLaw dx (kernel (positiveSymbol h)) =
      (weightedLaw volume positiveKernel).map (scaledWrap h) := by
  have hm : FiniteSymbol (positiveSymbol h) := actual_kernel.finite hh
  have hp : ∀ x, 0 ≤ kernel (positiveSymbol h) x := actual_kernel.kernel_nonneg hh
  have hw : Measurable (scaledWrap h) :=
    (wrap_continuous.comp (continuous_id.const_smul h)).measurable
  let _ : IsFiniteMeasure (weightedLaw dx (kernel (positiveSymbol h))) :=
    ⟨by rw [weightedLaw_univ ((hm.smooth_kernel.memLp 1).integrable le_rfl) hp]
        exact ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure (weightedLaw volume positiveKernel) :=
    ⟨by rw [weightedLaw_univ kernel_integrable (fun z => (kernel_pos z).le)]
        exact ENNReal.ofReal_lt_top⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hw.aemeasurable f.continuous.aestronglyMeasurable,
    integral_weightedLaw hm.smooth_kernel.continuous.measurable hp,
    integral_weightedLaw positiveKernel_measurable (fun z => (kernel_pos z).le)]
  exact hm.real_transfer kernel_integrable (a := h) (fun _ => rfl) f.continuous

private theorem positive_set_integral (hh : 0 < h) {s : Set Torus} (hs : MeasurableSet s) :
    (∫ x in s, kernel (positiveSymbol h) x ∂dx) =
      ∫ y in (scaledWrap h) ⁻¹' s, positiveKernel y := by
  have hm : FiniteSymbol (positiveSymbol h) := actual_kernel.finite hh
  have hw : Measurable (scaledWrap h) :=
    (wrap_continuous.comp (continuous_id.const_smul h)).measurable
  have he := congrArg (fun μ : Measure Torus => μ s) (actual_push hh)
  rw [Measure.map_apply hw hs] at he
  have hi {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {A : Set X}
      (hf : Integrable f μ) (hp : ∀ x, 0 ≤ f x) (ha : MeasurableSet A) :
      (weightedLaw μ f A).toReal = ∫ x in A, f x ∂μ := by
    rw [weightedLaw,withDensity_apply _ ha,← ofReal_integral_eq_lintegral_ofReal
      hf.integrableOn (ae_of_all _ hp), ENNReal.toReal_ofReal (integral_nonneg hp)]
  rw [← hi ((hm.smooth_kernel.memLp 1).integrable le_rfl) (show ∀ x, 0 ≤ kernel (positiveSymbol h) x from actual_kernel.kernel_nonneg hh) hs, he,
    hi kernel_integrable (fun z => (kernel_pos z).le) (hw hs)]

private theorem positive_tail (hh : 0 < h) (hr : 0 < r) {s : Set Torus} (hs : MeasurableSet s)
    (hsep : ∀ x ∈ s, h*r ≤ flatDist x 0) :
    (∫ x in s, kernel (positiveSymbol h) x ∂dx) ≤ upperMass * tailCost / r^11 := by
  rw [positive_set_integral hh hs]
  apply le_trans _ (positiveKernel_tail hr)
  refine integral_mono_measure (Measure.restrict_mono ?_ le_rfl)
    (ae_of_all _ fun z => (kernel_pos z).le) kernel_integrable.integrableOn
  intro z hz
  have hle := flatDist_scaledWrap_le hh z 0
  rw [show scaledWrap h 0 = 0 by simp [scaledWrap, wrap_zero],dist_zero_right] at hle
  exact le_of_mul_le_mul_left ((hsep _ hz).trans hle) hh

end CriticalNS.Scheme

end Shard_KernelTail

section Shard_RadiusWindow

/-! Windows of length 4τ. Since the squared radius is proportional to e, c and the spatial scaling cancel completely in the relative error,
retaining the step parameter δ; an active threshold of 2η loses a factor of 2, whereas 6η reduces it to 2/3. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Set Filter
open scoped Topology NNReal


open Radial
variable {E : ℝ → ℝ} {K : ℝ≥0} {b a c d g s t : ℝ}

@[expose] def windowRate (K b a g : ℝ) := K * a * b^(-(4-g))

private theorem windowRate_eq (K : ℝ) (hb : 0 < b) (a g : ℝ) :
    windowRate K b a g * η b g = K * a / b^4 := by
  rw [windowRate,η,mul_assoc (K*a),← Real.rpow_add hb,
    show -(4-g) + -g = -(4:ℝ) by ring,Real.rpow_neg hb.le,
    show (4:ℝ) = (↑(4:ℕ) : ℝ) by norm_num,Real.rpow_natCast,div_eq_mul_inv]

private theorem windowRate_nonneg (K : ℝ≥0) (hb : 0 < b) (ha : 0 < a) (g : ℝ) :
    0 ≤ windowRate K b a g := by unfold windowRate; positivity

private theorem energy_window (hK : LipschitzWith K E) (hb : 0 < b) (ha : 0 < a)
    (hst : |s-t| ≤ 4 * τ b) (g : ℝ) :
    |energyTime E b a s - energyTime E b a t| ≤ 4 * windowRate K b a g * η b g := by
  refine (energyTime_lip hK hb ha s t).trans ?_
  rw [mul_assoc,windowRate_eq _ hb,mul_comm 4]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (τ_pos hb)).mpr hst) (by positivity)

private theorem energy_window_active (hK : LipschitzWith K E) (hb : 0 < b) (ha : 0 < a)
    (hst : |s-t| ≤ 4 * τ b) (h : windowRate K b a g < 1)
    (ht : 6 * η b g ≤ energyTime E b a t) : 2 * η b g < energyTime E b a s := by
  have hm := (abs_le.mp (energy_window hK hb ha hst g)).1
  linarith [mul_lt_mul_of_pos_right h (η_pos hb g)]

private theorem relative_of_square {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (he : |x^2-y^2| ≤ q * y^2) : |x-y| / y ≤ q := by
  rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos_of_nonneg_of_pos hx hy),mul_comm (x+y)] at he
  apply (div_le_iff₀ hy).mpr
  apply (mul_le_mul_iff_left₀ hy).mp
  rw [mul_assoc,← sq]
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) (abs_nonneg _)) he

private theorem radius_window {w : ℝ} (hw : 0 < w) (he : ∀ t, 0 ≤ E t) (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hst : |s-t| ≤ 4 * τ b)
    (ht : w * η b g ≤ energyTime E b a t) :
    let R := shellRadius E c b a
    |R s - R t| / R t ≤ 4 / w * windowRate K b a g := by
  intro R
  have hp : 0 < R t := by
    have h : 0 < R t ^ 2 := by
      rw [shellRadius_sq_energy he ha]
      exact mul_pos (by positivity) ((mul_pos hw (η_pos hb g)).trans_le ht)
    exact lt_of_le_of_ne (shellRadius_nonneg hc.le hb ha E _) fun h0 => by
      rw [show R t = 0 from h0.symm] at h
      norm_num at h
  apply relative_of_square (shellRadius_nonneg hc.le hb ha E _) hp
  rw [shellRadius_sq_energy he ha,shellRadius_sq_energy he ha,← mul_sub,abs_mul,
    abs_of_pos (by positivity : 0 < c^2*b^2/a), mul_left_comm (4/w * _)]
  refine mul_le_mul_of_nonneg_left ((energy_window hK hb ha hst g).trans ?_) (by positivity)
  have hq := windowRate_nonneg K hb ha g
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ 4/w * windowRate K b a g))
  field_simp


theorem zeta_small (n : ℕ) : zeta n ≤ 1/160 := Radial.zeta_small_base n

theorem inv_zeta_le_sharp {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    (zeta n)⁻¹ ≤ zetaInvScale * m N n ^ shellExp := by
  have h₁ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hn₀ : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hm : (1 : ℝ) ≤ m N n := by unfold m; linarith
  have hn2 : (n + 2 : ℝ) ≤ 2 * m N n := by unfold m; linarith
  have hpow : (n + 2 : ℝ) ^ shellExp ≤ (2 * m N n) ^ shellExp :=
    Real.rpow_le_rpow (by positivity) hn2 shellExp_pos.le
  have h2 : (2 : ℝ) ^ shellExp ≤ 4 := by
    calc (2 : ℝ) ^ shellExp ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) shellExp_le_two
      _ = 4 := by norm_num
  refine (Radial.inv_zeta_rpow n).trans ?_
  rw [Real.mul_rpow (by norm_num) (by linarith)] at hpow
  calc zetaFactor * (n + 2 : ℝ) ^ shellExp
      ≤ zetaFactor * ((2 : ℝ) ^ shellExp * m N n ^ shellExp) :=
        mul_le_mul_of_nonneg_left hpow zetaFactor_pos.le
    _ ≤ zetaFactor * (4 * m N n ^ shellExp) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) zetaFactor_pos.le
    _ = zetaInvScale * m N n ^ shellExp := by unfold zetaFactor zetaInvScale; ring

theorem inv_zeta_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ) : (zeta n)⁻¹ ≤ zetaInvScale * m N n ^ 2 := by
  have h₁ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hm : (1 : ℝ) ≤ m N n := by unfold m; linarith [Nat.cast_nonneg (α := ℝ) n]
  refine (inv_zeta_le_sharp hN n).trans ?_
  rw [← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hm (by push_cast; exact shellExp_le_two))
    zetaInvScale_pos.le

private theorem eventually_shell_power {C p ε : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * pace.B N n ^ (-p) < ε * zeta n := by
  have hz := zetaInvScale_pos
  filter_upwards [eventually_ge_atTop 1,
    pace.polynomial_rpow_lt hp (show 0 ≤ zetaInvScale*C by positivity) 2 hε] with N hN h
  intro n
  rw [← div_lt_iff₀ (zeta_pos n), div_eq_mul_inv]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (inv_zeta_le hN n)
    (mul_nonneg hC (Real.rpow_pos_of_pos (pace.B_pos N n) _).le)) ?_
  have hh := h n
  rw [Real.rpow_two] at hh
  convert hh using 1
  ring

theorem eventually_window_rate (K : ℝ≥0) (hd : 0 < d) (hg : 0 ≤ g) (h4 : g < 4) :
    ∀ᶠ N in atTop, ∀ n : ℕ, windowRate K (pace.B N n) (pace.δ d g N n) g < zeta n / 20 := by
  filter_upwards [eventually_shell_power (pace := pace) (show 0 ≤ (K:ℝ)*d by positivity)
    (sub_pos.mpr h4) (by norm_num : (0:ℝ) < 1/20)] with N hN
  intro n
  have h := hN n
  rw [windowRate, show zeta n / 20 = 1/20 * zeta n by ring]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pace.δ_le_start hd hg N n) K.coe_nonneg)
      (Real.rpow_pos_of_pos (pace.B_pos N n) _).le) h


theorem active_window (he : ∀ t, 0 ≤ E t) (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) {n : ℕ}
    (h : windowRate K b a g < zeta n/20)
    {I : Set ℝ} (hlen : ∀ s ∈ I, ∀ t ∈ I, |s-t| ≤ 4 * τ b)
    (hact : ∃ t ∈ I, 6 * η b g ≤ energyTime E b a t) :
    (∀ s ∈ I, 2 * η b g < energyTime E b a s) ∧
      ∀ s ∈ I, ∀ t ∈ I,
        |shellRadius E c b a s - shellRadius E c b a t| / shellRadius E c b a t < zeta n/10 := by
  obtain ⟨u,hu,he'⟩ := hact
  have hp (s) (hs : s ∈ I) :=
    energy_window_active hK hb ha (hlen s hs u hu) (by linarith [zeta_small n]) he'
  refine ⟨hp,?_⟩
  intro s hs t ht
  exact (radius_window (by norm_num : (0:ℝ) < 2) he hK hc hb ha
    (hlen s hs t ht) (hp t ht).le).trans_lt (by linarith)


theorem eventually_radius_gain (he : ∀ t, 0 ≤ E t) (hc : 0 < c) (hd : 0 < d)
    (hg : 0 ≤ g) {p A : ℝ} (hp : p < 1 - g/2) (hA : 0 ≤ A) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ t,
      2 * η (pace.B N n) g ≤ energyTime E (pace.B N n) (pace.δ d g N n) t →
      A * pace.B N n ^ p < zeta n * shellRadius E c (pace.B N n) (pace.δ d g N n) t := by
  filter_upwards [eventually_shell_power (pace := pace) hA (sub_pos.mpr hp)
    (by positivity : 0 < √(2*c^2/d))] with N hN
  intro n t ht
  have hb := pace.B_pos N n
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (shellRadius_floor he hc hb (pace.δ_pos hd g N n) (pace.δ_le_start hd hg N n) ht) (zeta_pos n).le)
  rw [← mul_assoc,← div_lt_iff₀ (Real.rpow_pos_of_pos hb (1-g/2)),mul_div_assoc,
    ← Real.rpow_sub hb,show p - (1-g/2) = -(1-g/2-p) by ring, mul_comm (zeta n)]
  exact hN n

theorem eventually_radius_min (he : ∀ t, 0 ≤ E t) (hc : 0 < c) (hd : 0 < d) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ t,
      2 * η (pace.B N n) γ₁ ≤ energyTime E (pace.B N n) (pace.δ d γ₁ N n) t →
      pace.B N n ^ driftVelExp ≤ shellRadius E c (pace.B N n) (pace.δ d γ₁ N n) t := by
  filter_upwards [eventually_radius_gain (pace := pace) he hc hd γ₁_pos.le
    driftVelExp_lt_radiusExp zero_le_one] with N hN
  intro n t ht
  have h := hN n t ht
  rw [one_mul] at h
  exact h.le.trans (mul_le_of_le_one_left (shellRadius_nonneg hc.le (pace.B_pos N n)
    (pace.δ_pos hd γ₁ N n) E t) ((zeta_small n).trans (by norm_num)))


end CriticalNS.Scale

end Shard_RadiusWindow

section Shard_ConvolutionTail

/-! Separate the two tail terms on the preimage under addition, keeping the respective decays of the positive kernel and the band kernel. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

private theorem split_tail {f : X → ℝ} {g : Y → ℝ} (hf : Integrable f μ)
    (hg : Integrable g ν) (hp : ∀ x, 0 ≤ f x) (hq : ∀ y, 0 ≤ g y)
    {A : Set X} {B : Set Y} {T : Set (X × Y)} (ht : ∀ p ∈ T, p.1 ∈ A ∨ p.2 ∈ B) :
    (∫ p in T, f p.1 * g p.2 ∂μ.prod ν) ≤
      (∫ x in A, f x ∂μ) * (∫ y, g y ∂ν) + (∫ x, f x ∂μ) * ∫ y in B, g y ∂ν := by
  have h : T ⊆ A ×ˢ univ ∪ univ ×ˢ B := fun p hx =>
    (ht p hx).imp (fun ha => ⟨ha,trivial⟩) (fun hb => ⟨trivial,hb⟩)
  have hi : Integrable (fun p : X × Y => f p.1 * g p.2) (μ.prod ν) := hf.mul_prod hg
  apply (integral_mono_measure ((Measure.restrict_mono h le_rfl).trans (Measure.restrict_union_le _ _))
    (ae_of_all _ fun p => mul_nonneg (hp p.1) (hq p.2))
    (Integrable.add_measure hi.integrableOn hi.integrableOn)).trans_eq
  rw [integral_add_measure hi.integrableOn hi.integrableOn,setIntegral_prod_mul,
    setIntegral_prod_mul, Measure.restrict_univ, Measure.restrict_univ]

end

section
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] [Measure.IsAddRightInvariant μ]
private theorem convolution_set {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    {S : Set X} (hs : MeasurableSet S) :
    (∫ x in S, ∫ y, f (x-y) * g y ∂μ ∂μ) =
    ∫ p in {p : X × X | p.1 + p.2 ∈ S}, f p.1 * g p.2 ∂μ.prod μ := by
  let T : Set (X × X) := {p : X × X | p.1 + p.2 ∈ S}
  have hT : MeasurableSet T := (continuous_fst.add continuous_snd).measurable hs
  let F : X × X → ℝ := (S ×ˢ univ).indicator (fun p => f (p.1 - p.2) * g p.2)
  let G : X × X → ℝ := T.indicator (fun p => f p.1 * g p.2)
  have hF_cont : Continuous (fun p : X × X => f (p.1 - p.2) * g p.2) :=
    (hf.comp (continuous_fst.sub continuous_snd)).mul (hg.comp continuous_snd)
  have hG_cont : Continuous (fun p : X × X => f p.1 * g p.2) :=
    (hf.comp continuous_fst).mul (hg.comp continuous_snd)
  have hF_int : Integrable F (μ.prod μ) :=
    (hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
      (hs.prod MeasurableSet.univ)
  have hG_int : Integrable G (μ.prod μ) :=
    (hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator hT
  calc
    (∫ x in S, ∫ y, f (x - y) * g y ∂μ ∂μ)
      = ∫ x, S.indicator (fun x => ∫ y, f (x - y) * g y ∂μ) x ∂μ :=
        (integral_indicator hs).symm
    _ = ∫ x, ∫ y, F (x, y) ∂μ ∂μ := by
        congr 1 with x
        by_cases hx : x ∈ S
        · simp [F, hx]
        · simp [F, hx]
    _ = ∫ p, F p ∂μ.prod μ := (integral_prod F hF_int).symm
    _ = ∫ y, ∫ x, F (x, y) ∂μ ∂μ := integral_prod_symm F hF_int
    _ = ∫ y, ∫ x, G (x, y) ∂μ ∂μ := by
        congr 1 with y
        rw [← integral_add_right_eq_self (fun x => F (x, y)) y]
        congr 1 with x
        by_cases hxy : x + y ∈ S
        · simp [F, G, T, hxy]
        · simp [F, G, T, hxy]
    _ = ∫ p, G p ∂μ.prod μ := (integral_prod_symm G hG_int).symm
    _ = ∫ p in T, f p.1 * g p.2 ∂μ.prod μ := integral_indicator hT

end

variable {D d d₀ ρ : ℝ} {s t : Set Torus} {F : TensorField}

private theorem positiveAverage_tail (hD : 0 < D) (hd : 0 < d) (hr : 0 < ρ)
    (hF : SmoothTensor F) (hs : MeasurableSet s)
    (hsep : ∀ x ∈ s, ∀ y ∉ t, ρ ≤ D * flatDist x y) :
    (∫ x in s, positiveAverage (d/D) F x ∂boxVolume D⁻¹) ≤
      upperMass * tailCost / (ρ/d)^11 * tensorMass (boxVolume D⁻¹) F +
      (∫ z, positiveKernel z) * tensorMass ((boxVolume D⁻¹).restrict t) F := by
  have hh := div_pos hd hD
  have hm : FiniteSymbol (positiveSymbol (d/D)) := actual_kernel.finite hh
  have hf := (continuous_tensorValue hF).norm
  have hi := hf.integrable_of_hasCompactSupport (μ := dx) (HasCompactSupport.of_compactSpace _)
  let A := {z : Torus | ρ/D ≤ flatDist z 0}
  have hA : MeasurableSet A := measurableSet_le measurable_const (continuous_flatDist 0).measurable
  have ht := positive_tail hh (div_pos hr hd) hA (by
    rw [show d/D * (ρ/d) = ρ/D by field_simp]
    exact fun _ hz => hz)
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  have he := split_tail (A := A) (B := t) (T := {p : Torus × Torus | p.1+p.2 ∈ s})
    ((hm.smooth_kernel.memLp 1).integrable le_rfl) hi
    (fun x => actual_kernel.kernel_nonneg hh x) (fun _ => norm_nonneg _) (by
      rintro ⟨z,y⟩ hz
      by_cases hy : y ∈ t
      · exact Or.inr hy
      left
      have h := hsep (z+y) hz y hy
      rw [← flatDist_sub (z+y) y y,add_sub_cancel_right,sub_self,mul_comm] at h
      exact (div_le_iff₀ hD).mpr h)
  rw [show (∫ z, kernel (positiveSymbol (d/D)) z ∂dx) = ∫ z, positiveKernel z from
    actual_kernel.kernel_mass hh] at he
  rw [tensorMass_box hD, tensorMass_restrict_box hD,boxVolume,inv_pow,inv_inv,
    Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  simp only [positiveAverage,hm.scalar_eq_integral hi]
  rw [convolution_set hm.smooth_kernel.continuous hf hs]
  refine (mul_le_mul_of_nonneg_left (he.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right ht (tensorMass_nonneg dx F)) _)) (pow_nonneg hD.le 3)).trans_eq ?_
  unfold tensorMass
  ring

private theorem positionAverage_tail (hD : 0 < D) (h₀ : 0 < d₀) (hr : 0 < ρ)
    (hF : Integrable (tensorValue F) dx) (hs : MeasurableSet s)
    (hsep : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → 2*ρ ≤ D * flatDist x y) (j p : ℕ) :
    (∫ x in s, positiveAverage (wavelength d₀ j/D) (positionBand D d₀ j F) x ∂boxVolume D⁻¹) ≤
      upperMass * tailCost / (ρ/wavelength d₀ j)^11 *
        tensorMass (boxVolume D⁻¹) (positionBand D d₀ j F) +
      (∫ z, positiveKernel z) * (positionMoment p [] / (1+ρ/wavelength d₀ j)^p *
        tensorMass (boxVolume D⁻¹) F) := by
  let t := {z : Torus | ∀ y, tensorValue F y ≠ 0 → ρ ≤ D * flatDist z y}
  have ht : IsClosed t := by
    simp only [t, ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.mul (continuous_flatDist y))
  have hg : ∀ x ∈ s, ∀ z ∉ t, ρ ≤ D * flatDist x z := by
    intro x hx z hz
    by_contra! h
    apply hz
    intro y hy
    linarith [hsep x hx y hy, mul_le_mul_of_nonneg_left (flatDist_triangle x z y) hD.le]
  exact (positiveAverage_tail hD (wavelength_pos h₀ j) hr (positionBand_smooth hD h₀ j F)
    hs hg).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (positionBand_tail hD h₀ hr.le hF ht.measurableSet (fun _ hz => hz) j p)
      (integral_nonneg fun z => (kernel_pos z).le)) _)

end CriticalNS.Scheme

end Shard_ConvolutionTail

section Shard_LocalNumbers

/-!
Scalar weights for the §5 localized correction. Retain both bandwise sources first, then eliminate d via three mass bounds
and one pointwise bound; terms where derivatives fall on the band use a mass bound without losing the minimum wavelength.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Damped
variable {b d R X : ℝ}

@[expose] def bandPeak (b d : ℝ) := τ b / d^3
@[expose] def bandMass (b d : ℝ) := √b * d^2 * sigma d
@[expose] def localMass (b R d : ℝ) := min (bandMass b d) (R^3 * bandPeak b d)
@[expose] def linearStress (b R d : ℝ) := (√b)⁻¹ * localMass b R d / R
@[expose] def linearForce (b R d : ℝ) := (√b)⁻¹ * localMass b R d * (R⁻¹^2 + R⁻¹*d⁻¹)

theorem bandPeak_pos (hb : 0 < b) (hd : 0 < d) : 0 < bandPeak b d :=
  div_pos (τ_pos hb) (pow_pos hd _)

theorem bandMass_pos (hb : 0 < b) (hd : 0 < d) : 0 < bandMass b d :=
  mul_pos (mul_pos (Real.sqrt_pos.mpr hb) (pow_pos hd _)) (sigma_pos hd)

theorem localMass_pos (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) : 0 < localMass b R d :=
  lt_min (bandMass_pos hb hd) (mul_pos (pow_pos hr _) (bandPeak_pos hb hd))

theorem bandMass_le (hb : 0 < b) (hd : 0 < d) : bandMass b d ≤ √b * d := by
  unfold bandMass
  rw [sq,← mul_assoc,mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (mul_sigma_le_one hd)

theorem linearStress_pos (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) : 0 < linearStress b R d :=
  div_pos (mul_pos (by positivity) (localMass_pos hb hr hd)) hr

theorem linearStress_mass (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearStress b R d ≤ d^2 * sigma d / R := by
  have hp := Real.sqrt_pos.mpr hb
  unfold linearStress localMass
  apply div_le_div_of_nonneg_right _ hr.le
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_pos.mpr hp).le).trans_eq ?_
  unfold bandMass
  field_simp

theorem linearStress_le (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearStress b R d ≤ d / R := by
  refine (linearStress_mass hb hr hd).trans (div_le_div_of_nonneg_right ?_ hr.le)
  rw [sq,mul_assoc]
  exact mul_le_of_le_one_right hd.le (mul_sigma_le_one hd)

theorem linearStress_peak (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearStress b R d ≤ R^2 / (b^2 * d^3) := by
  have hp := Real.sqrt_pos.mpr hb
  unfold linearStress localMass
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_pos.mpr hp).le) hr.le).trans_eq ?_
  unfold bandPeak τ
  field_simp
  rw [Real.sq_sqrt hb.le]

theorem linearStress_fourth (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearStress b R d ^ 4 ≤ 1 / (b^2 * R) := by
  have hp := linearStress_pos hb hr hd
  rw [pow_succ]
  refine (mul_le_mul (pow_le_pow_left₀ hp.le (linearStress_le hb hr hd) 3)
    (linearStress_peak hb hr hd) hp.le (by positivity)).trans_eq ?_
  field_simp

theorem linearForce_eq (b R d : ℝ) :
    linearForce b R d = linearStress b R d * (R⁻¹ + d⁻¹) := by
  unfold linearForce linearStress
  simp only [div_eq_mul_inv]
  ring

theorem linearForce_le (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    linearForce b R d ≤ (linearStress b R d + 1) / R := by
  rw [linearForce_eq,mul_add,add_div,← div_eq_mul_inv,← div_eq_mul_inv]
  exact add_le_add le_rfl ((div_le_div_of_nonneg_right (linearStress_le hb hr hd) hd.le).trans_eq
    (by field_simp))


end CriticalNS.Scale

end Shard_LocalNumbers

section Shard_PositionCost

/-!
Mass of the position cutoff and its quotient by min(d, 1), requiring only finite integral of the compactly supported input.
Summing in (d/d₀)¹⁰ gives a cost free of both the band count and the reciprocal of the minimum wavelength.
-/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


variable {D d d₀ ρ : ℝ} {s : Set Torus} {F : TensorField}

@[expose] def positionCost (d₀ ρ : ℝ) :=
  upperMass * tailCost * positionMoment 0 [] * (d₀/ρ)^11 +
    (∫ z, positiveKernel z) * positionMoment 12 [] * (d₀/ρ)^12

theorem positionCost_nonneg (h₀ : 0 ≤ d₀) (hr : 0 < ρ) : 0 ≤ positionCost d₀ ρ := by
  have ha := upperMass_nonneg
  have hb := tailCost_nonneg
  have hc := positionMoment_nonneg 0 []
  have he := positionMoment_nonneg 12 []
  have hk : 0 ≤ ∫ z, positiveKernel z := integral_nonneg fun z => (kernel_pos z).le
  unfold positionCost
  positivity

private theorem positionBand_L1 (hD : 0 < D) (h₀ : 0 < d₀)
    (hF : Integrable (tensorValue F) dx) (j : ℕ) :
    tensorMass (boxVolume D⁻¹) (positionBand D d₀ j F) ≤
      positionMoment 0 [] * tensorMass (boxVolume D⁻¹) F := by
  simpa only [Measure.restrict_univ,pow_zero,div_one] using
    positionBand_tail hD h₀ (le_refl 0) hF MeasurableSet.univ
      (fun x _ y _ => mul_nonneg hD.le (flatDist_nonneg x y)) j 0

private theorem positionCost_band (hD : 0 < D) (h₀ : 0 < d₀) (hr : 0 < ρ)
    (hF : Integrable (tensorValue F) dx) (hs : MeasurableSet s)
    (hsep : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → 2*ρ ≤ D * flatDist x y) (j : ℕ) :
    (∫ x in s, positiveAverage (wavelength d₀ j/D) (positionBand D d₀ j F) x ∂boxVolume D⁻¹) ≤
      positionCost d₀ ρ * tensorMass (boxVolume D⁻¹) F * (wavelength d₀ j/d₀)^11 := by
  let d := wavelength d₀ j
  have hd : 0 < d := wavelength_pos h₀ j
  have hp := positionMoment_nonneg 12 []
  have hk : 0 ≤ ∫ z, positiveKernel z := integral_nonneg fun z => (kernel_pos z).le
  have ha := upperMass_nonneg
  have hb := tailCost_nonneg
  have hw : positionMoment 12 [] / (1+ρ/d)^12 ≤
      positionMoment 12 [] / (ρ/d)^12 := div_le_div_of_nonneg_left hp (by positivity)
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _)
  have hq : positionMoment 12 [] / (ρ/d)^12 ≤
      positionMoment 12 [] * (d₀/ρ)^12 * (d/d₀)^11 := by
    calc
      _ = positionMoment 12 [] * (d/ρ)^11 * (d/ρ) := by field_simp
      _ ≤ positionMoment 12 [] * (d/ρ)^11 * (d₀/ρ) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (wavelength_le h₀.le j) hr.le)
          (by positivity)
      _ = _ := by field_simp
  refine (positionAverage_tail hD h₀ hr hF hs hsep j 12).trans ?_
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (positionBand_L1 hD h₀ hF j)
      (by change 0 ≤ upperMass * tailCost / (ρ/d)^11; positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw.trans hq)
      (tensorMass_nonneg _ _)) hk)).trans_eq ?_
  unfold positionCost
  rw [add_mul, add_mul]
  congr 1
  · change upperMass * tailCost / (ρ/d)^11 * _ = _
    dsimp only [d] at *
    field_simp
  · ring

private theorem ratio_inv (hd : 0 < d) (hle : d ≤ d₀) (h₀ : 1 ≤ d₀) :
    (d/d₀)^11 ≤ (d/d₀)^10 * min d 1 := by
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left (le_min
    (div_le_self hd.le h₀) ((div_le_one (hd.trans_le hle)).mpr hle))
    (by have := hd.trans_le hle; positivity)

private theorem sum_ratio (h₀ : 0 < d₀) (n : ℕ) :
    (∑ j : Fin (n+1), (wavelength d₀ j.val / d₀)^10) ≤ 1024/1023 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (wavelength d₀ i/d₀)^10)]
  have h := sum_geometric_falling (by norm_num : (1:ℝ) < 1024)
    (fun i => pow_nonneg (div_nonneg (wavelength_pos h₀ i).le h₀.le) 10)
    (fun i => by rw [wavelength_succ]; ring) zero_le_one (J := Finset.range (n+1))
    (fun i _ => pow_le_one₀ (div_nonneg (wavelength_pos h₀ i).le h₀.le)
      ((div_le_one h₀).mpr (wavelength_le h₀.le i)))
  norm_num at h ⊢
  exact h


end CriticalNS.Scheme

end Shard_PositionCost

section Shard_LocalMass

/-!
The localized mass retains its original σ(d) decay at h = min d R. When the wavelength exceeds R,
bound by volume times peak, retaining (R/d)³ and two additional negative powers of b.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Damped
variable {b R d : ℝ}

private theorem localMass_volume (b R d : ℝ) :
    localMass b R d ≤ τ b * (R/d)^3 := by
  refine (min_le_right _ _).trans_eq ?_
  rw [bandPeak,div_pow]
  ring

private theorem localMass_clipped (hb : 1 ≤ b) (hr : 1 ≤ R) (hd : 0 < d) :
    localMass b R d ≤ √b * (min d R)^2 * sigma d := by
  have hb' := zero_lt_one.trans_le hb
  have hr' := zero_lt_one.trans_le hr
  rcases le_total d R with h|h
  · rw [min_eq_left h]
    exact min_le_left _ _
  rw [min_eq_right h,sigma,min_eq_right (inv_le_one_of_one_le₀ (hr.trans h))]
  refine (localMass_volume b R d).trans ?_
  have h₀ := Real.sqrt_pos.mpr hb'
  have h₁ : R ≤ b^2*d^2 :=
    (h.trans (le_self_pow₀ (hr.trans h) (by decide : (2:ℕ) ≠ 0))).trans
      (le_mul_of_one_le_left (sq_nonneg d) (one_le_pow₀ hb))
  unfold τ
  field_simp
  nlinarith only [h₁, congrArg (fun x : ℝ => b*d^2*x) (Real.sq_sqrt hb'.le)]

private theorem localMass_unit (hb : 1 ≤ b) (hr : 1 ≤ R) (hd : 0 < d) :
    localMass b R d / min d R ≤ √b * (min d R * sigma d) ∧
    localMass b R d / (min d R)^2 ≤ √b * sigma d := by
  have hh := lt_min hd (zero_lt_one.trans_le hr)
  have hm := localMass_clipped hb hr hd
  constructor
  · rw [div_le_iff₀ hh]
    exact hm.trans_eq (by ring)
  rw [div_le_iff₀ (sq_pos_of_pos hh)]
  exact hm.trans_eq (by ring)

theorem localMass_derivatives (hb : 1 ≤ b) (hr : 1 ≤ R) (hd : 0 < d) :
    localMass b R d / min d R ≤ √b ∧ localMass b R d / (min d R)^2 ≤ √b := by
  obtain ⟨h₁,h₂⟩ := localMass_unit hb hr hd
  exact ⟨h₁.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sigma_pos hd).le).trans (mul_sigma_le_one hd))),
    h₂.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (sigma_le_one _))⟩

private theorem localMass_interpolate (hb : 1 ≤ b) (hr : 1 ≤ R) (hd : 0 < d) :
    let h := min d R
    let V := bandPeak b d * localMass b R d
    V ≤ (h/d)^2 * sigma d / (b*d) ∧ V / h^2 ≤ sigma d / (b*d^3) := by
  intro h V
  have hb' := zero_lt_one.trans_le hb
  have hh : 0 < h := lt_min hd (zero_lt_one.trans_le hr)
  have hp := Real.sqrt_pos.mpr hb'
  have hv : V ≤ (h/d)^2 * sigma d / (b*d) := by
    refine (mul_le_mul_of_nonneg_left (localMass_clipped hb hr hd) (bandPeak_pos hb' hd).le).trans_eq ?_
    unfold h bandPeak τ
    field_simp
  exact ⟨hv,(div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq (by field_simp)⟩


private theorem localMass_energy_tail (hb : 0 < b) (hr : 0 < R) (hd : 0 < d) :
    let V := bandPeak b d * localMass b R d
    V ≤ R^3/(b^3*d^6) ∧ (R ≤ d → V / (min d R)^2 ≤ R/(b^3*d^6)) := by
  intro V
  have hv : V ≤ R^3/(b^3*d^6) := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (bandPeak_pos hb hd).le).trans_eq ?_
    rw [bandPeak,show τ b/d^3 * (R^3 * (τ b/d^3)) = R^3*τ b^2/(d^3)^2 by ring, ← τ_sq hb]
    field_simp
  refine ⟨hv,fun h => ?_⟩
  rw [min_eq_right h]
  exact (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq (by field_simp)

theorem localMass_energy (hb : 1 ≤ b) (hr : 1 ≤ R) (hd : 0 < d) :
    let V := bandPeak b d * localMass b R d
    V ≤ 1/(b*d) ∧ V / (min d R)^2 ≤ 1/(b*d^3) := by
  have hb' := zero_lt_one.trans_le hb
  have hr' := zero_lt_one.trans_le hr
  obtain ⟨h₁,h₂⟩ := localMass_interpolate hb hr hd
  have hh := div_pos (lt_min hd hr') hd
  have h : (min d R / d)^2 ≤ 1 :=
    pow_le_one₀ hh.le ((div_le_one hd).mpr (min_le_left _ _))
  exact ⟨h₁.trans (div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (sigma_pos hd).le h).trans (sigma_le_one _)) (by positivity)),
    h₂.trans (div_le_div_of_nonneg_right (sigma_le_one _) (by positivity))⟩


end CriticalNS.Scale

end Shard_LocalMass

section Shard_PositionLoss

/-! Loss from cutting off starting points in physical coordinates, allowing a continuous [0, 1] cutoff that equals 1 in the near region. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


variable {D d d₀ ρ Q : ℝ} {s : Set Torus} {F : TensorField}
    {χ : Torus → ℝ} {w : Dir → Torus → ℝ}

@[expose] def clip (χ : Torus → ℝ) (w : Dir → Torus → ℝ) (e : Dir) (x : Torus) := χ x * w e x

@[expose] def removed (D : ℝ) (χ : Torus → ℝ) (w : Dir → Torus → ℝ) :=
  ∑ e, ∫ x, |w e x - clip χ w e x| ∂boxVolume D⁻¹

private theorem removed_nonneg (D : ℝ) (χ : Torus → ℝ) (w : Dir → Torus → ℝ) :
    0 ≤ removed D χ w :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _

private theorem clip_mass (D : ℝ) (hχ : Continuous χ) (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hw : ∀ e, Continuous (w e)) :
    (∑ e, ∫ x, |clip χ w e x| ∂boxVolume D⁻¹) ≤ ∑ e, ∫ x, |w e x| ∂boxVolume D⁻¹ := by
  apply Finset.sum_le_sum
  intro e _
  refine integral_mono ((hχ.mul (hw e)).abs.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((hw e).abs.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) fun x => ?_
  simp only [clip,abs_mul,abs_of_nonneg (hc x).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hc x).2

private theorem removed_le (D : ℝ) {h : ℝ} (hh : 0 < h)
    (hχ : Continuous χ) (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hs : MeasurableSet s) (hone : ∀ x ∉ s, χ x = 1)
    (hw : ∀ e, Continuous (w e))
    (hb : ∀ e x, 0 ≤ w e x ∧ w e x ≤ 6 * lowCost (2*π/Q) * positiveAverage h F x) :
    removed D χ w ≤ 54 * lowCost (2*π/Q) *
      (∫ x in s, positiveAverage h F x ∂boxVolume D⁻¹) := by
  have hpa := (positiveAverage_mem hh Q F).1.continuous
  let g := fun x => 6 * lowCost (2*π/Q) * positiveAverage h F x
  have hi : Integrable g (boxVolume D⁻¹) :=
    (continuous_const.mul hpa).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle (e : Dir) :
      (∫ x, |w e x - clip χ w e x| ∂boxVolume D⁻¹) ≤ ∫ x in s, g x ∂boxVolume D⁻¹ := by
    rw [← integral_indicator hs]
    refine integral_mono (((hw e).sub (hχ.mul (hw e))).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (hi.indicator hs) fun x => ?_
    unfold clip
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      have hp := (hb e x).1
      rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left hp (hc x).2))]
      exact (sub_le_self _ (mul_nonneg (hc x).1 hp)).trans (hb e x).2
    · simp [hx,hone x hx]
  refine (Finset.sum_le_sum (fun e _ => hle e)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, card_dir, nsmul_eq_mul, g,integral_const_mul]
  ring

private theorem removed_band (hD : 0 < D) (h₀ : 1 ≤ d₀) (hr : 0 < ρ) (j : ℕ)
    (hF : Integrable (tensorValue F) dx) (hχ : Continuous χ) (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hs : MeasurableSet s) (hone : ∀ x ∉ s, χ x = 1)
    (hsep : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → 2*ρ ≤ D * flatDist x y)
    (hw : ∀ e, Continuous (w e)) (hb : ∀ e x, 0 ≤ w e x ∧
      w e x ≤ 6 * lowCost (2*π/2) * positiveAverage (wavelength d₀ j/D) (positionBand D d₀ j F) x) :
    removed D χ w / min (wavelength d₀ j) 1 ≤
      54 * lowCost (2*π/2) * (positionCost d₀ ρ * tensorMass (boxVolume D⁻¹) F) *
        (wavelength d₀ j/d₀)^10 := by
  have h := zero_lt_one.trans_le h₀
  have hd := wavelength_pos h j
  have hl := lowCost_nonneg (by positivity : 0 ≤ 2*π/2)
  have hp := positionCost_nonneg h.le hr
  have hm := tensorMass_nonneg (boxVolume D⁻¹) F
  rw [div_le_iff₀ (lt_min hd zero_lt_one)]
  refine (removed_le (Q := 2) D (div_pos hd hD) hχ hc hs hone hw hb).trans ?_
  refine (mul_le_mul_of_nonneg_left ((positionCost_band hD h hr hF hs hsep j).trans
    (mul_le_mul_of_nonneg_left (ratio_inv hd (wavelength_le h.le j) h₀)
      (mul_nonneg hp hm))) (by positivity : 0 ≤ 54 * lowCost (2*π/2))).trans_eq ?_
  ring


variable {n : ℕ} {m : Fin (n+1) → Dir → Torus → ℝ}

@[expose] def lossRate (d₀ ρ : ℝ) :=
  54 * lowCost (2*π/2) * positionCost d₀ ρ * (1024/1023)

@[expose] def weightedLoss (D : ℝ) {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (χ : Torus → ℝ) (m : ι → Dir → Torus → ℝ) :=
  ∑ b, removed D χ (m b) / min (d b) 1

private theorem total_removed {ι : Type*} [Fintype ι] {d : ι → ℝ} (hd : ∀ b, 0 < d b)
    (D : ℝ) (χ : Torus → ℝ) (m : ι → Dir → Torus → ℝ) :
    (∑ b, removed D χ (m b)) ≤ weightedLoss D d χ m := by
  exact Finset.sum_le_sum fun b _ =>
    le_div_self (removed_nonneg _ _ _) (lt_min (hd b) zero_lt_one) (min_le_right _ _)

private theorem weightedLoss_le (hD : 0 < D) (h₀ : 1 ≤ d₀) (hr : 0 < ρ)
    (hF : Integrable (tensorValue F) dx) (hχ : Continuous χ) (hc : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hs : MeasurableSet s) (hone : ∀ x ∉ s, χ x = 1)
    (hsep : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → 2*ρ ≤ D * flatDist x y)
    (hw : ∀ b e, Continuous (m b e)) (hb : ∀ b e x, 0 ≤ m b e x ∧
      m b e x ≤ 6 * lowCost (2*π/2) *
        positiveAverage (gridBand d₀ n b/D) (positionBand D d₀ b.val F) x) :
    weightedLoss D (gridBand d₀ n) χ m ≤ lossRate d₀ ρ * tensorMass (boxVolume D⁻¹) F := by
  have h := zero_lt_one.trans_le h₀
  have hl := lowCost_nonneg (by positivity : 0 ≤ 2*π/2)
  have hp := positionCost_nonneg h.le hr
  have hm := tensorMass_nonneg (boxVolume D⁻¹) F
  unfold weightedLoss gridBand
  refine (Finset.sum_le_sum (s := Finset.univ) fun (b : Fin (n+1)) _ =>
    removed_band (w := m b) (F := F) hD h₀ hr b.val hF hχ hc hs hone hsep (hw b) (hb b)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_ratio h n) (by positivity :
    0 ≤ 54 * lowCost (2*π/2) * (positionCost d₀ ρ * tensorMass (boxVolume D⁻¹) F))).trans_eq ?_
  unfold lossRate
  ring

end CriticalNS.Scheme

end Shard_PositionLoss

section Shard_StartChange

/-! After modifying the starting-point density, the expectation difference over the whole window is controlled by the removed mass; the empty option evaluates to zero. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse ChoiceSpace
open scoped ENNReal

variable {D γ Q ℓ τ A : ℝ}

private theorem startWeight_diff (D : ℝ) (hg : 0 < γ) (hl : 0 < ℓ) {u v f : Torus → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hp : ∀ x, 0 ≤ u x) (hq : ∀ x, 0 ≤ v x)
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ A * (2*π*γ*c₂*ℓ)) :
    |(∫ y, f y ∂startWeight D γ ℓ u) - (∫ y, f y ∂startWeight D γ ℓ v)| ≤
      A * ∫ y, |u y - v y| ∂boxVolume D⁻¹ := by
  let C := 2*π*γ*c₂*ℓ
  have hc : 0 < C := by have := c₂_pos; unfold C; positivity
  have hi {w : Torus → ℝ} (hw : Continuous w) :
      Integrable (fun x => w x / C * f x) (boxVolume D⁻¹) :=
    ((hw.div_const C).mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [startWeight,startWeight,integral_weightedLaw (hu.div_const _).measurable
    (fun x => div_nonneg (hp x) hc.le),integral_weightedLaw (hv.div_const _).measurable
    (fun x => div_nonneg (hq x) hc.le)]
  simp only [smul_eq_mul]
  rw [← integral_sub (hi hu) (hi hv),← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono ((hi hu).sub (hi hv)).abs
    (((hu.sub hv).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul A)
    fun x => ?_)
  change |u x / C * f x - v x / C * f x| ≤ A * |u x - v x|
  rw [← sub_mul,← sub_div,abs_mul,abs_div,abs_of_pos hc]
  refine (mul_le_mul_of_nonneg_left (show |f x| ≤ A*C from hb x) (by positivity :
    0 ≤ |u x-v x|/C)).trans_eq ?_
  field_simp

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
    [DiscreteTopology ι] [BorelSpace ι] {d : ι → ℝ} {w : ι → Dir → Torus → ℝ} {χ : Torus → ℝ}

private theorem start_expand (D : ℝ) (hg : 0 < γ) (Q : ℝ) (hd : ∀ b, 0 < d b)
    (hw : ∀ b e, Continuous (w b e)) (hp : ∀ b e x, 0 ≤ w b e x)
    {f : Primary ι → ℝ} (hf : Continuous f) (hz : f blank = 0) :
    (∫ o, f o ∂primaryLaw D γ Q d w) =
      ∑ b, ∑ e, ∫ y, f (place (b,e) y) ∂startWeight D γ (travelLength Q (d b)) (w b e) := by
  have hi (a : ι × Dir) : Integrable (fun y => f (place a y)) (starts D γ Q d w a) := by
    let _ : IsFiniteMeasure (starts D γ Q d w a) :=
      startWeight_finite D hg (travelLength_pos Q (hd _)) (hw _ _) (hp _ _)
    exact (hf.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [primaryLaw,law_integral hf.stronglyMeasurable hi,hz,smul_zero,add_zero,Fintype.sum_prod_type]
  rfl

private theorem expectation_diff (D : ℝ) (hg : 0 < γ) (Q : ℝ) (hd : ∀ b, 0 < d b)
    (hw : ∀ b e, Continuous (w b e)) (hp : ∀ b e x, 0 ≤ w b e x)
    (hχ : Continuous χ) (hc : ∀ x, 0 ≤ χ x) {f : Primary ι → ℝ} (hf : Continuous f)
    (hz : f blank = 0) (C : ι → ℝ)
    (hb : ∀ b e y, |f (place (b,e) y)| ≤ C b * (2*π*γ*c₂*travelLength Q (d b))) :
    |(∫ o, f o ∂primaryLaw D γ Q d w) -
      (∫ o, f o ∂primaryLaw D γ Q d (fun b => clip χ (w b)))| ≤
        ∑ b, C b * removed D χ (w b) := by
  rw [start_expand D hg Q hd hw hp hf hz, start_expand (w := fun b => clip χ (w b)) D hg Q hd
    (fun b e => hχ.mul (hw b e)) (fun b e x => mul_nonneg (hc x) (hp b e x)) hf hz,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [← Finset.sum_sub_distrib,removed,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  exact startWeight_diff D hg (travelLength_pos Q (hd b)) (hw b e) (hχ.mul (hw b e))
    (hp b e) (fun x => mul_nonneg (hc x) (hp b e x))
    (hf.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))) (hb b e)


@[expose] def primaryMean (D γ Q τ : ℝ) (d : ι → ℝ) (w : ι → Dir → Torus → ℝ)
    [IsFiniteMeasure (primaryLaw D γ Q d w)] : Residual :=
  meanResidual (primaryLaw D γ Q d w) (primarySource D γ Q τ d)
    (primarySource_continuous D γ Q τ d)

private theorem primaryMean_apply (D γ Q τ : ℝ) (d : ι → ℝ) (w : ι → Dir → Torus → ℝ)
    [IsFiniteMeasure (primaryLaw D γ Q d w)] (φ : SpatialTest) :
    primaryMean D γ Q τ d w φ = ∫ o, primarySource D γ Q τ d o φ ∂primaryLaw D γ Q d w := rfl

@[expose] def variationRate (Q : ℝ) := primaryVariation / (c₂ * travel Q)

theorem variationRate_nonneg (Q : ℝ) : 0 ≤ variationRate Q :=
  div_nonneg primaryVariation_nonneg (mul_nonneg c₂_pos.le (travel_pos Q).le)

omit [MeasurableSpace ι] [TopologicalSpace ι] [DiscreteTopology ι] [BorelSpace ι] in
private theorem weightedLoss_nonneg (D : ℝ) (hd : ∀ b, 0 < d b)
    (χ : Torus → ℝ) (w : ι → Dir → Torus → ℝ) : 0 ≤ weightedLoss D d χ w :=
  Finset.sum_nonneg fun b _ => div_nonneg (removed_nonneg _ _ _) (lt_min (hd b) zero_lt_one).le

variable [IsFiniteMeasure (primaryLaw D γ Q d w)]
  [IsFiniteMeasure (primaryLaw D γ Q d (fun b => clip χ (w b)))]

@[expose] def removedResidual (D γ Q τ : ℝ) (d : ι → ℝ) (χ : Torus → ℝ) (w : ι → Dir → Torus → ℝ)
    [IsFiniteMeasure (primaryLaw D γ Q d w)]
    [IsFiniteMeasure (primaryLaw D γ Q d (fun b => clip χ (w b)))] : Residual :=
  τ⁻¹ • (primaryMean D γ Q τ d w - primaryMean D γ Q τ d (fun b => clip χ (w b)))

private theorem removedResidual_bound (hγ : 0 < γ) (hτ : 0 < τ) (hd : ∀ b, 0 < d b)
    (hw : ∀ b e, Continuous (w b e)) (hp : ∀ b e x, 0 ≤ w b e x)
    (hχ : Continuous χ) (hc : ∀ x, 0 ≤ χ x) (φ : SpatialTest) (C : ι → ℝ)
    (hb : ∀ b e y, |singleSource D γ (travelLength Q (d b)) τ e y φ| ≤
      τ * C b * (2*π*γ*c₂*travelLength Q (d b))) :
    |removedResidual D γ Q τ d χ w φ| ≤ ∑ b, C b * removed D χ (w b) := by
  rw [removedResidual, LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hτ),
    inv_mul_le_iff₀ hτ,LinearMap.sub_apply,primaryMean_apply,primaryMean_apply]
  simp_rw [Finset.mul_sum,← mul_assoc]
  exact expectation_diff D hγ Q hd hw hp hχ hc (primarySource_continuous D γ Q τ d φ)
    rfl (fun b => τ*C b) hb

private theorem removedResidual_bounds (hD : 0 < D) (hγ : 0 < γ) (hτ : 0 < τ) (hd : ∀ b, 0 < d b)
    (hw : ∀ b e, Continuous (w b e)) (hp : ∀ b e x, 0 ≤ w b e x)
    (hχ : Continuous χ) (hc : ∀ x, 0 ≤ χ x) :
    forceNorm (removedResidual D γ Q τ d χ w) ≤
      ENNReal.ofReal (variationRate Q * weightedLoss D d χ w) ∧
    stressNorm D (removedResidual D γ Q τ d χ w) ≤
      ENNReal.ofReal (∑ b, removed D χ (w b)) := by
  have h₁ := primaryVariation_nonneg
  have h₂ := c₂_pos
  have h₃ := travel_pos Q
  constructor
  · refine (forceNorm_le_iff (mul_nonneg (variationRate_nonneg Q)
      (weightedLoss_nonneg D hd χ w))).mpr fun φ hφ => ?_
    rw [weightedLoss,Finset.mul_sum]
    simp_rw [← mul_div_assoc, mul_div_right_comm]
    refine removedResidual_bound hγ hτ hd hw hp hχ hc φ
      (fun b => variationRate Q / min (d b) 1) ?_
    intro b e y
    have hl := lt_min (hd b) zero_lt_one
    refine ((forceNorm_le_iff (by positivity : 0 ≤ 2*π*γ*τ*primaryVariation)).mp
      (single_bounds hD hγ (travelLength_pos Q (hd b)) hτ e y).1 φ hφ).trans_eq ?_
    unfold travelLength variationRate
    field_simp
  · refine (stressNorm_le_iff (Finset.sum_nonneg fun b _ => removed_nonneg _ _ _)).mpr
      fun φ hφ => ?_
    refine (removedResidual_bound (D := D) (Q := Q) hγ hτ hd hw hp hχ hc φ
      (fun _ => 1) ?_).trans_eq (by simp)
    intro b e y
    have hl := travelLength_pos Q (hd b)
    refine ((stressNorm_le_iff (by positivity : 0 ≤ 2*π*γ*travelLength Q (d b)*τ*c₂)).mp
      (single_bounds hD hγ hl hτ e y).2 φ hφ).trans_eq ?_
    ring

end CriticalNS.Scheme

end Shard_StartChange

section Shard_PositionLaw

/-!
Position bands including the zero mode in the local construction. Choose the starting-point density first so the expectation identity holds for all cell widths;
the truncated weight need not remain band-limited.
-/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse ChoiceSpace
open scoped ENNReal
variable {D d₀ γ M ρ : ℝ} {s : Set Torus} {F : TensorField}
  {n : ℕ} {χ : Torus → ℝ}

@[expose] def positionBudget (γ M : ℝ) (n : ℕ) :=
  ((n:ℝ) + 1) * (bandCost 2 γ * (max lowMass bandMoment * M))

private theorem position_starts (hD : 0 < D) (h₀ : 1 ≤ d₀) (h₂ : d₀ < 2)
    (hg : 0 < γ) (hF : SmoothTensor F) (hsym : ∀ x i j, F i j x = F j i x)
    (hM : tensorMass (boxVolume D⁻¹) F ≤ M) (hG : tensorGradientMass D F ≤ M)
    (hsmall : positionBudget γ M n ≤ 1) :
    ∃ w : Fin (n+1) → Dir → Torus → ℝ,
      (∀ b e, w b e ∈ band (freqBall (gridBand d₀ n b/D) (majorantRadius 2))) ∧
      (∀ b e x, 0 ≤ w b e x ∧ w b e x ≤ 6 * lowCost (2*π/2) *
        positiveAverage (gridBand d₀ n b/D) (positionBand D d₀ b.val F) x) ∧
      (∀ b, (∑ e, ∫ x, |w b e x| ∂boxVolume D⁻¹) ≤
        densityCost 2 * tensorMass (boxVolume D⁻¹) (positionBand D d₀ b.val F)) ∧
      IsProbabilityMeasure (primaryLaw D γ 2 (gridBand d₀ n) w) ∧
      (∀ χ : Torus → ℝ, Continuous χ → (∀ x, χ x ∈ Icc (0:ℝ) 1) →
        IsProbabilityMeasure (primaryLaw D γ 2 (gridBand d₀ n) (fun b => clip χ (w b)))) ∧
      ∀ (τ : ℝ) (φ : SpatialTest),
        (∫ o, primarySource D γ 2 τ (gridBand d₀ n) o φ ∂primaryLaw D γ 2 (gridBand d₀ n) w) =
          τ * lowResidual (div_pos (wavelength_pos (zero_lt_one.trans_le h₀) n) hD)
            (stressResidual D hF) φ := by
  have h := zero_lt_one.trans_le h₀
  have hd := gridBand_pos h n
  have hQ : (0:ℝ) < 2 := by norm_num
  have hh (b : Fin (n+1)) := lemma_2_5 hQ (hd b) hD (positionBand_mem hD h b.val F)
    (positionBand_symmetric D d₀ b.val hsym)
  choose w hw hp he hm ht using fun b => (hh b).2.2
  have hpos (b e x) := (hp b e x).1
  have hwc (b e) := (hw b e).1.continuous
  have hmass (b : Fin (n+1)) := positionBand_mass hD h₀ h₂ hF hM hG b.val
  have hB : Fintype.card (Fin (n+1)) * (bandCost 2 γ * (max lowMass bandMoment * M)) ≤ 1 := by
    simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using
      (show ((n:ℝ)+1) * (bandCost 2 γ * (max lowMass bandMoment * M)) ≤ 1 from hsmall)
  have hr := mul_nonneg (lowMass_pos.le.trans (le_max_left lowMass bandMoment))
    ((tensorMass_nonneg _ _).trans hM)
  have hμ := primaryLaw_probability D hg hQ hd hr hB hwc hpos hm hmass
  refine ⟨w,hw,hp,hm,hμ,?_,?_⟩
  · intro χ hχ hc
    exact primaryLaw_probability D hg hQ hd hr hB
      (fun b e => hχ.mul (hwc b e)) (fun b e x => mul_nonneg (hc x).1 (hpos b e x))
      (fun b => (clip_mass D hχ hc (hwc b)).trans (hm b)) hmass
  · intro τ φ
    rw [primarySource_mean hD hg 2 τ hd hw hpos he (fun b => positionBand_smooth hD h b.val F)
        (fun b => (hh b).2.1.1) φ, ← positionBand_residual_sum hD h hF n,
      LinearMap.sum_apply]
    rfl


private theorem position_zero_law {w : Fin (n+1) → Dir → Torus → ℝ}
    (hD : 0 < D) (h₀ : 0 < d₀) (hg : 0 < γ)
    (hF : Integrable (tensorValue F) dx) (hz : tensorMass (boxVolume D⁻¹) F = 0)
    (hw : ∀ b e, Continuous (w b e)) (hp : ∀ b e x, 0 ≤ w b e x)
    (hm : ∀ b, (∑ e, ∫ x, |w b e x| ∂boxVolume D⁻¹) ≤
      densityCost 2 * tensorMass (boxVolume D⁻¹) (positionBand D d₀ b.val F)) :
    primaryLaw D γ 2 (gridBand d₀ n) w = Measure.dirac blank := by
  have hH (b : Fin (n+1)) : tensorMass (boxVolume D⁻¹) (positionBand D d₀ b.val F) ≤
      0 * min (gridBand d₀ n b) 1 := by
    simpa only [hz,mul_zero,zero_mul] using positionBand_L1 hD h₀ hF b.val
  have hsum := totalWeight D hg (by norm_num : (0:ℝ) < 2) (gridBand_pos h₀ n)
    le_rfl hw hp hm hH
  have hzero : occupied (starts D γ 2 (gridBand d₀ n) w) = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [occupied_mass]
    simpa using hsum
  simp [primaryLaw,law,completeLaw,hzero]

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
  obtain ⟨w,hw,hp,hm,hμ,hν,he⟩ := position_starts hD h₀ h₂ hg hF hsym hM hG hsmall
  have h := zero_lt_one.trans_le h₀
  have hd := gridBand_pos h n
  have hi : Integrable (tensorValue F) dx := (continuous_tensorValue hF).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hwc (b e) := (hw b e).1.continuous
  have hclip (b e) : Continuous (clip χ (w b) e) := hχ.mul (hwc b e)
  have hn (b e x) : 0 ≤ clip χ (w b) e x := mul_nonneg (hc x).1 (hp b e x).1
  have hν' := hν χ hχ hc
  refine ⟨fun b => clip χ (w b), hν',hclip,hn,fun b e x hx => by simp [clip,hx],?_,?_⟩
  · exact fun hz => position_zero_law hD h hg hi hz hclip hn
      (fun b => (clip_mass D hχ hc (hwc b)).trans (hm b))
  intro τ ht
  have hl := weightedLoss_le hD h₀ hr hi hχ hc hs hone hsep hwc hp
  obtain ⟨hf,hs'⟩ := removedResidual_bounds (Q := 2) hD hg ht hd hwc
    (fun b e x => (hp b e x).1) hχ (fun x => (hc x).1)
  refine ⟨removedResidual D γ 2 τ (gridBand d₀ n) χ w,
    hf.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hl (variationRate_nonneg 2))),
    hs'.trans (ENNReal.ofReal_le_ofReal ((total_removed hd D χ w).trans hl)),?_⟩
  intro φ
  simp only [removedResidual, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    primaryMean_apply,he]
  rw [mul_sub, inv_mul_cancel_left₀ ht.ne',sub_sub_cancel]

end CriticalNS.Scheme

end Shard_PositionLaw
