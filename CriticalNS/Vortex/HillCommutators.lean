module

public import Mathlib.MeasureTheory.Measure.Support
public import CriticalNS.Foundation.BandMultipliers
public import CriticalNS.Transport.AnnularHeat
public import CriticalNS.Transport.DampedJets
public import CriticalNS.Transport.DampedTorus
public import CriticalNS.Transport.HillAveraging
public import CriticalNS.Transport.ResidualRiesz
public import CriticalNS.Vortex.DirectionEnvelope
public import CriticalNS.Vortex.TransportCommutator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translated Hill Vortex Commutators, Quadratic Covariances, and Exterior Copies

Monograph chapter `CriticalNS.Vortex.HillCommutators` consolidating 10 topological layer sections.
-/

public section
noncomputable section

open MeasureTheory Set Filter CriticalNS.Fourier UnitAddTorus
open scoped Topology Real FourierTransform

namespace CriticalNS.Scheme

/-!
## Nine Directions for the Positive-Weight Lemma

Ordered index pairs simultaneously label unit directions and linear
coefficients: diagonal pairs give coordinate directions, upper-triangular pairs
give sums, and lower-triangular pairs give differences ordered by increasing
indices. Swapping indices pairs terms automatically without enumerating nine
cases.
-/

open Hill
open scoped RealInnerProductSpace

abbrev Dir := Axis × Axis
abbrev Mat := Axis → Axis → ℝ

@[simp] theorem card_dir : Fintype.card Dir = 9 := by simp [Dir, Axis]

@[expose] def orientation (d : Dir) : ℝ := if d.2 < d.1 then -1 else 1

@[expose] def direction (d : Dir) : Vec :=
  if d.1 = d.2 then axis d.1
  else (Real.sqrt 2)⁻¹ • (axis d.2 + orientation d • axis d.1)

@[expose] def coefficient (d : Dir) : Mat →ₗ[ℝ] ℝ where
  toFun H := orientation d * H d.1 d.2
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_left_comm _ _ _

@[expose] def dyad (d : Dir) (i j : Axis) : ℝ := direction d i * direction d j

@[simp] theorem direction_diag (i : Axis) : direction (i, i) = axis i := ite_eq_left rfl

@[simp] theorem coefficient_diag (i : Axis) (H : Mat) :
    coefficient (i, i) H = H i i := by simp [coefficient, orientation]

theorem direction_norm (d : Dir) : ‖direction d‖ = 1 := by
  by_cases h : d.1 = d.2
  · simp [direction, h]
  · have ho : |orientation d| = 1 := by unfold orientation; split <;> norm_num
    have hv : ‖axis d.2 + orientation d • axis d.1‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, inner_smul_right,
        norm_smul, Real.norm_eq_abs, ho, one_mul]
      simp [Ne.symm h]; norm_num
    rw [direction, ite_eq_right h, norm_smul, hv, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (by positivity)]

private theorem dyad_off {i j : Axis} (h : i ≠ j) (k l : Axis) :
    dyad (i, j) k l =
      (axis j k + orientation (i, j) * axis i k) *
      (axis j l + orientation (i, j) * axis i l) / 2 := by
  simp only [dyad, direction, ite_eq_right h, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  field_simp; rw [Real.sq_sqrt (by norm_num)]; ring

theorem sum_pair (f : Dir → ℝ) :
    2 * ∑ d, f d = ∑ i : Axis, ∑ j : Axis, (f (i, j) + f (j, i)) := by
  rw [two_mul, Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib]
  exact congrArg _ Finset.sum_comm

private theorem sum_dyad (k l : Axis) : (∑ d : Dir, dyad d k l) = 3 * axis k l := by
  have hpair (i j : Axis) : dyad (i, j) k l + dyad (j, i) k l =
      axis i k * axis i l + axis j k * axis j l := by
    by_cases hij : i = j
    · subst j; simp [dyad]
    · rcases lt_or_gt_of_ne hij with h | h <;>
        (simp only [dyad_off h.ne, dyad_off h.ne', orientation, h, not_lt.mpr h.le, ↓reduceIte];
          ring)
  have h := sum_pair (fun d => dyad d k l)
  simp_rw [hpair] at h
  rw [← mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0), h]
  by_cases he : k = l
  · subst l; norm_num [Finset.sum_add_distrib, Axis]
  · simp [Finset.sum_add_distrib, he, Ne.symm he]

theorem decompose {H : Mat} (hs : ∀ i j, H i j = H j i) (k l : Axis) :
    (∑ d : Dir, coefficient d H * dyad d k l) = H k l := by
  have hpair (i j : Axis) :
      coefficient (i, j) H * dyad (i, j) k l + coefficient (j, i) H * dyad (j, i) k l =
        H i j * (axis i k * axis j l + axis j k * axis i l) := by
    by_cases hij : i = j
    · subst j; rw [coefficient_diag, dyad, direction_diag]; ring
    · rcases lt_or_gt_of_ne hij with h | h <;>
        (simp only [dyad_off h.ne, dyad_off h.ne', coefficient, LinearMap.coe_mk, AddHom.coe_mk,
          orientation, h, not_lt.mpr h.le, ↓reduceIte, hs j i]; ring)
  have h := sum_pair (fun d => coefficient d H * dyad d k l)
  simp_rw [hpair] at h
  rw [← mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0), h]
  simp [mul_add, Finset.sum_add_distrib, Hill.axis_apply, hs l k, two_mul]

/-- Target value for path averaging; the isotropic contribution of A is exactly 3A. -/
@[expose] def target (A : ℝ) (H : Mat) (d : Dir) : ℝ := A + coefficient d H

end CriticalNS.Scheme

namespace CriticalNS

/-!
## Choice Sum

Places discrete types, continuous positions, and the empty option in a single measurable space.
-/

open scoped ENNReal

abbrev ChoiceSpace (ι X : Type*) := Unit ⊕ (ι × X)

namespace ChoiceSpace

variable {X ι F : Type*}

@[expose] def blank : ChoiceSpace ι X := Sum.inl ()

@[expose] def place (i : ι) (x : X) : ChoiceSpace ι X := Sum.inr (i,x)

theorem measurable_place [MeasurableSpace X] [MeasurableSpace ι] (i : ι) : Measurable (place (X := X) i) :=
  measurable_inr.comp (measurable_const.prodMk measurable_id)

@[expose] def value (a : F) (f : ι → X → F) : ChoiceSpace ι X → F :=
  Sum.elim (fun _ => a) (Function.uncurry f)

@[simp] theorem value_blank (a : F) (f : ι → X → F) : value a f blank = a := rfl

@[simp] theorem value_place (a : F) (f : ι → X → F) (i : ι) (x : X) :
    value a f (place i x) = f i x := rfl

theorem value_continuous [TopologicalSpace F] [TopologicalSpace ι] [DiscreteTopology ι] [TopologicalSpace X]
    {f : ι → X → F} (a : F) (hf : ∀ i, Continuous (f i)) : Continuous (value a f) :=
  continuous_sum_dom.mpr ⟨continuous_const,continuous_prod_of_discrete_left.mpr hf⟩

variable [MeasurableSpace X] [MeasurableSpace ι] [Fintype ι]

@[expose] def occupied (μ : ι → Measure X) : Measure (ChoiceSpace ι X) :=
  ∑ i, (μ i).map (place i)

theorem occupied_mass (μ : ι → Measure X) :
    occupied μ univ = ∑ i, μ i univ := by
  simp only [occupied, sum_apply, Measure.map_apply (measurable_place _)
    MeasurableSet.univ, preimage_univ]

end ChoiceSpace

end CriticalNS

namespace CriticalNS.Scheme

/-!
## Finite-Dimensional Inverse Estimate for the Positive-Weight Lemma

Inverts on the subspace dominated by a constant multiple of A without dividing
by A, allowing A to vanish. Iterating the scalar upper bound gives injectivity
and an inverse norm bound; finite dimensionality then yields surjectivity.
-/

variable {X : Type*} {A f g : X → ℝ} {B C D δ : ℝ}

def Dominated (A : X → ℝ) (C : ℝ) (f : X → ℝ) : Prop :=
  ∀ x, |f x| ≤ C * A x

theorem Dominated.mono (hf : Dominated A C f) (hA : ∀ x, 0 ≤ A x)
    (h : C ≤ D) : Dominated A D f :=
  fun x => (hf x).trans (mul_le_mul_of_nonneg_right h (hA x))

theorem Dominated.add (hf : Dominated A C f) (hg : Dominated A D g) :
    Dominated A (C + D) (f + g) := fun x => by
  rw [Pi.add_apply, add_mul]; exact (abs_add_le _ _).trans (add_le_add (hf x) (hg x))

theorem Dominated.sub (hf : Dominated A C f) (hg : Dominated A D g) :
    Dominated A (C + D) (f - g) := fun x => by
  rw [Pi.sub_apply, add_mul]; exact (abs_sub _ _).trans (add_le_add (hf x) (hg x))

theorem Dominated.smul (hf : Dominated A C f) (r : ℝ) :
    Dominated A (|r| * C) (r • f) := fun x => by
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)

variable {V : Submodule ℝ (X → ℝ)} {T : V →ₗ[ℝ] V}

private def weightSpace (V : Submodule ℝ (X → ℝ)) (A : X → ℝ) : Submodule ℝ V where
  carrier := {f | ∃ C : ℝ, 0 ≤ C ∧ Dominated A C f.val}
  zero_mem' := ⟨0, le_rfl, fun x => by simp⟩
  add_mem' := by rintro f g ⟨C, hC, hf⟩ ⟨D, hD, hg⟩; exact ⟨C + D, add_nonneg hC hD, hf.add hg⟩
  smul_mem' := by rintro r f ⟨C, hC, hf⟩; exact ⟨|r| * C, by positivity, hf.smul r⟩

/-! Local requirement on band-limited functions f, tested only against functions admitting the given upper bound. -/
def CloseToId (T : V →ₗ[ℝ] V) (A : X → ℝ) (δ : ℝ) : Prop :=
  ∀ f : V, ∀ C : ℝ, 0 ≤ C → Dominated A C f.val →
    Dominated A (δ * C) ((T f).val - f.val)

theorem CloseToId.mono (hT : CloseToId T A δ) (hA : ∀ x, 0 ≤ A x)
    {η : ℝ} (h : δ ≤ η) : CloseToId T A η :=
  fun f C hC hf => (hT f C hC hf).mono hA (mul_le_mul_of_nonneg_right h hC)

/-- Iterating |f| ≤ |Tf| + |Tf − f| sends the remainder δⁿC to zero pointwise. -/
private theorem CloseToId.inverse_bound (hT : CloseToId T A δ) (hA : ∀ x, 0 ≤ A x)
    (hδ : 0 ≤ δ) (hδ' : δ < 1) {f : V} (hf : f ∈ weightSpace V A)
    (hB : 0 ≤ B) (hb : Dominated A B (T f).val) :
    Dominated A (B / (1 - δ)) f.val := by
  obtain ⟨C, hC, hf⟩ := hf
  let L := B / (1 - δ)
  have hL : 0 ≤ L := div_nonneg hB (sub_nonneg.mpr hδ'.le)
  have heq : L = B + δ * L := by linarith [div_mul_cancel₀ B (sub_pos.mpr hδ').ne']
  have hiter (n : ℕ) : Dominated A (L + δ ^ n * C) f.val := by
    induction n with
    | zero => simpa using hf.mono hA (le_add_of_nonneg_left hL)
    | succ n ih =>
      have h := hb.sub (hT f _ (by positivity) ih)
      rwa [sub_sub_cancel, show B + δ * (L + δ ^ n * C) = L + δ ^ (n + 1) * C by
        rw [pow_succ]; linarith] at h
  exact fun x => ge_of_tendsto'
    (by simpa using (tendsto_const_nhds (x := L) |>.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ').mul_const C)).mul_const (A x))
    fun n => hiter n x

/-- Whenever the weighted distance of each directional path average from the
identity is at most 1/6, nine positive weights are obtained within the same
finite-dimensional function space. -/
private theorem exists_positive_weights [FiniteDimensional ℝ V] {H : X → Mat}
    (T : Dir → V →ₗ[ℝ] V) (hT : ∀ d, CloseToId (T d) A (1 / 6))
    (ha : A ∈ V) (hh : ∀ i j, (fun x => H x i j) ∈ V)
    (hs : ∀ x i j, H x i j = H x j i)
    (hb : ∀ x i j, |H x i j| ≤ A x / 4) :
    ∃ m : Dir → V,
      (∀ d x, (T d (m d)).val x = target (A x) (H x) d) ∧
      (∀ d x, A x / 2 ≤ (m d).val x ∧ (m d).val x ≤ 3 * A x / 2) ∧
      (∀ x i j, ∑ d, (T d (m d)).val x * dyad d i j =
        H x i j + 3 * A x * Hill.axis i j) := by
  have hA (x : X) : 0 ≤ A x := by linarith [hb x 0 0, abs_nonneg (H x 0 0)]
  have hcoef (d : Dir) (x : X) : |coefficient d (H x)| ≤ A x / 4 := by
    simp only [coefficient, LinearMap.coe_mk, AddHom.coe_mk, orientation]
    split <;> simpa using hb x d.1 d.2
  let y (d : Dir) : V :=
    ⟨fun x => target (A x) (H x) d, V.add_mem ha (V.smul_mem (orientation d) (hh d.1 d.2))⟩
  have hy (d : Dir) : Dominated A (5 / 4) (y d).val := fun x => by
    dsimp [y, target]
    linarith [abs_add_le (A x) (coefficient d (H x)), abs_of_nonneg (hA x), hcoef d x]
  have hpre (d : Dir) : ∃ f : V, T d f = y d ∧
      Dominated A (3 / 2) f.val ∧ Dominated A (1 / 4) (f.val - (y d).val) := by
    let S := weightSpace V A
    let R : S →ₗ[ℝ] S := (T d).restrict fun f ⟨C, hC, hf⟩ =>
      ⟨1 / 6 * C + C, by positivity, sub_add_cancel (T d f).val f.val ▸ (hT d f C hC hf).add hf⟩
    have hinj : Function.Injective R := fun f g he => Subtype.ext <| sub_eq_zero.mp <|
      Subtype.ext <| funext fun x => abs_nonpos_iff.mp <| by
        have h0 : T d (f.val - g.val) = 0 := by
          rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val he
        simpa using (hT d).inverse_bound hA (by norm_num) (by norm_num)
          (S.sub_mem f.property g.property) (B := 0) le_rfl (by rw [h0]; intro y; simp) x
    obtain ⟨⟨f, hfS⟩, hf⟩ :=
      (LinearMap.injective_iff_surjective (K := ℝ) (V := ↥S) (f := R)).mp hinj
        ⟨y d, 5 / 4, by norm_num, hy d⟩
    have he : T d f = y d := congrArg Subtype.val hf
    have hbd : Dominated A (3 / 2) f.val := by
      rw [show (3 / 2 : ℝ) = 5 / 4 / (1 - 1 / 6) by norm_num]
      exact (hT d).inverse_bound hA (by norm_num) (by norm_num) hfS (by norm_num) (he.symm ▸ hy d)
    exact ⟨f, he, hbd, fun x => by
      simpa only [he, Pi.sub_apply, abs_sub_comm, show (1 / 6 : ℝ) * (3 / 2) = 1 / 4 by norm_num] using
        hT d f _ (by norm_num) hbd x⟩
  choose m hm hbound hdiff using hpre
  refine ⟨m, fun d x => by rw [hm], fun d x => ?_, fun x i j => ?_⟩
  · have h2 := abs_le.mp (hdiff d x)
    simp only [Pi.sub_apply, y, target] at h2
    constructor <;> linarith [abs_le.mp (hbound d x), abs_le.mp (hcoef d x)]
  · simp_rw [hm, y, target, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_dyad,
      decompose (hs x)]; ring

end CriticalNS.Scheme

namespace CriticalNS

/-!
## Choice Law

Supplements the empty option by the remaining mass; on compact spaces, finitely many representatives are chosen within the probability support.
-/

open scoped ENNReal

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

@[expose] def completeLaw (μ : Measure X) (a : X) : Measure X :=
  μ + (1 - μ univ) • Measure.dirac a

theorem completeLaw_probability (h : μ univ ≤ 1) (a : X) :
    IsProbabilityMeasure (completeLaw μ a) :=
  ⟨by simp [completeLaw, add_tsub_cancel_of_le h]⟩

theorem completeLaw_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : X → F} (a : X) (hf : StronglyMeasurable f) (hi : Integrable f μ) :
    (∫ x, f x ∂completeLaw μ a) = (∫ x, f x ∂μ) + (1 - μ univ).toReal • f a := by
  rw [completeLaw, integral_add_measure hi ((integrable_dirac' hf eNorm_lt_top).smul_measure
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)),
    integral_smul_measure, integral_dirac' f a hf]

theorem finite_supported_moments [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    [SecondCountableTopology X] [IsProbabilityMeasure μ]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : X → F} (hf : Continuous f) :
    ∃ (n : ℕ) (x : Fin n → X) (p : Fin n → ℝ),
      n ≤ Module.finrank ℝ F + 1 ∧ (∀ i, x i ∈ μ.support) ∧ (∀ i, 0 < p i) ∧
        ∑ i, p i = 1 ∧ ∑ i, p i • f (x i) = ∫ y, f y ∂μ :=
  finite_moments (Measure.isClosed_support.isCompact.image hf) Measure.support_mem_ae
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end

namespace ChoiceSpace
variable {X ι : Type*} [MeasurableSpace X] [MeasurableSpace ι] [Fintype ι]
    {μ : ι → Measure X}

scoped instance opens [TopologicalSpace ι] [DiscreteTopology ι] [BorelSpace ι]
    [TopologicalSpace X] [OpensMeasurableSpace X] : OpensMeasurableSpace (ChoiceSpace ι X) :=
  opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hs =>
    measurableSet_sum_iff.mpr ⟨(hs.preimage continuous_inl).measurableSet,
      (hs.preimage continuous_inr).measurableSet⟩

@[expose] def law (μ : ι → Measure X) := completeLaw (occupied μ) blank

theorem law_probability (hm : (∑ i, μ i univ) ≤ 1) : IsProbabilityMeasure (law μ) :=
  completeLaw_probability (by rw [occupied_mass]; exact hm) _

theorem law_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : ChoiceSpace ι X → F} (hg : StronglyMeasurable g)
    (hi : ∀ i, Integrable (fun x => g (place i x)) (μ i)) :
    (∫ o, g o ∂law μ) = (∑ i, ∫ x, g (place i x) ∂μ i) +
      (1 - ∑ i, μ i univ).toReal • g blank := by
  have hint : Integrable g (occupied μ) := integrable_finsetSum_measure.mpr fun i _ =>
    (integrable_map_measure hg.aestronglyMeasurable (measurable_place i).aemeasurable).mpr (hi i)
  rw [law, completeLaw_integral blank hg hint, occupied_mass, occupied,
    integral_finsetSum_measure (integrable_finsetSum_measure.mp hint)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_map (measurable_place i).aemeasurable
    hg.aestronglyMeasurable

end ChoiceSpace

end CriticalNS

namespace CriticalNS.Scheme

/-!
## Finite Frequency Bands and Path-Translation Averages

The translation distribution may be any finite positive measure on the torus.
Finite Fourier expansion shows that the frequency band does not expand, and a
probability measure has unit zero-frequency multiplier, preserving the integral
of each weight.
-/

section

open scoped ComplexConjugate

abbrev Freq := Axis → ℤ

@[expose] def coeff (f : Torus → ℝ) (k : Freq) := mFourierCoeff (fun x => (f x : ℂ)) k

theorem coeff_add {f g : Torus → ℝ} (hf : SmoothScalar f) (hg : SmoothScalar g) (k : Freq) :
    coeff (f + g) k = coeff f k + coeff g k := by
  simp_rw [coeff, Pi.add_apply, mFourierCoeff_eq_integral_dx, Complex.ofReal_add, add_mul]
  exact integral_add (integrable_mul_mFourier ((hf.memLp 1).integrable le_rfl) _)
    (integrable_mul_mFourier ((hg.memLp 1).integrable le_rfl) _)

theorem coeff_smul (f : Torus → ℝ) (c : ℝ) (k : Freq) :
    coeff (c • f) k = c • coeff f k := by
  rw [Complex.real_smul]; exact mFourierCoeff_real_const_mul f c k

/-! Space of all real trigonometric polynomials supported on a given finite frequency set S. -/
@[expose] def band (S : Finset Freq) : Submodule ℝ (Torus → ℝ) where
  carrier := {f | SmoothScalar f ∧ ∀ k ∉ S, coeff f k = 0}
  zero_mem' := by
    refine ⟨contDiff_const, fun k _ => ?_⟩
    change mFourierCoeff (fun _ : Torus => ((0 : ℝ) : ℂ)) k = 0
    rw [mFourierCoeff_real_const]
    simp
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨ContDiff.add hf hg, fun k hk => by rw [coeff_add hf hg, hf' k hk, hg' k hk, add_zero]⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    exact ⟨ContDiff.const_smul c hf, fun k hk => by rw [coeff_smul, hf' k hk, smul_zero]⟩

variable {S : Finset Freq} {f : Torus → ℝ}

def bandCoeffs (S : Finset Freq) : band S →ₗ[ℝ] (S → ℂ) where
  toFun f k := coeff f.val k.val
  map_add' f g := funext fun k => coeff_add f.property.1 g.property.1 k.val
  map_smul' c f := funext fun k => coeff_smul f.val c k.val

theorem bandCoeffs_injective (S : Finset Freq) : Function.Injective (bandCoeffs S) :=
  fun f g he => Subtype.ext <| smooth_ext_of_mFourierCoeff f.property.1 g.property.1 fun k =>
    if hk : k ∈ S then congrFun he ⟨k, hk⟩ else (f.property.2 k hk).trans (g.property.2 k hk).symm

instance (S : Finset Freq) : FiniteDimensional ℝ (band S) :=
  FiniteDimensional.of_injective (bandCoeffs S) (bandCoeffs_injective S)

@[expose] def pathMean (μ : Measure Torus) (f : Torus → ℝ) (x : Torus) :=
  ∫ y, f (x - y) ∂μ

def pathSymbol (μ : Measure Torus) (k : Freq) : ℂ := ∫ y, mFourier (-k) y ∂μ

private theorem pathMean_repr (μ : Measure Torus) [IsFiniteMeasure μ] (hf : f ∈ band S) :
    SmoothScalar (pathMean μ f) ∧ ∀ k, coeff (pathMean μ f) k = coeff f k * pathSymbol μ k := by
  have hfc : FiniteSymbol (coeff f) :=
    ⟨S.finite_toSet.subset fun k hk => by_contra fun h => hk (hf.2 k h), mFourierCoeff_real_neg f⟩
  have hfp : FiniteSymbol (fun k => coeff f k * pathSymbol μ k) :=
    ⟨hfc.1.subset (Function.support_mul_subset_left _ _), fun k => by
      simp only [hfc.2, map_mul, pathSymbol, ← integral_conj, neg_neg, mFourier_neg,
        starRingEnd_self_apply]⟩
  have hker : pathMean μ f = kernel (fun k => coeff f k * pathSymbol μ k) := funext fun x =>
    Complex.ofReal_inj.mp <| by
      have h : kernel (coeff f) = f := realSynthesis_mFourierCoeff hf.1
      rw [hfp.ofReal_kernel]
      unfold pathMean pathSymbol
      simpa only [h, mul_one, Complex.ofReal_one, one_mul] using
        hfc.integral_eq_synthesis (μ := μ) (integrable_const 1) x
  exact ⟨hker ▸ hfp.smooth_kernel, fun k => hker ▸ hfp.coeff_kernel k⟩

theorem pathMean_mem_band (μ : Measure Torus) [IsFiniteMeasure μ] (hf : f ∈ band S) :
    pathMean μ f ∈ band S :=
  let ⟨hs, hc⟩ := pathMean_repr μ hf
  ⟨hs, fun k hk => by rw [hc, hf.2 k hk, zero_mul]⟩

theorem shifted_integrable (μ : Measure Torus) [IsFiniteMeasure μ] (hf : Continuous f)
    (x : Torus) : Integrable (fun y => f (x - y)) μ :=
  (hf.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact

private def pathMap (S : Finset Freq) (μ : Measure Torus) [IsFiniteMeasure μ] :
    band S →ₗ[ℝ] band S where
  toFun f := ⟨pathMean μ f.val, pathMean_mem_band μ f.property⟩
  map_add' f g := Subtype.ext <| funext fun x =>
    integral_add (shifted_integrable μ f.property.1.continuous x)
      (shifted_integrable μ g.property.1.continuous x)
  map_smul' c f := Subtype.ext <| funext fun x => integral_const_mul c (fun y => f.val (x - y))

end

/-!
## Short Paths

Controls short translations directly via the weighted Bernstein inequality, keeping the distance loss linear and retaining the local slow-variation factor.
-/

section

open Chart Rotations Damped
open scoped ContDiff

variable {h Q C r : ℝ} {A f : Torus → ℝ} {p : ℕ} {S : Finset Freq}

@[expose] def freqBall (h Q : ℝ) : Finset Freq :=
  (frequencyCube ⌊Q / (2 * π * h)⌋₊).filter fun k => ‖scaledFrequency h k‖ ≤ Q

theorem mem_freqBall (hh : 0 < h) {k : Freq} :
    k ∈ freqBall h Q ↔ ‖scaledFrequency h k‖ ≤ Q := by
  rw [freqBall, Finset.mem_filter]; exact ⟨And.right, fun hk => ⟨cube_of_radius hh hk, hk⟩⟩

theorem mem_freq_band (hh : 0 < h) :
    f ∈ band (freqBall h Q) ↔ SmoothScalar f ∧ ∀ k, Q < ‖scaledFrequency h k‖ → coeff f k = 0 := by
  change (SmoothScalar f ∧ ∀ k ∉ freqBall h Q, coeff f k = 0) ↔ _
  simp only [mem_freqBall hh, not_le]

private def Slow (A : Torus → ℝ) (h : ℝ) (p : ℕ) : Prop :=
  ∀ x y, A y ≤ (1 + flatDist x y / h) ^ p * A x

@[expose] def allowedShift (Q : ℝ) (p : ℕ) := (1/6:ℝ) / (1 + 3 * (Q * momentMax p 1) * 2^p)

private theorem allowedShift_pos (hQ : 1 ≤ Q) (p : ℕ) : 0 < allowedShift Q p := by
  have hM := momentMax_nonneg p 1
  have hq := zero_lt_one.trans_le hQ
  unfold allowedShift; positivity

private theorem short_path_close (hh : 0 < h) (hQ : 1 ≤ Q) (hA : ∀ x, 0 ≤ A x) (hs : Slow A h p)
    {μ : Measure Torus} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, flatDist y 0 ≤ allowedShift Q p * h) :
    CloseToId (pathMap (freqBall h Q) μ) A (1 / 6) := by
  set r := allowedShift Q p
  have hM := momentMax_nonneg p 1
  have hq := zero_lt_one.trans_le hQ
  have hr : 0 < r := allowedShift_pos hQ p
  have hcost : 3 * (Q * momentMax p 1) * (1 + r) ^ p * r ≤ 1 / 6 := by
    have hr1 : r ≤ 1 :=
      (div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 6) (le_add_of_nonneg_right (by positivity))).trans
        (by norm_num)
    calc 3 * (Q * momentMax p 1) * (1 + r) ^ p * r
        ≤ 3 * (Q * momentMax p 1) * 2 ^ p * r := by gcongr; linarith
      _ ≤ (1 + 3 * (Q * momentMax p 1) * 2 ^ p) * r := by gcongr; linarith
      _ = 1 / 6 := mul_div_cancel₀ _ (by positivity)
  intro f C hC hb x
  obtain ⟨hsm, hsp⟩ := (mem_freq_band hh).mp f.property
  have hAx := hA x
  let a := rep x
  have ha : wrap a = x := wrap_rep x
  have hgrad (z : Vec) (hz : z ∈ Metric.closedBall a (r * h)) :
      ‖fderiv ℝ (f.val ∘ wrap) z‖ ≤ 3 * (Q * momentMax p 1) * (1 + r) ^ p * C * A x / h := by
    have hdz : flatDist x (wrap z) / h ≤ r := by
      rw [div_le_iff₀ hh, ← ha]
      exact (flatDist_wrap_le a z).trans (by rw [dist_comm]; exact Metric.mem_closedBall.mp hz)
    have hfd := flatDist_nonneg x (wrap z)
    have hAz : A (wrap z) ≤ (1 + r) ^ p * A x := (hs _ _).trans (by gcongr)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    calc ‖fderiv ℝ (f.val ∘ wrap) z v‖
        = ‖∑ i : Axis, fderiv ℝ (f.val ∘ wrap) z (v i • Hill.axis i)‖ := by rw [← map_sum, axes_sum]
      _ ≤ ∑ i : Axis, ‖fderiv ℝ (f.val ∘ wrap) z (v i • Hill.axis i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Axis, ‖v‖ * ((Q * momentMax p 1) * (C * ((1 + r) ^ p * A x)) / h) :=
          Finset.sum_le_sum fun i _ => by
            rw [map_smul, norm_smul, Real.norm_eq_abs]
            have := hA (wrap z)
            gcongr
            · exact PiLp.norm_apply_le v i
            · rw [← partialX_lift (g := f.val) (v := f.val ∘ wrap) (fun _ => rfl)
                ((smooth_wrap hsm).differentiable (by simp)), le_div_iff₀ hh, mul_comm]
              have hw (y : Torus) : |f.val y| ≤ (1 + flatDist (wrap z) y / h) ^ p * (C * A (wrap z)) := by
                rw [← mul_left_comm]; exact (hb y).trans (by gcongr; exact hs _ _)
              exact (show h * |partialX i f.val (wrap z)| ≤ Q * momentMax p 1 * (C * A (wrap z)) by
                simpa [bernsteinCosts, mul_assoc] using
                  uniform_bernstein hh hQ hC (hA _) hsm hsp (wrap z) hw [i] (by simp)).trans
                (by gcongr)
      _ = _ := by simp [Axis]; ring
  change |(∫ y, f.val (x - y) ∂μ) - f.val x| ≤ _
  rw [← Real.norm_eq_abs, show (∫ y, f.val (x - y) ∂μ) - f.val x = ∫ y, f.val (x - y) - f.val x ∂μ by
    rw [integral_sub (shifted_integrable μ hsm.continuous x) (integrable_const _),
      integral_const, probReal_univ, one_smul]]
  refine (norm_integral_le_of_norm_le_const (C := 1 / 6 * C * A x) ?_).trans
    (by rw [probReal_univ, mul_one, mul_assoc])
  filter_upwards [hμ] with y hy
  have hba : ‖a - rep y - a‖ = flatDist y 0 := by rw [sub_sub_cancel_left, norm_neg, rep_norm]
  have hmvt := (convex_closedBall a (r * h)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (smooth_wrap hsm).differentiable (by simp) z) hgrad
    (Metric.mem_closedBall_self ((flatDist_nonneg _ _).trans hy))
    (Metric.mem_closedBall.mpr (by rw [dist_eq_norm, hba]; exact hy))
  rw [Function.comp_apply, Function.comp_apply, wrap_sub, ha, wrap_rep, hba] at hmvt
  calc ‖f.val (x - y) - f.val x‖
      ≤ 3 * (Q * momentMax p 1) * (1 + r) ^ p * C * A x / h * flatDist y 0 := hmvt
    _ = 3 * (Q * momentMax p 1) * (1 + r) ^ p * (flatDist y 0 / h) * C * A x := by ring
    _ ≤ 3 * (Q * momentMax p 1) * (1 + r) ^ p * r * C * A x := by
        gcongr; exact (div_le_iff₀ hh).mpr hy
    _ ≤ 1 / 6 * C * A x := by gcongr

end

end CriticalNS.Scheme

namespace CriticalNS.Fourier

/-!
## Band Stress

Projects and band-limits the residual on the unit torus before inverting −Δ
componentwise. Divergence at physical period D brings a factor D⁻¹, giving
coefficient D / D³ in front of the symmetrized gradient. The second term in the
row divergence vanishes by divergence-freeness, and the frequency support
remains the original open annulus.
-/

open scoped ENNReal

variable {m : (Axis → ℤ) → ℂ} {u : Slice} {F : TensorField} {μ : Measure Torus}
  {D d : ℝ} {G : Residual}

theorem partialX_add {f g : Torus → ℝ} (hf : SmoothScalar f) (hg : SmoothScalar g) (j : Axis) :
    partialX j (f+g) = partialX j f + partialX j g := by
  funext x
  have h := ((hasDerivAt_shift hf j x 0).add (hasDerivAt_shift hg j x 0)).deriv
  have hzero : project 0 = 0 := by ext i; rfl
  simpa only [Pi.single_zero, hzero, add_zero] using! h

theorem smoothTensor_smul (hF : SmoothTensor F) (c : ℝ) : SmoothTensor (c • F) :=
  fun i j => (hF i j).const_smul c

theorem tensorDiv_smul (hF : SmoothTensor F) (c : ℝ) :
    tensorDiv (c • F) = c • tensorDiv F := by
  rw [tensorDiv, tensorDiv, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => partialSlice_smul (hF.column j) c j

@[expose] def symGradient (u : Slice) : TensorField :=
  fun i j => partialX j (fun x => u x i) + partialX i (fun x => u x j)

private theorem smooth_symGradient (hu : SmoothSlice u) : SmoothTensor (symGradient u) :=
  fun i j => ContDiff.add ((hu i).partialX j) ((hu j).partialX i)

theorem greenSymbol_zero (m : (Axis → ℤ) → ℂ) : greenSymbol m 0 = 0 := by simp [greenSymbol, frequencySquare]

private theorem FiniteSymbol.laplacian_green_residual (hm : FiniteSymbol m) (hz : m 0 = 0)
    (h : forceNorm G ≠ ∞) : laplacianSlice (hm.green.residual G) = -hm.residual G := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  have hden : laplacianSlice (vectorDensity (greenSymbol m) μ u) = -vectorDensity m μ u := by
    rw [hm.realize_density hu hm.green (fun _ hk => by rw [greenSymbol, hk, zero_div]),
      hm.laplacian_green hz, ← hm.realize_density hu hm (fun _ hk => hk)]
  rw [hm.green.residual_of_force (greenSymbol_zero _) hu he, hm.residual_of_force hz hu he,
    ← leray_laplacianSlice (hm.green.smooth_vectorDensity hu), hden,
    ← neg_one_smul ℝ (vectorDensity m μ u), leray_smul (hm.smooth_vectorDensity hu), neg_one_smul]

@[expose] def bandStress (hd : 0 < d) (hD : 0 < D) (G : Residual) : TensorField :=
  (D/D^3) • symGradient ((finite_bandSymbol (div_pos hd hD)).green.residual G)

theorem bandStress_eq (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞) :
    bandStress hd hD G = (-D) • symGradient (poissonSlice (residualBand hd hD G)) := by
  have hm := finite_bandSymbol (div_pos hd hD)
  have hs := hm.smooth_residual_of_force (bandSymbol_zero _) h
  have hg := hm.green.smooth_residual_of_force (greenSymbol_zero _) h
  have hsym (a : ℝ) : symGradient (a • poissonSlice (hm.residual G)) =
      a • symGradient (poissonSlice (hm.residual G)) := by
    funext i j x
    simp only [symGradient, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Pi.add_apply,
      partialX_const_mul ((smooth_poissonSlice hs) _), mul_add]
  have hps (a : ℝ) : poissonSlice (a • hm.residual G) = a • poissonSlice (hm.residual G) := by
    ext x i; exact congrFun (solvePoisson_const_mul (hs i) a) x
  have hgr : hm.green.residual G = -poissonSlice (hm.residual G) := by
    have hi : (∫ x, hm.green.residual G x ∂dx) = 0 := by
      rw [← hm.green.residual_projected (greenSymbol_zero _) h, CriticalNS.Fourier.integral_leray hg]
    have he : poissonSlice (laplacianSlice (hm.green.residual G)) = hm.green.residual G := by
      ext x i
      simp only [poissonSlice_apply, laplacianSlice_apply, solvePoisson_laplacianX (hg i), sub_eq_self]
      simpa using ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integral_comp_comm hg.integrable).trans
        (by rw [hi, map_zero])
    rw [hm.laplacian_green_residual (bandSymbol_zero _) h, ← neg_one_smul ℝ, hps (-1),
      neg_one_smul] at he
    exact he.symm
  rw [bandStress, hgr, ← neg_one_smul ℝ, hsym (-1), residualBand, FiniteSymbol.physicalResidual,
    hps _, hsym _, smul_smul, smul_smul]
  congr 1; ring

theorem smooth_bandStress (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞) :
    SmoothTensor (bandStress hd hD G) :=
  smoothTensor_smul (smooth_symGradient
    ((finite_bandSymbol (div_pos hd hD)).green.smooth_residual_of_force (greenSymbol_zero _) h)) _

theorem bandStress_symmetric (hd : 0 < d) (hD : 0 < D) (G : Residual)
    (x : Torus) (i j : Axis) :
    bandStress hd hD G i j x = bandStress hd hD G j i x := by
  simp only [bandStress, Pi.smul_apply, symGradient, add_comm]

theorem bandStress_div (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞) :
    D⁻¹ • tensorDiv (bandStress hd hD G) = -residualBand hd hD G := by
  have hm := finite_bandSymbol (div_pos hd hD)
  have hs := hm.green.smooth_residual_of_force (greenSymbol_zero _) h
  have htd : tensorDiv (symGradient (hm.green.residual G)) = laplacianSlice (hm.green.residual G) := by
    ext x i
    have h0 : partialX i (divergenceX (hm.green.residual G)) x = 0 := by
      rw [← hm.green.residual_projected (greenSymbol_zero _) h, divergenceX_leray hs]
      exact congrArg (· i) (congrFun gradientX_zero x)
    rw [tensorDiv_apply, laplacianSlice_apply]
    unfold laplacianX; conv_rhs => rw [← add_zero (∑ j, _), ← h0]
    unfold divergenceX
    rw [partialX_sum _ (g := fun j => partialX j (fun y => hm.green.residual G y j))
        (fun j _ => (hs j).partialX j), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [symGradient, partialX_add ((hs i).partialX j) ((hs j).partialX i), Pi.add_apply,
        partialX_comm (hs j) j i]
  rw [bandStress, tensorDiv_smul (smooth_symGradient hs), htd,
    hm.laplacian_green_residual (bandSymbol_zero _) h, smul_smul, div_eq_mul_inv,
    inv_mul_cancel_left₀ hD.ne', smul_neg]
  rfl

end CriticalNS.Fourier

namespace CriticalNS.Scheme

/-!
## Weight Majorant

Common upper bound for the positive-weight lemma, comparing reproducing kernels on arbitrary frequency balls and allowing the zero mode.
-/

open Chart Rotations Damped
open scoped ContDiff

variable {h Q R : ℝ} {f : Torus → ℝ} {H : TensorField}

@[expose] def lowCost (s : ℝ) := (max 1 s)^36 * lowDecay 36 / (s^3 * lowerMass)

theorem lowCost_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ lowCost s :=
  div_nonneg (mul_nonneg (by positivity) (lowDecay_nonneg _))
    (mul_nonneg (pow_nonneg hs _) lowerMass_pos.le)

@[expose] def majorantRadius (Q : ℝ) := max Q (envelopeRadius 4)

theorem majorantRadius_ge (Q : ℝ) : 1 ≤ majorantRadius Q :=
  (one_le_radius _).trans (le_max_right _ _)

@[expose] def positiveSymbol (h : ℝ) := envelopeSymbol positiveKernel h

@[expose] def positiveAverage (h : ℝ) (H : TensorField) : Torus → ℝ :=
  scalarMultiplier (positiveSymbol h) (fun x => ‖tensorValue H x‖)

@[expose] def majorant (h Q : ℝ) (H : TensorField) (x : Torus) :=
  4 * lowCost (2*π/Q) * positiveAverage h H x

private theorem tensor_int (hH : ∀ i j, H i j ∈ band (freqBall h Q)) :
    Integrable (tensorValue H) dx :=
  integrable_tensorValue fun j =>
    (SmoothTensor.column (F := H) (fun i j => (hH i j).1) j).integrable

theorem positiveAverage_mem (hh : 0 < h) (Q : ℝ) (H : TensorField) :
    positiveAverage h H ∈ band (freqBall h (majorantRadius Q)) := by
  have hK := actual_kernel.finite hh
  refine (mem_freq_band hh).mpr ⟨hK.smooth_scalar _, fun k hk => ?_⟩
  rw [coeff, positiveAverage, positiveSymbol, hK.coeff_scalar,
    actual_kernel.support h k ((le_max_right _ _).trans_lt hk), zero_mul]

theorem majorant_mem (hh : 0 < h) (Q : ℝ) (H : TensorField) :
    majorant h Q H ∈ band (freqBall h (majorantRadius Q)) :=
  (band _).smul_mem (4 * lowCost (2*π/Q)) (positiveAverage_mem hh Q H)

theorem majorant_nonneg (hh : 0 < h) (hQ : 0 < Q)
    (hH : ∀ i j, H i j ∈ band (freqBall h Q)) (x : Torus) : 0 ≤ majorant h Q H x :=
  mul_nonneg (mul_nonneg (by norm_num) (lowCost_nonneg (by positivity))) <|
    nonneg_convolution (actual_kernel.finite hh) (actual_kernel.kernel_nonneg hh)
      (tensor_int hH).norm (fun _ => norm_nonneg _) x

private theorem entry_bound (hh : 0 < h) (hQ : 0 < Q)
    (hH : ∀ i j, H i j ∈ band (freqBall h Q)) (x : Torus) (i j : Axis) :
    |H i j x| ≤ majorant h Q H x / 4 := by
  have hdom (y : Torus) :
      |kernel (lowSymbol (h / Q)) y| ≤ lowCost (2 * π / Q) * kernel (positiveSymbol h) y := by
    obtain ⟨hi, hF⟩ := Kernel.inverse_kernel smooth_lowProfile compactSupport_lowProfile
    refine (finite_lowSymbol (div_pos hh hQ)).compare_scaled (actual_kernel.finite hh)
      hi kernel_integrable (a := 2 * π * (h / Q)) (by positivity) hh
      (fun k => by rw [hF]; rfl) (fun _ => rfl) (fun z => ?_) y
    rw [show 2 * π * (h / Q) / h = 2 * π / Q by field_simp]
    set s := 2 * π / Q
    have hs : 0 < s := by positivity
    have hlow := lowerMass_pos; have hlc := lowCost_nonneg hs.le
    have hz : 1 + ‖s • z‖ ≤ max 1 s * (1 + ‖z‖) := by
      rw [norm_smul, Real.norm_of_nonneg hs.le, mul_add, mul_one]
      gcongr; exacts [le_max_left _ _, le_max_right _ _]
    calc ‖𝓕⁻ lowProfile z‖
        ≤ (max 1 s) ^ 36 * lowDecay 36 / (1 + ‖s • z‖) ^ 36 := by
          rw [le_div_iff₀' (by positivity)]
          calc (1 + ‖s • z‖) ^ 36 * ‖𝓕⁻ lowProfile z‖
              ≤ (max 1 s * (1 + ‖z‖)) ^ 36 * ‖𝓕⁻ lowProfile z‖ := by gcongr
            _ = (max 1 s) ^ 36 * ((1 + ‖z‖) ^ 36 * ‖𝓕⁻ lowProfile z‖) := by ring
            _ ≤ (max 1 s) ^ 36 * lowDecay 36 := by gcongr; exact low_decay 36 z
      _ = lowCost s * (s ^ 3 * (lowerMass / (1 + ‖s • z‖) ^ 36)) := by unfold lowCost; field_simp
      _ ≤ lowCost s * (s ^ 3 * positiveKernel (s • z)) := by gcongr; exact kernel_lower _
  have hf := (mem_freq_band hh).mp (hH i j)
  have hK := actual_kernel.finite hh
  suffices |H i j x| ≤ lowCost (2 * π / Q) * positiveAverage h H x from
    this.trans_eq (by rw [majorant]; ring)
  rw [← congrFun (reproduced_of_bound hh hQ hf.1 hf.2) x,
    (finite_lowSymbol (div_pos hh hQ)).scalar_eq_integral ((hf.1.memLp 1).integrable le_rfl),
    ← Real.norm_eq_abs, positiveAverage, positiveSymbol,
    hK.scalar_eq_integral (tensor_int hH).norm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((integrable_smul_convolution hK.smooth_kernel.continuous (tensor_int hH).norm x).const_mul _)
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
  gcongr
  · exact (abs_nonneg _).trans (hdom _)
  · exact hdom _
  · exact (Hill.coord_le (column H j y) i).trans (PiLp.norm_apply_le (tensorValue H y) j)

end CriticalNS.Scheme

namespace CriticalNS.Fourier

/-!
## Band Stress Mass

Physical Frobenius mass of the band stress. Force and stress representatives
yield gains of d and 1, respectively. Kernel bounds for coordinate
multi-derivatives are proved first, and constants are then unified by order.
-/

open Chart
open scoped ENNReal

variable {u : Slice} {F : TensorField} {μ : Measure Torus} {D d ρ : ℝ} {G : Residual}

@[expose] def partialsTensor (js : List Axis) (F : TensorField) : TensorField := fun i j => partials js (F i j)

@[expose] def physicalTensorPartial (D : ℝ) (js : List Axis) (F : TensorField) : TensorField :=
  (D^js.length)⁻¹ • partialsTensor js F

theorem physicalTensorPartial_nil (D : ℝ) (F : TensorField) :
    physicalTensorPartial D [] F = F := by
  simp only [physicalTensorPartial, List.length_nil, pow_zero, inv_one, one_smul]; rfl

theorem smooth_partialsTensor (hF : SmoothTensor F) (js : List Axis) :
    SmoothTensor (partialsTensor js F) := fun i j => (hF i j).partials js

theorem partialsTensor_smul (hF : SmoothTensor F) (a : ℝ) (js : List Axis) :
    partialsTensor js (a • F) = a • partialsTensor js F := by
  induction js with
  | nil => rfl
  | cons k js ih =>
    funext i j
    change partialX k (partialsTensor js (a • F) i j) = _
    rw [ih]; exact partialX_const_mul (smooth_partialsTensor hF js i j) a k

theorem tensorMass_smul (μ : Measure Torus) (F : TensorField) (c : ℝ) :
    tensorMass μ (c • F) = |c| * tensorMass μ F := by
  have he (x : Torus) : tensorValue (c • F) x = c • tensorValue F x := rfl
  simp only [tensorMass, he, norm_smul, Real.norm_eq_abs, integral_const_mul]

theorem tensorMass_box (hD : 0 < D) (F : TensorField) :
    tensorMass (boxVolume D⁻¹) F = D^3 * tensorMass dx F := by
  rw [tensorMass, integral_boxVolume (inv_pos.mpr hD), inv_pow, inv_inv, tensorMass]

theorem norm_tensorValue_transpose (F : TensorField) (x : Torus) :
    ‖tensorValue (fun i j => F j i) x‖ = ‖tensorValue F x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [tensorValue_norm_sq, tensorValue_norm_sq, Finset.sum_comm]

private theorem FiniteSymbol.partials_residual {m : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m)
    (hz : m 0 = 0) (h : forceNorm G ≠ ∞ ∨ stressNorm D G ≠ ∞) (js : List Axis) :
    partialsSlice js (hm.residual G) = (hm.derivs js).residual G := by
  rcases h with hf | hs
  · obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density hf
    rw [hm.residual_of_force hz hu he,
      (hm.derivs js).residual_of_force (derivsSymbol_zero_at hz _) hu he,
      partialsSlice_leray (hm.smooth_vectorDensity hu), hm.partials_vectorDensity hu]
  · obtain ⟨μ, _, _, R, hR, _, he⟩ := stressNorm_density hs
    have hcomm (j : Axis) : derivsSymbol js (derivSymbol j m) = derivSymbol j (derivsSymbol js m) := by
      induction js with
      | nil => rfl
      | cons l js ih =>
        rw [derivsSymbol, ih, derivsSymbol]; funext k; exact mul_left_comm _ _ _
    have hsm (j : Axis) := (hm.deriv j).smooth_vectorDensity (integrable_column hR j)
    rw [hm.residual_of_stress hR he, (hm.derivs js).residual_of_stress hR he,
      partialsSlice_sum (V := fun j => D⁻¹ • leray (vectorDensity (derivSymbol j m) μ (column R j)))
        (fun j => (smooth_leray (hsm j)).smul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [partialsSlice_smul (smooth_leray (hsm j)), partialsSlice_leray (hsm j),
      (hm.deriv j).partials_vectorDensity (integrable_column hR j), hcomm]

private theorem green_band_L1_uniform (n : ℕ) :
    ∃ C > (0 : ℝ), ∀ js : List Axis, js.length = n → ∀ r : ℝ, 0 < r →
      (∫ x, lerayMajorant (derivsSymbol js (greenSymbol (bandSymbol r))) x ∂dx) ≤
        C * r ^ 2 / r ^ n := by
  obtain ⟨C, hC, hb⟩ := uniform_derivative_constants
    (P := fun _ js a => ∀ r : ℝ, 0 < r →
      (∫ x, lerayMajorant (derivsSymbol js (greenSymbol (bandSymbol r))) x ∂dx) ≤
        a * r ^ 2 / r ^ js.length)
    (fun _ _ _ _ hab ha r hr => (ha r hr).trans (by gcongr))
    (fun _ js => by
      obtain ⟨C, hC, hb⟩ := annularSupport_bandProfile.green.leray_L1
        (smooth_greenProfile smooth_bandProfile annularSupport_bandProfile)
        (by norm_num : (0 : ℝ) < 1 / 4) 0 js
      exact ⟨C, hC, fun r hr => by
        simpa [mixedHeatSymbol, timeSymbol_zero, heatSymbol_zero, heatFactor, div_eq_mul_inv,
          abs_of_nonneg (sq_nonneg r)] using hb (finite_bandSymbol hr).green hr
            (by norm_num : (0 : ℝ) ≤ 1 * 0) (greenSymbol_eq hr (bandSymbol_sample r))⟩) 0 n
  exact ⟨C, hC, fun js hj r hr => by simpa only [hj] using hb 0 le_rfl js hj r hr⟩

private theorem bandStress_mass_bound (hd : 0 < d) (hD : 0 < D)
    (h : forceNorm G ≠ ∞ ∨ stressNorm D G ≠ ∞) (js : List Axis) {B : ℝ}
    (hb : ∀ j, (∫ x, ‖((finite_bandSymbol (div_pos hd hD)).green.derivs (j :: js)).residual G x‖ ∂dx) ≤ B) :
    tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G)) ≤
      D / D ^ js.length * (6 * B) := by
  have hm := (finite_bandSymbol (div_pos hd hD)).green
  have hs := h.elim (hm.smooth_residual_of_force (greenSymbol_zero _)) hm.smooth_residual_of_stress
  have hpsym (ks : List Axis) :
      partialsTensor ks (symGradient (hm.residual G)) = symGradient (partialsSlice ks (hm.residual G)) := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      funext i j; have hks := smooth_partialsSlice hs ks
      change partialX k (partialsTensor ks (symGradient (hm.residual G)) i j) = _
      rw [ih, symGradient, partialX_add ((hks i).partialX j) ((hks j).partialX i),
        partialX_comm (hks i) k j, partialX_comm (hks j) k i]; rfl
  calc tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G))
      = D / D ^ js.length * tensorMass dx (symGradient (partialsSlice js (hm.residual G))) := by
        rw [physicalTensorPartial, bandStress, partialsTensor_smul (smooth_symGradient hs),
          hpsym js, tensorMass_box hD, tensorMass_smul, tensorMass_smul,
          abs_of_pos (inv_pos.mpr (pow_pos hD _)), abs_of_pos (div_pos hD (pow_pos hD _))]
        field_simp
    _ ≤ D / D ^ js.length * (6 * B) := by
        gcongr
        have hu := smooth_partialsSlice hs js
        have hi (j : Axis) := (smooth_partialSlice hu j).integrable.norm
        calc tensorMass dx (symGradient (partialsSlice js (hm.residual G)))
            ≤ ∫ x, 2 * ∑ j, ‖partialSlice j (partialsSlice js (hm.residual G)) x‖ ∂dx := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                ((integrable_finsetSum _ fun j _ => hi j).const_mul _) (ae_of_all _ fun x => ?_)
              let F : TensorField := fun i j => partialX j (fun y => partialsSlice js (hm.residual G) y i)
              calc ‖tensorValue F x + tensorValue (fun i j => F j i) x‖
                  ≤ ‖tensorValue F x‖ + ‖tensorValue (fun i j => F j i) x‖ := norm_add_le _ _
                _ = 2 * ‖tensorValue F x‖ := by rw [norm_tensorValue_transpose, two_mul]
                _ ≤ 2 * ∑ j, ‖partialSlice j (partialsSlice js (hm.residual G)) x‖ := by
                    gcongr
                    refine le_of_sq_le_sq ?_ (by positivity)
                    rw [PiLp.norm_sq_eq_of_L2]
                    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _
          _ = 2 * ∑ j, ∫ x, ‖((hm.derivs (j :: js)).residual G) x‖ ∂dx := by
              rw [integral_const_mul, integral_finsetSum _ (fun j _ => hi j)]
              simp_rw [← hm.partials_residual (greenSymbol_zero _) h, partialsSlice_cons]
          _ ≤ 2 * ∑ _j : Axis, B := by gcongr with j; exact hb j
          _ = 6 * B := by simp [Axis]; ring

/-! When one residual norm is infinite, the other estimate remains valid. -/
theorem bandStress_mass_cell (n : ℕ) :
    ∃ C > (0:ℝ), ∀ {D d ρ : ℝ} (hd : 0 < d) (hD : 0 < D) {G : Residual}, 0 ≤ ρ →
      forceNorm G ≤ ENNReal.ofReal ρ → stressNorm D G ≤ ENNReal.ofReal ρ →
      ∀ js : List Axis, js.length = n →
      tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G)) ≤
        C * ρ / d^n * min d 1 := by
  obtain ⟨C₁, hC₁, hb₁⟩ := green_band_L1_uniform (n + 1)
  obtain ⟨C₂, hC₂, hb₂⟩ := green_band_L1_uniform (n + 2)
  refine ⟨max (6 * C₁) (6 * C₂ * Real.sqrt 3), by positivity, ?_⟩
  intro D d ρ hd hD G hρ hf hs js hj
  have hr := div_pos hd hD
  have hm := (finite_bandSymbol hr).green
  have hf' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf
  have hs' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
  have hfρ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf).trans_eq (ENNReal.toReal_ofReal hρ)
  have hsρ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq (ENNReal.toReal_ofReal hρ)
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · calc _ ≤ D / D ^ js.length * (6 * (C₁ * (d / D) ^ 2 / (d / D) ^ (n + 1) * (forceNorm G).toReal)) :=
          bandStress_mass_bound hd hD (Or.inl hf') js fun j =>
            ((hm.derivs (j :: js)).residual_force_L1 (derivsSymbol_zero_at (greenSymbol_zero _) _) hf').trans
              (by gcongr; exact hb₁ (j :: js) (by simp [hj]) _ hr)
      _ = 6 * C₁ * (forceNorm G).toReal / d ^ n * d := by
          rw [hj, pow_succ _ n, div_pow _ _ n]; field_simp
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc _ ≤ D / D ^ js.length * (6 * (D⁻¹ * (C₂ * (d / D) ^ 2 / (d / D) ^ (n + 2)) *
          (Real.sqrt 3 * (stressNorm D G).toReal))) :=
          bandStress_mass_bound hd hD (Or.inr hs') js fun j =>
            (hm.derivs (j :: js)).residual_stress_L1 hD hs' (by positivity) fun l =>
              hb₂ (l :: j :: js) (by simp [hj]) _ hr
      _ = 6 * C₂ * Real.sqrt 3 * (stressNorm D G).toReal / d ^ n * 1 := by
          rw [hj, pow_add _ n 2, div_pow _ _ n]; field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem bandStress_mass :
    ∃ C > (0:ℝ), ∀ {D d ρ : ℝ} (hd : 0 < d) (hD : 0 < D) {G : Residual}, 0 ≤ ρ →
      forceNorm G ≤ ENNReal.ofReal ρ → stressNorm D G ≤ ENNReal.ofReal ρ →
      tensorMass (boxVolume D⁻¹) (bandStress hd hD G) ≤ C * ρ * min d 1 :=
  let ⟨C, hC, hb⟩ := bandStress_mass_cell 0
  ⟨C, hC, fun {_ _ _} hd hD {_} hρ hf hs => by
    simpa only [physicalTensorPartial_nil, pow_zero, div_one] using hb hd hD hρ hf hs [] rfl⟩

end CriticalNS.Fourier

namespace CriticalNS.Scheme

/-!
## Positive Paths

Exact decomposition of the nine short-translation averages using only probability normalization and the displacement bound; the output remains in the common frequency ball.
-/

open Chart Rotations Damped
open scoped ContDiff

variable {h Q : ℝ} {H : TensorField} {μ : Dir → Measure Torus} [∀ d, IsProbabilityMeasure (μ d)]

@[expose] def travel (Q : ℝ) := allowedShift (majorantRadius Q) 36

theorem travel_pos (Q : ℝ) : 0 < travel Q := allowedShift_pos (majorantRadius_ge Q) _

@[expose] def atPoint (H : TensorField) (x : Torus) : Mat := fun i j => H i j x

@[expose] def densityCost (Q : ℝ) := 39 * lowCost (2*π/Q) * ∫ z, positiveKernel z

theorem exists_starts (hh : 0 < h) (hQ : 0 < Q)
    (hH : ∀ i j, H i j ∈ band (freqBall h Q))
    (hs : ∀ x i j, H i j x = H j i x)
    (hμ : ∀ d, ∀ᵐ y ∂μ d, flatDist y 0 ≤ travel Q * h) :
    ∃ m : Dir → Torus → ℝ,
      (∀ d, m d ∈ band (freqBall h (majorantRadius Q))) ∧
      (∀ d x, pathMean (μ d) (m d) x = target (majorant h Q H x) (atPoint H x) d) ∧
      (∀ d x, majorant h Q H x / 2 ≤ m d x ∧ m d x ≤ 3 * majorant h Q H x / 2) ∧
      (∀ x i j, ∑ d, pathMean (μ d) (m d) x * dyad d i j =
        H i j x + 3 * majorant h Q H x * Hill.axis i j) := by
  have hb (i j : Axis) : H i j ∈ band (freqBall h (majorantRadius Q)) :=
    ⟨(hH i j).1, fun k hk => (hH i j).2 k fun h' =>
      hk ((mem_freqBall hh).mpr (((mem_freqBall hh).mp h').trans (le_max_left _ _)))⟩
  have hslow : Slow (majorant h Q H) h 36 := fun x y => by
    have hs' := slow_convolution (actual_kernel.finite hh) (actual_kernel.kernel_slow hh)
      (tensor_int hH).norm (fun _ => norm_nonneg _) x y
    rw [one_mul] at hs'
    simpa only [majorant, positiveAverage, positiveSymbol, mul_left_comm] using
      mul_le_mul_of_nonneg_left hs' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        (lowCost_nonneg (by positivity)))
  have ht (d : Dir) := short_path_close hh (majorantRadius_ge Q) (majorant_nonneg hh hQ hH)
    hslow (hμ d)
  obtain ⟨m, hm, hb', he⟩ := exists_positive_weights (H := atPoint H)
    (fun d => pathMap _ (μ d)) ht (majorant_mem hh Q H) hb hs (entry_bound hh hQ hH)
  exact ⟨fun d => (m d).val, fun d => (m d).property, hm, hb', he⟩

variable {m : Dir → Torus → ℝ} {A : Torus → ℝ} {S : Finset Freq}

/-- Translation averaging preserves the zero mode, and integrals of off-diagonal terms over the nine directions cancel completely. -/
theorem starts_mass (hm : ∀ d, m d ∈ band S) (hs : ∀ x i j, H i j x = H j i x)
    (he : ∀ d x, pathMean (μ d) (m d) x = target (A x) (atPoint H x) d) :
    (∑ d, ∫ x, m d x ∂dx) = ∫ x, 9 * A x + ∑ i, H i i x ∂dx := by
  have hi (d : Dir) : Integrable (pathMean (μ d) (m d)) dx :=
    ((pathMean_mem_band (μ d) (hm d)).1.memLp 1).integrable le_rfl
  have htr (d : Dir) : ∑ i, dyad d i i = 1 := by
    change ∑ i, direction d i * direction d i = 1
    rw [← Hill.inner_sum, real_inner_self_eq_norm_sq, direction_norm, one_pow]
  calc _ = ∑ d, ∫ x, pathMean (μ d) (m d) x ∂dx :=
        Finset.sum_congr rfl fun d _ => Complex.ofReal_inj.mp <| by
          rw [← mFourierCoeff_zero_frequency, ← mFourierCoeff_zero_frequency]
          change coeff (m d) 0 = coeff (pathMean (μ d) (m d)) 0
          rw [(pathMean_repr (μ d) (hm d)).2]; simp [pathSymbol, mFourier_zero]
    _ = _ := by
        rw [← integral_finsetSum _ (fun d _ => hi d)]
        refine integral_congr_ae <| ae_of_all _ fun x => ?_
        have hcoef : ∑ d : Dir, coefficient d (atPoint H x) = ∑ i, H i i x := by
          calc _ = ∑ d : Dir, coefficient d (atPoint H x) * ∑ i, dyad d i i := by simp [htr]
            _ = ∑ i, ∑ d : Dir, coefficient d (atPoint H x) * dyad d i i := by
                simp_rw [Finset.mul_sum]; exact Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun i _ => decompose (hs x) i i
        simp [he, target, Finset.sum_add_distrib, hcoef]

theorem starts_mass_bound (hh : 0 < h) (hQ : 0 < Q)
    (hH : ∀ i j, H i j ∈ band (freqBall h Q)) (hs : ∀ x i j, H i j x = H j i x)
    (hm : ∀ d, m d ∈ band S) (hp : ∀ d x, 0 ≤ m d x)
    (he : ∀ d x, pathMean (μ d) (m d) x = target (majorant h Q H x) (atPoint H x) d) :
    (∑ d, ∫ x, |m d x| ∂dx) ≤ densityCost Q * tensorMass dx H := by
  have hi := ((majorant_mem hh Q H).1.memLp 1).integrable le_rfl
  have hi' : Integrable (fun x => ∑ i, H i i x) dx :=
    integrable_finsetSum _ fun i _ => ((hH i i).1.memLp 1).integrable le_rfl
  simp_rw [abs_of_nonneg (hp _ _)]
  rw [starts_mass hm hs he]
  calc _ ≤ ∫ x, 39 / 4 * majorant h Q H x ∂dx := by
        refine integral_mono ((hi.const_mul 9).add hi') (hi.const_mul _) fun x => ?_
        have hsum : ∑ i : Axis, H i i x ≤ 3 * (majorant h Q H x / 4) := by
          calc ∑ i : Axis, H i i x
              ≤ ∑ _i : Axis, majorant h Q H x / 4 :=
                Finset.sum_le_sum fun i _ => (le_abs_self _).trans (entry_bound hh hQ hH x i i)
            _ = 3 * (majorant h Q H x / 4) := by simp [Axis]
        linarith
    _ = _ := by
        have hK := actual_kernel.finite hh
        have hpos : (∫ x, positiveAverage h H x ∂dx) = (∫ z, positiveKernel z) * tensorMass dx H := by
          rw [← actual_kernel.kernel_mass hh]
          apply Complex.ofReal_injective
          rw [Complex.ofReal_mul, hK.integral_kernel, ← mFourierCoeff_zero_frequency,
            tensorMass, ← mFourierCoeff_zero_frequency]
          exact hK.coeff_scalar _ _
        simp only [majorant, integral_const_mul, hpos, densityCost]; ring

end CriticalNS.Scheme
