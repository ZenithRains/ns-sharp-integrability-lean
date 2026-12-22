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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translated Hill Vortex Commutators, Quadratic Covariances, and Exterior Copies

Monograph chapter `CriticalNS.Vortex.HillCommutators` consolidating 10 topological layer sections.
-/

public section
noncomputable section

section Shard_PositiveFrame

/-!
# Nine Directions for the Positive-Weight Lemma

Ordered index pairs simultaneously label unit directions and linear
coefficients: diagonal pairs give coordinate directions, upper-triangular pairs
give sums, and lower-triangular pairs give differences ordered by increasing
indices. Swapping indices pairs terms automatically without enumerating nine
cases.
-/

namespace CriticalNS.Scheme

open Hill MeasureTheory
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

private theorem direction_plus {i j : Axis} (h : i < j) :
    direction (i, j) = (Real.sqrt 2)⁻¹ • (axis i + axis j) := by
  simp [direction, h.ne, orientation, not_lt.mpr h.le, add_comm]

private theorem direction_minus {i j : Axis} (h : i < j) :
    direction (j, i) = (Real.sqrt 2)⁻¹ • (axis i - axis j) := by
  simp [direction, h.ne', orientation, h, sub_eq_add_neg]

private theorem coefficient_apply (d : Dir) (H : Mat) :
    coefficient d H = orientation d * H d.1 d.2 := rfl

@[simp] theorem coefficient_diag (i : Axis) (H : Mat) :
    coefficient (i, i) H = H i i := by simp [coefficient_apply, orientation]

private theorem coefficient_plus {i j : Axis} (h : i < j) (H : Mat) :
    coefficient (i, j) H = H i j := by
  simp [coefficient_apply, orientation, not_lt.mpr h.le]

private theorem coefficient_minus {i j : Axis} (h : i < j) (H : Mat) :
    coefficient (j, i) H = -H j i := by
  simp [coefficient_apply, orientation, h]

theorem direction_norm (d : Dir) : ‖direction d‖ = 1 := by
  obtain ⟨i, j⟩ := d
  rcases lt_trichotomy i j with h | h | h
  · have hv : ‖axis i + axis j‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real]
      simp [h.ne]
      norm_num
    rw [direction_plus h, norm_smul, hv, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (by positivity)]
  · subst j
    simp
  · have hv : ‖axis j - axis i‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real]
      simp [h.ne]
      norm_num
    rw [direction_minus h, norm_smul, hv, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (by positivity)]

private theorem direction_support (i j k : Axis) :
    direction (i, j) k ≠ 0 ↔ k = i ∨ k = j := by
  by_cases hij : i = j
  · subst j
    simp [eq_comm]
  by_cases hki : k = i
  · subst k
    have ho : orientation (i, j) ≠ 0 := by unfold orientation; split <;> norm_num
    simp [direction, hij, Ne.symm hij, ho, show Real.sqrt 2 ≠ 0 by positivity]
  · simp [direction, hij, hki, Ne.symm hki, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne, eq_comm]

private theorem direction_swap_orthogonal {i j : Axis} (h : i ≠ j) :
    ⟪direction (i, j), direction (j, i)⟫ = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [direction_plus h, direction_minus h]
    simp [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      h.ne, h.ne']
  · rw [real_inner_comm, direction_plus h, direction_minus h]
    simp [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      h.ne, h.ne']

private theorem direction_injective : Function.Injective direction := by
  rintro ⟨i, j⟩ ⟨k, l⟩ he
  have hs (a : Axis) : a = i ∨ a = j ↔ a = k ∨ a = l := by
    rw [← direction_support, ← direction_support, he]
  have hk := (hs k).mpr (Or.inl rfl)
  have hl := (hs l).mpr (Or.inr rfl)
  have hi := (hs i).mp (Or.inl rfl)
  have hj := (hs j).mp (Or.inr rfl)
  have hd : (i = k ∧ j = l) ∨ (i = l ∧ j = k ∧ i ≠ j) := by grind
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hij⟩
  · rfl
  · have hz := direction_swap_orthogonal hij
    rw [he, real_inner_self_eq_norm_sq, direction_norm] at hz
    norm_num at hz

private theorem ncard_directions : (Set.range direction).ncard = 9 := by
  rw [Set.ncard_range_of_injective direction_injective, Nat.card_eq_fintype_card, card_dir]

private theorem dyad_plus {i j : Axis} (h : i < j) (k l : Axis) :
    dyad (i, j) k l = (axis i k + axis j k) * (axis i l + axis j l) / 2 := by
  simp only [dyad, direction_plus h, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  field_simp
  rw [Real.sq_sqrt (by norm_num)]
  ring

private theorem dyad_minus {i j : Axis} (h : i < j) (k l : Axis) :
    dyad (j, i) k l = (axis i k - axis j k) * (axis i l - axis j l) / 2 := by
  simp only [dyad, direction_minus h, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp
  rw [Real.sq_sqrt (by norm_num)]
  ring

private theorem dyad_pair (i j k l : Axis) :
    dyad (i, j) k l + dyad (j, i) k l =
      axis i k * axis i l + axis j k * axis j l := by
  rcases lt_trichotomy i j with h | h | h
  · rw [dyad_plus h, dyad_minus h]; ring
  · subst j; simp [dyad]
  · rw [dyad_plus h, dyad_minus h]; ring

private theorem coefficient_pair {H : Mat} (hs : ∀ i j, H i j = H j i) (i j k l : Axis) :
    coefficient (i, j) H * dyad (i, j) k l + coefficient (j, i) H * dyad (j, i) k l =
      H i j * (axis i k * axis j l + axis j k * axis i l) := by
  rcases lt_trichotomy i j with h | h | h
  · rw [coefficient_plus h, coefficient_minus h, dyad_plus h, dyad_minus h, hs j i]; ring
  · subst j; rw [coefficient_diag, dyad, direction_diag]; ring
  · rw [coefficient_plus h, coefficient_minus h, dyad_plus h, dyad_minus h, hs j i]; ring

theorem sum_pair (f : Dir → ℝ) :
    2 * ∑ d, f d = ∑ i : Axis, ∑ j : Axis, (f (i, j) + f (j, i)) := by
  rw [two_mul, Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

private theorem sum_dyad (k l : Axis) : (∑ d : Dir, dyad d k l) = 3 * axis k l := by
  have h := sum_pair (fun d => dyad d k l)
  simp_rw [dyad_pair] at h
  rw [← mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0), h]
  by_cases he : k = l
  · subst l
    norm_num [Finset.sum_add_distrib, Axis]
  · simp [Finset.sum_add_distrib, he, Ne.symm he]

theorem decompose {H : Mat} (hs : ∀ i j, H i j = H j i) (k l : Axis) :
    (∑ d : Dir, coefficient d H * dyad d k l) = H k l := by
  have h := sum_pair (fun d => coefficient d H * dyad d k l)
  simp_rw [coefficient_pair hs] at h
  rw [← mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0), h]
  simp [mul_add, Finset.sum_add_distrib, Hill.axis_apply, hs l k, two_mul]

private theorem coefficient_abs (d : Dir) (H : Mat) :
    |coefficient d H| = |H d.1 d.2| := by
  rw [coefficient_apply, orientation]
  split <;> simp

private theorem coefficient_le (d : Dir) (H : Mat) : |coefficient d H| ≤ ‖H‖ := by
  rw [coefficient_abs, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm (H d.1) d.2).trans (norm_le_pi_norm H d.1)

/-! Mat carries the max-entry absolute value norm, so each coefficient functional has norm exactly 1. -/
private theorem coefficient_opNorm (d : Dir) : ‖(coefficient d).toContinuousLinearMap‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun H => ?_
    rw [one_mul, Real.norm_eq_abs]
    exact coefficient_le d H
  · let H : Mat := fun _ _ => 1
    have h := (coefficient d).toContinuousLinearMap.le_opNorm H
    change ‖coefficient d H‖ ≤ _ at h
    rw [Real.norm_eq_abs, coefficient_abs] at h
    simpa [H] using h

private theorem coefficient_abs_sum (H : Mat) :
    (∑ d : Dir, |coefficient d H|) = ∑ i, ∑ j, |H i j| := by
  simp only [coefficient_abs, Fintype.sum_prod_type]

private theorem dyad_abs_le (d : Dir) (i j : Axis) : |dyad d i j| ≤ 1 := by
  have hh (k : Axis) : |direction d k| ≤ 1 := (coord_le _ _).trans (direction_norm d).le
  rw [dyad, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hh i)).trans (hh j)

private theorem dyad_trace (d : Dir) : ∑ i, dyad d i i = 1 := by
  change ∑ i, direction d i * direction d i = 1
  rw [← Hill.inner_sum, real_inner_self_eq_norm_sq, direction_norm, one_pow]

private theorem coefficient_sum {H : Mat} (hs : ∀ i j, H i j = H j i) :
    ∑ d : Dir, coefficient d H = ∑ i, H i i := by
  calc
    _ = ∑ d : Dir, coefficient d H * ∑ i, dyad d i i := by simp [dyad_trace]
    _ = ∑ i, ∑ d : Dir, coefficient d H * dyad d i i := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => decompose hs i i

/-- Target value for path averaging; the isotropic contribution of A is exactly 3A. -/
@[expose] def target (A : ℝ) (H : Mat) (d : Dir) : ℝ := A + coefficient d H

private theorem target_identity {H : Mat} (hs : ∀ i j, H i j = H j i) (A : ℝ) (i j : Axis) :
    ∑ d : Dir, target A H d * dyad d i j = H i j + 3 * A * axis i j := by
  simp only [target, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_dyad, decompose hs]
  ring

private theorem target_mass {H : Mat} (hs : ∀ i j, H i j = H j i) (A : ℝ) :
    ∑ d : Dir, target A H d = 9 * A + ∑ i, H i i := by
  rw [show target A H = fun d => A + coefficient d H from rfl,
    Finset.sum_add_distrib, coefficient_sum hs]
  simp

private theorem target_perturbation {H : Mat} {A B E : ℝ} {d : Dir} {m : ℝ}
    (hb : |H d.1 d.2| ≤ B) (he : |m - target A H d| ≤ E) :
    A - B - E ≤ m ∧ m ≤ A + B + E := by
  rw [← coefficient_abs d H, abs_le] at hb
  rw [target, abs_le] at he
  constructor <;> linarith

private theorem quarter_bounds {H : Mat} {A m : ℝ} {d : Dir}
    (hb : |H d.1 d.2| ≤ A / 4) (he : |m - target A H d| ≤ A / 4) :
    A / 2 ≤ m ∧ m ≤ 3 * A / 2 := by
  constructor <;> linarith [target_perturbation hb he]

/-- Diagonal components yield a sharper total-mass upper bound, while off-diagonal components cancel completely. -/
private theorem target_mass_bounds {H : Mat} (hs : ∀ i j, H i j = H j i) {A B : ℝ}
    (hb : ∀ i, |H i i| ≤ B) :
    |(∑ d : Dir, target A H d) - 9 * A| ≤ 3 * B := by
  rw [target_mass hs, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [Axis] using Finset.sum_le_card_nsmul Finset.univ (fun i : Axis => |H i i|) B
    (fun i _ => hb i)

private theorem mass_perturbation {H : Mat} (hs : ∀ i j, H i j = H j i) {A B E : ℝ} {m : Dir → ℝ}
    (hb : ∀ i, |H i i| ≤ B) (he : ∀ d, |m d - target A H d| ≤ E) :
    |(∑ d, m d) - 9 * A| ≤ 3 * B + 9 * E := by
  have h : |∑ d, (m d - target A H d)| ≤ 9 * E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun d => |m d - target A H d|) E
      (fun d _ => he d)
  rw [Finset.sum_sub_distrib] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [abs_le.mp (target_mass_bounds (A := A) hs hb)]

end CriticalNS.Scheme

end Shard_PositiveFrame

section Shard_ChoiceSum

/-! Places discrete types, continuous positions, and the empty option in a single measurable space. -/

namespace CriticalNS

open MeasureTheory Set Filter
open scoped ENNReal Topology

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

variable [NormedAddCommGroup F] {μ : ι → Measure X} {g : ChoiceSpace ι X → F}

private theorem occupied_integrable (hg : StronglyMeasurable g)
    (hi : ∀ i, Integrable (fun x => g (place i x)) (μ i)) : Integrable g (occupied μ) :=
  integrable_finsetSum_measure.mpr fun i _ =>
    (integrable_map_measure hg.aestronglyMeasurable (measurable_place i).aemeasurable).mpr (hi i)

private theorem occupied_integral [NormedSpace ℝ F] (hg : StronglyMeasurable g)
    (hi : ∀ i, Integrable (fun x => g (place i x)) (μ i)) :
    (∫ o, g o ∂occupied μ) = ∑ i, ∫ x, g (place i x) ∂μ i := by
  rw [occupied, integral_finsetSum_measure (integrable_finsetSum_measure.mp
    (occupied_integrable hg hi))]
  exact Finset.sum_congr rfl fun i _ => integral_map (measurable_place i).aemeasurable
    hg.aestronglyMeasurable

end ChoiceSpace

end CriticalNS

end Shard_ChoiceSum

section Shard_WeightedInverse

/-!
# Finite-Dimensional Inverse Estimate for the Positive-Weight Lemma

Inverts on the subspace dominated by a constant multiple of A without dividing
by A, allowing A to vanish. Iterating the scalar upper bound gives injectivity
and an inverse norm bound; finite dimensionality then yields surjectivity.
-/

namespace CriticalNS.Scheme

open Filter
open scoped Topology

variable {X : Type*} {A f g : X → ℝ} {B C D δ : ℝ}

@[expose] def Dominated (A : X → ℝ) (C : ℝ) (f : X → ℝ) : Prop :=
  ∀ x, |f x| ≤ C * A x

theorem Dominated.mono (hf : Dominated A C f) (hA : ∀ x, 0 ≤ A x)
    (h : C ≤ D) : Dominated A D f :=
  fun x => (hf x).trans (mul_le_mul_of_nonneg_right h (hA x))

theorem Dominated.add (hf : Dominated A C f) (hg : Dominated A D g) :
    Dominated A (C + D) (f + g) := by
  intro x
  rw [Pi.add_apply, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf x) (hg x))

theorem Dominated.sub (hf : Dominated A C f) (hg : Dominated A D g) :
    Dominated A (C + D) (f - g) := by
  intro x
  rw [Pi.sub_apply, add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf x) (hg x))

theorem Dominated.smul (hf : Dominated A C f) (r : ℝ) :
    Dominated A (|r| * C) (r • f) := by
  intro x
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)

private theorem Dominated.eq_zero (hf : Dominated A 0 f) : f = 0 := by
  funext x
  exact abs_nonpos_iff.mp (by simpa using hf x)

variable {V : Submodule ℝ (X → ℝ)} {T : V →ₗ[ℝ] V}

@[expose] def weightSpace (V : Submodule ℝ (X → ℝ)) (A : X → ℝ) : Submodule ℝ V where
  carrier := {f | ∃ C : ℝ, 0 ≤ C ∧ Dominated A C f.val}
  zero_mem' := ⟨0, le_rfl, fun x => by simp⟩
  add_mem' := by
    rintro f g ⟨C, hC, hf⟩ ⟨D, hD, hg⟩
    exact ⟨C + D, add_nonneg hC hD, hf.add hg⟩
  smul_mem' := by
    rintro r f ⟨C, hC, hf⟩
    exact ⟨|r| * C, mul_nonneg (abs_nonneg _) hC, hf.smul r⟩

/-! Local requirement on band-limited functions f, tested only against functions admitting the given upper bound. -/
@[expose] def CloseToId (T : V →ₗ[ℝ] V) (A : X → ℝ) (δ : ℝ) : Prop :=
  ∀ f : V, ∀ C : ℝ, 0 ≤ C → Dominated A C f.val →
    Dominated A (δ * C) ((T f).val - f.val)

theorem CloseToId.mono (hT : CloseToId T A δ) (hA : ∀ x, 0 ≤ A x)
    {η : ℝ} (h : δ ≤ η) : CloseToId T A η :=
  fun f C hC hf => (hT f C hC hf).mono hA (mul_le_mul_of_nonneg_right h hC)

private theorem CloseToId.mapsTo (hT : CloseToId T A δ) (hδ : 0 ≤ δ) :
    ∀ f ∈ weightSpace V A, T f ∈ weightSpace V A := by
  rintro f ⟨C, hC, hf⟩
  have h := (hT f C hC hf).add hf
  rw [sub_add_cancel] at h
  exact ⟨δ * C + C, add_nonneg (mul_nonneg hδ hC) hC, h⟩

/-- Iterating |f| ≤ |Tf| + |Tf − f| sends the remainder δⁿC to zero pointwise. -/
private theorem CloseToId.inverse_bound (hT : CloseToId T A δ) (hA : ∀ x, 0 ≤ A x)
    (hδ : 0 ≤ δ) (hδ' : δ < 1) {f : V} (hf : f ∈ weightSpace V A)
    (hB : 0 ≤ B) (hb : Dominated A B (T f).val) :
    Dominated A (B / (1 - δ)) f.val := by
  obtain ⟨C, hC, hf⟩ := hf
  let L := B / (1 - δ)
  have hL : 0 ≤ L := div_nonneg hB (sub_nonneg.mpr hδ'.le)
  have heq : L = B + δ * L := by
    have hm : L * (1 - δ) = B := div_mul_cancel₀ B (sub_pos.mpr hδ').ne'
    linarith
  have hiter (n : ℕ) : Dominated A (L + δ ^ n * C) f.val := by
    induction n with
    | zero => simpa using hf.mono hA (le_add_of_nonneg_left hL)
    | succ n ih =>
      have h := hb.sub (hT f _ (by positivity) ih)
      rw [sub_sub_cancel] at h
      have hr : B + δ * (L + δ ^ n * C) = L + δ ^ (n + 1) * C := by
        rw [pow_succ]
        linarith
      rwa [hr] at h
  intro x
  have hlim : Tendsto (fun n : ℕ => (L + δ ^ n * C) * A x) atTop (𝓝 (L * A x)) := by
    simpa using (tendsto_const_nhds (x := L) |>.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ').mul_const C)).mul_const (A x)
  exact ge_of_tendsto' hlim fun n => hiter n x

private theorem CloseToId.eq_zero_of_map_eq_zero (hT : CloseToId T A δ) (hA : ∀ x, 0 ≤ A x)
    (hδ : 0 ≤ δ) (hδ' : δ < 1) {f : V} (hf : f ∈ weightSpace V A) (hz : T f = 0) :
    f = 0 := by
  have h := hT.inverse_bound hA hδ hδ' hf (B := 0) le_rfl (by rw [hz]; intro x; simp)
  rw [zero_div] at h
  exact Subtype.ext h.eq_zero

private theorem CloseToId.injectiveOn (hT : CloseToId T A δ) (hA : ∀ x, 0 ≤ A x)
    (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    Set.InjOn T (weightSpace V A) := by
  intro f hf g hg he
  apply sub_eq_zero.mp
  exact hT.eq_zero_of_map_eq_zero hA hδ hδ' ((weightSpace V A).sub_mem hf hg)
    (by rw [map_sub, he, sub_self])

private theorem CloseToId.exists_preimage [FiniteDimensional ℝ V]
    (hT : CloseToId T A δ) (hA : ∀ x, 0 ≤ A x) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (y : V) (hB : 0 ≤ B) (hy : Dominated A B y.val) :
    ∃ f : V, T f = y ∧ Dominated A (B / (1 - δ)) f.val ∧
      Dominated A (δ * (B / (1 - δ))) (f.val - y.val) := by
  let S := weightSpace V A
  let R : S →ₗ[ℝ] S := T.restrict (hT.mapsTo hδ)
  have hinj : Function.Injective R := by
    intro f g he
    exact Subtype.ext (hT.injectiveOn hA hδ hδ' f.property g.property
      (congrArg Subtype.val he))
  have hsur : Function.Surjective R :=
    (LinearMap.injective_iff_surjective (K := ℝ) (V := ↥S) (f := R)).mp hinj
  have hyS : y ∈ S := ⟨B, hB, hy⟩
  obtain ⟨f, hf⟩ := hsur ⟨y, hyS⟩
  have he : T f.val = y := congrArg Subtype.val hf
  have hb := hT.inverse_bound hA hδ hδ' f.property hB (he.symm ▸ hy)
  refine ⟨f.val, he, hb, ?_⟩
  have h := hT f.val _ (div_nonneg hB (sub_nonneg.mpr hδ'.le)) hb
  rw [he] at h
  intro x
  rw [Pi.sub_apply, abs_sub_comm]
  exact h x

/-- Target value within αA of A; the lower bound is nonnegative whenever 2δ + α ≤ 1. -/
private theorem CloseToId.preimage_sandwich [FiniteDimensional ℝ V] {α : ℝ}
    (hT : CloseToId T A δ) (hA : ∀ x, 0 ≤ A x) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hα : 0 ≤ α) (y : V) (hy : Dominated A α (y.val - A)) :
    ∃ f : V, T f = y ∧ ∀ x,
      (1 - α - 2 * δ) / (1 - δ) * A x ≤ f.val x ∧
        f.val x ≤ (1 + α) / (1 - δ) * A x := by
  have hbase : Dominated A 1 A := fun x => by rw [abs_of_nonneg (hA x), one_mul]
  have hb := hbase.add hy
  rw [add_sub_cancel] at hb
  obtain ⟨f, hf, hu, he⟩ := hT.exists_preimage hA hδ hδ' y (by positivity) hb
  refine ⟨f, hf, fun x => ⟨?_, (le_abs_self _).trans (hu x)⟩⟩
  have hc : (1 - α - 2 * δ) / (1 - δ) = 1 - α - δ * ((1 + α) / (1 - δ)) := by
    field_simp
    ring
  rw [hc]
  have h₁ := (abs_le.mp (hy x)).1
  have h₂ := (abs_le.mp (he x)).1
  rw [Pi.sub_apply] at h₁ h₂
  linarith

private theorem sandwich_threshold {α : ℝ} (hδ : δ < 1) :
    (0 ≤ (1 - α - 2 * δ) / (1 - δ) ↔ 2 * δ + α ≤ 1) ∧
    (1 / 2 ≤ (1 - α - 2 * δ) / (1 - δ) ↔ 3 * δ + 2 * α ≤ 1) ∧
    ((1 + α) / (1 - δ) ≤ 3 / 2 ↔ 3 * δ + 2 * α ≤ 1) := by
  have hp := sub_pos.mpr hδ
  rw [le_div_iff₀ hp, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · constructor <;> intro <;> linarith
  · constructor <;> constructor <;> intro <;> linarith

private theorem target_mem {H : X → Mat} (ha : A ∈ V)
    (hh : ∀ i j, (fun x => H x i j) ∈ V) (d : Dir) :
    (fun x => target (A x) (H x) d) ∈ V :=
  V.add_mem ha (V.smul_mem (orientation d) (hh d.1 d.2))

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
  let y (d : Dir) : V := ⟨_, target_mem ha hh d⟩
  have hy (d : Dir) : Dominated A (1 / 4) ((y d).val - A) := by
    intro x
    change |A x + coefficient d (H x) - A x| ≤ _
    rw [add_sub_cancel_left, coefficient_abs]
    linarith [hb x d.1 d.2]
  have hpre (d : Dir) := (hT d).preimage_sandwich hA (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (y d) (hy d)
  choose m hm hbound using hpre
  have he (d : Dir) (x : X) : (T d (m d)).val x = target (A x) (H x) d := by
    rw [hm]
  refine ⟨m, he, ?_, ?_⟩
  · intro d x
    constructor <;> linarith [hbound d x]
  · intro x i j
    simp_rw [he]
    exact target_identity (hs x) _ _ _

end CriticalNS.Scheme

end Shard_WeightedInverse

section Shard_ChoiceLaw

/-! Supplements the empty option by the remaining mass; on compact spaces, finitely many representatives are chosen within the probability support. -/

namespace CriticalNS

open MeasureTheory Set Filter
open scoped ENNReal Topology

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

@[expose] def completeLaw (μ : Measure X) (a : X) : Measure X :=
  μ + (1 - μ univ) • Measure.dirac a

theorem completeLaw_probability (h : μ univ ≤ 1) (a : X) :
    IsProbabilityMeasure (completeLaw μ a) := by
  refine ⟨?_⟩
  simp [completeLaw, add_tsub_cancel_of_le h]

theorem completeLaw_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : X → F} (a : X) (hf : StronglyMeasurable f) (hi : Integrable f μ) :
    (∫ x, f x ∂completeLaw μ a) = (∫ x, f x ∂μ) + (1 - μ univ).toReal • f a := by
  have hc : 1 - μ univ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hd : Integrable f (Measure.dirac a) := integrable_dirac' hf eNorm_lt_top
  rw [completeLaw, integral_add_measure hi (hd.smul_measure hc),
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
    [TopologicalSpace X] [OpensMeasurableSpace X] : OpensMeasurableSpace (ChoiceSpace ι X) := by
  refine opensMeasurableSpace_iff_forall_measurableSet.mpr fun s hs => ?_
  exact measurableSet_sum_iff.mpr ⟨(hs.preimage continuous_inl).measurableSet,
    (hs.preimage continuous_inr).measurableSet⟩

@[expose] def law (μ : ι → Measure X) := completeLaw (occupied μ) blank

theorem law_probability (hm : (∑ i, μ i univ) ≤ 1) : IsProbabilityMeasure (law μ) :=
  completeLaw_probability (by rw [occupied_mass]; exact hm) _

theorem law_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : ChoiceSpace ι X → F} (hg : StronglyMeasurable g)
    (hi : ∀ i, Integrable (fun x => g (place i x)) (μ i)) :
    (∫ o, g o ∂law μ) = (∑ i, ∫ x, g (place i x) ∂μ i) +
      (1 - ∑ i, μ i univ).toReal • g blank := by
  rw [law, completeLaw_integral blank hg (occupied_integrable hg hi), occupied_integral hg hi,
    occupied_mass]

private theorem law_empty (h : ∀ i, μ i = 0) : law μ = Measure.dirac blank := by
  simp [law, completeLaw, occupied, h]

end ChoiceSpace

end CriticalNS

end Shard_ChoiceLaw

section Shard_PathAverage

/-!
# Finite Frequency Bands and Path-Translation Averages

The translation distribution may be any finite positive measure on the torus.
Finite Fourier expansion shows that the frequency band does not expand, and a
probability measure has unit zero-frequency multiplier, preserving the integral
of each weight.
-/

namespace CriticalNS.Scheme

open Fourier MeasureTheory UnitAddTorus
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
  rw [Complex.real_smul]
  exact mFourierCoeff_real_const_mul f c k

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

private theorem mem_band : f ∈ band S ↔ SmoothScalar f ∧ ∀ k ∉ S, coeff f k = 0 := Iff.rfl

private theorem band_mono {S' : Finset Freq} (hS : S ⊆ S') : band S ≤ band S' :=
  fun _ hf => ⟨hf.1, fun k hk => hf.2 k (fun h => hk (hS h))⟩

@[expose] def bandCoeffs (S : Finset Freq) : band S →ₗ[ℝ] (S → ℂ) where
  toFun f k := coeff f.val k.val
  map_add' f g := funext fun k => coeff_add f.property.1 g.property.1 k.val
  map_smul' c f := funext fun k => coeff_smul f.val c k.val

theorem bandCoeffs_injective (S : Finset Freq) : Function.Injective (bandCoeffs S) := by
  intro f g he
  refine Subtype.ext (smooth_ext_of_mFourierCoeff f.property.1 g.property.1 ?_)
  intro k
  by_cases hk : k ∈ S
  · exact congrFun he ⟨k, hk⟩
  · exact (f.property.2 k hk).trans (g.property.2 k hk).symm

instance (S : Finset Freq) : FiniteDimensional ℝ (band S) :=
  FiniteDimensional.of_injective (bandCoeffs S) (bandCoeffs_injective S)

private theorem finite_coeff (hf : f ∈ band S) : FiniteSymbol (coeff f) := by
  refine ⟨S.finite_toSet.subset ?_, mFourierCoeff_real_neg f⟩
  exact fun k hk => by_contra fun h => hk (hf.2 k h)

private theorem band_expansion (hf : f ∈ band S) (x : Torus) :
    (f x : ℂ) = ∑ k ∈ S, coeff f k * mFourier k x := by
  have h : kernel (coeff f) = f := realSynthesis_mFourierCoeff hf.1
  exact (congrArg (fun g : Torus → ℝ => (g x : ℂ)) h.symm).trans
    ((finite_coeff hf).kernel_sum hf.2 x)

@[expose] def pathMean (μ : Measure Torus) (f : Torus → ℝ) (x : Torus) :=
  ∫ y, f (x - y) ∂μ

@[expose] def pathSymbol (μ : Measure Torus) (k : Freq) : ℂ := ∫ y, mFourier (-k) y ∂μ

private theorem pathSymbol_neg (μ : Measure Torus) (k : Freq) :
    pathSymbol μ (-k) = conj (pathSymbol μ k) := by
  rw [pathSymbol, pathSymbol, ← integral_conj]
  simp only [neg_neg, mFourier_neg, starRingEnd_self_apply]

private theorem pathSymbol_zero (μ : Measure Torus) [IsProbabilityMeasure μ] : pathSymbol μ 0 = 1 := by
  rw [pathSymbol, neg_zero, mFourier_zero]
  simp

private theorem finite_pathSymbol (μ : Measure Torus) (hf : f ∈ band S) :
    FiniteSymbol (fun k => coeff f k * pathSymbol μ k) :=
  ⟨(finite_coeff hf).1.subset (Function.support_mul_subset_left _ _), fun k => by
    simp only [(finite_coeff hf).2, pathSymbol_neg, map_mul]⟩

private theorem pathMean_eq_kernel (μ : Measure Torus) [IsFiniteMeasure μ] (hf : f ∈ band S) :
    pathMean μ f = kernel (fun k => coeff f k * pathSymbol μ k) := by
  have h : kernel (coeff f) = f := realSynthesis_mFourierCoeff hf.1
  funext x
  apply Complex.ofReal_inj.mp
  rw [(finite_pathSymbol μ hf).ofReal_kernel]
  have he := (finite_coeff hf).integral_eq_synthesis (μ := μ) (integrable_const 1) x
  unfold pathMean pathSymbol
  simpa only [h, mul_one, Complex.ofReal_one, one_mul] using he

private theorem pathMean_coeff (μ : Measure Torus) [IsFiniteMeasure μ] (hf : f ∈ band S) (k : Freq) :
    coeff (pathMean μ f) k = coeff f k * pathSymbol μ k := by
  rw [pathMean_eq_kernel μ hf]
  exact (finite_pathSymbol μ hf).coeff_kernel k

theorem pathMean_mem_band (μ : Measure Torus) [IsFiniteMeasure μ] (hf : f ∈ band S) :
    pathMean μ f ∈ band S := by
  refine ⟨?_, fun k hk => by rw [pathMean_coeff μ hf, hf.2 k hk, zero_mul]⟩
  rw [pathMean_eq_kernel μ hf]
  exact (finite_pathSymbol μ hf).smooth_kernel

private theorem pathMean_integral (μ : Measure Torus) [IsProbabilityMeasure μ] (hf : f ∈ band S) :
    (∫ x, pathMean μ f x ∂dx) = ∫ x, f x ∂dx := by
  apply Complex.ofReal_inj.mp
  rw [← mFourierCoeff_zero_frequency, ← mFourierCoeff_zero_frequency]
  change coeff (pathMean μ f) 0 = coeff f 0
  rw [pathMean_coeff μ hf, pathSymbol_zero, mul_one]

theorem shifted_integrable (μ : Measure Torus) [IsFiniteMeasure μ] (hf : Continuous f)
    (x : Torus) : Integrable (fun y => f (x - y)) μ :=
  (hf.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact

@[expose] def pathMap (S : Finset Freq) (μ : Measure Torus) [IsFiniteMeasure μ] :
    band S →ₗ[ℝ] band S where
  toFun f := ⟨pathMean μ f.val, pathMean_mem_band μ f.property⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    exact integral_add (shifted_integrable μ f.property.1.continuous x)
      (shifted_integrable μ g.property.1.continuous x)
  map_smul' c f := by
    apply Subtype.ext
    funext x
    exact integral_const_mul c (fun y => f.val (x - y))

private theorem pathMap_apply (μ : Measure Torus) [IsFiniteMeasure μ] (f : band S) :
    (pathMap S μ f).val = pathMean μ f.val := rfl

end CriticalNS.Scheme

end Shard_PathAverage

section Shard_ShortPaths

/-! Controls short translations directly via the weighted Bernstein inequality, keeping the distance loss linear and retaining the local slow-variation factor. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

variable {h Q C r : ℝ} {A f : Torus → ℝ} {p : ℕ} {S : Finset Freq}

@[expose] def freqBall (h Q : ℝ) : Finset Freq :=
  (frequencyCube ⌊Q / (2 * π * h)⌋₊).filter fun k => ‖scaledFrequency h k‖ ≤ Q

theorem mem_freqBall (hh : 0 < h) {k : Freq} :
    k ∈ freqBall h Q ↔ ‖scaledFrequency h k‖ ≤ Q := by
  rw [freqBall, Finset.mem_filter]
  exact ⟨And.right, fun hk => ⟨cube_of_radius hh hk, hk⟩⟩

theorem mem_freq_band (hh : 0 < h) :
    f ∈ band (freqBall h Q) ↔ SmoothScalar f ∧ ∀ k, Q < ‖scaledFrequency h k‖ → coeff f k = 0 := by
  simp only [mem_band, mem_freqBall hh, not_le]

@[expose] def Slow (A : Torus → ℝ) (h : ℝ) (p : ℕ) : Prop :=
  ∀ x y, A y ≤ (1 + flatDist x y / h)^p * A x

private theorem axis_op_bound {T : Vec →L[ℝ] ℝ} (hC : 0 ≤ C)
    (hb : ∀ i, |T (Hill.axis i)| ≤ C) : ‖T‖ ≤ 3*C := by
  refine T.opNorm_le_bound (by positivity) fun x => ?_
  conv_lhs => rw [← axes_sum x, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ : Axis => ‖x‖ * C) (fun i _ => ?_)).trans_eq ?_)
  · rw [map_smul, norm_smul]
    exact mul_le_mul (PiLp.norm_apply_le x i) (by simpa only [Real.norm_eq_abs] using hb i)
      (norm_nonneg _) (norm_nonneg _)
  · simp [Axis]
    ring

private theorem weighted_gradient (hh : 0 < h) (hQ : 1 ≤ Q) (hA : ∀ x, 0 ≤ A x) (hs : Slow A h p)
    (hf : f ∈ band (freqBall h Q)) (hC : 0 ≤ C) (hb : Dominated A C f) (z : Vec) :
    ‖fderiv ℝ (f ∘ wrap) z‖ ≤ 3 * ((Q * momentMax p 1) * (C * A (wrap z)) / h) := by
  obtain ⟨hsm,hsp⟩ := (mem_freq_band hh).mp hf
  have h0 := momentMax_nonneg p 1
  have hQ0 := zero_le_one.trans hQ
  have hx := hA (wrap z)
  refine axis_op_bound (by positivity) fun i => ?_
  rw [← partialX_lift (g := f) (v := f ∘ wrap) (fun _ => rfl)
    ((smooth_wrap hsm).differentiable (by simp)), le_div_iff₀ hh, mul_comm]
  have hw (y : Torus) : |f y| ≤ (1 + flatDist (wrap z) y / h)^p * (C * A (wrap z)) :=
    (hb _).trans ((mul_le_mul_of_nonneg_left (hs _ _) hC).trans_eq (mul_left_comm _ _ _))
  simpa [bernsteinCosts, mul_assoc] using
    uniform_bernstein hh hQ hC hx hsm hsp (wrap z) hw [i] (by simp)

/-! The true length factor of translation z is ‖z‖/h, and r bounds the variation of the weight along the segment. -/
private theorem short_shift (hh : 0 < h) (hQ : 1 ≤ Q) (hA : ∀ x, 0 ≤ A x) (hs : Slow A h p)
    (hf : f ∈ band (freqBall h Q)) (hC : 0 ≤ C) (hb : Dominated A C f)
    (x y : Torus) (hy : flatDist y 0 ≤ r*h) :
    |f (x-y) - f x| ≤ (3 * (Q * momentMax p 1) * (1+r)^p *
      (flatDist y 0 / h)) * C * A x := by
  let a := rep x
  let b := a - rep y
  let M := 3 * (Q * momentMax p 1) * (1+r)^p * C * A x / h
  have hsm := (smooth_wrap hf.1).differentiable (by simp)
  have ha : wrap a = x := wrap_rep x
  have hdist : dist b a = flatDist y 0 := by
    rw [dist_eq_norm, show b - a = -rep y by unfold b; abel, norm_neg, rep_norm]
  have hx : a ∈ Metric.closedBall a (r*h) :=
    Metric.mem_closedBall_self ((flatDist_nonneg _ _).trans hy)
  have hb' : b ∈ Metric.closedBall a (r*h) := Metric.mem_closedBall.mpr (hdist.trans_le hy)
  have hgrad (z : Vec) (hz : z ∈ Metric.closedBall a (r*h)) : ‖fderiv ℝ (f ∘ wrap) z‖ ≤ M := by
    have hdz : flatDist x (wrap z) / h ≤ r := by
      rw [div_le_iff₀ hh, ← ha]
      exact (flatDist_wrap_le a z).trans (by rw [dist_comm]; exact Metric.mem_closedBall.mp hz)
    have hval : A (wrap z) ≤ (1+r)^p * A x :=
      (hs _ _).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (flatDist_nonneg _ _) hh.le))
          (add_le_add_right hdz _) _) (hA x))
    refine (weighted_gradient hh hQ hA hs hf hC hb z).trans ?_
    have hq := zero_le_one.trans hQ
    have ht := momentMax_nonneg p 1
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hval hC) (mul_nonneg hq ht)) hh.le)
      (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by unfold M; ring)
  have he := (convex_closedBall a (r*h)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hsm z) hgrad hx hb'
  have hbwrap : wrap b = x-y := by rw [show b = a - rep y from rfl, wrap_sub, ha, wrap_rep]
  rw [Function.comp_apply, Function.comp_apply, hbwrap, ha, Real.norm_eq_abs,
    ← dist_eq_norm, hdist] at he
  exact he.trans_eq (by unfold M; ring)


@[expose] def shiftCost (Q : ℝ) (p : ℕ) (r : ℝ) := 3 * (Q * momentMax p 1) * (1+r)^p * r

private theorem path_close (hh : 0 < h) (hQ : 1 ≤ Q) (hA : ∀ x, 0 ≤ A x) (hs : Slow A h p)
    {μ : Measure Torus} [IsProbabilityMeasure μ] (hr : 0 ≤ r)
    (hμ : ∀ᵐ y ∂μ, flatDist y 0 ≤ r*h) :
    CloseToId (pathMap (freqBall h Q) μ) A (shiftCost Q p r) := by
  intro f C hC hb x
  change |(∫ y, f.val (x-y) ∂μ) - f.val x| ≤ _
  have he : (∫ y, f.val (x-y) - f.val x ∂μ) = (∫ y, f.val (x-y) ∂μ) - f.val x := by
    rw [integral_sub (shifted_integrable μ f.property.1.continuous x) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  rw [← he, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := shiftCost Q p r * C * A x) ?_).trans ?_
  · filter_upwards [hμ] with y hy
    rw [Real.norm_eq_abs]
    have hq := zero_le_one.trans hQ
    have hm := momentMax_nonneg p 1
    unfold shiftCost
    exact (short_shift hh hQ hA hs f.property hC hb x y hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ hh).mpr hy) (by positivity)) hC) (hA x))
  · rw [probReal_univ, mul_one]


@[expose] def allowedShift (Q : ℝ) (p : ℕ) := (1/6:ℝ) / (1 + 3 * (Q * momentMax p 1) * 2^p)

private theorem allowedShift_pos (hQ : 1 ≤ Q) (p : ℕ) : 0 < allowedShift Q p := by
  have hM := momentMax_nonneg p 1
  have hq := zero_lt_one.trans_le hQ
  unfold allowedShift
  positivity

private theorem shiftCost_small (hQ : 1 ≤ Q) (p : ℕ) :
    shiftCost Q p (allowedShift Q p) < 1/6 := by
  have hM := momentMax_nonneg p 1
  have hq := zero_lt_one.trans_le hQ
  have hr := allowedShift_pos hQ p
  have hden : 0 ≤ 3 * (Q * momentMax p 1) * 2^p := by positivity
  have hr1 : allowedShift Q p ≤ 1 :=
    (div_le_self (by norm_num : (0:ℝ) ≤ 1/6) (le_add_of_nonneg_right hden)).trans (by norm_num)
  have ht : (1+allowedShift Q p)^p ≤ 2^p :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have he : (1 + 3 * (Q * momentMax p 1) * 2^p) * allowedShift Q p = 1/6 :=
    mul_div_cancel₀ _ (by positivity)
  exact (mul_lt_mul_of_pos_right
    ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 3 * (Q * momentMax p 1))).trans_lt
      (lt_add_of_pos_left _ zero_lt_one)) hr).trans_eq he

private theorem short_path_close (hh : 0 < h) (hQ : 1 ≤ Q) (hA : ∀ x, 0 ≤ A x) (hs : Slow A h p)
    {μ : Measure Torus} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, flatDist y 0 ≤ allowedShift Q p * h) :
    CloseToId (pathMap (freqBall h Q) μ) A (1/6) :=
  (path_close hh hQ hA hs (allowedShift_pos hQ p).le hμ).mono hA (shiftCost_small hQ p).le


end CriticalNS.Scheme

end Shard_ShortPaths

section Shard_BandStress

/-!
Projects and band-limits the residual on the unit torus before inverting −Δ
componentwise. Divergence at physical period D brings a factor D⁻¹, giving
coefficient D / D³ in front of the symmetrized gradient. The second term in the
row divergence vanishes by divergence-freeness, and the frequency support
remains the original open annulus.
-/

namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus
open scoped Real ENNReal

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

private theorem symGradient_symmetric (u : Slice) (i j : Axis) :
    symGradient u i j = symGradient u j i := add_comm _ _

private theorem symGradient_trace (u : Slice) (x : Torus) :
    (∑ i, symGradient u i i x) = 2 * divergenceX u x := by
  simp only [symGradient, Pi.add_apply, Finset.sum_add_distrib, two_mul, divergenceX]

private theorem tensorDiv_symGradient (hu : SmoothSlice u) :
    tensorDiv (symGradient u) = laplacianSlice u + gradientX (divergenceX u) := by
  ext x i
  change tensorDiv (symGradient u) x i = laplacianSlice u x i + partialX i (divergenceX u) x
  rw [tensorDiv_apply, laplacianSlice_apply]
  unfold divergenceX laplacianX
  rw [partialX_sum _ (g := fun j => partialX j (fun y => u y j))
    (fun j _ => (hu j).partialX j), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [symGradient, partialX_add ((hu i).partialX j) ((hu j).partialX i), Pi.add_apply,
    partialX_comm (hu j) j i]

private theorem FiniteSymbol.laplacian_green_density (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hu : Integrable u μ) :
    laplacianSlice (vectorDensity (greenSymbol m) μ u) = -vectorDensity m μ u := by
  rw [hm.realize_density hu hm.green (fun _ hk => by rw [greenSymbol, hk, zero_div]),
    hm.laplacian_green hz, ← hm.realize_density hu hm (fun _ hk => hk)]

theorem greenSymbol_zero (m : (Axis → ℤ) → ℂ) : greenSymbol m 0 = 0 := by
  simp [greenSymbol, frequencySquare]

private theorem FiniteSymbol.laplacian_green_residual (hm : FiniteSymbol m) (hz : m 0 = 0)
    (h : forceNorm G ≠ ∞) : laplacianSlice (hm.green.residual G) = -hm.residual G := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  rw [hm.green.residual_of_force (greenSymbol_zero _) hu he, hm.residual_of_force hz hu he,
    ← leray_laplacianSlice (hm.green.smooth_vectorDensity hu), hm.laplacian_green_density hz hu,
    ← neg_one_smul ℝ (vectorDensity m μ u), leray_smul (hm.smooth_vectorDensity hu), neg_one_smul]

private theorem FiniteSymbol.divergence_residual (hm : FiniteSymbol m) (hz : m 0 = 0)
    (h : forceNorm G ≠ ∞) : divergenceX (hm.residual G) = 0 := by
  rw [← hm.residual_projected hz h, divergenceX_leray (hm.smooth_residual_of_force hz h)]

private theorem FiniteSymbol.partials_residual (hm : FiniteSymbol m) (hz : m 0 = 0)
    (h : forceNorm G ≠ ∞) (js : List Axis) :
    partialsSlice js (hm.residual G) = (hm.derivs js).residual G := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  rw [hm.residual_of_force hz hu he, (hm.derivs js).residual_of_force (derivsSymbol_zero_at hz _) hu he,
    partialsSlice_leray (hm.smooth_vectorDensity hu), hm.partials_vectorDensity hu]

private theorem symGradient_smul (hu : SmoothSlice u) (a : ℝ) :
    symGradient (a • u) = a • symGradient u := by
  funext i j x
  simp only [symGradient, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Pi.add_apply,
    partialX_const_mul (hu _), mul_add]

private theorem poissonSlice_smul (hu : SmoothSlice u) (a : ℝ) :
    poissonSlice (a • u) = a • poissonSlice u := by
  ext x i
  exact congrFun (solvePoisson_const_mul (hu i) a) x

private theorem poissonSlice_laplacianSlice (hu : SmoothSlice u) :
    poissonSlice (laplacianSlice u) = u - fun _ => ∫ y, u y ∂dx := by
  ext x i
  simp only [poissonSlice_apply, laplacianSlice_apply, solvePoisson_laplacianX (hu i),
    Pi.sub_apply, PiLp.sub_apply]
  rw [show (∫ y, u y ∂dx) i = ∫ y, u y i ∂dx from
    ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integral_comp_comm hu.integrable).symm]

private theorem FiniteSymbol.green_residual (hm : FiniteSymbol m) (hz : m 0 = 0)
    (h : forceNorm G ≠ ∞) : hm.green.residual G = -poissonSlice (hm.residual G) := by
  have hg := hm.green.smooth_residual_of_force (greenSymbol_zero _) h
  have hi : (∫ x, hm.green.residual G x ∂dx) = 0 := by
    rw [← hm.green.residual_projected (greenSymbol_zero _) h, CriticalNS.Fourier.integral_leray hg]
  have he := poissonSlice_laplacianSlice hg
  rw [hm.laplacian_green_residual hz h, hi, ← neg_one_smul ℝ (hm.residual G),
    poissonSlice_smul (hm.smooth_residual_of_force hz h), neg_one_smul] at he
  exact (sub_zero _).symm.trans he.symm

@[expose] def bandStress (hd : 0 < d) (hD : 0 < D) (G : Residual) : TensorField :=
  (D/D^3) • symGradient ((finite_bandSymbol (div_pos hd hD)).green.residual G)

theorem bandStress_eq (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞) :
    bandStress hd hD G = (-D) • symGradient (poissonSlice (residualBand hd hD G)) := by
  have hm := finite_bandSymbol (div_pos hd hD)
  have hs := hm.smooth_residual_of_force (bandSymbol_zero _) h
  rw [bandStress, hm.green_residual (bandSymbol_zero _) h, ← neg_one_smul ℝ,
    symGradient_smul (smooth_poissonSlice hs), residualBand, FiniteSymbol.physicalResidual,
    poissonSlice_smul hs, symGradient_smul (smooth_poissonSlice hs), smul_smul, smul_smul]
  congr 1
  ring

theorem smooth_bandStress (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞) :
    SmoothTensor (bandStress hd hD G) :=
  smoothTensor_smul (smooth_symGradient
    ((finite_bandSymbol (div_pos hd hD)).green.smooth_residual_of_force (greenSymbol_zero _) h)) _

theorem bandStress_symmetric (hd : 0 < d) (hD : 0 < D) (G : Residual)
    (x : Torus) (i j : Axis) :
    bandStress hd hD G i j x = bandStress hd hD G j i x := by
  simp only [bandStress, Pi.smul_apply]
  rw [symGradient_symmetric _ i j]

private theorem bandStress_trace (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞) (x : Torus) :
    (∑ i, bandStress hd hD G i i x) = 0 := by
  have hm := finite_bandSymbol (div_pos hd hD)
  simp only [bandStress, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, symGradient_trace,
    hm.green.divergence_residual (greenSymbol_zero _) h, Pi.zero_apply, mul_zero]

theorem bandStress_div (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞) :
    D⁻¹ • tensorDiv (bandStress hd hD G) = -residualBand hd hD G := by
  have hm := finite_bandSymbol (div_pos hd hD)
  have hs := hm.green.smooth_residual_of_force (greenSymbol_zero _) h
  rw [bandStress, tensorDiv_smul (smooth_symGradient hs), tensorDiv_symGradient hs,
    hm.green.divergence_residual (greenSymbol_zero _) h, gradientX_zero, add_zero,
    hm.laplacian_green_residual (bandSymbol_zero _) h, smul_smul, div_eq_mul_inv,
    inv_mul_cancel_left₀ hD.ne', smul_neg]
  rfl

private theorem FiniteSymbol.coeff_residual_zero (hm : FiniteSymbol m) (hz : m 0 = 0)
    (h : forceNorm G ≠ ∞) {k : Axis → ℤ} (hk : m k = 0) :
    sliceCoeff (hm.residual G) k = 0 := by
  obtain ⟨μ, _, _, u, hu, _, he⟩ := forceNorm_density h
  have hc : sliceCoeff (vectorDensity m μ u) k = 0 := by
    rw [hm.coeff_vectorDensity hu, hk, zero_smul]
  have h0 (i : Axis) : mFourierCoeff (fun x => (vectorDensity m μ u x i : ℂ)) k = 0 :=
    congrFun hc i
  rw [hm.residual_of_force hz hu he]
  funext i
  simp [sliceCoeff, mFourierCoeff_leray (hm.smooth_vectorDensity hu), h0]

private theorem symGradient_coeff (hu : SmoothSlice u) (i j : Axis) (k : Axis → ℤ) :
    Scheme.coeff (symGradient u i j) k =
      2 * (π : ℂ) * Complex.I * (k j * sliceCoeff u k i + k i * sliceCoeff u k j) := by
  rw [symGradient, Scheme.coeff_add ((hu i).partialX j) ((hu j).partialX i)]
  simp only [Scheme.coeff, mFourierCoeff_partialX (hu _), sliceCoeff, mul_add, mul_assoc]

private theorem bandStress_coeff_zero (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞)
    {k : Axis → ℤ} (hk : bandSymbol (d/D) k = 0) (i j : Axis) :
    Scheme.coeff (bandStress hd hD G i j) k = 0 := by
  have hm := (finite_bandSymbol (div_pos hd hD)).green
  have hs := hm.smooth_residual_of_force (greenSymbol_zero _) h
  have hc := hm.coeff_residual_zero (greenSymbol_zero _) h
    (show greenSymbol (bandSymbol (d/D)) k = 0 by rw [greenSymbol, hk, zero_div])
  simp only [bandStress, Pi.smul_apply, Scheme.coeff_smul, symGradient_coeff hs, hc,
    Pi.zero_apply, mul_zero, add_zero, smul_zero]

private theorem bandStress_support (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞)
    {k : Axis → ℤ} {i j : Axis} (hk : Scheme.coeff (bandStress hd hD G i j) k ≠ 0) :
    1/2 < ‖scaledFrequency (d/D) k‖ ∧ ‖scaledFrequency (d/D) k‖ < 2 :=
  (bandSymbol_ne_zero_iff _ _).mp fun he => hk (bandStress_coeff_zero hd hD h he i j)

private theorem bandStress_mem (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞) (i j : Axis) :
    bandStress hd hD G i j ∈ Scheme.band (Scheme.freqBall (d/D) 2) := by
  refine (Scheme.mem_freq_band (div_pos hd hD)).mpr ⟨smooth_bandStress hd hD h i j, ?_⟩
  exact fun _ hk => by_contra fun hc => (bandStress_support hd hD h hc).2.not_ge hk.le

end CriticalNS.Fourier

end Shard_BandStress

section Shard_WeightMajorant

/-! Common upper bound for the positive-weight lemma, comparing reproducing kernels on arbitrary frequency balls and allowing the zero mode. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

variable {h Q R : ℝ} {f : Torus → ℝ} {H : TensorField}

@[expose] def lowCost (s : ℝ) := (max 1 s)^36 * lowDecay 36 / (s^3 * lowerMass)

theorem lowCost_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ lowCost s :=
  div_nonneg (mul_nonneg (by positivity) (lowDecay_nonneg _))
    (mul_nonneg (pow_nonneg hs _) lowerMass_pos.le)

private theorem low_vs_positive {s : ℝ} (hs : 0 < s) (z : Vec) :
    ‖𝓕⁻ lowProfile z‖ ≤ lowCost s * (s^3 * positiveKernel (s • z)) := by
  have h0 := lowerMass_pos
  have hz : 1 + ‖s • z‖ ≤ max 1 s * (1+‖z‖) := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_add, mul_one]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (norm_nonneg _))
  calc
    _ ≤ (max 1 s)^36 * lowDecay 36 / (1+‖s • z‖)^36 := by
      rw [le_div_iff₀' (by positivity)]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz 36)
        (norm_nonneg _)).trans ?_
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (low_decay 36 z) (by positivity)
    _ = lowCost s * (s^3 * (lowerMass / (1+‖s • z‖)^36)) := by
      unfold lowCost
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (kernel_lower _) (by positivity)) (lowCost_nonneg hs.le)

@[expose] def majorantRadius (Q : ℝ) := max Q (envelopeRadius 4)

theorem majorantRadius_ge (Q : ℝ) : 1 ≤ majorantRadius Q :=
  (one_le_radius _).trans (le_max_right _ _)

@[expose] def positiveSymbol (h : ℝ) := envelopeSymbol positiveKernel h

private theorem low_dominated_ball (hh : 0 < h) (hQ : 0 < Q) (x : Torus) :
    |kernel (lowSymbol (h/Q)) x| ≤ lowCost (2*π/Q) * kernel (positiveSymbol h) x := by
  obtain ⟨hi,hF⟩ := Kernel.inverse_kernel smooth_lowProfile compactSupport_lowProfile
  refine (finite_lowSymbol (div_pos hh hQ)).compare_scaled (actual_kernel.finite hh)
    hi kernel_integrable (a := 2*π*(h/Q)) (by positivity) hh ?_ (fun _ => rfl) ?_ x
  · intro k
    rw [hF]
    rfl
  · intro z
    rw [show 2*π*(h/Q)/h = 2*π/Q by field_simp]
    exact low_vs_positive (by positivity) z

@[expose] def positiveAverage (h : ℝ) (H : TensorField) : Torus → ℝ :=
  scalarMultiplier (positiveSymbol h) (fun x => ‖tensorValue H x‖)

@[expose] def majorant (h Q : ℝ) (H : TensorField) (x : Torus) :=
  4 * lowCost (2*π/Q) * positiveAverage h H x

private theorem entry_le (H : TensorField) (i j : Axis) (x : Torus) :
    |H i j x| ≤ ‖tensorValue H x‖ :=
  (Hill.coord_le (column H j x) i).trans (PiLp.norm_apply_le (tensorValue H x) j)

private theorem tensor_int (hH : ∀ i j, H i j ∈ band (freqBall h Q)) :
    Integrable (tensorValue H) dx :=
  integrable_tensorValue fun j =>
    (SmoothTensor.column (F := H) (fun i j => (hH i j).1) j).integrable

private theorem positiveAverage_nonneg (hh : 0 < h) (hH : ∀ i j, H i j ∈ band (freqBall h Q))
    (x : Torus) : 0 ≤ positiveAverage h H x :=
  nonneg_convolution (actual_kernel.finite hh) (actual_kernel.kernel_nonneg hh)
    (tensor_int hH).norm (fun _ => norm_nonneg _) x

private theorem positiveAverage_bound (hh : 0 < h) (hQ : 0 < Q)
    (hH : ∀ i j, H i j ∈ band (freqBall h Q)) (i j : Axis) (x : Torus) :
    |H i j x| ≤ lowCost (2*π/Q) * positiveAverage h H x := by
  have hf := (mem_freq_band hh).mp (hH i j)
  have he := congrFun (reproduced_of_bound hh hQ hf.1 hf.2) x
  rw [(finite_lowSymbol (div_pos hh hQ)).scalar_eq_integral
    ((hf.1.memLp 1).integrable le_rfl)] at he
  have hK := actual_kernel.finite hh
  have hi : Integrable (fun y => kernel (positiveSymbol h) (x-y) * ‖tensorValue H y‖) dx :=
    integrable_smul_convolution hK.smooth_kernel.continuous (tensor_int hH).norm x
  rw [← he, ← Real.norm_eq_abs, positiveAverage, positiveSymbol,
    hK.scalar_eq_integral (tensor_int hH).norm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
  exact mul_le_mul (low_dominated_ball hh hQ _) (entry_le H _ _ _) (abs_nonneg _)
    ((abs_nonneg _).trans (low_dominated_ball hh hQ _))

private theorem majorant_slow (hh : 0 < h) (hQ : 0 < Q)
    (hH : ∀ i j, H i j ∈ band (freqBall h Q)) :
    Slow (majorant h Q H) h 36 := by
  intro x y
  have hs := slow_convolution (actual_kernel.finite hh) (actual_kernel.kernel_slow hh)
    (tensor_int hH).norm (fun _ => norm_nonneg _) x y
  rw [one_mul] at hs
  exact (mul_le_mul_of_nonneg_left hs
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (lowCost_nonneg (by positivity : 0 ≤ 2*π/Q)))).trans_eq
    (mul_left_comm _ _ _)

theorem positiveAverage_mem (hh : 0 < h) (Q : ℝ) (H : TensorField) :
    positiveAverage h H ∈ band (freqBall h (majorantRadius Q)) := by
  have hK := actual_kernel.finite hh
  refine (mem_freq_band hh).mpr ⟨hK.smooth_scalar _, fun k hk => ?_⟩
  rw [coeff, positiveAverage, positiveSymbol, hK.coeff_scalar,
    actual_kernel.support h k ((le_max_right _ _).trans_lt hk), zero_mul]

theorem majorant_mem (hh : 0 < h) (Q : ℝ) (H : TensorField) :
    majorant h Q H ∈ band (freqBall h (majorantRadius Q)) :=
  (band _).smul_mem (4 * lowCost (2*π/Q)) (positiveAverage_mem hh Q H)

private theorem entry_bound (hh : 0 < h) (hQ : 0 < Q)
    (hH : ∀ i j, H i j ∈ band (freqBall h Q)) (x : Torus) (i j : Axis) :
    |H i j x| ≤ majorant h Q H x / 4 :=
  (positiveAverage_bound hh hQ hH i j x).trans_eq (by rw [majorant]; ring)

theorem majorant_nonneg (hh : 0 < h) (hQ : 0 < Q)
    (hH : ∀ i j, H i j ∈ band (freqBall h Q)) (x : Torus) : 0 ≤ majorant h Q H x :=
  mul_nonneg (mul_nonneg (by norm_num) (lowCost_nonneg (by positivity))) (positiveAverage_nonneg hh hH x)

private theorem integral_positiveAverage (hh : 0 < h) (H : TensorField) :
    (∫ x, positiveAverage h H x ∂dx) = (∫ z, positiveKernel z) * tensorMass dx H := by
  have hK := actual_kernel.finite hh
  rw [← actual_kernel.kernel_mass hh]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, hK.integral_kernel, ← mFourierCoeff_zero_frequency,
    tensorMass, ← mFourierCoeff_zero_frequency]
  exact hK.coeff_scalar _ _

private theorem integral_majorant (hh : 0 < h) (Q : ℝ) (H : TensorField) :
    (∫ x, majorant h Q H x ∂dx) =
      (4 * lowCost (2*π/Q) * ∫ z, positiveKernel z) * tensorMass dx H := by
  unfold majorant
  rw [integral_const_mul, integral_positiveAverage hh]
  ac_rfl


end CriticalNS.Scheme

end Shard_WeightMajorant

section Shard_BandStressMass

/-!
Physical Frobenius mass of the band stress. Force and stress representatives
yield gains of d and 1, respectively. Kernel bounds for coordinate
multi-derivatives are proved first, and constants are then unified by order.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart
open scoped Real ENNReal

variable {u : Slice} {F : TensorField} {μ : Measure Torus} {D d ρ : ℝ} {G : Residual}

@[expose] def partialsTensor (js : List Axis) (F : TensorField) : TensorField := fun i j => partials js (F i j)

@[expose] def physicalTensorPartial (D : ℝ) (js : List Axis) (F : TensorField) : TensorField :=
  (D^js.length)⁻¹ • partialsTensor js F

theorem physicalTensorPartial_nil (D : ℝ) (F : TensorField) :
    physicalTensorPartial D [] F = F := by
  simp only [physicalTensorPartial, List.length_nil, pow_zero, inv_one, one_smul]
  rfl

theorem smooth_partialsTensor (hF : SmoothTensor F) (js : List Axis) :
    SmoothTensor (partialsTensor js F) := fun i j => (hF i j).partials js

theorem partialsTensor_smul (hF : SmoothTensor F) (a : ℝ) (js : List Axis) :
    partialsTensor js (a • F) = a • partialsTensor js F := by
  induction js with
  | nil => rfl
  | cons k js ih =>
    funext i j
    change partialX k (partialsTensor js (a • F) i j) = a • partialX k (partialsTensor js F i j)
    rw [ih]
    exact partialX_const_mul (smooth_partialsTensor hF js i j) a k

private theorem partialsTensor_symGradient (hu : SmoothSlice u) (js : List Axis) :
    partialsTensor js (symGradient u) = symGradient (partialsSlice js u) := by
  induction js with
  | nil => rfl
  | cons k js ih =>
    funext i j
    change partialX k (partialsTensor js (symGradient u) i j) = _
    have hs := smooth_partialsSlice hu js
    rw [ih, symGradient, partialX_add ((hs i).partialX j) ((hs j).partialX i),
      partialX_comm (hs i) k j, partialX_comm (hs j) k i]
    rfl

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

private theorem norm_symGradient (u : Slice) (x : Torus) :
    ‖tensorValue (symGradient u) x‖ ≤ 2 * ∑ j, ‖partialSlice j u x‖ := by
  let F : TensorField := fun i j => partialX j (fun y => u y i)
  have he : tensorValue (symGradient u) x =
      tensorValue F x + tensorValue (fun i j => F j i) x := rfl
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_tensorValue_transpose F x, ← two_mul]
  refine mul_le_mul_of_nonneg_left (le_of_sq_le_sq ?_ (by positivity)) (by norm_num)
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg (partialSlice j u x))

private theorem tensorMass_symGradient (hu : SmoothSlice u) :
    tensorMass dx (symGradient u) ≤ 2 * ∑ j, ∫ x, ‖partialSlice j u x‖ ∂dx := by
  have hi (j : Axis) := (smooth_partialSlice hu j).integrable.norm
  rw [tensorMass, ← integral_finsetSum _ (fun j _ => hi j), ← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((integrable_finsetSum _ fun j _ => hi j).const_mul _) (ae_of_all _ (norm_symGradient u))

private theorem derivsSymbol_deriv (m : (Axis → ℤ) → ℂ) (j : Axis) (js : List Axis) :
    derivsSymbol js (derivSymbol j m) = derivSymbol j (derivsSymbol js m) := by
  induction js with
  | nil => rfl
  | cons l js ih =>
    rw [derivsSymbol, ih, derivsSymbol]
    funext k
    exact mul_left_comm _ _ _

private theorem FiniteSymbol.partials_residual_of_stress {m : (Axis → ℤ) → ℂ}
    (hm : FiniteSymbol m) (h : stressNorm D G ≠ ∞) (js : List Axis) :
    partialsSlice js (hm.residual G) = (hm.derivs js).residual G := by
  obtain ⟨μ, _, _, R, hR, _, he⟩ := stressNorm_density h
  have hs (j : Axis) := (hm.deriv j).smooth_vectorDensity (integrable_column hR j)
  rw [hm.residual_of_stress hR he, (hm.derivs js).residual_of_stress hR he,
    partialsSlice_sum (V := fun j => D⁻¹ • leray (vectorDensity (derivSymbol j m) μ (column R j)))
      (fun j => (smooth_leray (hs j)).smul _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partialsSlice_smul (smooth_leray (hs j)), partialsSlice_leray (hs j),
    (hm.deriv j).partials_vectorDensity (integrable_column hR j), derivsSymbol_deriv]

private theorem bandStress_mass_eq (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞ ∨ stressNorm D G ≠ ∞) (js : List Axis) :
    tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G)) =
      D / D^js.length * tensorMass dx
        (symGradient (partialsSlice js ((finite_bandSymbol (div_pos hd hD)).green.residual G))) := by
  have hm := (finite_bandSymbol (div_pos hd hD)).green
  have hs := h.elim (hm.smooth_residual_of_force (greenSymbol_zero _)) hm.smooth_residual_of_stress
  rw [physicalTensorPartial, bandStress, partialsTensor_smul (smooth_symGradient hs),
    partialsTensor_symGradient hs, tensorMass_box hD, tensorMass_smul, tensorMass_smul,
    abs_of_pos (inv_pos.mpr (pow_pos hD _)), abs_of_pos (div_pos hD (pow_pos hD _))]
  field_simp

private theorem exists_green_band_L1 (js : List Axis) :
    ∃ C > (0:ℝ), ∀ r : ℝ, 0 < r →
      (∫ x, lerayMajorant (derivsSymbol js (greenSymbol (bandSymbol r))) x ∂dx) ≤
        C * r^2 / r^js.length := by
  obtain ⟨C, hC, hb⟩ := annularSupport_bandProfile.green.leray_L1
    (smooth_greenProfile smooth_bandProfile annularSupport_bandProfile)
    (by norm_num : (0:ℝ) < 1/4) 0 js
  refine ⟨C, hC, fun r hr => ?_⟩
  simpa [mixedHeatSymbol, timeSymbol_zero, heatSymbol_zero, heatFactor, div_eq_mul_inv,
    abs_of_nonneg (sq_nonneg r)] using hb (finite_bandSymbol hr).green hr
      (by norm_num : (0:ℝ) ≤ 1 * 0) (greenSymbol_eq hr (bandSymbol_sample r))

private theorem green_band_L1_uniform (n : ℕ) :
    ∃ C > (0:ℝ), ∀ js : List Axis, js.length = n → ∀ r : ℝ, 0 < r →
      (∫ x, lerayMajorant (derivsSymbol js (greenSymbol (bandSymbol r))) x ∂dx) ≤
        C * r^2 / r^n := by
  have hp {js : List Axis} {a b : ℝ} (hab : a ≤ b) (r : ℝ) (hr : 0 < r) :
      a * r^2 / r^js.length ≤ b * r^2 / r^js.length :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab (sq_nonneg r)) (by positivity)
  obtain ⟨C, hC, hb⟩ := uniform_derivative_constants
    (P := fun _ js a => ∀ r : ℝ, 0 < r →
      (∫ x, lerayMajorant (derivsSymbol js (greenSymbol (bandSymbol r))) x ∂dx) ≤
        a * r^2 / r^js.length)
    (fun _ js _ _ hab ha r hr => (ha r hr).trans (hp (js := js) hab r hr))
    (fun _ => exists_green_band_L1) 0 n
  refine ⟨C, hC, fun js hj r hr => ?_⟩
  simpa only [hj] using hb 0 le_rfl js hj r hr

private theorem bandStress_mass_sum (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞ ∨ stressNorm D G ≠ ∞) (js : List Axis) :
    tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G)) ≤
      D / D^js.length * (2 * ∑ j, ∫ x,
        ‖((finite_bandSymbol (div_pos hd hD)).green.derivs (j :: js)).residual G x‖ ∂dx) := by
  have hm := (finite_bandSymbol (div_pos hd hD)).green
  have hs := h.elim (hm.smooth_residual_of_force (greenSymbol_zero _)) hm.smooth_residual_of_stress
  rw [bandStress_mass_eq hd hD h]
  refine mul_le_mul_of_nonneg_left ((tensorMass_symGradient (smooth_partialsSlice hs js)).trans_eq ?_)
    (by positivity)
  rcases h with hf | ht
  · simp_rw [← hm.partials_residual (greenSymbol_zero _) hf, partialsSlice_cons]
  · simp_rw [← hm.partials_residual_of_stress ht, partialsSlice_cons]

private theorem bandStress_mass_bound (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞ ∨ stressNorm D G ≠ ∞)
    (js : List Axis) {B : ℝ}
    (hb : ∀ j, (∫ x, ‖((finite_bandSymbol (div_pos hd hD)).green.derivs (j :: js)).residual G x‖ ∂dx) ≤ B) :
    tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G)) ≤
      D / D^js.length * (6 * B) := by
  refine (bandStress_mass_sum hd hD h js).trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun j _ => hb j)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_) (by positivity))
  simp [Axis]
  ring

private theorem bandStress_mass_force (n : ℕ) :
    ∃ C > (0:ℝ), ∀ {D d : ℝ} (hd : 0 < d) (hD : 0 < D) {G : Residual}, forceNorm G ≠ ∞ →
      ∀ js : List Axis, js.length = n →
      tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G)) ≤
        C * d / d^n * (forceNorm G).toReal := by
  obtain ⟨C, hC, hb⟩ := green_band_L1_uniform (n+1)
  refine ⟨6*C, by positivity, ?_⟩
  intro D d hd hD G h js hj
  have hr := div_pos hd hD
  have hm := (finite_bandSymbol hr).green
  have he (j : Axis) := ((hm.derivs (j :: js)).residual_force_L1
    (derivsSymbol_zero_at (greenSymbol_zero _) _) h).trans
      (mul_le_mul_of_nonneg_right (hb (j :: js) (by simp [hj]) _ hr) ENNReal.toReal_nonneg)
  refine (bandStress_mass_bound hd hD (Or.inl h) js he).trans_eq ?_
  rw [hj, pow_succ _ n, div_pow _ _ n]
  field_simp

private theorem bandStress_mass_stress (n : ℕ) :
    ∃ C > (0:ℝ), ∀ {D d : ℝ} (hd : 0 < d) (hD : 0 < D) {G : Residual},
      stressNorm D G ≠ ∞ → ∀ js : List Axis, js.length = n →
      tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G)) ≤
        C / d^n * (stressNorm D G).toReal := by
  obtain ⟨C, hC, hb⟩ := green_band_L1_uniform (n+2)
  refine ⟨6*C*Real.sqrt 3, by positivity, ?_⟩
  intro D d hd hD G hs js hj
  have hr := div_pos hd hD
  have hm := (finite_bandSymbol hr).green
  have he (j : Axis) := (hm.derivs (j :: js)).residual_stress_L1 hD hs
    (show 0 ≤ C * (d/D)^2 / (d/D)^(n+2) by positivity)
    (fun l => hb (l :: j :: js) (by simp [hj]) _ hr)
  refine (bandStress_mass_bound hd hD (Or.inr hs) js he).trans_eq ?_
  rw [hj, pow_add _ n 2, div_pow _ _ n]
  field_simp

private theorem bandStress_mass_estimates (n : ℕ) :
    ∃ A > (0:ℝ), ∃ B > (0:ℝ), ∀ {D d : ℝ} (hd : 0 < d) (hD : 0 < D) {G : Residual},
      forceNorm G ≠ ∞ → stressNorm D G ≠ ∞ → ∀ js : List Axis, js.length = n →
      tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G)) ≤
        min (A * d / d^n * (forceNorm G).toReal) (B / d^n * (stressNorm D G).toReal) := by
  obtain ⟨A, hA, ha⟩ := bandStress_mass_force n
  obtain ⟨B, hB, hb⟩ := bandStress_mass_stress n
  refine ⟨A, hA, B, hB, ?_⟩
  intro D d hd hD G hf hs js hj
  exact le_min (ha hd hD hf js hj) (hb hd hD hs js hj)

/-! When one residual norm is infinite, the other estimate remains valid. -/
private theorem bandStress_mass_dual (n : ℕ) :
    ∃ A > (0:ℝ), ∃ B > (0:ℝ), ∀ {D d : ℝ} (hd : 0 < d) (hD : 0 < D) (G : Residual),
      ∀ js : List Axis, js.length = n →
      ENNReal.ofReal (tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G))) ≤
        min (ENNReal.ofReal (A * d / d^n) * forceNorm G)
          (ENNReal.ofReal (B / d^n) * stressNorm D G) := by
  obtain ⟨A, hA, ha⟩ := bandStress_mass_force n
  obtain ⟨B, hB, hb⟩ := bandStress_mass_stress n
  refine ⟨A, hA, B, hB, ?_⟩
  intro D d hd hD G js hj
  refine le_min ?_ ?_
  · by_cases h : forceNorm G = ∞
    · rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity : 0 < A * d / d^n)).ne']
      exact le_top
    exact (ENNReal.ofReal_le_ofReal (ha hd hD h js hj)).trans_eq (by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal h])
  · by_cases h : stressNorm D G = ∞
    · rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity : 0 < B / d^n)).ne']
      exact le_top
    exact (ENNReal.ofReal_le_ofReal (hb hd hD h js hj)).trans_eq (by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal h])

theorem bandStress_mass_cell (n : ℕ) :
    ∃ C > (0:ℝ), ∀ {D d ρ : ℝ} (hd : 0 < d) (hD : 0 < D) {G : Residual}, 0 ≤ ρ →
      forceNorm G ≤ ENNReal.ofReal ρ → stressNorm D G ≤ ENNReal.ofReal ρ →
      ∀ js : List Axis, js.length = n →
      tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js (bandStress hd hD G)) ≤
        C * ρ / d^n * min d 1 := by
  obtain ⟨A, hA, B, hB, hb⟩ := bandStress_mass_estimates n
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  intro D d ρ hd hD G hρ hf hs js hj
  have hf' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf
  have hs' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
  have hfρ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf).trans_eq (ENNReal.toReal_ofReal hρ)
  have hsρ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq (ENNReal.toReal_ofReal hρ)
  refine (hb hd hD hf' hs' js hj).trans ?_
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ max A B * ρ / d^n)]
  exact min_le_min
    ((mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left A B)
      hd.le) (by positivity)) hfρ ENNReal.toReal_nonneg (by positivity)).trans_eq (by ring))
    ((mul_le_mul (div_le_div_of_nonneg_right (le_max_right A B)
      (by positivity)) hsρ ENNReal.toReal_nonneg (by positivity)).trans_eq (by ring))

theorem bandStress_mass :
    ∃ C > (0:ℝ), ∀ {D d ρ : ℝ} (hd : 0 < d) (hD : 0 < D) {G : Residual}, 0 ≤ ρ →
      forceNorm G ≤ ENNReal.ofReal ρ → stressNorm D G ≤ ENNReal.ofReal ρ →
      tensorMass (boxVolume D⁻¹) (bandStress hd hD G) ≤ C * ρ * min d 1 := by
  obtain ⟨C, hC, hb⟩ := bandStress_mass_cell 0
  refine ⟨C, hC, ?_⟩
  intro D d ρ hd hD G hρ hf hs
  simpa only [physicalTensorPartial_nil, pow_zero, div_one] using hb hd hD hρ hf hs [] rfl

end CriticalNS.Fourier

end Shard_BandStressMass

section Shard_PositivePaths

/-! Exact decomposition of the nine short-translation averages using only probability normalization and the displacement bound; the output remains in the common frequency ball. -/

namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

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
  have hb (i j : Axis) : H i j ∈ band (freqBall h (majorantRadius Q)) := by
    refine band_mono (fun k hk => (mem_freqBall hh).mpr ?_) (hH i j)
    exact ((mem_freqBall hh).mp hk).trans (le_max_left _ _)
  have ht (d : Dir) := short_path_close hh (majorantRadius_ge Q) (majorant_nonneg hh hQ hH)
    (majorant_slow hh hQ hH) (hμ d)
  obtain ⟨m,hm,hb',he⟩ := exists_positive_weights (H := atPoint H)
    (fun d => pathMap _ (μ d)) ht (majorant_mem hh Q H) hb hs (entry_bound hh hQ hH)
  exact ⟨fun d => (m d).val, fun d => (m d).property, hm, hb', he⟩

variable {m : Dir → Torus → ℝ} {A : Torus → ℝ} {S : Finset Freq}

/-- Translation averaging preserves the zero mode, and integrals of off-diagonal terms over the nine directions cancel completely. -/
theorem starts_mass (hm : ∀ d, m d ∈ band S) (hs : ∀ x i j, H i j x = H j i x)
    (he : ∀ d x, pathMean (μ d) (m d) x = target (A x) (atPoint H x) d) :
    (∑ d, ∫ x, m d x ∂dx) = ∫ x, 9 * A x + ∑ i, H i i x ∂dx := by
  have hi (d : Dir) : Integrable (pathMean (μ d) (m d)) dx :=
    ((pathMean_mem_band (μ d) (hm d)).1.memLp 1).integrable le_rfl
  calc
    _ = ∑ d, ∫ x, pathMean (μ d) (m d) x ∂dx :=
      Finset.sum_congr rfl fun d _ => (pathMean_integral (μ d) (hm d)).symm
    _ = _ := by
      rw [← integral_finsetSum _ (fun d _ => hi d)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp_rw [he]
      exact target_mass (H := atPoint H x) (hs x) _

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
  calc
    _ ≤ ∫ x, 39/4 * majorant h Q H x ∂dx := by
      refine integral_mono ((hi.const_mul 9).add hi') (hi.const_mul _) fun x => ?_
      have htrace := target_mass_bounds (H := atPoint H x) (A := majorant h Q H x) (hs x)
        (fun i => entry_bound hh hQ hH x i i)
      rw [target_mass (H := atPoint H x) (hs x)] at htrace
      change 9 * majorant h Q H x + (∑ i, atPoint H x i i) ≤ 39/4 * majorant h Q H x
      linarith [(abs_le.mp htrace).2]
    _ = _ := by rw [integral_const_mul, integral_majorant hh, densityCost]; ring

end CriticalNS.Scheme

end Shard_PositivePaths
