module

public import CriticalNS.Foundation.CoreGeometry
public import CriticalNS.Foundation.Rotations
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 从单位环面到中心半开立方体的保测代表及换元。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Chart

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff RealInnerProductSpace


def lower (_ : Axis) : ℝ := -(1/2)
def cube : Set Vec := {x | ∀ i, x i ∈ Ioc (lower i) (lower i + 1)}
def wrap (x : Vec) : Torus := project x.ofLp
def rep (x : Torus) : Vec :=
  WithLp.toLp 2 (UnitAddTorus.measurableEquivPiIoc lower x).1

theorem wrap_rep (x : Torus) : wrap (rep x) = x :=
  (UnitAddTorus.measurableEquivPiIoc lower).symm_apply_apply x

theorem rep_mem (x : Torus) : rep x ∈ cube :=
  (UnitAddTorus.measurableEquivPiIoc lower x).2

theorem rep_wrap {x : Vec} (hx : x ∈ cube) : rep (wrap x) = x := by
  have h := (UnitAddTorus.measurableEquivPiIoc lower).apply_symm_apply ⟨x.ofLp,hx⟩
  exact congrArg (fun z => WithLp.toLp 2 z.val) h

theorem wrap_add (x y : Vec) : wrap (x+y) = wrap x + wrap y :=
  project_add x.ofLp y.ofLp

theorem wrap_sub (x y : Vec) : wrap (x-y) = wrap x - wrap y := by
  rw [eq_sub_iff_add_eq, ← wrap_add, sub_add_cancel]

theorem wrap_zero : wrap 0 = 0 := rfl

theorem wrap_continuous : Continuous wrap :=
  project_continuous.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).continuous

theorem cube_measurable : MeasurableSet cube := by
  rw [cube, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ioc.preimage (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.measurable

theorem cube_pi_measurable :
    MeasurableSet {x : Axis → ℝ | ∀ i, x i ∈ Ioc (lower i) (lower i + 1)} :=
  MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)

theorem rep_emb : MeasurableEmbedding rep :=
  (MeasurableEquiv.toLp 2 (Axis → ℝ)).measurableEmbedding.comp
    ((MeasurableEmbedding.subtype_coe cube_pi_measurable).comp
      (UnitAddTorus.measurableEquivPiIoc lower).measurableEmbedding)

theorem rep_preserving : MeasurePreserving rep dx (volume.restrict cube) :=
  ((PiLp.volume_preserving_toLp Axis).restrict_preimage cube_measurable).comp
    ((measurePreserving_subtype_coe cube_pi_measurable).comp
      (UnitAddTorus.measurePreserving_equivPiIoc lower))

theorem wrap_preserving : MeasurePreserving wrap (volume.restrict cube) dx := by
  refine ⟨wrap_continuous.measurable, ?_⟩
  rw [← rep_preserving.map_eq, Measure.map_map wrap_continuous.measurable
    rep_preserving.measurable, show wrap ∘ rep = id from funext wrap_rep, Measure.map_id]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integral_rep (f : Vec → F) : (∫ x, f (rep x) ∂dx) = ∫ y in cube, f y :=
  rep_preserving.integral_comp rep_emb f

theorem integral_wrap (f : Torus → F) : (∫ x : Torus, f x ∂dx) = ∫ y in cube, f (wrap y) := by
  simpa only [wrap_rep] using integral_rep (fun y => f (wrap y))

omit [NormedSpace ℝ F] in
theorem integrable_rep {f : Vec → F} : Integrable (fun x => f (rep x)) dx ↔ IntegrableOn f cube :=
  rep_preserving.integrable_comp_emb rep_emb

omit [NormedSpace ℝ F] in
theorem integrable_wrap {f : Torus → F} :
    Integrable f dx ↔ IntegrableOn (fun y => f (wrap y)) cube := by
  simpa only [wrap_rep] using integrable_rep (f := fun y => f (wrap y))

theorem cube_coord {x : Vec} (hx : x ∈ cube) (i : Axis) : |x i| ≤ 1/2 := by
  have h := hx i
  simp only [mem_Ioc, lower] at h
  exact abs_le.mpr ⟨h.1.le, by linarith⟩

theorem cube_of_norm_lt {x : Vec} (h : ‖x‖ < 1/2) : x ∈ cube := by
  intro i
  have hh := abs_lt.mp (((Real.norm_eq_abs (x i)).symm.trans_le (PiLp.norm_apply_le x i)).trans_lt h)
  simp only [mem_Ioc,lower]
  exact ⟨hh.1, by linarith⟩

theorem cube_norm_le {x : Vec} (hx : x ∈ cube) : ‖x‖ ≤ 1 := by
  have h : ‖x‖ ^ 2 ≤ ∑ _ : Axis, (1/2:ℝ)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (by rw [Real.norm_eq_abs]; exact cube_coord hx i) _
  norm_num [Axis] at h
  nlinarith

theorem wrap_flatDist {x : Vec} (hx : x ∈ cube) : flatDist (wrap x) 0 = ‖x‖ := by
  have he (i : Axis) : dist (wrap x i) ((0 : Torus) i) = ‖x i‖ := by
    rw [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs]
    exact (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr
      (by simpa using cube_coord hx i)
  rw [flatDist, EuclideanSpace.norm_eq]
  simp_rw [he]

theorem rep_norm (x : Torus) : ‖rep x‖ = flatDist x 0 := by
  rw [← wrap_flatDist (rep_mem x), wrap_rep]

theorem rep_dist (x y : Torus) : ‖rep (x-y)‖ = flatDist x y := by
  rw [rep_norm, ← flatDist_sub x y y, sub_self]

abbrev Index := Axis → ℤ

def lattice : Index →+ Vec where
  toFun := Rotations.frequency
  map_zero' := by ext i; simp [Rotations.frequency]
  map_add' k h := by ext i; simp [Rotations.frequency]

theorem lattice_apply (k : Index) (j : Axis) : lattice k j = (k j : ℝ) := rfl

theorem lattice_injective : Function.Injective lattice := by
  intro k h he
  ext i
  exact Int.cast_injective (α := ℝ) (congrArg (fun y : Vec => y i) he)

theorem wrap_lattice (k : Index) : wrap (lattice k) = 0 := by
  ext i
  exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨k i, by rw [zsmul_eq_mul, mul_one]; rfl⟩

theorem wrap_shift (x : Vec) (k : Index) : wrap (x + lattice k) = wrap x := by
  rw [wrap_add, wrap_lattice, add_zero]

theorem exists_lattice_of_wrap_zero {x : Vec} (hx : wrap x = 0) : ∃ k : Index, lattice k = x := by
  have hh (i : Axis) : ∃ n : ℤ, (n:ℝ) = x i := by
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ) (x := x i)).mp (congrFun hx i)
    exact ⟨n, by simpa [zsmul_eq_mul] using hn⟩
  choose k hk using hh
  exact ⟨k, PiLp.ext hk⟩

theorem wrap_eq_iff (x y : Vec) : wrap x = wrap y ↔ ∃ k : Index, x = y + lattice k := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := exists_lattice_of_wrap_zero (show wrap (x-y) = 0 by
      rw [wrap_sub,h,sub_self])
    exact ⟨k, by rw [hk, add_sub_cancel]⟩
  · rintro ⟨k,rfl⟩
    exact wrap_shift _ _

theorem unique_representative (x : Vec) : ∃! k : Index, x + lattice k ∈ cube := by
  obtain ⟨k, hk⟩ := (wrap_eq_iff (rep (wrap x)) x).mp (wrap_rep _)
  refine ⟨k, by change x + lattice k ∈ cube; rw [← hk]; exact rep_mem _, fun h hh => ?_⟩
  have he := rep_wrap hh
  rw [wrap_shift, hk] at he
  exact (lattice_injective (add_left_cancel he)).symm

theorem periodic_rep {F : Type*} {f : Vec → F}
    (hf : ∀ x k, f (x + lattice k) = f x) (x : Vec) : f (rep (wrap x)) = f x := by
  obtain ⟨k,hk⟩ := (wrap_eq_iff _ _).mp (wrap_rep (wrap x))
  rw [hk, hf]

theorem rep_centered (x y : Torus) : wrap (rep (x-y)) + y = x := by
  rw [wrap_rep, sub_add_cancel]

theorem cube_volume : volume cube = 1 := by
  have h := rep_preserving.measure_preimage (MeasurableSet.univ.nullMeasurableSet)
  simpa [dx] using h.symm


end CriticalNS.Chart

namespace CriticalNS.Rotations

open Chart

theorem flatDist_wrap_le (x y : Vec) : flatDist (wrap x) (wrap y) ≤ dist x y := by
  rw [← flatDist_sub _ _ (wrap y), sub_self, ← wrap_sub, dist_eq_norm, flatDist,
    EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg ?_ _
  rw [Pi.zero_apply, dist_zero_right]
  exact QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))

end CriticalNS.Rotations
