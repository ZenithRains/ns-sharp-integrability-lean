module

public import CriticalNS.Correction.CellAverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 从格平均和完整选项期望构造修正源。左开右闭格逐点不交，
允许在网格外将源设为零。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open scoped ENNReal
variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {τ t U P : ℝ}
    {F : ℝ → Residual} {A J : ↥I → Residual}

def corrected (τ : ℝ) (s : ι → ℝ) (F : ℝ → Residual) (A : ↥I → Residual) (t : ℝ) :
    Residual := ∑ j : ↥I, (cell τ (s j)).indicator (fun t => F t - A j) t

theorem corrected_on (h : Spaced I s τ) (i : ↥I) (hi : t ∈ cell τ (s i)) :
    corrected τ s F A t = F t - A i := by
  rw [corrected,Finset.sum_eq_single_of_mem i (Finset.mem_univ i),indicator_of_mem hi]
  exact fun j _ hj => indicator_of_notMem (fun hx => hj (h.unique_cell hx hi)) _

theorem corrected_off (ht : ∀ j : ↥I, t ∉ cell τ (s j)) :
    corrected τ s F A t = 0 :=
  Finset.sum_eq_zero fun j _ => indicator_of_notMem (ht j) _

theorem corrected_action (τ : ℝ) (s : ι → ℝ) (F : ℝ → Residual) (A : ↥I → Residual)
    (φ : SpatialTest) :
    (fun t => corrected τ s F A t φ) =
      ∑ j : ↥I, (cell τ (s j)).indicator (fun t => F t φ - A j φ) := by
  funext t
  rw [corrected,LinearMap.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : t ∈ cell τ (s i) <;> simp [h]

theorem corrected_measurable {φ : SpatialTest}
    (hm : AEStronglyMeasurable (fun t => F t φ) volume) (τ : ℝ) (s : ι → ℝ)
    (A : ↥I → Residual) :
    AEStronglyMeasurable (fun t => corrected τ s F A t φ) volume := by
  rw [corrected_action]
  exact Finset.aestronglyMeasurable_sum _ fun j _ =>
    (hm.sub aestronglyMeasurable_const).indicator measurableSet_Ioc

theorem corrected_dual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L : SpatialTest →ₗ[ℝ] X} (h : Spaced I s τ) (hU : 0 ≤ U) (hP : 0 ≤ P)
    (hf : dualSize L (F t) ≤ ENNReal.ofReal U)
    (ha : ∀ j, dualSize L (A j) ≤ ENNReal.ofReal P) :
    dualSize L (corrected τ s F A t) ≤ ENNReal.ofReal (U+P) := by
  by_cases ht : ∃ i : ↥I, t ∈ cell τ (s i)
  · obtain ⟨i,hi⟩ := ht
    rw [corrected_on h i hi]
    exact dual_sub hU hP hf (ha i)
  push Not at ht
  rw [corrected_off ht]
  exact (dualSize_le_iff (add_nonneg hU hP)).mpr fun φ _ => by simp [add_nonneg hU hP]

theorem corrected_equivariant (he : EquivariantResidual (F t))
    (ha : ∀ i, EquivariantResidual (A i)) : EquivariantResidual (corrected τ s F A t) := by
  intro g
  rw [corrected,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : t ∈ cell τ (s i)
  · rw [indicator_of_mem h,map_sub,he g,ha i g]
  · rw [indicator_of_notMem h,map_zero]


theorem corrected_mean (ht : 0 < τ) (h : Spaced I s τ) (i : ↥I)
    (hi : CellIntegrable τ (s i) F) (ha : A i = cellMean hi + τ⁻¹ • J i) (φ : SpatialTest) :
    J i φ = -(∫ r in cell τ (s i), corrected τ s F A r φ) := by
  have hEq : (fun r => corrected τ s F A r φ) =ᵐ[volume.restrict (cell τ (s i))]
      (fun r => F r φ - A i φ) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_
    dsimp only
    rw [corrected_on h i hr]
    rfl
  have hfin : Fact (volume (cell τ (s i)) < ⊤) := ⟨by simp [cell]⟩
  rw [integral_congr_ae hEq,integral_sub (hi φ) (integrable_const _),setIntegral_const,
    cell_volume ht.le,smul_eq_mul,ha,LinearMap.add_apply,cellMean_apply,LinearMap.smul_apply,
    smul_eq_mul]
  field_simp
  ring

theorem corrected_off_grid (τ : ℝ) (s : ι → ℝ) (F : ℝ → Residual) (A : ↥I → Residual) :
    ∀ᵐ r, (∀ j : ↥I, r ∉ cell τ (s j)) → corrected τ s F A r = 0 :=
  ae_of_all _ fun _ ht => corrected_off ht


end CriticalNS.Scheme
