module

public import CriticalNS.Transport.ResidualNorms
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 误差分布在有限和上的对偶三角不等式，不要求每个分布都具有有限范数。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus Rotations Chart Set Filter
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate


open scoped ENNReal
variable {ι V E : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : V →ₗ[ℝ] E} {G H : V →ₗ[ℝ] ℝ}

theorem dualSize_test {v : V} (hv : ‖J v‖ ≤ 1) (G : V →ₗ[ℝ] ℝ) :
    ENNReal.ofReal |G v| ≤ dualSize J G :=
  le_iSup_of_le v (le_iSup_of_le hv le_rfl)

theorem dualSize_add (J : V →ₗ[ℝ] E) (G H : V →ₗ[ℝ] ℝ) :
    dualSize J (G + H) ≤ dualSize J G + dualSize J H := by
  refine iSup_le fun v => iSup_le fun hv => ?_
  rw [LinearMap.add_apply]
  refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact add_le_add (dualSize_test hv G) (dualSize_test hv H)

theorem dualSize_sub (J : V →ₗ[ℝ] E) (G H : V →ₗ[ℝ] ℝ) :
    dualSize J (G - H) ≤ dualSize J G + dualSize J H := by
  rw [sub_eq_add_neg]
  refine (dualSize_add J G (-H)).trans ?_
  simp only [dualSize, LinearMap.neg_apply, abs_neg, le_refl]

theorem dualSize_sum (J : V →ₗ[ℝ] E) (S : Finset ι) (F : ι → V →ₗ[ℝ] ℝ) :
    dualSize J (∑ i ∈ S, F i) ≤ ∑ i ∈ S, dualSize J (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [dualSize]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (dualSize_add _ _ _).trans (add_le_add le_rfl ih)

theorem dualSize_sum_bound {S : Finset ι} {F : ι → V →ₗ[ℝ] ℝ} {K : ι → ℝ} {A : ℝ}
    (hn : ∀ i ∈ S, 0 ≤ K i) (h : ∀ i ∈ S, dualSize J (F i) ≤ ENNReal.ofReal (K i))
    (hs : ∑ i ∈ S, K i ≤ A) : dualSize J (∑ i ∈ S, F i) ≤ ENNReal.ofReal A := by
  refine ((dualSize_sum J S F).trans (Finset.sum_le_sum h)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg hn]
  exact ENNReal.ofReal_le_ofReal hs


end CriticalNS.Fourier
