module

public import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# 正权重的有限矩选取

公开版第 1101 至 1111 行。以维数加一为上限，按点数取有限个紧像的并。
把所有要保留的矩放在同一个有限维向量空间里，选点仍取自原可行集。
-/

@[expose] public section
namespace CriticalNS

open MeasureTheory Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem positive_combination {s : Set E} {y : E} (hy : y ∈ convexHull ℝ s) :
    ∃ (n : ℕ) (z : Fin n → E) (w : Fin n → ℝ),
      n ≤ Module.finrank ℝ E + 1 ∧ (∀ i, z i ∈ s) ∧ (∀ i, 0 < w i) ∧
        ∑ i, w i = 1 ∧ ∑ i, w i • z i = y := by
  obtain ⟨ι, hι, z, w, hz, ha, hw, hsum, hbar⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  let e := (Fintype.equivFin ι).symm
  exact ⟨Fintype.card ι, z ∘ e, w ∘ e,
    ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1),
    fun i => hz (mem_range_self _), fun i => hw _, (e.sum_comp w).trans hsum,
    (e.sum_comp (fun i => w i • z i)).trans hbar⟩

theorem compact_convexHull {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  let _ : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let f (n : ℕ) (p : Convexity.StdSimplex ℝ (Fin n) × (Fin n → s)) : E :=
    ∑ i, p.1.weights i • (p.2 i).val
  have heq : convexHull ℝ s = ⋃ n : Fin (Module.finrank ℝ E + 2), range (f n) := by
    refine Set.Subset.antisymm (fun x hx => ?_) (iUnion_subset fun n => ?_)
    · obtain ⟨n, z, w, hn, hz, hw, hsum, hbar⟩ := positive_combination hx
      have hws : w ∈ range (fun q : Convexity.StdSimplex ℝ (Fin n) => (q.weights : Fin n → ℝ)) := by
        rw [Convexity.StdSimplex.range_toFun_comp_weights]
        exact ⟨mem_iInter.mpr fun i => (hw i).le, hsum⟩
      obtain ⟨q, rfl⟩ := hws
      exact mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_of_le hn⟩, (q, fun i => ⟨z i, hz i⟩), hbar⟩
    · rintro _ ⟨⟨w, z⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => w.weights_nonneg i)
        w.total_of_fintype (fun i _ => subset_convexHull ℝ s (z i).property)
  rw [heq]
  refine isCompact_iUnion fun n => isCompact_range (f := f n) ?_
  unfold f
  apply continuous_finsetSum
  intro i _
  exact ((Convexity.StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst).smul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

theorem finite_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} {f : Ω → E} (hs : IsCompact (f '' s))
    (hμ : ∀ᵐ x ∂μ, x ∈ s) (hf : Integrable f μ) :
    ∃ (n : ℕ) (x : Fin n → Ω) (w : Fin n → ℝ),
      n ≤ Module.finrank ℝ E + 1 ∧ (∀ i, x i ∈ s) ∧ (∀ i, 0 < w i) ∧
        ∑ i, w i = 1 ∧ ∑ i, w i • f (x i) = ∫ x, f x ∂μ := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hmem : (∫ x, f x ∂μ) ∈ convexHull ℝ (f '' s) :=
    (convex_convexHull ℝ _).integral_mem (compact_convexHull hs).isClosed
      (hμ.mono fun x hx => subset_convexHull ℝ _ (mem_image_of_mem f hx)) hf
  obtain ⟨n, z, w, hn, hz, hw, hsum, hbar⟩ := positive_combination hmem
  choose x hx hx' using (fun i => show ∃ x ∈ s, f x = z i from hz i)
  exact ⟨n, x, w, hn, hx, hw, hsum, by simp_rw [hx']; exact hbar⟩

end CriticalNS
