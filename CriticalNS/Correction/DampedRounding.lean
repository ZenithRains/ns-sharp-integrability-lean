module

public import CriticalNS.Correction.DampedSampling
public import CriticalNS.Correction.Rounding
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 所有块、频带、空间分量与热龄一次舍入

E 为有限观测集，实际取频带、有序偏导与向量分量的乘积。
行数不会进入误差常数。列质量只计算含有当前格子的二进块。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.DyadicIntervals Set

variable {I : Finset ℤ} {X : ↥I → Type}
  {E : Type} [Fintype E] {r : E → ℝ} {p : ∀ j, X j → ℝ}
  {F : ∀ j, X j → Index → E → ℝ → Torus → ℝ}
  {o : ℤ} {h n m : ℕ} {C : ℝ}

def blockCells (I : Finset ℤ) (o : ℤ) (z : Index) : Finset ↥I :=
  Finset.univ.filter fun j => (j : ℤ) ∈ block o z

@[simp] theorem mem_blockCells {j : ↥I} {z : Index} :
    j ∈ blockCells I o z ↔ (j : ℤ) ∈ block o z := by simp [blockCells]

theorem blockCells_sum {M : Type*} [AddCommMonoid M] {z : Index} (hz : block o z ⊆ I)
    (f : ℤ → M) : (∑ j ∈ blockCells I o z, f (j : ℤ)) = ∑ j ∈ block o z, f j := by
  have he : I.filter (fun j => j ∈ block o z) = block o z := by
    ext j
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp (fun h => hz h)
  rw [blockCells, Finset.sum_filter, Finset.sum_coe_sort I
    (fun j => if j ∈ block o z then f j else 0), ← Finset.sum_filter, he]

theorem blockCells_card (I : Finset ℤ) (o : ℤ) (z : Index) :
    (blockCells I o z).card ≤ I.card := by
  simpa using Finset.card_le_univ (blockCells I o z)

/-- 已纳入真实区间限制的矩阵单元。 -/
def columnRow (o : ℤ) (n m : ℕ) (F : ∀ j, X j → Index → E → ℝ → Torus → ℝ)
    (j : ↥I) (l : X j) (z : Index) (e : E) (b : BoxIndex) : ℝ :=
  if block o z ⊆ I ∧ (j : ℤ) ∈ block o z then boxRow n m b (F j l z e) else 0

def columnBudget (h n m : ℕ) (r : E → ℝ) (C : ℝ) : ℝ :=
  (h+1 : ℝ) * ∑ e, boxCost n m (r e) * C

theorem columnBudget_nonneg (hr : ∀ e, 0 < r e) (hC : 0 ≤ C) (h n m : ℕ) :
    0 ≤ columnBudget h n m r C :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ =>
    mul_nonneg (boxCost_nonneg n m (hr e).le) hC)

theorem columnRow_mass (hr : ∀ e, 0 < r e) (hC : 0 ≤ C)
    (hF : ∀ (j : ↥I) (l : X j), ∀ z ∈ indices h, block o z ⊆ I → (j : ℤ) ∈ block o z →
      ∀ e, ColumnControl (r e) C (F j l z e)) (n m : ℕ) (j : ↥I) (l : X j) :
    (∑ z ∈ indices h, ∑ e, ∑ b ∈ boxIndices n m, |columnRow o n m F j l z e b|) ≤
      columnBudget h n m r C := by
  have hB : 0 ≤ ∑ e, boxCost n m (r e) * C :=
    Finset.sum_nonneg fun e _ => mul_nonneg (boxCost_nonneg _ _ (hr e).le) hC
  refine sum_containing_le o j.val hB ?_ ?_
  · intro z hz hj
    by_cases hs : block o z ⊆ I
    · simp only [columnRow, ite_eq_left (And.intro hs hj)]
      exact Finset.sum_le_sum fun e _ => (hF j l z hz hs hj e).box_mass (hr e) hC n m
    · simpa [columnRow, hs] using hB
  · intro z _ hj
    simp [columnRow, hj]

abbrev SelectionRows (E : Type) (h n m : ℕ) :=
  ↥(indices h) × E × ↥(boxIndices n m)

def selectionMatrix (o : ℤ) (h n m : ℕ)
    (F : ∀ j, X j → Index → E → ℝ → Torus → ℝ)
    (j : ↥I) (l : X j) (q : SelectionRows E h n m) : ℝ :=
  columnRow o n m F j l q.1 q.2.1 q.2.2

theorem selectionMatrix_mass (hr : ∀ e, 0 < r e) (hC : 0 ≤ C)
    (hF : ∀ (j : ↥I) (l : X j), ∀ z ∈ indices h, block o z ⊆ I → (j : ℤ) ∈ block o z →
      ∀ e, ColumnControl (r e) C (F j l z e)) (n m : ℕ) (j : ↥I) (l : X j) :
    (∑ q, |selectionMatrix o h n m F j l q|) ≤ columnBudget h n m r C := by
  change (∑ q : ↥(indices h) × E × ↥(boxIndices n m),
    |columnRow o n m F j l q.1 q.2.1 q.2.2|) ≤ _
  simp only [Fintype.sum_prod_type]
  refine (le_of_eq ?_).trans (columnRow_mass hr hC hF n m j l)
  rw [← Finset.sum_coe_sort (indices h)]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun e _ => ?_
  exact Finset.sum_coe_sort _ (fun b => |columnRow o n m F j l z e b|)

variable [∀ j, Fintype (X j)]

omit [Fintype E] in
theorem selectionMatrix_center
    (h0 : ∀ (j : ↥I), ∀ z ∈ indices h, block o z ⊆ I → (j : ℤ) ∈ block o z →
      ∀ e, (∑ l, p j l • F j l z e) = 0)
    (n m : ℕ) (j : ↥I) (q : SelectionRows E h n m) :
    ∑ l, p j l * selectionMatrix o h n m F j l q = 0 := by
  obtain ⟨⟨z,hz⟩, e, ⟨b,_⟩⟩ := q
  by_cases hs : block o z ⊆ I ∧ (j : ℤ) ∈ block o z
  · have he := congrArg (boxRow n m b) (h0 j z hz hs.1 hs.2 e)
    simpa only [selectionMatrix, columnRow, ite_eq_left hs, map_sum, map_smul,
      smul_eq_mul, map_zero] using he
  · simp [selectionMatrix, columnRow, hs]

/-- 一次分组舍入同时选择全部真实格，空集也允许。 -/
theorem simultaneous_box_selection
    (hp : ∀ j l, 0 ≤ p j l) (hs : ∀ j, ∑ l, p j l = 1)
    (hr : ∀ e, 0 < r e) (hC : 0 ≤ C)
    (hF : ∀ (j : ↥I) (l : X j), ∀ z ∈ indices h, block o z ⊆ I → (j : ℤ) ∈ block o z →
      ∀ e, ColumnControl (r e) C (F j l z e))
    (h0 : ∀ (j : ↥I), ∀ z ∈ indices h, block o z ⊆ I → (j : ℤ) ∈ block o z →
      ∀ e, (∑ l, p j l • F j l z e) = 0)
    (n m : ℕ) :
    ∃ k : ∀ j, X j, ∀ z ∈ indices h, block o z ⊆ I → ∀ e, ∀ b ∈ boxIndices n m,
      |∑ j ∈ blockCells I o z, boxRow n m b (F j (k j) z e)| ≤
        2 * columnBudget h n m r C := by
  obtain ⟨k,hk⟩ := Rounding.grouped_rounding (selectionMatrix o h n m F) p hp hs
    (columnBudget_nonneg hr hC h n m) (selectionMatrix_mass hr hC hF n m)
  refine ⟨k, ?_⟩
  intro z hz hsub e b hb
  have he := hk (⟨z,hz⟩,e,⟨b,hb⟩)
  simp_rw [selectionMatrix_center h0, sub_zero] at he
  rw [blockCells, Finset.sum_filter]
  simpa only [selectionMatrix, columnRow, hsub, true_and] using he

def sampleCost (h n m N : ℕ) (r : E → ℝ) (C : ℝ) (e : E) : ℝ :=
  reconstructionCost n m * (2 * columnBudget h n m r C) +
    samplingError n m (r e) * (N * C)

theorem sampleCost_nonneg (hr : ∀ e, 0 < r e) (hC : 0 ≤ C)
    (h n m N : ℕ) (e : E) : 0 ≤ sampleCost h n m N r C e := by
  have h₁ := columnBudget_nonneg hr hC h n m
  have h₂ := samplingError_nonneg n m (hr e)
  unfold sampleCost reconstructionCost
  positivity

/-- 一个选项同时控制全部归一化空间点和压缩热龄。
只有格点近似误差乘真实格数，舍入项只乘层数。 -/
theorem simultaneous_samples
    (hp : ∀ j l, 0 ≤ p j l) (hs : ∀ j, ∑ l, p j l = 1)
    (hr : ∀ e, 0 < r e) (hC : 0 ≤ C)
    (hF : ∀ (j : ↥I) (l : X j), ∀ z ∈ indices h, block o z ⊆ I → (j : ℤ) ∈ block o z →
      ∀ e, ColumnControl (r e) C (F j l z e))
    (h0 : ∀ (j : ↥I), ∀ z ∈ indices h, block o z ⊆ I → (j : ℤ) ∈ block o z →
      ∀ e, (∑ l, p j l • F j l z e) = 0)
    (n m : ℕ) :
    ∃ k : ∀ j, X j, ∀ z ∈ indices h, block o z ⊆ I → ∀ e, ∀ t ∈ Icc (0:ℝ) 1,
      ∀ x, |∑ j ∈ blockCells I o z, F j (k j) z e t x| ≤ sampleCost h n m I.card r C e := by
  obtain ⟨k,hk⟩ := simultaneous_box_selection hp hs hr hC hF h0 n m
  refine ⟨k, ?_⟩
  intro z hz hsub e t ht x
  have hb := sampling_sum_bound (G := fun j => F j (k j) z e)
    (J := blockCells I o z) (hr e) (mul_nonneg zero_le_two (columnBudget_nonneg hr hC h n m))
    hC (fun j hj => hF _ _ z hz hsub (mem_blockCells.mp hj) e) (hk z hz hsub e) ht x
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast blockCells_card I o z) hC)
    (samplingError_nonneg n m (hr e))))

end CriticalNS.Damped
