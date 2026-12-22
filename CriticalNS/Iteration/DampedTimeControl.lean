module

public import CriticalNS.Iteration.DampedStrongTime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 固定一步上的时间连续性

局域算子的位移参数和空间点都可以纳入索引 X。一个常数同时控制值与时间
Lipschitz 模量。本文件的常数只用于证明正则性，定量估计由局域质量界给出。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier MeasureTheory Set Filter
open scoped Topology NNReal

variable {X Y E : Type*} [NormedAddCommGroup E] {I : Set ℝ}
  {f g : ℝ → X → E} {a b : ℝ}

def TimeControl (I : Set ℝ) (f : ℝ → X → E) : Prop :=
  ∃ C : ℝ≥0, (∀ t ∈ I, ∀ x, ‖f t x‖ ≤ C) ∧
    ∀ x, LipschitzOnWith C (fun t => f t x) I

namespace TimeControl

theorem of_bounds {A C : ℝ}
    (hb : ∀ t ∈ I, ∀ x, ‖f t x‖ ≤ A)
    (hl : ∀ s ∈ I, ∀ t ∈ I, ∀ x, ‖f s x - f t x‖ ≤ C * dist s t) :
    TimeControl I f := by
  let M := (max A C).toNNReal
  have hA : A ≤ M := (le_max_left _ _).trans (Real.le_coe_toNNReal _)
  have hC : C ≤ M := (le_max_right _ _).trans (Real.le_coe_toNNReal _)
  refine ⟨M,fun t ht x => (hb t ht x).trans hA,fun x => lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro s hs t ht
  rw [dist_eq_norm_sub]
  exact (hl s hs t ht x).trans (mul_le_mul_of_nonneg_right hC dist_nonneg)

theorem of_compact [TopologicalSpace X] [CompactSpace X] {C : ℝ≥0}
    (hs : ∀ t ∈ Icc a b, Continuous (f t))
    (hl : ∀ x, LipschitzOnWith C (fun t => f t x) (Icc a b)) :
    TimeControl (Icc a b) f := by
  have h : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith (Function.uncurry f) C
    (fun t ht => (hs t ht).continuousOn) (fun x _ => hl x)
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn h
  exact of_bounds (fun t ht x => hA (t,x) ⟨ht,mem_univ _⟩)
    (fun s hs t ht x => (dist_eq_norm_sub _ _).symm.trans_le ((hl x).dist_le_mul s hs t ht))

theorem congr (h : TimeControl I f) (he : ∀ t ∈ I, ∀ x, f t x = g t x) :
    TimeControl I g := by
  obtain ⟨C,hb,hl⟩ := h
  refine ⟨C,fun t ht x => (he t ht x ▸ hb t ht x),fun x => ?_⟩
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht => ?_
  rw [← he s hs,← he t ht]
  exact (hl x).dist_le_mul s hs t ht

theorem comp (h : TimeControl I f) (p : Y → X) :
    TimeControl I (fun t y => f t (p y)) := by
  obtain ⟨C,hb,hl⟩ := h
  exact ⟨C,fun t ht y => hb t ht (p y),fun y => hl (p y)⟩

theorem add (hf : TimeControl I f) (hg : TimeControl I g) :
    TimeControl I (fun t x => f t x + g t x) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  exact ⟨A+B,fun t ht x => (norm_add_le _ _).trans (add_le_add (hA t ht x) (hB t ht x)),
    fun x => (hf x).add (hg x)⟩

theorem sub (hf : TimeControl I f) (hg : TimeControl I g) :
    TimeControl I (fun t x => f t x - g t x) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  exact ⟨A+B,fun t ht x => (norm_sub_le _ _).trans (add_le_add (hA t ht x) (hB t ht x)),
    fun x => (hf x).sub (hg x)⟩

theorem smul [NormedSpace ℝ E] {u : ℝ → X → ℝ}
    (hu : TimeControl I u) (hf : TimeControl I f) :
    TimeControl I (fun t x => u t x • f t x) := by
  obtain ⟨A,hA,ha⟩ := hu
  obtain ⟨B,hB,hb⟩ := hf
  refine of_bounds (A := (A:ℝ)*B) (C := 2*(A:ℝ)*B) ?_ ?_
  · intro t ht x
    rw [norm_smul]
    exact mul_le_mul (hA t ht x) (hB t ht x) (norm_nonneg _) A.coe_nonneg
  intro s hs t ht x
  have e : u s x • f s x - u t x • f t x =
      (u s x - u t x) • f s x + u t x • (f s x - f t x) := by
    rw [sub_smul,smul_sub,sub_add_sub_cancel]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,← dist_eq_norm_sub,← dist_eq_norm_sub]
  exact (add_le_add
    (mul_le_mul ((ha x).dist_le_mul s hs t ht) (hB s hs x) (norm_nonneg _) (by positivity))
    (mul_le_mul (hA t ht x) ((hb x).dist_le_mul s hs t ht) dist_nonneg A.coe_nonneg)).trans_eq
      (by ring)

theorem mul {u w : ℝ → X → ℝ} (hu : TimeControl I u) (hw : TimeControl I w) :
    TimeControl I (fun t x => u t x * w t x) := hu.smul hw

theorem coord {u : ℝ → X → Vec} (hu : TimeControl I u) (i : Axis) :
    TimeControl I (fun t x => u t x i) := by
  obtain ⟨C,hb,hl⟩ := hu
  exact of_bounds (fun t ht x => (PiLp.norm_apply_le _ _).trans (hb t ht x))
    (fun s hs t ht x => (PiLp.norm_apply_le (u s x - u t x) i).trans
      ((dist_eq_norm_sub _ _).symm.trans_le ((hl x).dist_le_mul s hs t ht)))

theorem of_coords {u : ℝ → X → Vec} (h : ∀ i, TimeControl I (fun t x => u t x i)) :
    TimeControl I u := by
  choose C hb hl using h
  refine of_bounds (A := ∑ i, (C i : ℝ)) (C := ∑ i, (C i : ℝ)) ?_ ?_
  · intro t ht x
    exact (norm_vec_le_sum _).trans (Finset.sum_le_sum fun i _ => hb i t ht x)
  intro s hs t ht x
  rw [Finset.sum_mul]
  exact (norm_vec_le_sum _).trans (Finset.sum_le_sum fun i _ =>
    (dist_eq_norm_sub _ _).symm.trans_le ((hl i x).dist_le_mul s hs t ht))

theorem const {g : X → E} {A : ℝ} (hg : ∀ x, ‖g x‖ ≤ A) :
    TimeControl I (fun _ => g) :=
  of_bounds (C := 0) (fun _ _ => hg) (by simp)

end TimeControl

theorem TimeLipschitzOn.control {V : Velocity} (h : TimeLipschitzOn V a b)
    (hs : ∀ t ∈ Icc a b, SmoothSlice (V t)) (l : List Axis) :
    TimeControl (Icc a b) (fun t => partialsSlice l (V t)) := by
  obtain ⟨C,hC⟩ := h l.length
  exact TimeControl.of_compact (fun t ht => (smooth_partialsSlice (hs t ht) l).continuous)
    (hC l le_rfl)

end CriticalNS.Damped
