module

public import CriticalNS.Iteration.PulseTranslate
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 窗口外延拓和局部重叠。以闭窗口的当时重叠量控制全局模量，
不需要把两个端点的活动集相加。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


open scoped NNReal

theorem pulse_extension {F : Type*} [NormedAddCommGroup F]
    {u : ℝ → F} {a b : ℝ} {C : ℝ≥0} (hab : a ≤ b)
    (h : LipschitzOnWith C u (Icc a b))
    (hzero : ∀ t, t ≤ a ∨ b ≤ t → u t = 0) : LipschitzWith C u := by
  have he (t : ℝ) : u (projIcc a b hab t) = u t := by
    rcases le_or_gt t a with ht|ht
    · rw [projIcc_of_le_left hab ht]
      exact (hzero a (.inl le_rfl)).trans (hzero t (.inl ht)).symm
    rcases le_or_gt b t with ht'|ht'
    · rw [projIcc_of_right_le hab ht']
      exact (hzero b (.inr le_rfl)).trans (hzero t (.inr ht')).symm
    rw [projIcc_of_mem hab ⟨ht.le,ht'.le⟩]
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [← he s, ← he t]
  refine (h.dist_le_mul _ (projIcc a b hab s).property _ (projIcc a b hab t).property).trans ?_
  exact mul_le_mul_of_nonneg_left (by simpa using! (LipschitzWith.projIcc hab).dist_le_mul s t)
    C.coe_nonneg

theorem window_lip_global {F : Type*} [MetricSpace F] {u : ℝ → F} {C : ℝ≥0}
    (hc : Continuous u)
    (h : ∀ t : ℝ, ∀ᶠ s in 𝓝 t, dist (u s) (u t) ≤ (C:ℝ) * dist s t) :
    LipschitzWith C u := by
  have ho (a b : ℝ) (hab : a ≤ b) : dist (u b) (u a) ≤ C * dist b a := by
    let S := {x | dist (u x) (u a) ≤ C * dist x a}
    have hs : IsClosed S := isClosed_le (hc.dist continuous_const)
      (continuous_const.mul (continuous_id.dist continuous_const))
    refine (hs.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
      (show a ∈ S by simp [S]) ?_ (right_mem_Icc.mpr hab)
    rintro t ⟨ht,ht',_⟩
    change dist (u t) (u a) ≤ C * dist t a at ht
    filter_upwards [(h t).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hst
    change t < s at hst
    refine (dist_triangle _ (u t) _).trans ((add_le_add hs ht).trans_eq ?_)
    rw [← mul_add,Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hst),
      abs_of_nonneg (sub_nonneg.mpr ht'), abs_of_nonneg (sub_nonneg.mpr (ht'.trans hst.le))]
    ring
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rcases le_total t s with hts|hst
  · exact ho t s hts
  rw [dist_comm,dist_comm s]
  exact ho s t hst

theorem overlap_modulus {F ι : Type*} [NormedAddCommGroup F]
    (I : Finset ι) (u : ι → ℝ → F) (J : ℝ → Finset ι) (C : ι → ℝ≥0) (M : ℝ≥0)
    (h : ∀ i ∈ I, LipschitzWith (C i) (u i))
    (hC : ∀ s, ∑ i ∈ J s, C i ≤ M)
    (hzero : ∀ i ∈ I, ∀ t, i ∉ J t → ∀ᶠ s in 𝓝 t, u i s = 0) :
    ∀ t : ℝ, ∀ᶠ s in 𝓝 t,
      dist (∑ i ∈ I, u i s) (∑ i ∈ I, u i t) ≤ (M:ℝ) * dist s t := by
  intro t
  classical
  have h_ev : ∀ᶠ s in 𝓝 t, ∀ i ∈ I, i ∉ J t → u i s = 0 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    by_cases hiJ : i ∈ J t
    · exact Eventually.of_forall fun _ hnot => (hnot hiJ).elim
    · exact (hzero i hi t hiJ).mono fun _ hs _ => hs
  have ht : ∀ i ∈ I, i ∉ J t → u i t = 0 := h_ev.self_of_nhds
  refine h_ev.mono fun s hs => ?_
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  have h_eq : ∑ i ∈ I, (u i s - u i t) = ∑ i ∈ I ∩ J t, (u i s - u i t) := by
    refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
    intro i hi hnot
    have hiJ : i ∉ J t := fun hJ => hnot (Finset.mem_inter.mpr ⟨hi, hJ⟩)
    rw [hs i hi hiJ, ht i hi hiJ, sub_self]
  rw [h_eq]
  calc
    ‖∑ i ∈ I ∩ J t, (u i s - u i t)‖
      ≤ ∑ i ∈ I ∩ J t, ‖u i s - u i t‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ I ∩ J t, (C i : ℝ) * dist s t := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← dist_eq_norm]
      exact (h i (Finset.mem_of_mem_inter_left hi)).dist_le_mul s t
    _ ≤ ∑ i ∈ J t, (C i : ℝ) * dist s t := by
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right ?_
      intro i _ _
      positivity
    _ = (∑ i ∈ J t, (C i : ℝ)) * dist s t := (Finset.sum_mul _ _ _).symm
    _ ≤ (M : ℝ) * dist s t := by
      gcongr
      exact_mod_cast hC t


theorem window_sum_lipschitz {F ι : Type*} [NormedAddCommGroup F]
    (I : Finset ι) (u : ι → ℝ → F) (J : ℝ → Finset ι) (C : ι → ℝ≥0) (M : ℝ≥0)
    (h : ∀ i ∈ I, LipschitzWith (C i) (u i))
    (hC : ∀ s, ∑ i ∈ J s, C i ≤ M)
    (hzero : ∀ i ∈ I, ∀ t, i ∉ J t → ∀ᶠ s in 𝓝 t, u i s = 0) :
    LipschitzWith M (fun s => ∑ i ∈ I, u i s) :=
  window_lip_global (continuous_finsetSum I (fun i hi => (h i hi).continuous))
    (overlap_modulus I u J C M h hC hzero)


end CriticalNS.Pulse
