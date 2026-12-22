module

public import CriticalNS.Iteration.GlobalTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 端点为零的时间迹的零延拓。区间投影保留全部空间阶数的时间 Lipschitz 常数，两个端点在导数断言中共用同一例外集。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open MeasureTheory Set Filter CriticalNS.Fourier Chart
open scoped Topology NNReal ContDiff ENNReal


variable {a b t : ℝ} {V H : Velocity}

def extendZero (a b : ℝ) (V : Velocity) (t : ℝ) : Slice :=
  if t ∈ Icc a b then V t else 0

theorem extendZero_on (ht : t ∈ Icc a b) (V : Velocity) : extendZero a b V t = V t :=
  ite_eq_left ht

theorem extendZero_off (ht : t ∉ Icc a b) (V : Velocity) : extendZero a b V t = 0 :=
  ite_eq_right ht

theorem extendZero_proj (hab : a ≤ b) (ha : V a = 0) (hb : V b = 0) (t : ℝ) :
    extendZero a b V t = V (projIcc a b hab t) := by
  by_cases ht : t ∈ Icc a b
  · rw [extendZero_on ht,projIcc_of_mem hab ht]
  rw [extendZero_off ht]
  rcases not_and_or.mp ht with hl|hr
  · rw [projIcc_of_le_left hab (not_le.mp hl).le]
    exact ha.symm
  rw [projIcc_of_right_le hab (not_le.mp hr).le]
  exact hb.symm

theorem TimeTrace.extend_deriv (h : TimeTrace V H a b) :
    ∀ᵐ t, ∀ x, HasDerivAt (fun s => extendZero a b V s x) (extendZero a b H t x) t := by
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h.derivative,
    Measure.ae_ne volume a,Measure.ae_ne volume b] with t hd ha hb
  intro x
  by_cases ht : t ∈ Icc a b
  · have hi : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm ha),lt_of_le_of_ne ht.2 hb⟩
    rw [extendZero_on ht]
    refine (hd ht x).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hi] with s hs
    rw [extendZero_on (Ioo_subset_Icc_self hs)]
  rw [extendZero_off ht]
  refine (hasDerivAt_const t (0:Vec)).congr_of_eventuallyEq ?_
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds (show t ∈ (Icc a b)ᶜ from ht)] with s hs
  rw [extendZero_off hs]
  rfl

theorem TimeTrace.extend (h : TimeTrace V H a b) (hab : a ≤ b) (ha : V a = 0) (hb : V b = 0) :
    GlobalTrace (extendZero a b V) (extendZero a b H) := by
  intro u v _
  refine ⟨?_,ae_restrict_of_ae ?_,?_,ae_restrict_of_ae h.extend_deriv⟩
  · intro t _
    rw [extendZero_proj hab ha hb]
    exact h.smooth _ (projIcc a b hab t).property
  · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h.slope] with t ht
    by_cases hm : t ∈ Icc a b
    · rw [extendZero_on hm]
      exact ht hm
    rw [extendZero_off hm]
    exact GlobalTrace.zero.smooth t
  intro k
  obtain ⟨C,hC⟩ := h.lip k
  refine ⟨C,fun l hl x => lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro t _ s _
  rw [extendZero_proj hab ha hb,extendZero_proj hab ha hb]
  refine ((hC l hl x).dist_le_mul _ (projIcc a b hab t).property _
    (projIcc a b hab s).property).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  simpa using! (LipschitzWith.projIcc hab).dist_le_mul t s


end CriticalNS.Damped
