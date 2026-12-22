module

public import CriticalNS.Correction.PrefixIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! 第三节。以闭时间窗上的一阶测试函数记录开启源项产生的原子。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b s : ℝ} {φ w : ℝ → ℝ} {X H : ℝ → E}

/-- 负的加权源项 −wX 从 s 起开启，测试函数在 b 端消失。 -/
theorem integral_time_atom (hs : s ∈ Icc a b)
    (hH : ContinuousOn H (Icc a b))
    (hX : ∀ r ∈ Icc a b, HasDerivWithinAt X (H r) (Icc a b) r)
    (hw : ContDiff ℝ 1 w) (hw₀ : w s = 1)
    (hφ : ContDiff ℝ 1 φ) (hb : φ b = 0) :
    let Q := fun r => φ r • ((-w r) • H r + (-(deriv w r)) • X r) +
      deriv φ r • ((-w r) • X r)
    ContinuousOn Q (Icc a b) ∧ (∫ r in Icc s b, Q r) = φ s • X s := by
  let F (r : ℝ) := φ r • ((-w r) • X r)
  let Q (r : ℝ) := φ r • ((-w r) • H r + (-(deriv w r)) • X r) +
    deriv φ r • ((-w r) • X r)
  have hXc : ContinuousOn X (Icc a b) := fun r hr => (hX r hr).continuousWithinAt
  have hc : ContinuousOn Q (Icc a b) :=
    (hφ.continuous.continuousOn.smul ((hw.continuous.continuousOn.neg.smul hH).add
      (hw.continuous_deriv_one.continuousOn.neg.smul hXc))).add
      (hφ.continuous_deriv_one.continuousOn.smul (hw.continuous.continuousOn.neg.smul hXc))
  have hf (r : ℝ) (hr : r ∈ Icc a b) : HasDerivWithinAt F (Q r) (Icc a b) r :=
    ((hφ.differentiable one_ne_zero r).hasDerivAt.hasDerivWithinAt).smul
      (((hw.differentiable one_ne_zero r).hasDerivAt.hasDerivWithinAt.neg).smul (hX r hr))
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1 le_rfl
  have hfc : ContinuousOn F (Icc a b) := fun r hr => (hf r hr).continuousWithinAt
  have hi : IntervalIntegrable Q volume s b :=
    (hc.mono (by rw [uIcc_of_le hs.2]; exact hsub)).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 (hfc.mono hsub)
    (fun r hr => ((hf r (hsub (mem_Icc_of_Ioo hr))).mono hsub).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)) hi
  refine ⟨hc, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2, he]
  simp [F, hb, hw₀]

/-- 多个源项可以同刻开启。起点原子的符号和权重由逐项分部积分确定。 -/
theorem integral_time_atoms {ι : Type} {I : Finset ι} {s : ι → ℝ} {w : ι → ℝ → ℝ}
    {X H : ι → ℝ → E} (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hH : ∀ j ∈ I, ContinuousOn (H j) (Icc a b))
    (hX : ∀ j ∈ I, ∀ r ∈ Icc a b, HasDerivWithinAt (X j) (H j r) (Icc a b) r)
    (hw : ∀ j ∈ I, ContDiff ℝ 1 (w j)) (hw₀ : ∀ j ∈ I, w j (s j) = 1)
    (hφ : ContDiff ℝ 1 φ) (hb : φ b = 0) :
    (∫ r in Icc a b, φ r • (∑ j ∈ I.filter (fun j => s j ≤ r),
      ((-w j r) • H j r + (-(deriv (w j) r)) • X j r)) +
        deriv φ r • (∑ j ∈ I.filter (fun j => s j ≤ r), (-w j r) • X j r)) =
      ∑ j ∈ I, φ (s j) • X j (s j) := by
  let Q (j : ι) (r : ℝ) := φ r • ((-w j r) • H j r + (-(deriv (w j) r)) • X j r) +
    deriv φ r • ((-w j r) • X j r)
  have hQ (j : ι) (hj : j ∈ I) : ContinuousOn (Q j) (Icc a b) ∧
      (∫ r in Icc (s j) b, Q j r) = φ (s j) • X j (s j) :=
    integral_time_atom (hs j hj) (hH j hj) (hX j hj) (hw j hj) (hw₀ j hj) hφ hb
  have he : I.filter (fun j => s j ≤ b) = I :=
    Finset.filter_true_of_mem fun j hj => (hs j hj).2
  simp_rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  rw [integral_time_prefix (s := s) (G := Q) (fun j hj => (hs j hj).1)
    (fun j hj => (hQ j hj).1), he]
  exact Finset.sum_congr rfl fun j hj => (hQ j hj).2

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem integrableOn_time_prefix {ι : Type} {I : Finset ι} {G : ι → ℝ → E}
    (hG : ∀ j ∈ I, ContinuousOn (G j) (Icc a b)) (s : ι → ℝ) :
    IntegrableOn (fun r => ∑ j ∈ I.filter (fun j => s j ≤ r), G j r) (Icc a b) := by
  let H (j : ι) := (Ici (s j)).indicator (G j)
  have hH (j : ι) (hj : j ∈ I) : IntegrableOn (H j) (Icc a b) :=
    (hG j hj).integrableOn_Icc.indicator measurableSet_Ici
  refine (integrable_finsetSum I hH).congr (.of_forall fun r => ?_)
  simp only [Finset.sum_filter, H, Set.indicator, mem_Ici]

end CriticalNS.Damped
