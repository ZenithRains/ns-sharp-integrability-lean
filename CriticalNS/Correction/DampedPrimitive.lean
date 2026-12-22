module

public import CriticalNS.Correction.DampedAppliedPrefix
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# 含时刻原子的强形式原函数

对每个偏导在子区间上应用微积分基本定理，保留左端点和当前时刻开启的原子。
相消后即可得到势的真实值与积分原函数处处相同。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier MeasureTheory Set
open scoped ENNReal

variable {a b t : ℝ}

theorem weighted_atom_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s : ℝ} {w : ℝ → ℝ} {X H : ℝ → E}
    (hs : s ∈ Icc a b) (hH : ContinuousOn H (Icc a b))
    (hX : ∀ r ∈ Icc a b, HasDerivWithinAt X (H r) (Icc a b) r)
    (hw : ContDiff ℝ 1 w) (hw₀ : w s = 1) :
    let Q := fun r => (-w r) • H r + (-deriv w r) • X r
    ContinuousOn Q (Icc a b) ∧ ∀ t ∈ Icc s b,
      (∫ r in Icc s t, Q r) = (-w t) • X t + X s := by
  let Q (r : ℝ) := (-w r) • H r + (-deriv w r) • X r
  let P (r : ℝ) := (-w r) • X r
  have hc : ContinuousOn X (Icc a b) := fun r hr => (hX r hr).continuousWithinAt
  have hQ : ContinuousOn Q (Icc a b) := (hw.continuous.continuousOn.neg.smul hH).add
    (hw.continuous_deriv_one.continuousOn.neg.smul hc)
  have hP (r : ℝ) (hr : r ∈ Icc a b) : HasDerivWithinAt P (Q r) (Icc a b) r :=
    ((hw.differentiable one_ne_zero r).hasDerivAt.hasDerivWithinAt.neg).smul (hX r hr)
  refine ⟨hQ,fun t ht => ?_⟩
  have sub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hp : ContinuousOn P (Icc s t) := (hw.continuous.continuousOn.neg.smul hc).mono sub
  have hi : IntervalIntegrable Q volume s t :=
    (hQ.mono (by rw [uIcc_of_le ht.1]; exact sub)).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hp
    (fun r hr => ((hP r (sub (mem_Icc_of_Ioo hr))).mono sub).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)) hi
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1, he]
  simp [P, hw₀]

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {ω : ι → ℝ → ℝ} {Y : ι → ℝ → Slice}
  {L r₀ d ν : ℝ} {v : Velocity}

theorem prefix_primitive {R : ι → ℝ}
    (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hs : ∀ j ∈ I, s j ∈ Icc a b)
    (hY : ∀ j ∈ I, HeatImpulse L d ν (s j) (R j) (Y j))
    (hw : ∀ j ∈ I, ContDiff ℝ 1 (ω j)) (hw₀ : ∀ j ∈ I, ω j (s j) = 1)
    (ht : t ∈ Icc a b) (l : List Axis) (x : Torus) :
    (∫ r in Ioc a t, partialsSlice l (prefixSlope ν L r₀ v a b I s ω Y r) x) =
      partialsSlice l (prefixSolution L r₀ v a b I s ω Y t t) x +
        ∑ j ∈ I.filter (fun j => s j ≤ t), partialsSlice l (Y j (s j)) x := by
  let X (j : ι) (r : ℝ) := partialsSlice l
    (solution L (retained L r₀) (wavelength L) v a b r (s j) (Y j r)) x
  let H (j : ι) (r : ℝ) := partialsSlice l (solutionSlope ν L r₀ v a b r (s j) (Y j r)) x
  let Q (j : ι) (r : ℝ) := (-ω j r) • H j r + (-deriv (ω j) r) • X j r
  have he (j : ι) (hj : j ∈ I) : ContinuousOn (Q j) (Icc a b) ∧ ∀ u ∈ Icc (s j) b,
      (∫ r in Icc (s j) u, Q j r) = (-ω j u) • X j u + X j (s j) := by
    obtain ⟨hH,hX⟩ := (hY j hj).solution_deriv hd hL h₀ hv (hs j hj) l x
    exact weighted_atom_primitive (hs j hj) hH hX (hw j hj) (hw₀ j hj)
  have hf (r : ℝ) (j : ι) (hj : j ∈ I) := (hY j hj).smooth hd hL r
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  rw [← integral_Icc_eq_integral_Ioc, partialsSlice_prefixSolution hL h₀ hv ht hs (hf _) ω,
    ← Finset.sum_add_distrib]
  refine Eq.trans (setIntegral_congr_fun (g := fun r => ∑ j ∈ I.filter (fun j => s j ≤ r), Q j r)
    measurableSet_Icc fun r hr => partialsSlice_prefixSlope hL h₀ hv (sub hr) hs (hf r) ω ν l x) ?_
  rw [integral_time_prefix (s := s) (G := Q) (fun j hj => (hs j hj).1)
    (fun j hj => (he j hj).1.mono sub)]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hi,hjt⟩ := Finset.mem_filter.mp hj
  rw [(he j hi).2 t ⟨hjt,ht.2⟩]
  unfold X
  rw [dyadic_solution_self hL h₀ hv (hs j hi)]

end CriticalNS.Damped
