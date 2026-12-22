module

public import CriticalNS.Correction.PrefixContinuous
import CriticalNS.Transport.HeatProjection

/-! 第三节。先交换带符号有限和与时间积分，再估计中间时刻的总和。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set MeasureTheory Chart CriticalNS.Fourier CriticalNS.Scheme

variable {ι : Type} {I : Finset ι} {s : ι → ℝ} {a b t L r₀ : ℝ}
  {v : Velocity} {Y : ι → ℝ → Slice}

/-- 右端点与源项时间相等时，时间积分为零。保留和中的等号。 -/
theorem integral_time_prefix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ι → ℝ → E} (hs : ∀ j ∈ I, a ≤ s j)
    (hG : ∀ j ∈ I, ContinuousOn (G j) (Icc a t)) :
    (∫ r in Icc a t, ∑ j ∈ I.filter (fun j => s j ≤ r), G j r) =
      ∑ j ∈ I.filter (fun j => s j ≤ t), ∫ r in Icc (s j) t, G j r := by
  let H (j : ι) := (Ici (s j)).indicator (G j)
  have hH (j : ι) (hj : j ∈ I) : IntegrableOn (H j) (Icc a t) :=
    (hG j hj).integrableOn_Icc.indicator measurableSet_Ici
  have he (r : ℝ) :
      (∑ j ∈ I.filter (fun j => s j ≤ r), G j r) = ∑ j ∈ I, H j r := by
    simp only [Finset.sum_filter, H, Set.indicator, mem_Ici]
  simp_rw [he]
  rw [integral_finsetSum I hH, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi : Icc a t ∩ Ici (s j) = Icc (s j) t :=
    Set.ext fun q => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(hs j hj).trans h.1, h.2⟩, h.1⟩⟩
  unfold H
  rw [setIntegral_indicator measurableSet_Ici, hi]
  split
  · rfl
  · next h => rw [Icc_eq_empty h, setIntegral_empty]

theorem integrable_time_prefix {G : ι → ℝ → Slice}
    (hG : ∀ j ∈ I, ContinuousOn (Function.uncurry (G j)) (Icc a t ×ˢ univ)) (s : ι → ℝ) :
    Integrable (Function.uncurry fun r => ∑ j ∈ I.filter (fun j => s j ≤ r), G j r)
      ((volume.restrict (Icc a t)).prod dx) := by
  let H (j : ι) := (Prod.fst ⁻¹' Ici (s j) : Set (ℝ × Torus)).indicator (Function.uncurry (G j))
  have hH (j : ι) (hj : j ∈ I) :
      Integrable (H j) ((volume.restrict (Icc a t)).prod dx) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact ((hG j hj).integrableOn_compact (μ := volume.prod dx)
      (isCompact_Icc.prod isCompact_univ)).indicator (measurable_fst measurableSet_Ici)
  refine (integrable_finsetSum I hH).congr <| .of_forall fun p => ?_
  simp only [Function.uncurry, H, Set.indicator, mem_preimage, mem_Ici, Finset.sum_apply,
    Finset.sum_filter]

/-- 固定终值 t，保留中间时刻 r 处的完整带符号和。 -/
def commutatorProfile (L r₀ : ℝ) (v : Velocity) (a b : ℝ) (I : Finset ι)
    (s : ι → ℝ) (ω : ι → ℝ → ℝ) (Y : ι → ℝ → Slice) (t r : ℝ) : Slice :=
  transportedCommutator L r₀ v a b t r (prefixSolution L r₀ v a b I s ω Y r t)

/-- 以各源项 [Δ,U] 的有限和定义误差。积分公式单独证明。 -/
def commutatorError (ν L r₀ : ℝ) (v : Velocity) (a b : ℝ) (I : Finset ι)
    (s : ι → ℝ) (ω : ι → ℝ → ℝ) (Y : ι → ℝ → Slice) (t : ℝ) : Slice :=
  ν • ∑ j ∈ I.filter (fun j => s j ≤ t), ω j t • solutionCommutator L r₀ v a b t (s j) (Y j t)

theorem smooth_commutatorError (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (ν : ℝ) :
    SmoothSlice (commutatorError ν L r₀ v a b I s ω Y t) := by
  refine SmoothSlice.smul (smoothSlice_sum _ fun j hj => ?_) _
  have hi := (Finset.mem_filter.mp hj).1
  exact (smooth_solutionCommutator hL h₀ hv ht (hs j hi) (hY j hi)).smul _

theorem integrable_commutatorProfile (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (l : List Axis) :
    Integrable (Function.uncurry fun r => partialsSlice l (commutatorProfile L r₀ v a b I s ω Y t r))
      ((volume.restrict (Icc a t)).prod dx) := by
  let G (j : ι) (r : ℝ) := (-ω j t) • partialsSlice l
    (commutatorKernel L r₀ v a b t (s j) (Y j t) r)
  have hG (j : ι) (hj : j ∈ I) : ContinuousOn (Function.uncurry (G j)) (Icc a t ×ˢ univ) :=
    (continuousOn_const (c := -ω j t)).smul <|
      (continuousOn_commutatorKernel hL h₀ hv ht (hs j hj) (hY j hj) l).mono
        (Set.prod_mono (Icc_subset_Icc le_rfl ht.2) subset_rfl)
  refine (integrable_time_prefix hG s).congr ?_
  rw [Measure.restrict_prod_eq_prod_univ]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
  have hr : p.1 ∈ Icc a b := ⟨hp.1.1, hp.1.2.trans ht.2⟩
  exact congrFun (transportedCommutator_prefix hL h₀ hv ht hr hs hY ω l).symm p.2

/-- 原始 [Δ,U] 项的有限和等于 U(t,r)[Δ,B(r)]Ψ(r;t) 的积分。
取任意有序偏导后仍然成立。此处 ω 与热输入均只在 t 处取值。 -/
theorem commutatorError_integral (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (ν : ℝ) (l : List Axis) (x : Torus) :
    partialsSlice l (commutatorError ν L r₀ v a b I s ω Y t) x =
      ν • ∫ r in Icc a t, partialsSlice l (commutatorProfile L r₀ v a b I s ω Y t r) x := by
  let J := I.filter (fun j => s j ≤ t)
  let F (j : ι) := solutionCommutator L r₀ v a b t (s j) (Y j t)
  let G (j : ι) (r : ℝ) := (-ω j t) • partialsSlice l
    (commutatorKernel L r₀ v a b t (s j) (Y j t) r) x
  have hF (j : ι) (hj : j ∈ J) : SmoothSlice (F j) := by
    have hi := (Finset.mem_filter.mp hj).1
    exact smooth_solutionCommutator hL h₀ hv ht (hs j hi) (hY j hi)
  have hG (j : ι) (hj : j ∈ I) : ContinuousOn (G j) (Icc a t) :=
    (continuousOn_const (c := -ω j t)).smul <| continuousOn_time_slice
      (continuousOn_commutatorKernel hL h₀ hv ht (hs j hj) (hY j hj) l)
      (Icc_subset_Icc le_rfl ht.2) x
  change partialsSlice l (ν • ∑ j ∈ J, ω j t • F j) x = _
  rw [partialsSlice_smul (smoothSlice_sum J (w := fun j => ω j t • F j)
    fun j hj => (hF j hj).smul _), partialsSlice_sum_smul hF, Pi.smul_apply, Finset.sum_apply]
  refine congrArg (ν • ·) ?_
  symm
  calc
    _ = ∫ r in Icc a t, ∑ j ∈ I.filter (fun j => s j ≤ r), G j r := by
        refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
        have hr' : r ∈ Icc a b := ⟨hr.1, hr.2.trans ht.2⟩
        have he := congrFun (transportedCommutator_prefix hL h₀ hv ht hr' hs hY ω l) x
        rw [Finset.sum_apply] at he
        exact he
    _ = ∑ j ∈ J, ∫ r in Icc (s j) t, G j r :=
        integral_time_prefix (s := s) (fun j hj => (hs j hj).1) hG
    _ = _ := by
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨hi, hst⟩ := Finset.mem_filter.mp hj
        unfold F G
        rw [integral_smul, Pi.smul_apply, solutionCommutator_integral hL h₀ hv ht (hs j hi)
          hst (hY j hi), neg_smul, smul_neg]

end CriticalNS.Damped
