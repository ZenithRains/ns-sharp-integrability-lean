module

public import CriticalNS.Iteration.DampedGridAverage
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# 同一满测时间集上的所有空间导数

逐点原函数先提升成连续函数空间值的原函数。在该空间内使用积分的
微分定理，避免对不可数个空间点取满测集的交。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier MeasureTheory Set Filter
open scoped Topology NNReal

variable {a b : ℝ} {V H : Velocity}

def sliceMap (V : Velocity) (t : ℝ) : C(Torus,Vec) :=
  ContinuousMap.mkD (V t) 0

theorem sliceMap_apply {t : ℝ} (h : Continuous (V t)) (x : Torus) :
    sliceMap V t x = V t x := ContinuousMap.mkD_apply_of_continuous h

theorem measurable_sliceMap {μ : Measure ℝ} (hc : ∀ᵐ t ∂μ, Continuous (H t))
    (h : ∀ x, AEStronglyMeasurable (fun t => H t x) μ) :
    AEStronglyMeasurable (sliceMap H) μ := by
  have hm : NullMeasurable (sliceMap H) μ := by
    change @Measurable (NullMeasurableSpace ℝ μ) C(Torus,Vec) _ _ (sliceMap H)
    refine ContinuousMap.measurable_iff_eval.mpr fun x => ?_
    exact ((h x).aemeasurable.nullMeasurable.congr
      (hc.mono fun t ht => (sliceMap_apply ht x).symm)).measurable'
  exact hm.aemeasurable.aestronglyMeasurable

theorem timePrimitive_sliceMap (hv : ∀ t ∈ Icc a b, Continuous (V t))
    (hc : ∀ᵐ t ∂volume.restrict (Icc a b), Continuous (H t))
    (h : ∀ x, TimePrimitive (fun t => V t x) (fun t => H t x) a b)
    {C : ℝ≥0} (hb : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, ‖H t x‖ ≤ C) :
    TimePrimitive (sliceMap V) (sliceMap H) a b := by
  have hi : IntegrableOn (sliceMap H) (Icc a b) := by
    refine Integrable.of_bound (measurable_sliceMap hc (fun x => (h x).integrable.1)) C ?_
    filter_upwards [hc,hb] with t ht hu
    exact ((sliceMap H t).norm_le C.coe_nonneg).mpr fun x => by
      rw [sliceMap_apply ht]
      exact hu x
  refine ⟨hi,fun t ht => ?_⟩
  have hs : Ioc a t ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)
  apply ContinuousMap.ext
  intro x
  rw [sliceMap_apply (hv t ht),ContinuousMap.integral_apply (hi.mono_set hs),(h x).value t ht]
  refine integral_congr_ae ?_
  exact (hc.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))).mono fun _ hh => (sliceMap_apply hh x).symm

theorem timePrimitive_uniform (hv : ∀ t ∈ Icc a b, SmoothSlice (V t))
    (hc : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t))
    (h : ∀ l x, TimePrimitive (fun t => partialsSlice l (V t) x)
      (fun t => partialsSlice l (H t) x) a b)
    (hb : BoundedPartialsOn H a b) (l : List Axis) :
    TimePrimitive (sliceMap fun t => partialsSlice l (V t))
      (sliceMap fun t => partialsSlice l (H t)) a b := by
  obtain ⟨C,hC⟩ := hb l
  exact timePrimitive_sliceMap (fun t ht => (smooth_partialsSlice (hv t ht) l).continuous)
    (hc.mono fun _ ht => (smooth_partialsSlice ht l).continuous) (h l) hC

theorem strong_time_derivative (hv : ∀ t ∈ Icc a b, SmoothSlice (V t))
    (hc : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t))
    (h : ∀ l x, TimePrimitive (fun t => partialsSlice l (V t) x)
      (fun t => partialsSlice l (H t) x) a b)
    (hb : BoundedPartialsOn H a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ l,
      HasDerivAt (sliceMap fun r => partialsSlice l (V r))
        (sliceMap (fun r => partialsSlice l (H r)) t) t := by
  by_cases hab : a ≤ b
  · exact ae_all_iff.mpr fun l => (ae_restrict_iff' measurableSet_Icc).mpr
      ((timePrimitive_uniform hv hc h hb l).derivative hab)
  simp [Icc_eq_empty_of_lt (lt_of_not_ge hab)]

def SimultaneousDerivAt (V H : Velocity) (t : ℝ) : Prop :=
  ∀ l x, HasDerivAt (fun r => partialsSlice l (V r) x) (partialsSlice l (H t) x) t

theorem simultaneous_time_derivative (hv : ∀ t ∈ Icc a b, SmoothSlice (V t))
    (hc : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t))
    (h : ∀ l x, TimePrimitive (fun t => partialsSlice l (V t) x)
      (fun t => partialsSlice l (H t) x) a b)
    (hb : BoundedPartialsOn H a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), SimultaneousDerivAt V H t := by
  have hne : ∀ᵐ t : ℝ, t ≠ a ∧ t ≠ b := Eventually.and (by simp [ae_iff]) (by simp [ae_iff])
  filter_upwards [strong_time_derivative hv hc h hb,hc,ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae hne] with t ht hs hmem hn
  intro l x
  have hd := (ContinuousMap.evalCLM ℝ (M := Vec) x).hasFDerivAt.comp_hasDerivAt t (ht l)
  rw [show (ContinuousMap.evalCLM ℝ (M := Vec) x)
      (sliceMap (fun r => partialsSlice l (H r)) t) = partialsSlice l (H t) x from
      sliceMap_apply (smooth_partialsSlice hs l).continuous x] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (lt_of_le_of_ne hmem.1 hn.1.symm)
    (lt_of_le_of_ne hmem.2 hn.2)] with r hr
  exact (sliceMap_apply (V := fun t => partialsSlice l (V t))
    (smooth_partialsSlice (hv r hr) l).continuous x).symm

theorem SimultaneousDerivAt.value {t : ℝ} (h : SimultaneousDerivAt V H t) (x : Torus) :
    HasDerivAt (fun s => V s x) (H t x) t := h [] x

theorem simultaneous_velocity {L : ℝ}
    (hv : ∀ t ∈ Icc a b, SmoothSlice (V t))
    (hc : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t))
    (h : ∀ l x, TimePrimitive (fun t => partialsSlice l (V t) x)
      (fun t => partialsSlice l (H t) x) a b)
    (hb : BoundedPartialsOn H a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), SimultaneousDerivAt
      (fun r => physicalCurl L (V r)) (fun r => physicalCurl L (H r)) t :=
  simultaneous_time_derivative (fun t ht => smooth_physicalCurl (hv t ht) L)
    (hc.mono fun _ hs => smooth_physicalCurl hs L)
    (fun l x => physicalCurl_primitive_partials L x hv hc (fun j => h j x) l) (hb.curl hc L)

theorem TimeCorrection.simultaneous {L B ρ P Q K : ℝ} {hL : 0 < L} {n : ℕ}
    {v : Velocity} {F G : ℝ → Residual} {V H E : Bands L (wavelength L n) → Velocity}
    (h : TimeCorrection hL n B ρ P Q K a b v F G V H E)
    (hH : ∀ w, BoundedPartialsOn (H w) a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ w,
      SimultaneousDerivAt (fun r => physicalCurl L (V w r)) (fun r => physicalCurl L (H w r)) t :=
  ae_all_iff.mpr fun w => simultaneous_velocity (h.evolution w).smooth (h.evolution w).slope
    (h.evolution w).primitive (hH w)

end CriticalNS.Damped
