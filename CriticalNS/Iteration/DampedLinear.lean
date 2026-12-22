module

public import CriticalNS.Correction.BogovskiiRays
public import CriticalNS.Correction.DampedEvolution
public import CriticalNS.Correction.LayerMisfits
public import CriticalNS.Correction.LocalizedCorrection
public import CriticalNS.Iteration.DampedBudgets
public import CriticalNS.Iteration.GridOrbits
public import CriticalNS.Iteration.InnerAdvection
public import CriticalNS.Iteration.MovingLayers
public import CriticalNS.Vortex.CompactInverse
public import CriticalNS.Vortex.PrimaryWindows
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving Band Primitives, Leray Time Derivatives, and Linearized Step Bounds

Monograph chapter `CriticalNS.Iteration.DampedLinear` consolidating 14 topological layer sections.
-/

public section
noncomputable section

section Shard_DampedLocalJets

/-!
# Moving Localization Preserves Temporal Lipschitz Regularity of All Orders

Spatial derivatives are distributed termwise between the density and the input, followed by a zeroth-order temporal difference estimate.
Only single-step regularity is treated here, so constants may depend on the step.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Bogovskii Chart MeasureTheory Set Filter Metric
open scoped Topology NNReal ContDiff

variable {I : Set ℝ} {a b σ : ℝ} {R R' : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ}
  {V : Velocity}

namespace Bogovskii

private theorem weighted_dirs_time_control {F G : ℝ → Vec → ℝ}
    (hF : ∀ l : List Axis, TimeControl I (fun s => dirs (l.map Hill.axis) (F s)))
    (hG : ∀ l : List Axis, TimeControl I (fun s => dirs (l.map Hill.axis) (G s)))
    (hf : ∀ s ∈ I, ContDiff ℝ ∞ (F s)) (hg : ∀ s ∈ I, ContDiff ℝ ∞ (G s))
    (h₀ : ∀ s ∈ I, tsupport (F s) ⊆ closedBall 0 (1/2))
    (h₁ : ∀ s ∈ I, tsupport (G s) ⊆ closedBall 0 (1/2)) (l : List Axis) :
    TimeControl I (fun s => dirs (l.map Hill.axis) (weighted id (F s) (G s) id)) := by
  induction l using List.reverseRec generalizing F G with
  | nil =>
    exact weighted_time_control (hF []) (hG []) (fun s hs => (hf s hs).continuous)
      (fun s hs => (hg s hs).continuous) h₀ h₁
  | append_singleton l j ih =>
    have hc {U : ℝ → Vec → ℝ}
        (hU : ∀ k : List Axis, TimeControl I (fun s => dirs (k.map Hill.axis) (U s)))
        (k : List Axis) :
        TimeControl I (fun s => dirs (k.map Hill.axis) (dir (Hill.axis j) (U s))) := by
      simpa only [List.map_append,List.map_singleton,dirs_append,dirs_cons,dirs_nil]
        using hU (k++[j])
    have hA := ih (G := fun s => dir (Hill.axis j) (G s)) hF (hc hG) hf
      (fun s hs => contDiff_dir _ (hg s hs)) h₀
      (fun s hs => (tsupport_dir _ _).trans (h₁ s hs))
    have hB := ih (F := fun s => dir (Hill.axis j) (F s)) (hc hF) hG
      (fun s hs => contDiff_dir _ (hf s hs)) hg
      (fun s hs => (tsupport_dir _ _).trans (h₀ s hs)) h₁
    refine (hA.add hB).congr fun s hs x => ?_
    rw [List.map_append,List.map_singleton,dirs_append,dirs_cons,dirs_nil,
      dirs_dir_weighted (hf s hs) (hg s hs) (h₀ s hs) (h₁ s hs) contDiff_id contDiff_id,
      Pi.add_apply]

private theorem curlAdj_dirs_time_control {F : ℝ → Vec → ℝ} {G : ℝ → Vec → Vec}
    (hF : ∀ l : List Axis, TimeControl I (fun s => dirs (l.map Hill.axis) (F s)))
    (hG : ∀ l : List Axis, TimeControl I (fun s => dirs (l.map Hill.axis) (G s)))
    (hf : ∀ s ∈ I, ContDiff ℝ ∞ (F s)) (hg : ∀ s ∈ I, ContDiff ℝ ∞ (G s))
    (h₀ : ∀ s ∈ I, tsupport (F s) ⊆ closedBall 0 (1/2))
    (h₁ : ∀ s ∈ I, tsupport (G s) ⊆ closedBall 0 (1/2)) (l : List Axis) :
    TimeControl I (fun s => dirs (l.map Hill.axis) (curlAdj (F s) (G s))) := by
  have he (i : Axis) := weighted_dirs_time_control (G := fun s x => G s x i) hF
    (fun k => ((hG k).coord i).congr fun s hs x => by rw [dirs_coord (hg s hs)])
    hf (fun s hs => (contDiff_piLp 2).mp (hg s hs) i) h₀
    (fun s hs => (tsupport_coord _ i).trans (h₁ s hs)) l
  refine TimeControl.of_coords fun i => ?_
  refine (((he (i+1)).coord (i+2)).sub ((he (i+2)).coord (i+1))).congr fun s hs x => ?_
  rw [dirs_curlAdj_apply (hf s hs) (hg s hs) (h₀ s hs) (h₁ s hs)]

end Bogovskii

namespace Fourier

private theorem compactVectorLift_derivatives (hσ : σ < 1/2)
    (hv : ∀ l, TimeControl I (fun t => partialsSlice l (V t)))
    (hs : ∀ s ∈ I, SmoothSlice (V s))
    (hm : ∀ s ∈ I, ∀ x, σ < flatDist x 0 → V s x = 0) (l : List Axis) :
    TimeControl I (fun s => dirs (l.map Hill.axis) (compactVectorLift (V s))) := by
  refine (compactVectorLift_control (hv l)).congr fun s h x => ?_
  ext i
  rw [← congrFun (dirs_coord (compactVectorLift_smooth hσ (hs s h) (hm s h)) _ i) x]
  change compactLift (fun y => partialsSlice l (V s) y i) x =
    dirs _ (compactLift (fun y => V s y i)) x
  rw [← coordDerivs_eq_dirs,coordDerivs_compactLift hσ (hs s h i) (component_outside (hm s h) i)]
  simp only [partialsSlice_apply]

private theorem unitCurlAdj_derivatives_control (hR : ∀ s, 0 < R s)
    {K : ℝ≥0} (hr : LipschitzOnWith K R (Icc a b))
    (h₀ : ∀ s ∈ Icc a b, R s/16 ≤ σ) (hσ : σ < 1/2)
    (hv : ∀ l, TimeControl (Icc a b) (fun t => partialsSlice l (V t)))
    (hs : ∀ s ∈ Icc a b, SmoothSlice (V s))
    (hm : ∀ s ∈ Icc a b, ∀ x, σ < flatDist x 0 → V s x = 0) (l : List Axis) :
    TimeControl (Icc a b) (fun s => partialsSlice l (unitCurlAdj (hR s) (V s))) := by
  have hc s h := compactVectorLift_smooth hσ (hs s h) (hm s h)
  have he := curlAdj_dirs_time_control
    (fun k => density_derivatives_control hR hr h₀ (k.map Hill.axis))
    (compactVectorLift_derivatives hσ hv hs hm) (fun s _ => density_smooth (hR s)) hc
    (fun s h => (density_tsupport (hR s)).subset.trans
      (closedBall_subset_closedBall ((h₀ s h).trans hσ.le)))
    (fun s h => (compactVectorLift_support (hm s h)).trans (closedBall_subset_closedBall hσ.le)) l
  refine (he.comp rep).congr fun s h x => ?_
  have hu := curlAdj_lift_support (hR s) (h₀ s h) (hm s h)
  have hg := contDiff_curlAdj (density_smooth (hR s)) (hc s h)
    (density_tsupport (hR s)).subset (compactVectorLift_support (hm s h))
  rw [unitCurlAdj_eq_period (hR s) (h₀ s h) hσ (hm s h),partialsSlice_period hσ hu hg,
    period_eq_rep hσ ((support_coordDerivs _ _).trans hu),coordDerivs_eq_dirs]

private theorem partials_time_control (hχ : ∀ l, TimeControl I (fun s => partials l (χ s)))
    (j : Axis) (k : List Axis) :
    TimeControl I (fun s => partials k (partialX j (χ s))) := by
  simpa only [partials_append,partials_cons,partials_nil] using hχ (k++[j])

private theorem smooth_mul_pair {f g : Torus → ℝ} (hf : SmoothScalar f) (hg : SmoothScalar g) :
    SmoothScalar (fun x => f x * g x) := ContDiff.mul hf hg

private theorem mul_partials_control (hχ : ∀ l, TimeControl I (fun s => partials l (χ s)))
    (hψ : ∀ l, TimeControl I (fun s => partials l (ψ s)))
    (hf : ∀ s ∈ I, SmoothScalar (χ s)) (hg : ∀ s ∈ I, SmoothScalar (ψ s))
    (l : List Axis) : TimeControl I (fun s => partials l (fun x => χ s x * ψ s x)) := by
  induction l using List.reverseRec generalizing χ ψ with
  | nil => exact (hχ []).mul (hψ [])
  | append_singleton l j ih =>
    have hA := ih (χ := fun s => partialX j (χ s)) (partials_time_control hχ j) hψ
      (fun s hs => (hf s hs).partialX j) hg
    have hB := ih (ψ := fun s => partialX j (ψ s)) hχ (partials_time_control hψ j)
      hf (fun s hs => (hg s hs).partialX j)
    refine (hA.add hB).congr fun s hs x => ?_
    have he : partialX j (fun y => χ s y * ψ s y) =
        (fun y => partialX j (χ s) y * ψ s y) + (fun y => χ s y * partialX j (ψ s) y) :=
      funext (partialX_mul (hf s hs) (hg s hs) j)
    rw [partials_append,partials_cons,partials_nil,he,
      partials_add (smooth_mul_pair ((hf s hs).partialX j) (hg s hs))
        (smooth_mul_pair (hf s hs) ((hg s hs).partialX j)),Pi.add_apply]

private theorem component_partials_control
    (hv : ∀ l, TimeControl I (fun t => partialsSlice l (V t))) (i : Axis) (l : List Axis) :
    TimeControl I (fun t => partials l (fun x => V t x i)) :=
  ((hv l).coord i).congr fun _ _ x => partialsSlice_apply _ _ x i

private theorem smul_partials_control (hχ : ∀ l, TimeControl I (fun s => partials l (χ s)))
    (hv : ∀ l, TimeControl I (fun t => partialsSlice l (V t)))
    (hf : ∀ s ∈ I, SmoothScalar (χ s)) (hg : ∀ s ∈ I, SmoothSlice (V s))
    (l : List Axis) : TimeControl I (fun s => partialsSlice l (fun x => χ s x • V s x)) := by
  refine TimeControl.of_coords fun i => ?_
  refine (mul_partials_control hχ (component_partials_control hv i) hf
    (fun s h => hg s h i) l).congr fun s _ x => ?_
  simp only [partialsSlice_apply,PiLp.smul_apply,smul_eq_mul]

private theorem cutoffCross_derivatives_control
    (hχ : ∀ l, TimeControl I (fun s => partials l (χ s)))
    (hv : ∀ l, TimeControl I (fun t => partialsSlice l (V t)))
    (hf : ∀ s ∈ I, SmoothScalar (χ s)) (hg : ∀ s ∈ I, SmoothSlice (V s))
    (l : List Axis) : TimeControl I (fun s => partialsSlice l (cutoffCross (χ s) (V s))) := by
  have he (i j : Axis) := mul_partials_control (component_partials_control hv i)
    (partials_time_control hχ j) (fun s h => hg s h i) (fun s h => (hf s h).partialX j) l
  refine TimeControl.of_coords fun i => ?_
  refine ((he (i+1) (i+2)).sub (he (i+2) (i+1))).congr fun s hs x => ?_
  simp only [partialsSlice_apply,cutoffCross_apply]
  exact (congrFun (partials_sub (smooth_mul_pair (hg s hs (i+1)) ((hf s hs).partialX (i+2)))
    (smooth_mul_pair (hg s hs (i+2)) ((hf s hs).partialX (i+1))) l) x).symm

namespace MovingCut

private theorem derivatives_control (h : MovingCut a b σ R R' χ ψ)
    (hl : TimeLipschitzOn V a b) (hs : ∀ s ∈ Icc a b, SmoothSlice (V s)) (l : List Axis) :
    TimeControl (Icc a b) (fun s => partialsSlice l (h.localInput V s)) := by
  obtain ⟨_,hr⟩ := h.lip
  have hV := hl.control hs
  have hA := smul_partials_control h.control hV h.smooth hs l
  have hf s h' := cutoffCross_smooth (h.smooth s h') (hs s h')
  have hm s h' := cutoffCross_outside (h.support s h') (V s)
  have hB := unitCurlAdj_derivatives_control h.pos hr h.radius h.small
    (cutoffCross_derivatives_control h.control hV h.smooth hs) hf hm l
  refine (hA.add hB).congr fun s h' x => ?_
  have hg : SmoothSlice (fun y => χ s y • V s y) :=
    fun i => ContDiff.mul (h.smooth s h') (hs s h' i)
  exact (congrFun (partialsSlice_add hg
    (unitCurlAdj_smooth (h.pos s) (h.radius s h') h.small (hf s h') (hm s h')) l) x).symm

theorem lipschitz (h : MovingCut a b σ R R' χ ψ)
    (hl : TimeLipschitzOn V a b) (hs : ∀ s ∈ Icc a b, SmoothSlice (V s)) :
    TimeLipschitzOn (h.localInput V) a b := by
  choose C _ hC using h.derivatives_control hl hs
  intro k
  refine ⟨(words k).sup C,fun l hh x => ?_⟩
  exact (hC l x).weaken (Finset.le_sup (f := C) (mem_words.mpr hh))

end MovingCut
end Fourier
end CriticalNS

end Shard_DampedLocalJets

section Shard_DampedLocalPrimitive

/-!
# Primitives After Moving Cutoff

Pointwise Lipschitz functions of time are recovered from their left-endpoint values and derivatives. For derivatives in the space of continuous functions,
difference quotients converge uniformly across all spatial points on the same full-measure set of times.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier MeasureTheory Set Filter
open scoped Topology NNReal

variable {a b σ : ℝ} {R R' : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ} {V H : Velocity}

namespace Damped

private theorem TimePrimitive.of_lipschitz_real {P G : ℝ → ℝ} {C : ℝ≥0} (hab : a ≤ b)
    (h₀ : P a = 0) (hP : LipschitzOnWith C P (Icc a b))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt P (G t) t) :
    TimePrimitive P G a b := by
  have hf (t) (ht : t ∈ Icc a b) : AbsolutelyContinuousOnInterval P a t :=
    LipschitzOnWith.absolutelyContinuousOnInterval
      (hP.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2))
  refine (show TimePrimitive P (deriv P) a b from ⟨?_,?_⟩).congr (fun _ _ => rfl)
    (hd.mono fun _ h => h.deriv)
  · rw [IntegrableOn,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (hf b ⟨hab,le_rfl⟩).intervalIntegrable_deriv
  intro t ht
  rw [← intervalIntegral.integral_of_le ht.1,(hf t ht).integral_deriv_eq_sub,h₀,sub_zero]

private theorem TimePrimitive.of_lipschitz_vec {P G : ℝ → Vec} {C : ℝ≥0} (hab : a ≤ b)
    (h₀ : P a = 0) (hP : LipschitzOnWith C P (Icc a b))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt P (G t) t) :
    TimePrimitive P G a b := by
  apply TimePrimitive.of_components
  intro i
  refine of_lipschitz_real (C := C) hab (by simp [h₀]) ?_ ?_
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro s hs t ht
    rw [dist_eq_norm_sub]
    exact (PiLp.norm_apply_le (P s - P t) i).trans
      ((dist_eq_norm_sub _ _).symm.trans_le (hP.dist_le_mul s hs t ht))
  filter_upwards [hd] with t ht
  exact (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t ht

theorem TimeControl.primitive (hv : TimeControl (Icc a b) V) (hab : a ≤ b)
    (h₀ : V a = 0)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => V s x) (H t x) t)
    (x : Torus) : TimePrimitive (fun t => V t x) (fun t => H t x) a b := by
  obtain ⟨_,_,hl⟩ := hv
  exact TimePrimitive.of_lipschitz_vec hab (by simp [h₀]) (hl x) (hd.mono fun _ h => h x)

private theorem TimeControl.strong_primitive (hv : TimeControl (Icc a b) V) (hab : a ≤ b)
    (h₀ : V a = 0) (hs : ∀ t ∈ Icc a b, Continuous (V t))
    (hh : ∀ᵐ t ∂volume.restrict (Icc a b), Continuous (H t))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => V s x) (H t x) t) :
    TimePrimitive (sliceMap V) (sliceMap H) a b := by
  have hp := hv.primitive hab h₀ hd
  obtain ⟨C,_,hl⟩ := hv
  refine timePrimitive_sliceMap hs hh hp (C := C) ?_
  filter_upwards [MovingCut.interior_ae a b,hd] with t ht hd'
  intro x
  rw [← (hd' x).deriv]
  exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) (hl x)

theorem TimeControl.strong_derivative (hv : TimeControl (Icc a b) V) (hab : a ≤ b)
    (hs : ∀ t ∈ Icc a b, Continuous (V t))
    (hh : ∀ᵐ t ∂volume.restrict (Icc a b), Continuous (H t))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => V s x) (H t x) t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt (sliceMap V) (sliceMap H t) t := by
  have hc := hs a ⟨le_rfl,hab⟩
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hq := hv.sub (TimeControl.const fun x => hM x (mem_univ _))
  have hp := hq.strong_primitive (H := H) hab (by ext x; simp)
    (fun t ht => (hs t ht).sub hc) hh (hd.mono fun _ h x => (h x).sub_const _)
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mpr (hp.derivative hab),
    MovingCut.interior_ae a b] with t ht hm
  refine (ht.add_const (sliceMap V a)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hm.1 hm.2] with s hs'
  apply ContinuousMap.ext
  intro x
  rw [ContinuousMap.add_apply,sliceMap_apply (hs s hs'),sliceMap_apply hc,
    sliceMap_apply ((hs s hs').sub hc),sub_add_cancel]

end Damped

namespace Fourier.MovingCut

theorem initial (h : MovingCut a b σ R R' χ ψ) (h₀ : V a = 0) :
    h.localInput V a = 0 := by
  rw [localInput,h₀,unitLocal_zero]

theorem primitive (h : MovingCut a b σ R R' χ ψ) (hab : a ≤ b) (h₀ : V a = 0)
    (hv : TimeControl (Icc a b) V) (hs : ∀ s ∈ Icc a b, SmoothSlice (V s))
    (hh : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => V s x) (H t x) t)
    (x : Torus) : TimePrimitive (fun t => h.localInput V t x) (fun t => h.slope V H t x) a b :=
  (h.input_control hv hs).primitive hab (h.initial h₀) (h.hasDeriv hv hs hh hd) x

private theorem strong_primitive (h : MovingCut a b σ R R' χ ψ) (hab : a ≤ b) (h₀ : V a = 0)
    (hv : TimeControl (Icc a b) V) (hs : ∀ s ∈ Icc a b, SmoothSlice (V s))
    (hh : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => V s x) (H t x) t) :
    TimePrimitive (sliceMap (h.localInput V)) (sliceMap (h.slope V H)) a b :=
  (h.input_control hv hs).strong_primitive hab (h.initial h₀)
    (fun t ht => (h.smooth_input ht (hs t ht)).continuous)
    ((h.smooth_slope hs hh).mono fun _ h => h.continuous) (h.hasDeriv hv hs hh hd)

end Fourier.MovingCut
end CriticalNS

end Shard_DampedLocalPrimitive

section Shard_DampedLerayTime

/-!
# Leray Projection Preserves Locally Uniform Limits of Time Difference Quotients

Send the uniform norm U of the error to zero while requiring only a uniform bound W on the curl. Fixing an arbitrary
small cutoff radius r, the low-frequency part converges at rate U, and the high-frequency bound 2 r C W vanishes as r → 0.
This argument uses only local hypotheses at the time of the difference quotient, without temporal continuity of the slope.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier MeasureTheory Set Filter
open scoped Topology NNReal

variable {a b t D W : ℝ} {V H : Velocity} {u : Slice}

namespace Fourier

private theorem leray_uniform_limit {α : Type*} {l : Filter α} {v : α → Slice} {U : α → ℝ}
    (hD : 0 < D) (hs : ∀ᶠ i in l, SmoothSlice (v i)) (ht : Tendsto U l (𝓝 0))
    (hu : ∀ᶠ i in l, ∀ x, ‖v i x‖ ≤ U i)
    (hw : ∀ᶠ i in l, ∀ x, ‖physicalCurl D (v i) x‖ ≤ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x, ‖leray (v i) x‖ < ε := by
  have h₀ : Tendsto (fun r : ℝ => 2*r*(curlBandCost*W)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (a := 0) (s := Ioi (0:ℝ)) tendsto_id).const_mul (2:ℝ)).mul_const (curlBandCost*W)
  obtain ⟨r,hr,hrD,hW⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds hD).filter_mono nhdsWithin_le_nhds).and
      (h₀.eventually (eventually_lt_nhds hε)))).exists
  have hg : Tendsto (fun i => lerayLog D r (U i) W) l (𝓝 (2*r*(curlBandCost*W))) := by
    simpa only [lerayLog,mul_zero,zero_add] using
      (((ht.const_mul lerayBandCost).const_mul (1+Real.log (D/r)/Real.log 2)).add_const
        (2*r*(curlBandCost*W)))
  filter_upwards [hs,hu,hw,hg.eventually (eventually_lt_nhds hW)] with i h₁ h₂ h₃ h₄
  exact fun x => (leray_point_log hr hrD.le h₁ h₂ h₃ x).trans_lt h₄

private theorem leray_slope_error {s : ℝ} (hs : SmoothSlice (V s))
    (ht : SmoothSlice (V t)) (hu : SmoothSlice u) :
    leray (slope V t s - u) = slope (fun r => leray (V r)) t s - leray u := by
  rw [slope_def_module,slope_def_module,leray_sub ((hs.sub ht).smul _) hu,
    leray_smul (hs.sub ht),leray_sub hs ht]

private theorem smooth_slope {s : ℝ} (hs : SmoothSlice (V s))
    (ht : SmoothSlice (V t)) : SmoothSlice (slope V t s) := by
  rw [slope_def_module]
  exact (hs.sub ht).smul _

private theorem leray_derivAt (hD : 0 < D) (hs : ∀ᶠ s in 𝓝 t, SmoothSlice (V s))
    (hu : SmoothSlice (H t))
    (hd : HasDerivAt (sliceMap V) (sliceMap H t) t)
    (hw : ∀ᶠ s in 𝓝[≠] t, ∀ x, ‖physicalCurl D (slope V t s) x‖ ≤ W) :
    HasDerivAt (sliceMap fun s => leray (V s))
      (sliceMap (fun s => leray (H s)) t) t := by
  let U (s : ℝ) := ‖slope (sliceMap V) t s - sliceMap H t‖
  have hU : Tendsto U (𝓝[≠] t) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hd.tendsto_slope
  have ht := hs.self_of_nhds
  have hs' := hs.filter_mono (nhdsWithin_le_nhds (s := {t}ᶜ))
  have hu' : ∀ᶠ s in 𝓝[≠] t, ∀ x, ‖(slope V t s - H t) x‖ ≤ U s := by
    filter_upwards [hs'] with s hh
    intro x
    have he := ContinuousMap.norm_coe_le_norm (slope (sliceMap V) t s - sliceMap H t) x
    rw [ContinuousMap.sub_apply,slope_def_module,ContinuousMap.smul_apply,
      ContinuousMap.sub_apply,sliceMap_apply hh.continuous,sliceMap_apply ht.continuous,
      sliceMap_apply hu.continuous] at he
    rw [slope_def_module,Pi.sub_apply,Pi.smul_apply,Pi.sub_apply]
    exact he
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (smooth_physicalCurl hu D).continuous.continuousOn
  have hw' : ∀ᶠ s in 𝓝[≠] t, ∀ x, ‖physicalCurl D (slope V t s - H t) x‖ ≤ W + M := by
    filter_upwards [hs',hw] with s hh hw'
    intro x
    rw [physicalCurl_sub (smooth_slope hh ht) hu,Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add (hw' x) (hM x (mem_univ _)))
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := leray_uniform_limit hD (hs'.mono fun _ h => (smooth_slope h ht).sub hu) hU
    hu' hw' (half_pos hε)
  filter_upwards [hs',he] with s hh h
  rw [dist_eq_norm_sub]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr ?_) (half_lt_self hε)
  intro x
  rw [ContinuousMap.sub_apply,slope_def_module,ContinuousMap.smul_apply,
    ContinuousMap.sub_apply,sliceMap_apply (smooth_leray hh).continuous,
    sliceMap_apply (smooth_leray ht).continuous,sliceMap_apply (smooth_leray hu).continuous]
  have hx := h x
  rw [leray_slope_error hh ht hu,slope_def_module,Pi.sub_apply,Pi.smul_apply,Pi.sub_apply] at hx
  exact hx.le

end Fourier

namespace Damped

private theorem TimeLipschitzOn.curl_increment (hl : TimeLipschitzOn V a b)
    (hs : ∀ t ∈ Icc a b, SmoothSlice (V t)) :
    ∃ C : ℝ≥0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x,
      ‖physicalCurl 1 (V s - V t) x‖ ≤ C * dist s t := by
  obtain ⟨C,hC⟩ := hl 1
  refine ⟨3*C,fun s hs' t ht' x => ?_⟩
  rw [physicalCurl,inv_one,one_smul]
  refine (norm_curlX_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Axis, (C:ℝ) * dist s t := by
      refine Finset.sum_le_sum fun i _ => ?_
      change ‖partialsSlice [i] (V s - V t) x‖ ≤ _
      rw [partialsSlice_sub (hs s hs') (hs t ht'),Pi.sub_apply,← dist_eq_norm_sub]
      exact (hC [i] le_rfl x).dist_le_mul s hs' t ht'
    _ = _ := by simp [Axis,mul_assoc]

private theorem TimeLipschitzOn.curl_slope (hl : TimeLipschitzOn V a b)
    (hs : ∀ t ∈ Icc a b, SmoothSlice (V t)) {t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ C : ℝ≥0, ∀ᶠ s in 𝓝[≠] t, ∀ x, ‖physicalCurl 1 (slope V t s) x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hl.curl_increment hs
  refine ⟨C,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
    eventually_mem_nhdsWithin] with s hs' hne
  intro x
  have ht' := Ioo_subset_Icc_self ht
  have hs₀ : ‖s-t‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [slope_def_module,physicalCurl_smul ((hs s hs').sub (hs t ht')),Pi.smul_apply,
    norm_smul,norm_inv]
  refine (mul_le_mul_of_nonneg_left (hC s hs' t ht' x) (by positivity)).trans_eq ?_
  rw [dist_eq_norm_sub,mul_left_comm,inv_mul_cancel₀ hs₀,mul_one]

private theorem TimeLipschitzOn.partials (hl : TimeLipschitzOn V a b) (j : List Axis) :
    TimeLipschitzOn (fun t => partialsSlice j (V t)) a b := by
  intro k
  obtain ⟨C,hC⟩ := hl (k+j.length)
  refine ⟨C,fun l hl' x => ?_⟩
  simpa only [partialsSlice_append] using hC (l++j)
    (by rw [List.length_append]; exact Nat.add_le_add_right hl' _) x

private theorem TimeLipschitzOn.leray_lipschitz (hl : TimeLipschitzOn V a b)
    (hs : ∀ t ∈ Icc a b, SmoothSlice (V t)) :
    ∃ C : ℝ≥0, ∀ x, LipschitzOnWith C (fun s => leray (V s) x) (Icc a b) := by
  obtain ⟨C,hC⟩ := hl.curl_increment hs
  have hb := curlBandCost_nonneg
  refine ⟨(1/2 * (curlBandCost * C)).toNNReal,fun x => ?_⟩
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun s hs' t ht' => ?_
  have hst := (hs s hs').sub (hs t ht')
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hst.continuous.continuousOn
  rw [dist_eq_norm_sub,← Pi.sub_apply,← leray_sub (hs s hs') (hs t ht')]
  refine (leray_point one_pos hst (fun y => hM y (mem_univ _)) (hC s hs' t ht') x).trans ?_
  refine (lerayPrice_le_curl one_pos
    ((norm_nonneg _).trans (hM 0 (mem_univ _))) (by positivity)).trans_eq ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  ring

theorem TimeLipschitzOn.leray (hl : TimeLipschitzOn V a b)
    (hs : ∀ t ∈ Icc a b, SmoothSlice (V t)) :
    TimeLipschitzOn (fun t => Fourier.leray (V t)) a b := by
  choose C hC using fun l => (hl.partials l).leray_lipschitz
    (fun t ht => smooth_partialsSlice (hs t ht) l)
  intro k
  refine ⟨(words k).sup C,fun l hh x => ?_⟩
  have he := (hC l x).weaken (Finset.le_sup (f := C) (mem_words.mpr hh))
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun s hs' t ht' => ?_
  rw [partialsSlice_leray (hs s hs'),partialsSlice_leray (hs t ht')]
  exact he.dist_le_mul s hs' t ht'

private theorem TimeLipschitzOn.leray_strong_derivative (hl : TimeLipschitzOn V a b) (hab : a ≤ b)
    (hs : ∀ t ∈ Icc a b, SmoothSlice (V t))
    (hh : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => V s x) (H t x) t) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (sliceMap fun s => Fourier.leray (V s))
        (sliceMap (fun s => Fourier.leray (H s)) t) t := by
  have hV : TimeControl (Icc a b) V := hl.control hs []
  have h := hV.strong_derivative hab (fun t ht => (hs t ht).continuous)
    (hh.mono fun _ ht => ht.continuous) hd
  filter_upwards [h,hh,MovingCut.interior_ae a b] with t hd' hh' ht
  obtain ⟨B,hB⟩ := hl.curl_slope hs ht
  exact leray_derivAt one_pos
    ((show ∀ᶠ s in 𝓝 t, s ∈ Icc a b from Icc_mem_nhds ht.1 ht.2).mono hs)
    hh' hd' hB

private theorem pointwise_of_strong_derivative (hs : ∀ t ∈ Icc a b, Continuous (V t))
    (hh : ∀ᵐ t ∂volume.restrict (Icc a b), Continuous (H t))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt (sliceMap V) (sliceMap H t) t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => V s x) (H t x) t := by
  filter_upwards [hd,hh,MovingCut.interior_ae a b] with t hd' hh' ht
  intro x
  have he := (ContinuousMap.evalCLM ℝ (M := Vec) x).hasFDerivAt.comp_hasDerivAt t hd'
  rw [show (ContinuousMap.evalCLM ℝ (M := Vec) x) (sliceMap H t) = H t x from
    sliceMap_apply hh' x] at he
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s h
  exact (sliceMap_apply (hs s h) x).symm

private theorem TimeLipschitzOn.leray_derivative (hl : TimeLipschitzOn V a b) (hab : a ≤ b)
    (hs : ∀ t ∈ Icc a b, SmoothSlice (V t))
    (hh : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => V s x) (H t x) t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x,
      HasDerivAt (fun s => Fourier.leray (V s) x) (Fourier.leray (H t) x) t :=
  pointwise_of_strong_derivative (fun t ht => (smooth_leray (hs t ht)).continuous)
    (hh.mono fun _ h => (smooth_leray h).continuous) (hl.leray_strong_derivative hab hs hh hd)

private theorem TimeLipschitzOn.leray_primitive (hl : TimeLipschitzOn V a b) (hab : a ≤ b)
    (h₀ : V a = 0) (hs : ∀ t ∈ Icc a b, SmoothSlice (V t))
    (hh : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => V s x) (H t x) t)
    (x : Torus) :
    TimePrimitive (fun t => Fourier.leray (V t) x) (fun t => Fourier.leray (H t) x) a b := by
  have hc : TimeControl (Icc a b) (fun t => Fourier.leray (V t)) :=
    (hl.leray hs).control (fun t ht => smooth_leray (hs t ht)) []
  refine hc.primitive hab ?_ (hl.leray_derivative hab hs hh hd) x
  rw [h₀]
  exact leray_const 0

end Damped
end CriticalNS

end Shard_DampedLerayTime

section Shard_DampedMovingBand

/-!
# Moving Localization of the Time Correction

Take time derivatives across all spatial points on a single full-measure set. Exact primitives on the closed interval are preserved
both before and after projection, without introducing additional temporal atoms either bandwise or in the total sum.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier MeasureTheory Set Filter
open scoped Topology NNReal

variable {a b σ : ℝ} {R R' : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ} {V H : Velocity}

namespace Fourier.MovingCut

@[expose] def projected (m : MovingCut a b σ R R' χ ψ) (V : Velocity) (t : ℝ) : Slice :=
  leray (m.localInput V t)

@[expose] def projectedSlope (m : MovingCut a b σ R R' χ ψ) (V H : Velocity) (t : ℝ) : Slice :=
  leray (m.slope V H t)

private theorem projected_initial (m : MovingCut a b σ R R' χ ψ) (h₀ : V a = 0) :
    m.projected V a = 0 := by
  rw [projected,m.initial h₀]
  exact leray_const 0

private theorem localInput_sum {ι : Type*} [Fintype ι] {Z : ι → Velocity}
    (m : MovingCut a b σ R R' χ ψ) {t : ℝ} (ht : t ∈ Icc a b)
    (hs : ∀ i, SmoothSlice (Z i t)) :
    m.localInput (fun s => ∑ i, Z i s) t = ∑ i, m.localInput (Z i) t :=
  unitLocal_sum (m.pos t) (m.radius t ht) m.small (m.smooth t ht) (m.support t ht)
    Finset.univ (V := fun i => Z i t) (fun i _ => hs i)

theorem projected_sum {ι : Type*} [Fintype ι] {Z : ι → Velocity}
    (m : MovingCut a b σ R R' χ ψ) {t : ℝ} (ht : t ∈ Icc a b)
    (hs : ∀ i, SmoothSlice (Z i t)) :
    m.projected (fun s => ∑ i, Z i s) t = ∑ i, m.projected (Z i) t := by
  rw [projected,m.localInput_sum ht hs]
  exact leray_sum _ fun i _ => m.smooth_input ht (hs i)

end Fourier.MovingCut

namespace Damped

structure TimeTrace (V H : Velocity) (a b : ℝ) : Prop where
  smooth : ∀ t ∈ Icc a b, SmoothSlice (V t)
  slope : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t)
  lip : TimeLipschitzOn V a b
  derivative : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x,
    HasDerivAt (fun s => V s x) (H t x) t

namespace TimeTrace

theorem control (h : TimeTrace V H a b) : TimeControl (Icc a b) V :=
  h.lip.control h.smooth []

theorem strong_derivative (h : TimeTrace V H a b) (hab : a ≤ b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt (sliceMap V) (sliceMap H t) t :=
  h.control.strong_derivative hab (fun t ht => (h.smooth t ht).continuous)
    (h.slope.mono fun _ ht => ht.continuous) h.derivative

theorem primitive (h : TimeTrace V H a b) (hab : a ≤ b) (h₀ : V a = 0) (x : Torus) :
    TimePrimitive (fun t => V t x) (fun t => H t x) a b :=
  h.control.primitive hab h₀ h.derivative x

private theorem strong_primitive (h : TimeTrace V H a b) (hab : a ≤ b) (h₀ : V a = 0) :
    TimePrimitive (sliceMap V) (sliceMap H) a b :=
  h.control.strong_primitive hab h₀ (fun t ht => (h.smooth t ht).continuous)
    (h.slope.mono fun _ ht => ht.continuous) h.derivative

theorem leray (h : TimeTrace V H a b) (hab : a ≤ b) :
    TimeTrace (fun t => Fourier.leray (V t)) (fun t => Fourier.leray (H t)) a b :=
  ⟨fun t ht => smooth_leray (h.smooth t ht),h.slope.mono fun _ ht => smooth_leray ht,
    h.lip.leray h.smooth,h.lip.leray_derivative hab h.smooth h.slope h.derivative⟩

theorem localize (h : TimeTrace V H a b) (m : MovingCut a b σ R R' χ ψ) :
    TimeTrace (m.localInput V) (m.slope V H) a b :=
  ⟨fun t ht => m.smooth_input ht (h.smooth t ht),m.smooth_slope h.smooth h.slope,
    m.lipschitz h.lip h.smooth,m.hasDeriv h.control h.smooth h.slope h.derivative⟩

theorem projected (h : TimeTrace V H a b) (hab : a ≤ b) (m : MovingCut a b σ R R' χ ψ) :
    TimeTrace (m.projected V) (m.projectedSlope V H) a b :=
  (h.localize m).leray hab

theorem moving (h : TimeTrace V H a b) (hab : a ≤ b) (h₀ : V a = 0)
    (m : MovingCut a b σ R R' χ ψ) :
    TimeTrace (m.localInput V) (m.slope V H) a b ∧
    TimeTrace (m.projected V) (m.projectedSlope V H) a b ∧
    (∀ x, TimePrimitive (fun t => m.localInput V t x) (fun t => m.slope V H t x) a b) ∧
    (∀ x, TimePrimitive (fun t => m.projected V t x)
      (fun t => m.projectedSlope V H t x) a b) :=
  ⟨h.localize m,h.projected hab m,(h.localize m).primitive hab (m.initial h₀),
    (h.projected hab m).primitive hab (m.projected_initial h₀)⟩

private theorem unique_slope_sum {ι : Type*} [Fintype ι] {Z X : ι → Velocity}
    (h : TimeTrace V H a b) (hZ : ∀ i, TimeTrace (Z i) (X i) a b)
    (he : ∀ t ∈ Icc a b, V t = ∑ i, Z i t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), H t = ∑ i, X i t := by
  filter_upwards [h.derivative,ae_all_iff.mpr (fun i => (hZ i).derivative),
    MovingCut.interior_ae a b] with t hV hW ht
  funext x
  rw [Finset.sum_apply]
  refine (hV x).unique ?_
  have h' := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i s => Z i s x) (A' := fun i => X i t x) (fun i _ => hW i x)
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  rw [he s hs,Finset.sum_apply]

end TimeTrace

variable {L B ρ P Q K : ℝ} {hL : 0 < L} {n : ℕ} {v : Velocity}
  {F G : ℝ → Residual} {U X E : Bands L (wavelength L n) → Velocity}

namespace TimeCorrection

theorem trace_band (h : TimeCorrection hL n B ρ P Q K a b v F G U X E)
    (hX : ∀ w, BoundedPartialsOn (X w) a b) (w : Bands L (wavelength L n)) :
    TimeTrace (fun s => physicalCurl L (U w s)) (fun s => physicalCurl L (X w s)) a b :=
  ⟨fun t ht => smooth_physicalCurl ((h.evolution w).smooth t ht) L,
    (h.evolution w).slope.mono fun _ ht => smooth_physicalCurl ht L,
    ((h.regularity hX).1 w).2,(h.simultaneous hX).mono fun _ ht => (ht w).value⟩

theorem trace_total (h : TimeCorrection hL n B ρ P Q K a b v F G U X E)
    (hX : ∀ w, BoundedPartialsOn (X w) a b) :
    TimeTrace (totalVelocity L U) (totalVelocity L X) a b := by
  obtain ⟨_,hB,hT,hV⟩ := h.regularity hX
  have hS : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (totalVelocity L X t) :=
    (ae_all_iff.mpr (fun w => (h.evolution w).slope)).mono fun _ ht => smooth_totalVelocity L ht
  exact ⟨hV.smooth,hS,hT,(simultaneous_time_derivative hV.smooth hS h.primitive hB).mono
    fun _ ht => ht.value⟩

private theorem moving_band (h : TimeCorrection hL n B ρ P Q K a b v F G U X E)
    (hX : ∀ w, BoundedPartialsOn (X w) a b) (hab : a ≤ b)
    (m : MovingCut a b σ R R' χ ψ) (w : Bands L (wavelength L n)) :
    let z := fun s => physicalCurl L (U w s)
    let Y := fun s => physicalCurl L (X w s)
    TimeTrace (m.localInput z) (m.slope z Y) a b ∧
    TimeTrace (m.projected z) (m.projectedSlope z Y) a b ∧
    (∀ x, TimePrimitive (fun t => m.localInput z t x) (fun t => m.slope z Y t x) a b) ∧
    (∀ x, TimePrimitive (fun t => m.projected z t x)
      (fun t => m.projectedSlope z Y t x) a b) := by
  refine (h.trace_band hX w).moving hab ?_ m
  funext x
  exact (physicalCurl_primitive L x
    (P := U w) (H := X w) (fun i => (h.evolution w).primitive [i] x)).start hab

private theorem moving_total (h : TimeCorrection hL n B ρ P Q K a b v F G U X E)
    (hX : ∀ w, BoundedPartialsOn (X w) a b) (hab : a ≤ b)
    (m : MovingCut a b σ R R' χ ψ) :
    let z := totalVelocity L U
    let Y := totalVelocity L X
    TimeTrace (m.localInput z) (m.slope z Y) a b ∧
    TimeTrace (m.projected z) (m.projectedSlope z Y) a b ∧
    (∀ x, TimePrimitive (fun t => m.localInput z t x) (fun t => m.slope z Y t x) a b) ∧
    (∀ x, TimePrimitive (fun t => m.projected z t x)
      (fun t => m.projectedSlope z Y t x) a b) :=
  (h.trace_total hX).moving hab (h.start hab).2 m

theorem moving_sum (h : TimeCorrection hL n B ρ P Q K a b v F G U X E)
    (hX : ∀ w, BoundedPartialsOn (X w) a b) (hab : a ≤ b)
    (m : MovingCut a b σ R R' χ ψ) :
    let z := fun w s => physicalCurl L (U w s)
    let Y := fun w s => physicalCurl L (X w s)
    let Z := totalVelocity L U
    let T := totalVelocity L X
    (∀ t ∈ Icc a b, m.localInput Z t = ∑ w, m.localInput (z w) t) ∧
    (∀ t ∈ Icc a b, m.projected Z t = ∑ w, m.projected (z w) t) ∧
    ∀ᵐ t ∂volume.restrict (Icc a b),
      m.slope Z T t = ∑ w, m.slope (z w) (Y w) t ∧
      m.motion Z t = ∑ w, m.motion (z w) t ∧
      m.projectedSlope Z T t = ∑ w, m.projectedSlope (z w) (Y w) t := by
  intro z Y Z T
  have hs (t) (ht : t ∈ Icc a b) (w) := (h.trace_band hX w).smooth t ht
  have ha (t) (ht : t ∈ Icc a b) := m.localInput_sum (Z := z) ht (hs t ht)
  have hb (t) (ht : t ∈ Icc a b) := m.projected_sum (Z := z) ht (hs t ht)
  have hA := ((h.trace_total hX).localize m).unique_slope_sum
    (fun w => (h.trace_band hX w).localize m) ha
  have hB := ((h.trace_total hX).projected hab m).unique_slope_sum
    (fun w => (h.trace_band hX w).projected hab m) hb
  refine ⟨ha,hb,?_⟩
  filter_upwards [hA,hB,ae_restrict_mem measurableSet_Icc,
    ae_all_iff.mpr (fun w => (h.trace_band hX w).slope)] with t he hp ht hh
  refine ⟨he,?_,hp⟩
  change m.localInput T t + m.motion Z t = ∑ w, (m.localInput (Y w) t + m.motion (z w) t) at he
  rw [Finset.sum_add_distrib,← m.localInput_sum (Z := Y) ht hh] at he
  exact add_left_cancel he

end TimeCorrection
end Damped
end CriticalNS

end Shard_DampedMovingBand

section Shard_DampedTimeDual

/-!
# Testing Local Errors Against Pressure Projections

Pre-projection support yields a stress bound proportional to radius times mass. Only equivariance of the tested total field is required.
Even if individual directional commutators fail to be equivariant, spatial integration by parts still applies to the same averaged test.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Pulse Rotations MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal Topology

variable {a b σ D : ℝ} {R R' : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ}
  {V H : Velocity} {u : Slice}

namespace Damped

private theorem equivariant_of_derivative {t : ℝ}
    (he : ∀ᶠ s in 𝓝 t, Equivariant (V s))
    (hd : ∀ x, HasDerivAt (fun s => V s x) (u x) t) :
    Equivariant u := by
  intro g x
  have hg := (rotate g).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hd x)
  exact (hd (act g x)).unique (hg.congr_of_eventuallyEq (he.mono fun _ h => h g x))

private theorem TimeTrace.slope_equivariant (h : TimeTrace V H a b)
    (he : ∀ t ∈ Icc a b, Equivariant (V t)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), Equivariant (H t) := by
  filter_upwards [h.derivative,MovingCut.interior_ae a b] with t hd ht
  exact equivariant_of_derivative
    ((show ∀ᶠ s in 𝓝 t, s ∈ Icc a b from Icc_mem_nhds ht.1 ht.2).mono he) hd

private theorem equivariant_physicalLaplace (hu : SmoothSlice u) (he : Equivariant u) (D : ℝ) :
    Equivariant (physicalLaplace D u) := by
  refine (equivariant_iff_push _).mpr fun g => ?_
  rw [← physicalLaplace_push hu,(equivariant_iff_push _).mp he]

end Damped

namespace Fourier

private theorem MovingCut.motion_equivariant (m : MovingCut a b σ R R' χ ψ)
    (he : ∀ t ∈ Icc a b, ∀ g : Gamma, ∀ x, χ t (act g x) = χ t x) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ u, SmoothSlice u → Equivariant u →
      Equivariant (unitLocalMotion (m.pos t) (χ t) (ψ t) (R' t / R t) u) := by
  obtain ⟨_,hR⟩ := m.lip
  filter_upwards [m.derivative,MovingCut.interior_ae a b] with t ht hi
  intro u hu heq
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuous.continuousOn
  have hc : TimeControl (Icc a b) (fun _ => u) :=
    TimeControl.const fun x => hM x (mem_univ _)
  have hz : SmoothSlice 0 := fun _ => contDiff_const
  refine equivariant_of_derivative (t := t) (V := fun s => unitLocal (m.pos s) (χ s) u) ?_ ?_
  · filter_upwards [Icc_mem_nhds hi.1 hi.2] with s hs
    exact unitLocal_equivariant _ (m.smooth s hs) (he s hs) heq
  intro x
  have h := unitLocal_time_deriv hi m.pos hR m.radius m.small hc
    (fun _ _ => hu) (fun j => m.control [j]) m.smooth m.support hz ht.2.1 ht.1
    (fun y => hasDerivAt_const _ (u y)) ht.2.2.1 ht.2.2.2 x
  rwa [unitLocal_zero,Pi.zero_apply,zero_add] at h

private theorem diffusionInput_equivariant {r : ℝ} {φ : Torus → ℝ}
    (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hφ : SmoothScalar φ) (hc : ∀ x, b < flatDist x 0 → φ x = 0)
    (ha : ∀ g : Gamma, ∀ x, φ (act g x) = φ x)
    (hu : SmoothSlice u) (he : Equivariant u) :
    Equivariant (diffusionInput D hr φ u) := by
  have h₁ := equivariant_physicalLaplace (unitLocal_smooth hr h₀ hb hφ hc hu)
    (unitLocal_equivariant hr hφ ha he) D
  have h₂ := unitLocal_equivariant hr hφ ha (equivariant_physicalLaplace hu he D)
  intro g x
  rw [diffusionInput,Pi.sub_apply,Pi.sub_apply,h₁,h₂,map_sub]

private theorem sliceResidual_equivariant (hD : 0 < D) (hu : SmoothSlice u) (he : Equivariant u) :
    EquivariantResidual (sliceResidual D hu) := by
  intro g
  rw [sliceResidual,pushResidual_force_box hD hu]
  ext φ
  rw [forceAction_apply,forceAction_apply,(equivariant_iff_push _).mp he]

private theorem forceNorm_sliceResidual (hD : 0 < D) (hu : SmoothSlice u) :
    forceNorm (sliceResidual D hu) ≤ ENNReal.ofReal (physicalL1 D u) := by
  rw [physicalL1_boxVolume hD]
  exact forceNorm_le_mass (smooth_integrable_finite hu) fun _ => rfl

private theorem boxPair_average_local (hD : 0 < D) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0)
    {φ : SpatialTest} (hφ : ‖stressTest D φ‖ ≤ 1) :
    |boxPair D (averageTest φ) u| ≤ D*b * physicalL1 D u := by
  rw [boxPair,physicalL1_boxVolume hD,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      ((smooth_integrable_finite hu).norm.const_mul _) (.of_forall fun x => ?_))
  by_cases hx : b < flatDist x 0
  · simp [hs x hx]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((averageTest_bound hD hφ x).trans
      (mul_le_mul_of_nonneg_left (le_of_not_gt hx) hD.le)) (norm_nonneg _))

private theorem stressNorm_sliceResidual (hD : 0 < D) (hu : SmoothSlice u) (he : Equivariant u)
    (hb : 0 ≤ b) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    stressNorm D (sliceResidual D hu) ≤ ENNReal.ofReal (D*b * physicalL1 D u) := by
  have hm := physicalL1_nonneg hD u
  refine (stressNorm_le_iff (by positivity)).mpr fun φ hφ => ?_
  rw [← (sliceResidual_equivariant hD hu he).average_test]
  exact boxPair_average_local hD hu hs ((stressTest_norm_le_iff D φ).mpr hφ)

private theorem boxPair_partialSlice (hD : 0 < D) (hu : SmoothSlice u)
    (φ : SpatialTest) (j : Axis) :
    boxPair D φ (partialSlice j u) =
      -∫ x, ⟪partialSlice j φ.val x, u x⟫ ∂boxVolume D⁻¹ := by
  have hi {v w : Slice} (hv : SmoothSlice v) (hw : SmoothSlice w) (i : Axis) :
      Integrable (fun x => v x i * w x i) dx :=
    ((hv i).continuous.mul (hw i).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp := test_smooth φ
  rw [boxPair,integral_boxVolume (inv_pos.mpr hD),integral_boxVolume (inv_pos.mpr hD),
    ← mul_neg]
  simp_rw [Hill.inner_sum]
  rw [integral_finsetSum _ (fun i _ => hi hp (smooth_partialSlice hu j) i),
    integral_finsetSum _ (fun i _ => hi (smooth_partialSlice hp j) hu i),← Finset.sum_neg_distrib]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  simpa only [partialSlice_apply,neg_neg] using (congrArg Neg.neg (integral_partialX_mul (hp i) (hu i) j)).symm

private theorem boxPair_partial_average (hD : 0 < D) (hu : SmoothSlice u)
    {φ : SpatialTest} (hφ : ‖stressTest D φ‖ ≤ 1) (j : Axis) :
    |boxPair D (averageTest φ) (partialSlice j u)| ≤ D * physicalL1 D u := by
  have hp := (stressTest_norm_le_iff D _).mp (averageTest_contracts (stressTest_push_le D) hφ)
  have h (x : Torus) : ‖partialSlice j (averageTest φ).val x‖ ≤ D := by
    have hg := (norm_diff_le_gradient D _ x j).trans (hp x)
    rwa [physicalDiff,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hD).le,
      inv_mul_le_iff₀ hD,mul_one] at hg
  rw [boxPair_partialSlice hD hu,abs_neg,physicalL1_boxVolume hD,← integral_const_mul]
  exact abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      ((smooth_integrable_finite hu).norm.const_mul _) (.of_forall fun x =>
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))))

end Fourier
end CriticalNS

end Shard_DampedTimeDual

section Shard_DampedCommCost

/-!
# Explicit Costs of Single and Double Spatial Commutators

Normalization uses only r and local masses. The original density has unit total mass, and spatial derivatives use tensor masses
at unit scale. The costs invoke the second and third derivatives of the cutoff function, respectively.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Damped Chart Bogovskii MeasureTheory Set Metric
open scoped ContDiff

variable {D r : ℝ} {ρ : Vec → ℝ} {u : Slice} {χ : Torus → ℝ} {K : ℕ → ℝ}

@[expose] def cutSingleCost (K : ℕ → ℝ) : ℝ :=
  K 1 + 17/32 * (K 2 + densityMass 1 * K 1)

@[expose] def cutDoubleCost (K : ℕ → ℝ) : ℝ :=
  K 2 + 17/32 * (K 3 + 2*densityMass 1 * K 2 + densityMass 2 * K 1)

@[expose] def cutMotionCost (n : ℕ) : ℝ :=
  Scale.movingCost n 0 + 17/32 *
    (Scale.movingCost n 1 + (1/2)*densityRateMass * layerCutCost n 13 17 1)

private theorem cutMotionCost_nonneg (n : ℕ) : 0 ≤ cutMotionCost n := by
  have h₀ := Scale.movingCost_nonneg n 0
  have h₁ := Scale.movingCost_nonneg n 1
  have h₂ := densityRateMass_nonneg
  have h₃ := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17) 1
  unfold cutMotionCost
  positivity

theorem cutSingleCost_nonneg (hK : ∀ k, 0 ≤ K k) : 0 ≤ cutSingleCost K := by
  have h₁ := densityMass_nonneg 1
  have hc := hK 1
  have hd := hK 2
  unfold cutSingleCost
  positivity

theorem cutDoubleCost_nonneg (hK : ∀ k, 0 ≤ K k) : 0 ≤ cutDoubleCost K := by
  have h₁ := densityMass_nonneg 1
  have h₂ := densityMass_nonneg 2
  have hc := hK 1
  have hd := hK 2
  have he := hK 3
  unfold cutDoubleCost
  positivity

private theorem AdjKernel.cross_bound (h : AdjKernel r ρ) (hD : 0 < D) (hr : 0 < r)
    (hb : r < 1/2) (hχ : SmoothScalar χ) (hc : ∀ x, r < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) {G M : ℝ} (hg : ∀ x, ‖gradientX χ x‖ ≤ G) (hm : mass ρ ≤ M) :
    physicalL1 D (unitAdj ρ (cutoffCross χ u)) ≤
      17/32*r*M*G * localBoxMass D r u := by
  have hG := (norm_nonneg _).trans (hg 0)
  have h₀ : r/16 ≤ r := div_le_self hr.le (by norm_num)
  refine (h.cross_mass hD hr h₀ hb hχ hc hu hg).trans ?_
  rw [show (1:ℝ)/2 * (r/16+r) = 17/32*r by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hG)
      (localBoxMass_nonneg _ _ _)

namespace CutJet

private theorem commutator_mass (h : CutJet r K χ) (hD : 0 < D) (hr : 0 < r) (hb : r < 1/2)
    (hu : SmoothSlice u) (j : Axis) :
    physicalL1 D (cutCommutator hr χ j u) ≤ cutSingleCost K / r * localBoxMass D r u := by
  have h₀ : r/16 ≤ r := div_le_self hr.le (by norm_num)
  have hp x (hx : r < flatDist x 0) := partialX_outside h.outside hx j
  have hk := (AdjKernel.center hr).deriv j
  have h₁ := physicalL1_unitLocal hD hr h₀ hb (h.smooth.partialX j) hp hu
    (h.value [j]) (h.grad [j])
  have h₂ := hk.cross_bound hD hr hb h.smooth h.outside hu (h.grad [])
    (mass_density_dir hr (Hill.axis_norm j).le)
  refine (physicalL1_add hD (unitLocal_smooth hr h₀ hb (h.smooth.partialX j) hp hu)
    (hk.output h₀ hb (cutoffCross_smooth h.smooth hu) (cutoffCross_outside h.outside u))).trans
      ((add_le_add h₁ h₂).trans_eq ?_)
  simp only [List.length_cons,List.length_nil,cutSingleCost]
  field_simp
  ring

private theorem double_mass (h : CutJet r K χ) (hD : 0 < D) (hr : 0 < r) (hb : r < 1/2)
    (hu : SmoothSlice u) (j : Axis) :
    physicalL1 D (cutDouble hr χ j u) ≤ cutDoubleCost K / r^2 * localBoxMass D r u := by
  have h₀ : r/16 ≤ r := div_le_self hr.le (by norm_num)
  have hp x (hx : r < flatDist x 0) := partialX_outside h.outside hx j
  have hq x (hx : r < flatDist x 0) := partialX_outside hp hx j
  have hk := (AdjKernel.center hr).deriv j
  have hx := (h.smooth.partialX j).partialX j
  have ha := unitLocal_smooth hr h₀ hb hx hq hu
  have he := hk.output h₀ hb (cutoffCross_smooth (h.smooth.partialX j) hu) (cutoffCross_outside hp u)
  have hf := (hk.deriv j).output h₀ hb (cutoffCross_smooth h.smooth hu) (cutoffCross_outside h.outside u)
  have h₁ := physicalL1_unitLocal hD hr h₀ hb hx hq hu (h.value [j,j]) (h.grad [j,j])
  have h₂ := hk.cross_bound hD hr hb (h.smooth.partialX j) hp hu (h.grad [j])
    (mass_density_dir hr (Hill.axis_norm j).le)
  have h₃ := (hk.deriv j).cross_bound hD hr hb h.smooth h.outside hu (h.grad [])
    (mass_density_dir_dir hr (Hill.axis_norm j).le (Hill.axis_norm j).le)
  refine (physicalL1_add hD (ha.add (he.smul 2)) hf).trans
    ((add_le_add (physicalL1_add hD ha (he.smul 2)) h₃).trans ?_)
  rw [physicalL1_smul_eq,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num))) le_rfl).trans_eq ?_
  simp only [List.length_cons,List.length_nil,cutDoubleCost]
  field_simp
  ring

end CutJet
end CriticalNS.Fourier

end Shard_DampedCommCost

section Shard_DampedDiffusionBound

/-!
# Force and Stress Bounds for the Diffusion Commutator

Actual radius R, unit radius R/D. The first expansion retains the local masses of the three physical directional derivatives.
The second uses only the zeroth-order mass, gaining a length factor by pairing with an averaged test field restricted to the ball.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Damped Chart Bogovskii MeasureTheory Set Metric Pulse Rotations CriticalNS.Scheme
open scoped ContDiff ENNReal

variable {D R r b : ℝ} {u : Slice} {χ : Torus → ℝ} {K : ℕ → ℝ}

private theorem diffusion_mass_exact (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u) :
    physicalL1 D (diffusionInput D hr χ u) ≤
      (D^2)⁻¹ * ∑ j, (2 * physicalL1 D (cutCommutator hr χ j (partialSlice j u)) +
        physicalL1 D (cutDouble hr χ j u)) := by
  have ha j := cutCommutator_smooth hr h₀ hb hχ hc (smooth_partialSlice hu j) j
  have hq j := cutDouble_smooth hr h₀ hb hχ hc hu j
  rw [diffusion_force_form D hr h₀ hb hχ hc hu,physicalL1_smul_eq,abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (physicalL1_sum_le hD (fun j => (((ha j).smul 2).add (hq j)).integrable)).trans
    (Finset.sum_le_sum fun j _ => ?_)
  simpa only [physicalL1_smul_eq,abs_of_pos (by norm_num : (0:ℝ) < 2)] using
    physicalL1_add hD ((ha j).smul 2) (hq j)

private theorem diffusion_stress_exact (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (ha : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (hu : SmoothSlice u) (he : Equivariant u) :
    stressNorm D (sliceResidual D (diffusionInput_smooth D hr h₀ hb hχ hc hu)) ≤
      ENNReal.ofReal ((D^2)⁻¹ * ∑ j, (2 * (D * physicalL1 D (cutCommutator hr χ j u)) +
        D*b * physicalL1 D (cutDouble hr χ j u))) := by
  have hp : 0 < b := lt_of_lt_of_le (by positivity) h₀
  have hc₁ j := cutCommutator_smooth hr h₀ hb hχ hc hu j
  have hc₂ j := cutDouble_smooth hr h₀ hb hχ hc hu j
  have hv j := (smooth_partialSlice (hc₁ j) j).smul 2
  have hg := sliceResidual_equivariant hD (diffusionInput_smooth D hr h₀ hb hχ hc hu)
    (diffusionInput_equivariant D hr h₀ hb hχ hc ha hu he)
  refine (stressNorm_le_iff (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
    add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hD.le (physicalL1_nonneg hD _)))
      (mul_nonneg (by positivity) (physicalL1_nonneg hD _))))).mpr fun φ hφ => ?_
  have hφ' := (stressTest_norm_le_iff D φ).mpr hφ
  rw [← hg.average_test,sliceResidual_apply,diffusion_stress_form D hr h₀ hb hχ hc hu,
    boxPair_smul,boxPair_finset D _ (fun j _ => (hv j).sub (hc₂ j)),abs_mul,
    abs_of_pos (by positivity : 0 < (D^2)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [boxPair_sub _ _ (hv j) (hc₂ j),boxPair_smul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (boxPair_partial_average hD (hc₁ j) hφ' j) (by norm_num)
  exact boxPair_average_local hD (hc₂ j) (cutDouble_outside hr h₀ hb hc j u) hφ'

namespace CutJet

theorem smul (h : CutJet r K χ) {c : ℝ} (hc : |c| ≤ 1) :
    CutJet r K (fun x => c * χ x) := by
  refine ⟨ContDiff.mul contDiff_const h.smooth,fun x hx => by rw [h.outside x hx,mul_zero],?_,?_⟩
  · intro l x
    rw [partials_const_mul h.smooth,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (h.value l x)
  intro l x
  rw [partials_const_mul h.smooth,gradientX_const_mul (h.smooth.partials l),
    Pi.smul_apply,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (h.grad l x)

private theorem diffusion_mass (h : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R)
    (hs : R/D < 1/2) (hu : SmoothSlice u) :
    physicalL1 D (diffusionInput D (div_pos hR hD) χ u) ≤
      2 * cutSingleCost K / R * (∑ j, localBoxMass D (R/D) (physicalDiff D j u)) +
      3 * cutDoubleCost K / R^2 * localBoxMass D (R/D) u := by
  have hr := div_pos hR hD
  have h₀ : R/D/16 ≤ R/D := div_le_self hr.le (by norm_num)
  have hf (j : Axis) := h.commutator_mass hD hr hs (smooth_partialSlice hu j) j
  refine (diffusion_mass_exact hD hr h₀ hs h.smooth h.outside hu).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    add_le_add (mul_le_mul_of_nonneg_left (hf j) (by norm_num)) (h.double_mass hD hr hs hu j))
      (by positivity : 0 ≤ (D^2)⁻¹)).trans_eq ?_
  simp only [physicalDiff,localBoxMass_smul,abs_of_pos (inv_pos.mpr hD),Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card Axis = 3 by decide,Nat.cast_ofNat]
  field_simp

private theorem diffusion_stress (h : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R)
    (hs : R/D < 1/2) (ha : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (hu : SmoothSlice u) (he : Equivariant u) :
    stressNorm D (sliceResidual D (diffusionInput_smooth D (div_pos hR hD)
      (div_le_self (div_pos hR hD).le (by norm_num)) hs h.smooth h.outside hu)) ≤
      ENNReal.ofReal (3 * (2 * cutSingleCost K + cutDoubleCost K) / R * localBoxMass D (R/D) u) := by
  have hr := div_pos hR hD
  have h₀ : R/D/16 ≤ R/D := div_le_self hr.le (by norm_num)
  refine (diffusion_stress_exact hD hr h₀ hs h.smooth h.outside ha hu he).trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (h.commutator_mass hD hr hs hu j) hD.le) (by norm_num))
      (mul_le_mul_of_nonneg_left (h.double_mass hD hr hs hu j) (by positivity)))
      (by positivity : 0 ≤ (D^2)⁻¹)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Axis = 3 by decide,nsmul_eq_mul,
    Nat.cast_ofNat]
  field_simp

end CutJet
end CriticalNS.Fourier

end Shard_DampedDiffusionBound

section Shard_DampedLinearCut

/-!
# Joint Commutation of Time and Diffusion with Localization

The linearized equation is first expanded before pressure projection, leaving the kinematic term minus viscosity times diffusion.
Both test pairings use the same input, and support and strong mass estimates hold for this representative.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Damped Chart Pulse Rotations CriticalNS.Scheme MeasureTheory Set
open scoped Real ENNReal

variable {D R r b ν q M : ℝ} {u X : Slice} {χ ψ : Torus → ℝ} {K : ℕ → ℝ}

@[expose] def linearInput (D ν : ℝ) (hr : 0 < r) (χ ψ : Torus → ℝ) (q : ℝ) (u : Slice) : Slice :=
  unitLocalMotion hr χ ψ q u - ν • diffusionInput D hr χ u

theorem linearInput_smooth (D ν : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hψ : SmoothScalar ψ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hd : ∀ x, b < flatDist x 0 → ψ x = 0)
    (hu : SmoothSlice u) (q : ℝ) : SmoothSlice (linearInput D ν hr χ ψ q u) :=
  (unitLocalMotion_smooth hr h₀ hb hχ hψ hc hd hu q).sub
    ((diffusionInput_smooth D hr h₀ hb hχ hc hu).smul ν)

private theorem linearInput_outside (D ν : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hd : ∀ x, b < flatDist x 0 → ψ x = 0)
    (q : ℝ) (u : Slice) (x : Torus) (hx : b < flatDist x 0) :
    linearInput D ν hr χ ψ q u x = 0 := by
  rw [linearInput,Pi.sub_apply,Pi.smul_apply,unitLocalMotion_outside hr h₀ hb hc hd q u x hx,
    diffusionInput_outside D hr h₀ hb hc u x hx,smul_zero,sub_zero]

private theorem linearInput_equivariant (D ν : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (ha : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (hu : SmoothSlice u) (he : Equivariant u) (hm : Equivariant (unitLocalMotion hr χ ψ q u)) :
    Equivariant (linearInput D ν hr χ ψ q u) := by
  have hh := diffusionInput_equivariant D hr h₀ hb hχ hc ha hu he
  intro g x
  simp only [linearInput,Pi.sub_apply,Pi.smul_apply,hm g,hh g,map_sub,map_smul]

private theorem unitLocal_sub (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (hX : SmoothSlice X) :
    unitLocal hr χ (u-X) = unitLocal hr χ u - unitLocal hr χ X := by
  have hh := unitLocal_add hr h₀ hb hχ hc hu (hX.smul (-1))
  rw [unitLocal_smul,neg_one_smul,neg_one_smul] at hh
  simpa only [sub_eq_add_neg] using hh

private theorem linearInput_raw (D ν : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (hX : SmoothSlice X) (ψ : Torus → ℝ) (q : ℝ) :
    unitLocal hr χ X + unitLocalMotion hr χ ψ q u - ν • physicalLaplace D (unitLocal hr χ u) =
      unitLocal hr χ (X - ν • physicalLaplace D u) + linearInput D ν hr χ ψ q u := by
  rw [unitLocal_sub hr h₀ hb hχ hc hX ((smooth_physicalLaplace hu D).smul _),
    unitLocal_smul,linearInput,diffusionInput,smul_sub]
  abel

private theorem linearInput_projected (D ν : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hψ : SmoothScalar ψ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hd : ∀ x, b < flatDist x 0 → ψ x = 0)
    (hu : SmoothSlice u) (hX : SmoothSlice X) (q : ℝ) :
    leray (unitLocal hr χ X + unitLocalMotion hr χ ψ q u) -
      ν • physicalLaplace D (leray (unitLocal hr χ u)) =
      leray (unitLocal hr χ (X - ν • physicalLaplace D u)) +
      leray (linearInput D ν hr χ ψ q u) := by
  have hV := unitLocal_smooth hr h₀ hb hχ hc hu
  have he : leray (physicalLaplace D (unitLocal hr χ u)) =
      physicalLaplace D (leray (unitLocal hr χ u)) := by
    rw [physicalLaplace,physicalLaplace,leray_smul (smooth_laplacianSlice hV),
      leray_laplacianSlice hV]
  have hY := (unitLocal_smooth hr h₀ hb hχ hc hX).add
    (unitLocalMotion_smooth hr h₀ hb hχ hψ hc hd hu q)
  rw [← he,← leray_smul (smooth_physicalLaplace hV D),
    ← leray_sub hY ((smooth_physicalLaplace hV D).smul _),
    linearInput_raw D ν hr h₀ hb hχ hc hu hX,
    leray_add (unitLocal_smooth hr h₀ hb hχ hc (hX.sub ((smooth_physicalLaplace hu D).smul ν)))
      (linearInput_smooth D ν hr h₀ hb hχ hψ hc hd hu q)]

@[expose] def linearStressCost (K : ℕ → ℝ) (M : ℝ) :=
  M + 3 * (2 * cutSingleCost K + cutDoubleCost K)

@[expose] def linearForceCost (K : ℕ → ℝ) (M : ℝ) :=
  max (M + 3 * cutDoubleCost K) (2 * cutSingleCost K)

private theorem linearStressCost_nonneg (hK : ∀ j, 0 ≤ K j) (hM : 0 ≤ M) :
    0 ≤ linearStressCost K M := by
  have h₁ := cutSingleCost_nonneg hK
  have h₂ := cutDoubleCost_nonneg hK
  unfold linearStressCost
  positivity

private theorem linearForceCost_nonneg (hK : ∀ j, 0 ≤ K j) :
    0 ≤ linearForceCost K M :=
  le_max_of_le_right (mul_nonneg (by norm_num) (cutSingleCost_nonneg hK))

namespace CutJet

private theorem linear_mass (h : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R)
    (hs : R/D < 1/2) (hν : 0 ≤ ν) (hu : SmoothSlice u)
    (hψ : SmoothScalar ψ) (hp : ∀ x, R/D < flatDist x 0 → ψ x = 0)
    (hm : physicalL1 D (unitLocalMotion (div_pos hR hD) χ ψ q u) ≤
      ν * M / R^2 * localBoxMass D (R/D) u) :
    physicalL1 D (linearInput D ν (div_pos hR hD) χ ψ q u) ≤
      ν * ((M + 3 * cutDoubleCost K) / R^2 * localBoxMass D (R/D) u +
        2 * cutSingleCost K / R * (∑ j, localBoxMass D (R/D) (physicalDiff D j u))) := by
  have hr := div_pos hR hD
  have h₀ : R/D/16 ≤ R/D := div_le_self hr.le (by norm_num)
  have h₁ := unitLocalMotion_smooth hr h₀ hs h.smooth hψ h.outside hp hu q
  have h₂ := diffusionInput_smooth D hr h₀ hs h.smooth h.outside hu
  refine (physicalL1_sub hD h₁ (h₂.smul ν)).trans ?_
  rw [physicalL1_smul_eq,abs_of_nonneg hν]
  exact (add_le_add hm (mul_le_mul_of_nonneg_left (h.diffusion_mass hD hR hs hu) hν)).trans_eq
    (by ring)

private theorem linear_stress (h : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R)
    (hs : R/D < 1/2) (hν : 0 ≤ ν) (hu : SmoothSlice u) (he : Equivariant u)
    (ha : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (hψ : SmoothScalar ψ) (hp : ∀ x, R/D < flatDist x 0 → ψ x = 0)
    (heq : Equivariant (unitLocalMotion (div_pos hR hD) χ ψ q u))
    (hM : 0 ≤ M)
    (hm : physicalL1 D (unitLocalMotion (div_pos hR hD) χ ψ q u) ≤
      ν * M / R^2 * localBoxMass D (R/D) u) :
    stressNorm D (sliceResidual D (linearInput_smooth D ν (div_pos hR hD)
      (div_le_self (div_pos hR hD).le (by norm_num)) hs h.smooth hψ h.outside hp hu q)) ≤
      ENNReal.ofReal (ν * linearStressCost K M / R * localBoxMass D (R/D) u) := by
  have hr := div_pos hR hD
  have h₀ : R/D/16 ≤ R/D := div_le_self hr.le (by norm_num)
  have h₁ := unitLocalMotion_smooth hr h₀ hs h.smooth hψ h.outside hp hu q
  have h₂ := diffusionInput_smooth D hr h₀ hs h.smooth h.outside hu
  have hs₁ := stressNorm_sliceResidual hD h₁ heq hr.le
    (unitLocalMotion_outside hr h₀ hs h.outside hp q u)
  have hs₂ := h.diffusion_stress hD hR hs ha hu he
  have hx := physicalL1_nonneg hD (unitLocalMotion hr χ ψ q u)
  have hy := localBoxMass_nonneg D (R/D) u
  have ha₀ := cutSingleCost_nonneg (h.nonneg hr)
  have hb₀ := cutDoubleCost_nonneg (h.nonneg hr)
  have hc := linearStressCost_nonneg (h.nonneg hr) hM
  refine (stressNorm_le_iff (by positivity)).mpr fun φ hφ => ?_
  rw [sliceResidual_apply,linearInput,boxPair_sub D φ h₁ (h₂.smul ν),boxPair_smul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hν]
  have hf := (stressNorm_le_iff (by positivity)).mp hs₁ φ hφ
  have hg := (stressNorm_le_iff (by positivity)).mp hs₂ φ hφ
  refine (add_le_add (hf.trans (mul_le_mul_of_nonneg_left hm (by positivity)))
    (mul_le_mul_of_nonneg_left hg hν)).trans_eq ?_
  unfold linearStressCost
  field_simp

end CutJet
end CriticalNS.Fourier

end Shard_DampedLinearCut

section Shard_DampedMovingGradient

/-!
# Full Gradient of the Radius Rate

Regard the gradient as the dual vector of the scalar differential and apply Euclidean bounds directly in any unit direction.
Time variation of the radius consumes only one additional cutoff derivative, with no coordinate factor when combining gradients.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Radial

open Damped CriticalNS.Fourier Chart Bogovskii MeasureTheory Set Metric Filter
open scoped ContDiff Real NNReal

variable {D r i j : ℝ} {R G : ℝ → ℝ} {t : ℝ}

private theorem layerProfile_motion_dirs (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    {l : List Vec} (hl : ∀ z ∈ l, ‖z‖ ≤ 1) (x : Vec) :
    ‖dirs l (motion (layerProfile n i j)) x‖ ≤ layerMotionCost n i j l.length := by
  obtain ⟨h₁,h₂,_⟩ := layerProfile_data n hi hij hj
  refine (motion_shell_bound h₁ h₂ hl x).trans_eq ?_
  rw [show beta n + i*zeta n + (j-i)*zeta n = layerRatio n j from
    by unfold layerRatio; ring]
  simp only [layerMotionCost,layerCutCost,layerFactor,inv_pow,div_eq_mul_inv]

private theorem placed_layerMotion_gradient (n : ℕ) (hr : 0 < r) (hr' : r < 1/2)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (l : List Axis) (x : Torus) :
    ‖gradientX (partials l (placed (motion (layerProfile n i j)) r)) x‖ ≤
      layerMotionCost n i j (l.length+1) / r^(l.length+1) := by
  have hf := smooth_motion (layerProfile_smooth n hi hij hj)
  have hs := resize_tsupport ((tsupport_motion _).trans (layerProfile_support n hi hij hj)) hr
  have hc := smooth_resize hf r
  rw [placed,partials_period hr' hs hc,← innerSL_apply_norm ℝ,
    gradientX_period_dual hr' ((tsupport_dirs _ _).trans hs) (contDiff_dirs hc _)]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
    (div_nonneg (layerMotionCost_nonneg n hi hij hj _) (by positivity))
  intro v hv
  let k := v :: l.map Hill.axis
  have hm : ∀ z ∈ k, ‖z‖ ≤ 1 := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hv.le
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
    exact (Hill.axis_norm p).le
  change ‖dirs k (resize (motion (layerProfile n i j)) r) (rep x)‖ ≤ _
  have hk : k.length = l.length + 1 := by simp [k]
  rw [dirs_resize hf,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),
    hk,inv_pow,inv_mul_eq_div,resize]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (layerProfile_motion_dirs n hi hij hj hm _).trans_eq (by rw [hk])

private theorem gatedSlope_gradient {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ closedBall 0 1) (hr : 0 < R t) (hr' : R t < 1/2)
    (G : ℝ → ℝ) (l : List Axis) (x : Torus) :
    gradientX (partials l (gatedSlope f R G t)) x =
      deriv G t • gradientX (partials l (placed f (R t))) x +
      (G t * (deriv R t/R t)) • gradientX (partials l (placed (motion f) (R t))) x := by
  ext p
  exact gatedSlope_partials hf hs hr hr' G (p::l) x

private theorem layerMotion_gradient (n : ℕ) (hr : 0 < R t) (hd : R t ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (hR : DifferentiableAt ℝ R t)
    (G : ℝ → ℝ) (l : List Axis) (x : Torus) :
    ‖gradientX (partials l (layerMotion n D i j R G t)) x‖ ≤
      (|deriv G t| * layerCutCost n i j (l.length+1) +
       |G t| * (|deriv R t| / R t) * layerMotionCost n i j (l.length+1)) /
        (R t / D)^(l.length+1) := by
  have hD : 0 < D := by linarith
  have hp := div_pos hr hD
  have hp' : R t/D < 1/2 := (div_lt_iff₀ hD).mpr (by linarith)
  have hf := layerProfile_smooth n hi hij hj
  have hs := layerProfile_support n hi hij hj
  rw [layerMotion,gatedSlope_gradient (R := relativeRadius D R) (t := t) hf hs hp hp',relativeRadius_rate hR hD,relativeRadius,
    placed_layerProfile n hr hd hi hij hj]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos hr,
    add_div,mul_div_assoc,mul_div_assoc (|G t| * _)]
  exact add_le_add (mul_le_mul_of_nonneg_left ((layerCut_jet n hr hd hi hij hj).grad l x)
    (abs_nonneg _)) (mul_le_mul_of_nonneg_left
      (placed_layerMotion_gradient n hp hp' hi hij hj l x) (by positivity))

private theorem layerMotion_outside (n : ℕ) (hr : 0 < R t) (hd : R t ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (G : ℝ → ℝ) (x : Torus)
    (hx : R t/D < flatDist x 0) :
    layerMotion n D i j R G t x = 0 := by
  have hD : 0 < D := by linarith
  have hp : 0 < relativeRadius D R t := div_pos hr hD
  have hp' : relativeRadius D R t < 1/2 := (div_lt_iff₀ hD).mpr (by linarith)
  have hs := layerProfile_support n hi hij hj
  rw [layerMotion,gatedSlope,Pi.add_apply,placed_outside hs hp hp' hx,
    placed_outside ((tsupport_motion _).trans hs) hp hp' hx,mul_zero,mul_zero,zero_add]

end CriticalNS.Radial

namespace CriticalNS.Scale

open CriticalNS.Fourier Radial Rotations Set Filter MeasureTheory
open scoped NNReal Real

variable {E : ℝ → ℝ} {b a c q t : ℝ} {K : ℝ≥0}

private theorem movingGate_act (n : ℕ) (E : ℝ → ℝ) (c b a q t : ℝ) (g : Gamma) (x : Torus) :
    movingGate n E c b a q t (act g x) = movingGate n E c b a q t x := by
  rw [movingGate,layerGate,layerGate,layerCut,cutoff_act]

private theorem movingGate_jet (n : ℕ) (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) (t : ℝ) :
    CutJet (extendedRadius E c b a q t / (b/a)) (layerCutCost n 13 17)
      (movingGate n E c b a q t) := by
  have hp := extendedRadius_floor hc hb ha hq E t
  have hd := extendedRadius_upper hE hc hsmall hb ha hδ t
  exact (layerCut_jet n (hp.1.trans_le hp.2) (hd.1.trans hd.2.le)
    (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 17) (by norm_num)).smul
    (gateTime_abs E b a q t)

private theorem movingSlope_jet (n : ℕ) (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) :
    let D := b/a
    let R := extendedRadius E c b a q
    let r := relativeRadius D R
    let L := c^2 * b^(-(1/2:ℝ)) * K
    ∀ᵐ t, CutJet (r t) (fun k => movingCost n k * (L / R t^2))
      (movingSlope n E c b a q t) ∧ |deriv r t / r t| ≤ (1/2)*(L/R t^2) := by
  intro D R r L
  filter_upwards [extendedRadius_rate hK hc hb ha hq,
    movingSlope_all n hE hK hc hsmall hb ha hq hδ] with t ht hs
  have hp := extendedRadius_floor hc hb ha hq E t
  have hr : 0 < R t := hp.1.trans_le hp.2
  have hd := extendedRadius_upper hE hc hsmall hb ha hδ t
  have hD : R t ≤ D/40 := hd.1.trans hd.2.le
  have hD₀ : 0 < D := div_pos hb ha
  have hr' : 0 < r t := div_pos hr hD₀
  have h₀ : r t < 1/2 := (div_lt_iff₀ hD₀).mpr (by linarith)
  have hi : (0:ℝ) ≤ 13 := by norm_num
  have hij : (13:ℝ) < 17 := by norm_num
  have hj : (17:ℝ) ≤ 20 := by norm_num
  refine ⟨⟨gatedSlope_smooth (layerProfile_smooth n hi hij hj)
    (layerProfile_support n hi hij hj) hr' h₀ _,
    layerMotion_outside n hr hD hi hij hj _,hs,?_⟩,?_⟩
  · intro l x
    have hf := layerCutCost_nonneg n hij (l.length+1)
    have hm := layerMotionCost_nonneg n hi hij hj (l.length+1)
    have hx := layerMotion_gradient n hr hD hi hij hj ht.2.1 (gateTime E b a q) l x
    refine hx.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have hg : |gateTime E b a q t| * (|deriv R t| / R t) ≤ L / (2*R t^2) :=
      (mul_le_of_le_one_left (by positivity) (gateTime_abs E b a q t)).trans ht.2.2.2.1
    refine (add_le_add (mul_le_mul_of_nonneg_right ht.2.2.1 hf)
      (mul_le_mul_of_nonneg_right hg hm)).trans_eq ?_
    unfold movingCost R L
    ring
  · rw [relativeRadius_rate ht.2.1 hD₀,abs_div,abs_of_pos hr]
    exact ht.2.2.2.1.trans_eq (by unfold L R; ring)

end CriticalNS.Scale

end Shard_DampedMovingGradient

section Shard_DampedLinearTrace

/-!
# Pointwise-in-Time Identities for the Linear Time Commutator

Vanishing cutoff and cutoff slope force every input term to vanish, avoiding radius recovery at zeros of the energy.
The diffusion part commutes pointwise with the finite sum, while the time part uses a common full-measure set of times.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Bogovskii Pulse Rotations MeasureTheory Set Filter

variable {a b σ r : ℝ} {R R' : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ}
  {V H : Velocity}

namespace Fourier

private theorem unitAdj_zero (ρ : Vec → ℝ) : unitAdj ρ 0 = 0 := by
  have hz : curlAdj ρ (compactVectorLift 0) = 0 := by
    ext x i
    simp [curlAdj_apply,weighted,Bogovskii.slab,Bogovskii.fiber,compactVectorLift_apply]
  funext x
  simp [unitAdj,hz,period,periodSum]

private theorem cutoffCross_zero_cut (u : Slice) : cutoffCross 0 u = 0 := by
  ext x i
  simp [cutoffCross,gradientX_zero,cross_coord]

private theorem unitLocal_zero_cut (hr : 0 < r) (u : Slice) : unitLocal hr 0 u = 0 := by
  funext x
  simp [unitLocal,cutoffCross_zero_cut,unitCurlAdj_zero]

private theorem unitLocalMotion_zero_cut (hr : 0 < r) (q : ℝ) (u : Slice) :
    unitLocalMotion hr 0 0 q u = 0 := by
  rw [unitLocalMotion,unitLocal_zero_cut,cutoffCross_zero_cut,unitCurlAdjRate_eq_adj,
    unitAdj_zero,smul_zero,add_zero]

theorem physicalLaplace_zero (D : ℝ) : physicalLaplace D 0 = 0 := by
  have hc : SmoothSlice 0 := fun _ => contDiff_const
  have h := physicalLaplace_add hc hc D
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private theorem linearInput_zero_cut (D ν : ℝ) (hr : 0 < r) (q : ℝ) (u : Slice) :
    linearInput D ν hr 0 0 q u = 0 := by
  rw [linearInput,unitLocalMotion_zero_cut,diffusionInput,unitLocal_zero_cut,
    unitLocal_zero_cut,physicalLaplace_zero,sub_zero,smul_zero,sub_zero]

private theorem diffusionInput_sum {ι : Type} [Fintype ι] {Z : ι → Slice} {φ : Torus → ℝ}
    (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hφ : SmoothScalar φ) (hc : ∀ x, b < flatDist x 0 → φ x = 0)
    (hu : ∀ i, SmoothSlice (Z i)) :
    diffusionInput D hr φ (∑ i, Z i) = ∑ i, diffusionInput D hr φ (Z i) := by
  unfold diffusionInput
  rw [unitLocal_sum hr h₀ hb hφ hc _ (fun i _ => hu i),
    physicalLaplace_sum (fun i => unitLocal_smooth hr h₀ hb hφ hc (hu i)),
    physicalLaplace_sum hu,unitLocal_sum hr h₀ hb hφ hc _
      (fun i _ => smooth_physicalLaplace (hu i) D), Finset.sum_sub_distrib]

namespace MovingCut

@[expose] def linear (m : MovingCut a b σ R R' χ ψ) (D ν : ℝ) (V : Velocity) (t : ℝ) : Slice :=
  linearInput D ν (m.pos t) (χ t) (ψ t) (R' t / R t) (V t)

private theorem linear_raw (m : MovingCut a b σ R R' χ ψ) (D ν : ℝ) {t : ℝ}
    (ht : t ∈ Icc a b) (hv : SmoothSlice (V t)) (hh : SmoothSlice (H t)) :
    m.slope V H t - ν • physicalLaplace D (m.localInput V t) =
      m.localInput (fun s => H s - ν • physicalLaplace D (V s)) t + m.linear D ν V t :=
  linearInput_raw D ν (m.pos t) (m.radius t ht) m.small (m.smooth t ht) (m.support t ht)
    hv hh _ _

theorem slope_outside (m : MovingCut a b σ R R' χ ψ) :
    ∀ᵐ t ∂volume.restrict (Icc a b), SmoothScalar (ψ t) ∧
      ∀ x, σ < flatDist x 0 → ψ t x = 0 := by
  filter_upwards [m.derivative,interior_ae a b] with t hd ht
  refine ⟨hd.2.1,fun x hx => ?_⟩
  refine (hd.2.2.1 x).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact m.support s hs x hx

private theorem linear_projected (m : MovingCut a b σ R R' χ ψ) (D ν : ℝ)
    (hv : ∀ t ∈ Icc a b, SmoothSlice (V t))
    (hh : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t)) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      m.projectedSlope V H t - ν • physicalLaplace D (m.projected V t) =
        m.projected (fun s => H s - ν • physicalLaplace D (V s)) t +
          leray (m.linear D ν V t) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,m.slope_outside,hh] with t ht hs hh'
  exact linearInput_projected D ν (m.pos t) (m.radius t ht) m.small (m.smooth t ht) hs.1
    (m.support t ht) hs.2 (hv t ht) hh' _

private theorem off (m : MovingCut a b σ R R' χ ψ) {t : ℝ} (hχ : χ t = 0) (hψ : ψ t = 0)
    (D ν : ℝ) (V H : Velocity) :
    m.localInput V t = 0 ∧ m.projected V t = 0 ∧ m.slope V H t = 0 ∧
    m.projectedSlope V H t = 0 ∧ m.linear D ν V t = 0 := by
  have h₀ (X : Velocity) : m.localInput X t = 0 := by rw [localInput,hχ,unitLocal_zero_cut]
  have hs : m.slope V H t = 0 := by
    rw [slope,h₀,motion,hχ,hψ,unitLocalMotion_zero_cut,zero_add]
  refine ⟨h₀ V,?_,hs,?_,?_⟩
  · rw [projected,h₀]
    exact leray_const 0
  · rw [projectedSlope,hs]
    exact leray_const 0
  rw [linear,hχ,hψ,linearInput_zero_cut]

end MovingCut
end Fourier

namespace Damped

theorem TimeCorrection.linear_sum {L B ρ P Q K : ℝ} {hL : 0 < L} {n : ℕ} {v : Velocity}
    {F G : ℝ → Residual} {U X E : Bands L (wavelength L n) → Velocity}
    (h : TimeCorrection hL n B ρ P Q K a b v F G U X E)
    (hX : ∀ w, BoundedPartialsOn (X w) a b) (hab : a ≤ b)
    (m : MovingCut a b σ R R' χ ψ) (ν : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc a b), m.linear L ν (totalVelocity L U) t =
      ∑ w, m.linear L ν (fun s => physicalCurl L (U w s)) t := by
  filter_upwards [(h.moving_sum hX hab m).2.2,ae_restrict_mem measurableSet_Icc] with t ht hs
  let z := fun w s => physicalCurl L (U w s)
  change m.motion (totalVelocity L U) t -
    ν • diffusionInput L (m.pos t) (χ t) (∑ w, z w t) =
      ∑ w, (m.motion (z w) t - ν • diffusionInput L (m.pos t) (χ t) (z w t))
  rw [ht.2.1,diffusionInput_sum L (m.pos t) (m.radius t hs) m.small (m.smooth t hs)
    (m.support t hs) (Z := fun w => z w t) (fun w => (h.trace_band hX w).smooth t hs),
    Finset.sum_sub_distrib,Finset.smul_sum]

end Damped
end CriticalNS

end Shard_DampedLinearTrace

section Shard_DampedBandLinear

/-!
# Bandwise Bounds for the Linear Commutator

Retain the exact maximum and the minimum of the two masses. The simplified form for summation keeps
the raw d⁻¹, using a single joint budget for the zeroth-order and directional-derivative terms.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Bogovskii Pulse Rotations MeasureTheory Set Scale
open scoped Real ENNReal

variable {D R B d P Q ν q M : ℝ} {u : Slice} {χ ψ : Torus → ℝ} {K : ℕ → ℝ}

namespace Fourier

private theorem moving_mass (n : ℕ) (hD : 0 < D) (hR : 0 < R) (hs : R/D < 1/2)
    (hχ : CutJet (R/D) (layerCutCost n 13 17) χ)
    (hψ : CutJet (R/D) (fun k => movingCost n k * (M / R^2)) ψ)
    (hq : |q| ≤ (1/2)*(M/R^2)) (hu : SmoothSlice u) :
    physicalL1 D (unitLocalMotion (div_pos hR hD) χ ψ q u) ≤
      cutMotionCost n * (M/R^2) * localBoxMass D (R/D) u := by
  have hr := div_pos hR hD
  have hh := unitLocalMotion_ball hD hr hs hχ.smooth hψ.smooth hχ.outside hψ.outside hu
    (hψ.value []) (hχ.grad []) (hψ.grad []) q
  simp only [List.length_nil,Nat.zero_add,pow_zero,pow_one,div_one] at hh
  have hc := hχ.nonneg hr 1
  have hd := densityRateMass_nonneg
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (localBoxMass_nonneg _ _ _))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hd)
      (div_nonneg hc hr.le))) (by positivity))).trans_eq ?_
  unfold cutMotionCost
  field_simp

private theorem linearForceCost_split (hR : 0 < R) (hd : 0 < d) (hK : ∀ k, 0 ≤ K k) (M : ℝ) :
    max ((M + 3 * cutDoubleCost K) / R^2) (2 * cutSingleCost K / R / d) ≤
      linearForceCost K M * (R⁻¹^2 + R⁻¹*d⁻¹) := by
  have ht := linearForceCost_nonneg (M := M) hK
  rw [inv_pow,mul_add]
  apply max_le
  · rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
    (le_add_of_nonneg_left (by positivity))

end Fourier

namespace Damped.VelocityBounds

private theorem linear_mass_exact (h : VelocityBounds D d B P Q u)
    (hD : 0 < D) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 < R) (hs : R/D < 1/2) (hν : 0 ≤ ν)
    (hχ : CutJet (R/D) K χ) (hψ : SmoothScalar ψ)
    (hp : ∀ x, R/D < flatDist x 0 → ψ x = 0) (hM : 0 ≤ M)
    (hm : physicalL1 D (unitLocalMotion (div_pos hR hD) χ ψ q u) ≤
      ν * M / R^2 * localBoxMass D (R/D) u) :
    physicalL1 D (linearInput D ν (div_pos hR hD) χ ψ q u) ≤
      ν * (max ((M + 3 * cutDoubleCost K) / R^2) (2 * cutSingleCost K / R / d) *
        localBandBudget B R d P Q) := by
  have hh := cutDoubleCost_nonneg (hχ.nonneg (div_pos hR hD))
  exact (hχ.linear_mass hD hR hs hν h.smooth hψ hp hm).trans (mul_le_mul_of_nonneg_left
    (h.localBox_linear hD hd hB hP hQ hR hs (by positivity) _) hν)

private theorem linear_mass (h : VelocityBounds D d B P Q u)
    (hD : 0 < D) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 < R) (hs : R/D < 1/2) (hχ : CutJet (R/D) K χ) (hψ : SmoothScalar ψ)
    (hp : ∀ x, R/D < flatDist x 0 → ψ x = 0) (hM : 0 ≤ M)
    (hm : physicalL1 D (unitLocalMotion (div_pos hR hD) χ ψ q u) ≤
      (√B)⁻¹ * M / R^2 * localBoxMass D (R/D) u) :
    physicalL1 D (linearInput D (√B)⁻¹ (div_pos hR hD) χ ψ q u) ≤
      (linearForceCost K M * max Q (π*4/3*P)) * linearForce B R d := by
  have hk := hχ.nonneg (div_pos hR hD)
  have hf := linearForceCost_nonneg (M := M) hk
  have hb : 0 ≤ localBandBudget B R d P Q :=
    (localBoxMass_nonneg _ _ _).trans (by
      simpa only [List.length_nil,pow_zero,div_one,physicalPartial_nil,localBandBudget] using
        h.localBox_exact hD hd hB hP hQ hR hs [] (by simp))
  refine (h.linear_mass_exact hD hd hB hP hQ hR hs (by positivity) hχ hψ hp hM hm).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (linearForceCost_split hR hd hk M) (localBandBudget_le hB hR hd P hQ) hb
    (by positivity)) (by positivity : 0 ≤ (√B)⁻¹)).trans_eq ?_
  unfold linearForce
  ring

private theorem linear_stress (h : VelocityBounds D d B P Q u)
    (hD : 0 < D) (hd : 0 < d) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hR : 0 < R) (hs : R/D < 1/2) (hχ : CutJet (R/D) K χ) (hψ : SmoothScalar ψ)
    (hp : ∀ x, R/D < flatDist x 0 → ψ x = 0) (he : Equivariant u)
    (ha : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (heq : Equivariant (unitLocalMotion (div_pos hR hD) χ ψ q u)) (hM : 0 ≤ M)
    (hm : physicalL1 D (unitLocalMotion (div_pos hR hD) χ ψ q u) ≤
      (√B)⁻¹ * M / R^2 * localBoxMass D (R/D) u) :
    stressNorm D (sliceResidual D (linearInput_smooth D (√B)⁻¹ (div_pos hR hD)
      (div_le_self (div_pos hR hD).le (by norm_num)) hs hχ.smooth hψ hχ.outside hp h.smooth q)) ≤
      ENNReal.ofReal ((linearStressCost K M * max Q (π*4/3*P)) * linearStress B R d) := by
  have hk := linearStressCost_nonneg (hχ.nonneg (div_pos hR hD)) hM
  have hu : localBoxMass D (R/D) u ≤ max Q (π*4/3*P) * localMass B R d := by
    simpa only [List.length_nil,pow_zero,div_one,physicalPartial_nil] using
      h.localBox hD hd hB hP hQ hR hs [] (by simp)
  refine (hχ.linear_stress hD hR hs (by positivity) h.smooth he ha hψ hp heq hM hm).trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
  unfold linearStress
  ring

end Damped.VelocityBounds
end CriticalNS

end Shard_DampedBandLinear

section Shard_DampedLinearBounds

/-!
# Combined Interface for Bandwise Linear Remainders

Here s is the unit radius of the realized support, A bounds the pre-projection mass, and T is the stress cost on projected tests.
The finite sum shares a single support ball, and these representatives may be substituted outside any null set of times.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Damped Chart Pulse Rotations CriticalNS.Scheme MeasureTheory Set Filter
open scoped Real ENNReal Topology

variable {D s A T : ℝ} {u : Slice}

structure LinearBounds (D s A T : ℝ) (u : Slice) : Prop where
  smooth : SmoothSlice u
  equivariant : Equivariant u
  outside : ∀ x, s < flatDist x 0 → u x = 0
  mass : physicalL1 D u ≤ A
  stress : stressNorm D (sliceResidual D smooth) ≤ ENNReal.ofReal T

namespace LinearBounds

theorem force (h : LinearBounds D s A T u) (hD : 0 < D) :
    forceNorm (sliceResidual D h.smooth) ≤ ENNReal.ofReal A :=
  (forceNorm_sliceResidual hD h.smooth).trans (ENNReal.ofReal_le_ofReal h.mass)

private theorem invariant (h : LinearBounds D s A T u) (hD : 0 < D) :
    EquivariantResidual (sliceResidual D h.smooth) :=
  sliceResidual_equivariant hD h.smooth h.equivariant

theorem project (h : LinearBounds D s A T u) (hD : 0 < D) :
    sliceResidual D (smooth_leray h.smooth) = sliceResidual D h.smooth := by
  ext φ
  exact boxPair_leray hD φ h.smooth

theorem mono {s' A' T' : ℝ} (h : LinearBounds D s A T u)
    (hs : s ≤ s') (ha : A ≤ A') (ht : T ≤ T') :
    LinearBounds D s' A' T' u :=
  ⟨h.smooth,h.equivariant,fun x hx => h.outside x (hs.trans_lt hx),h.mass.trans ha,
    h.stress.trans (ENNReal.ofReal_le_ofReal ht)⟩

theorem sum {ι : Type} [Fintype ι] {U : ι → Slice} {A T : ι → ℝ} (hD : 0 < D)
    (hT : ∀ i, 0 ≤ T i) (h : ∀ i, LinearBounds D s (A i) (T i) (U i)) :
    LinearBounds D s (∑ i, A i) (∑ i, T i) (∑ i, U i) := by
  have hs := smoothSlice_sum Finset.univ (w := U) (fun i _ => (h i).smooth)
  refine ⟨hs,equivariant_sum (fun i => (h i).equivariant),?_,?_,?_⟩
  · intro x hx
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (h i).outside x hx
  · exact (Fourier.physicalL1_sum_le hD (fun i => (h i).smooth.integrable)).trans
      (Finset.sum_le_sum fun i _ => (h i).mass)
  refine (stressNorm_le_iff (Finset.sum_nonneg fun i _ => hT i)).mpr fun φ hφ => ?_
  rw [sliceResidual_apply,boxPair_finset D φ (w := U) (fun i _ => (h i).smooth)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (stressNorm_le_iff (hT i)).mp (h i).stress φ hφ)

end LinearBounds

variable {a b σ : ℝ} {R R' S : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ}

namespace MovingCut

private theorem slope_support (m : MovingCut a b σ R R' χ ψ)
    (hS : ContinuousOn S (Icc a b))
    (hc : ∀ t ∈ Icc a b, ∀ x, S t < flatDist x 0 → χ t x = 0) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, S t < flatDist x 0 → ψ t x = 0 := by
  filter_upwards [m.derivative,interior_ae a b] with t hd ht
  have hi := Icc_mem_nhds ht.1 ht.2
  have hs := hS.continuousAt hi
  intro x hx
  refine (hd.2.2.1 x).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [hi,hs.eventually (eventually_lt_nhds hx)] with s h₁ h₂
  exact hc s h₁ x h₂

private theorem linear_support (m : MovingCut a b σ R R' χ ψ)
    (hS : ContinuousOn S (Icc a b)) (h₀ : ∀ t ∈ Icc a b, R t/16 ≤ S t)
    (hs : ∀ t ∈ Icc a b, S t < 1/2)
    (hc : ∀ t ∈ Icc a b, ∀ x, S t < flatDist x 0 → χ t x = 0) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ D ν V x, S t < flatDist x 0 → m.linear D ν V t x = 0 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,m.slope_support hS hc] with t ht hp
  exact fun D ν V => linearInput_outside D ν (m.pos t) (h₀ t ht) (hs t ht)
    (hc t ht) hp _ (V t)

end MovingCut
end CriticalNS.Fourier

end Shard_DampedLinearBounds

section Shard_DampedMovingLinear

/-!
# Realized Time Switch and Bandwise Estimates for the Linear Commutator

The extended radius ensures the bound covers all energy levels on the closed window. In the inactive region, both the field and its time slope
vanish. The support moves along the realized layer 17, and the mass takes the full ball as the input region.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

open Damped CriticalNS.Fourier Chart Radial Pulse Rotations MeasureTheory Set Filter
open scoped Real ENNReal NNReal

variable {E : ℝ → ℝ} {b a c q P Q : ℝ} {K : ℝ≥0}

@[expose] def motionFactor (n : ℕ) (c K : ℝ) := cutMotionCost n * (c^2 * K)

@[expose] def linearForceFactor (n : ℕ) (c K P Q : ℝ) :=
  linearForceCost (layerCutCost n 13 17) (motionFactor n c K) * max Q (π*4/3*P)

@[expose] def linearStressFactor (n : ℕ) (c K P Q : ℝ) :=
  linearStressCost (layerCutCost n 13 17) (motionFactor n c K) * max Q (π*4/3*P)

theorem motionFactor_nonneg (n : ℕ) (c : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ motionFactor n c K :=
  mul_nonneg (cutMotionCost_nonneg n) (mul_nonneg (sq_nonneg _) hK)

private theorem linearForceFactor_nonneg (n : ℕ) (c K P : ℝ) (hQ : 0 ≤ Q) :
    0 ≤ linearForceFactor n c K P Q :=
  mul_nonneg (linearForceCost_nonneg (layerCutCost_nonneg n (by norm_num)))
    (le_max_of_le_left hQ)

theorem linearStressFactor_nonneg (n : ℕ) (c P : ℝ) {K : ℝ} (hK : 0 ≤ K) (hQ : 0 ≤ Q) :
    0 ≤ linearStressFactor n c K P Q :=
  mul_nonneg (linearStressCost_nonneg (layerCutCost_nonneg n (by norm_num))
    (motionFactor_nonneg n c hK)) (le_max_of_le_left hQ)

private theorem moving_linear (n : ℕ) (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (α β : ℝ) :
    let D := b/a
    let R := extendedRadius E c b a q
    let m := moving_cut n hE hc hsmall hb ha hq hδ α β
    ∀ᵐ t ∂volume.restrict (Icc α β), ∀ d, 0 < d → ∀ V : Velocity,
      VelocityBounds D d b P Q (V t) → Equivariant (V t) →
      LinearBounds D (layer n (R t) 17 / D)
        (linearForceFactor n c K P Q * linearForce b (R t) d)
        (linearStressFactor n c K P Q * linearStress b (R t) d)
        (m.linear D (√b)⁻¹ V t) := by
  intro D R m
  let r := relativeRadius D R
  let S (s : ℝ) := layer n (R s) 17 / D
  let χ := movingGate n E c b a q
  let ψ := movingSlope n E c b a q
  have hD : 0 < D := div_pos hb ha
  have hr (t : ℝ) : 0 < R t := by
    have h := extendedRadius_floor hc hb ha hq E t
    exact h.1.trans_le h.2
  have hs (t : ℝ) : R t ≤ D/40 := by
    have h := extendedRadius_upper hE hc hsmall hb ha hδ t
    exact h.1.trans h.2.le
  have h₀ (t : ℝ) : r t/16 ≤ S t :=
    (layer_bounds n (hr t) hD (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
  have ht (t : ℝ) : S t < 1/2 := layer_small n (hr t) (hs t) (by norm_num) (by norm_num)
  have hχ (t : ℝ) (x : Torus) (hx : S t < flatDist x 0) : χ t x = 0 := by
    have he := layerCut_outside n (hr t) hD (by norm_num : (13:ℝ) < 17) x hx
    exact (congrArg (gateTime E b a q t * ·) he).trans (mul_zero _)
  have hR : Continuous R := (extendedRadius_lipschitz hK hc hb ha hq).continuous
  have hS : Continuous S := (continuous_const.mul hR).div_const _
  have hα := m.linear_support hS.continuousOn (fun t _ => h₀ t) (fun t _ => ht t)
    (fun t _ => hχ t)
  have hβ := m.motion_equivariant (fun t _ => movingGate_act n E c b a q t)
  filter_upwards [hα,hβ,ae_restrict_of_ae
    (movingSlope_jet n hE hK hc hsmall hb ha hq hδ)] with t hout heq hψ
  intro d hd V hv he
  have hχ' := movingGate_jet n hE hc hsmall hb ha hq hδ t
  have hR₀ := hr t
  have hr₀ : 0 < R t/D := div_pos hR₀ hD
  have hr' : R t/D < 1/2 := (div_lt_iff₀ hD).mpr (by linarith [hs t])
  have hh := div_le_self hr₀.le (by norm_num : (1:ℝ) ≤ 16)
  have hM := motionFactor_nonneg n c K.coe_nonneg
  have hmass : physicalL1 D (unitLocalMotion hr₀ (χ t) (ψ t) (deriv r t / r t) (V t)) ≤
      (√b)⁻¹ * motionFactor n c K / R t^2 * localBoxMass D (R t/D) (V t) := by
    refine (moving_mass n hD hR₀ hr' hχ' hψ.1 hψ.2 hv.smooth).trans_eq ?_
    rw [Real.rpow_neg hb.le,← Real.sqrt_eq_rpow,motionFactor]
    ring
  have hh' := heq (V t) hv.smooth he
  refine ⟨linearInput_smooth D _ hr₀ hh hr' hχ'.smooth hψ.1.smooth hχ'.outside
    hψ.1.outside hv.smooth _,?_,hout _ _ V,?_,?_⟩
  · exact linearInput_equivariant D _ hr₀ hh hr' hχ'.smooth hχ'.outside
      (movingGate_act n E c b a q t) hv.smooth he hh'
  · exact hv.linear_mass hD hd hb hP hQ hR₀ hr' hχ' hψ.1.smooth hψ.1.outside hM hmass
  exact hv.linear_stress hD hd hb hP hQ hR₀ hr' hχ' hψ.1.smooth hψ.1.outside he
    (movingGate_act n E c b a q t) hh' hM hmass

private theorem moving_linear_off (n : ℕ) (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) (α β : ℝ) {t : ℝ}
    (ht : energyTime E b a t ≤ 2*q) (V H : Velocity) :
    let m := moving_cut n hE hc hsmall hb ha hq hδ α β
    m.localInput V t = 0 ∧ m.projected V t = 0 ∧ m.slope V H t = 0 ∧
    m.projectedSlope V H t = 0 ∧ m.linear (b/a) (√b)⁻¹ V t = 0 := by
  intro m
  obtain ⟨hχ,hψ⟩ := moving_off n hq ht c
  exact m.off hχ hψ _ _ _ _

end CriticalNS.Scale

end Shard_DampedMovingLinear

section Shard_DampedLinearStep

/-!
# Linear Errors Across All Bands Within One Step

The stress sum is free of the band count. The derivative part of the force takes the minimum of the band-counting and geometric-sum bounds.
Both pre- and post-projection equations and temporal differentiation at every spatial point hold on the same full-measure set.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Radial Pulse Rotations MeasureTheory Set Filter Scale
open scoped Real ENNReal NNReal

variable {D b a c q R s α β P Q A T : ℝ} {k n : ℕ}

namespace Scale

@[expose] def linearStressSeries (b R : ℝ) := 22/7 * ((√b)⁻¹ * R^(-(1/4:ℝ)))

@[expose] def linearForceSeries (b R : ℝ) (k : ℕ) :=
  linearStressSeries b R / R +
    min (((k:ℝ)+1) / R) (4 * √(((√b)⁻¹ * R^(-(1/4:ℝ)))/R))

theorem linearStressSeries_nonneg (hb : 0 < b) (hR : 0 < R) : 0 ≤ linearStressSeries b R := by
  unfold linearStressSeries
  positivity

theorem linearForceSeries_nonneg (hb : 0 < b) (hR : 0 < R) (k : ℕ) :
    0 ≤ linearForceSeries b R k := by
  unfold linearForceSeries linearStressSeries
  positivity

private theorem retained_linearForce (hb : 0 < b) (hR : 0 < R) (hD : 0 < D) (k : ℕ) :
    (∑ w : Bands D (wavelength D k), linearForce b R (wavelength D w)) ≤
      linearForceSeries b R k := by
  have hc : (retained D (wavelength D k)).card = k+1 :=
    (Fintype.card_coe _).symm.trans (bands_card hD k)
  rw [Finset.sum_coe_sort _ (fun i => linearForce b R (wavelength D i))]
  have hh := sum_linearForce hb hR hD (retained D (wavelength D k))
  simpa only [hc,Nat.cast_add,Nat.cast_one,linearForceSeries,linearStressSeries] using hh

private theorem retained_linearStress (hb : 0 < b) (hR : 0 < R) (hD : 0 < D) (k : ℕ) :
    (∑ w : Bands D (wavelength D k), linearStress b R (wavelength D w)) ≤
      linearStressSeries b R := by
  rw [Finset.sum_coe_sort _ (fun i => linearStress b R (wavelength D i))]
  exact sum_linearStress hb hR hD _

end Scale

namespace Fourier.LinearBounds

theorem bands {U : Bands D (wavelength D k) → Slice}
    (hD : 0 < D) (hb : 0 < b) (hR : 0 < R) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (h : ∀ w : Bands D (wavelength D k), LinearBounds D s (A * linearForce b R (wavelength D w))
      (T * linearStress b R (wavelength D w)) (U w)) :
    LinearBounds D s (A * linearForceSeries b R k) (T * linearStressSeries b R) (∑ w, U w) := by
  refine (sum hD (fun w : Bands D (wavelength D k) => mul_nonneg hT
    (linearStress_pos hb hR (wavelength_pos hD w)).le) h).mono le_rfl ?_ ?_
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (retained_linearForce hb hR hD k) hA
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (retained_linearStress hb hR hD k) hT

end Fourier.LinearBounds

namespace Damped.TimeCorrection

variable {E : ℝ → ℝ} {K : ℝ≥0} {ρ J : ℝ} {v : Velocity} {F G : ℝ → Residual}
  {hD : 0 < D} {U X Y : Bands D (wavelength D k) → Velocity}

theorem linear_step (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (hX : ∀ w, BoundedPartialsOn (X w) α β) (hab : α ≤ β)
    (he : ∀ t ∈ Icc α β, ∀ w, Equivariant (physicalCurl D (U w t)))
    (n : ℕ) (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (hb : 0 < b) (ha : 0 < a)
    (hq : 0 < q) (hδ : a*q ≤ 1+supEnergy E) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (heq : D = b/a) :
    let R := extendedRadius E c b a q
    let m := moving_cut n hE hc hsmall hb ha hq hδ α β
    let ν := (√b)⁻¹
    let Z := totalVelocity D U
    let H := totalVelocity D X
    ∀ᵐ t ∂volume.restrict (Icc α β),
      LinearBounds D (layer n (R t) 17 / D)
        (linearForceFactor n c K P Q * linearForceSeries b (R t) k)
        (linearStressFactor n c K P Q * linearStressSeries b (R t))
        (m.linear D ν Z t) ∧
      m.slope Z H t - ν • physicalLaplace D (m.localInput Z t) =
        m.localInput (fun s => H s - ν • physicalLaplace D (Z s)) t + m.linear D ν Z t ∧
      m.projectedSlope Z H t - ν • physicalLaplace D (m.projected Z t) =
        m.projected (fun s => H s - ν • physicalLaplace D (Z s)) t + leray (m.linear D ν Z t) ∧
      (∀ x, HasDerivAt (fun s => m.localInput Z s x) (m.slope Z H t x) t) ∧
      (∀ x, HasDerivAt (fun s => m.projected Z s x) (m.projectedSlope Z H t x) t) := by
  subst D
  intro R m ν Z H
  have hz := h.trace_total hX
  have ha₀ := linearForceFactor_nonneg n c K P hQ
  have ht₀ := linearStressFactor_nonneg n c P K.coe_nonneg hQ
  filter_upwards [moving_linear n hE hK hc hsmall hb ha hq hδ hP hQ α β,
    h.linear_sum hX hab m ν,ae_restrict_mem measurableSet_Icc,hz.slope,
    m.linear_projected (b/a) ν hz.smooth hz.slope,(hz.localize m).derivative,
    (hz.projected hab m).derivative] with t hbd hsum ht hxt hp h₁ h₂
  refine ⟨?_,m.linear_raw (b/a) ν ht (hz.smooth t ht) hxt,hp,h₁,h₂⟩
  have hr := extendedRadius_floor hc hb ha hq E t
  have hr₀ : 0 < R t := hr.1.trans_le hr.2
  rw [hsum]
  exact LinearBounds.bands hD hb hr₀ ha₀ ht₀ fun w =>
    hbd _ (wavelength_pos hD w) (fun s => physicalCurl (b/a) (U w s)) (h.zall w ht).2 (he t ht w)

end Damped.TimeCorrection
end CriticalNS

end Shard_DampedLinearStep
