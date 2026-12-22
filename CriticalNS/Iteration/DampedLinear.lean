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

open CriticalNS.Fourier MeasureTheory Set Filter Metric CriticalNS.Scheme
open scoped Topology NNReal Real

namespace CriticalNS

open Damped Chart

/-!
## Moving Localization Preserves Temporal Lipschitz Regularity of All Orders

Spatial derivatives are distributed termwise between the density and the input, followed by a zeroth-order temporal difference estimate.
Only single-step regularity is treated here, so constants may depend on the step.
-/

section

open Bogovskii
open scoped ContDiff

variable {I : Set ℝ} {a b σ : ℝ} {R R' : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ} {V : Velocity}

namespace Bogovskii

private theorem weighted_dirs_time_control {F G : ℝ → Vec → ℝ}
    (hF : ∀ l : List Axis, TimeControl I (fun s => dirs (l.map Hill.axis) (F s)))
    (hG : ∀ l : List Axis, TimeControl I (fun s => dirs (l.map Hill.axis) (G s)))
    (hf : ∀ s ∈ I, ContDiff ℝ ∞ (F s)) (hg : ∀ s ∈ I, ContDiff ℝ ∞ (G s))
    (h₀ : ∀ s ∈ I, tsupport (F s) ⊆ closedBall 0 (1 / 2))
    (h₁ : ∀ s ∈ I, tsupport (G s) ⊆ closedBall 0 (1 / 2)) (l : List Axis) :
    TimeControl I (fun s => dirs (l.map Hill.axis) (weighted id (F s) (G s) id)) := by
  induction l using List.reverseRec generalizing F G with
  | nil =>
    exact weighted_time_control (hF []) (hG []) (fun s hs => (hf s hs).continuous)
      (fun s hs => (hg s hs).continuous) h₀ h₁
  | append_singleton l j ih =>
    have hc {U : ℝ → Vec → ℝ} (hU : ∀ k : List Axis, TimeControl I (fun s => dirs (k.map Hill.axis) (U s)))
        (k : List Axis) : TimeControl I (fun s => dirs (k.map Hill.axis) (dir (Hill.axis j) (U s))) := by
      simpa only [List.map_append, List.map_singleton, dirs_append, dirs_cons, dirs_nil] using hU (k ++ [j])
    refine ((ih (G := fun s => dir (Hill.axis j) (G s)) hF (hc hG) hf (fun s hs => contDiff_dir _ (hg s hs))
        h₀ (fun s hs => (tsupport_dir _ _).trans (h₁ s hs))).add
      (ih (F := fun s => dir (Hill.axis j) (F s)) (hc hF) hG (fun s hs => contDiff_dir _ (hf s hs)) hg
        (fun s hs => (tsupport_dir _ _).trans (h₀ s hs)) h₁)).congr fun s hs x => ?_
    rw [List.map_append, List.map_singleton, dirs_append, dirs_cons, dirs_nil,
      dirs_dir_weighted (hf s hs) (hg s hs) (h₀ s hs) (h₁ s hs) contDiff_id contDiff_id, Pi.add_apply]

private theorem curlAdj_dirs_time_control {F : ℝ → Vec → ℝ} {G : ℝ → Vec → Vec}
    (hF : ∀ l : List Axis, TimeControl I (fun s => dirs (l.map Hill.axis) (F s)))
    (hG : ∀ l : List Axis, TimeControl I (fun s => dirs (l.map Hill.axis) (G s)))
    (hf : ∀ s ∈ I, ContDiff ℝ ∞ (F s)) (hg : ∀ s ∈ I, ContDiff ℝ ∞ (G s))
    (h₀ : ∀ s ∈ I, tsupport (F s) ⊆ closedBall 0 (1 / 2))
    (h₁ : ∀ s ∈ I, tsupport (G s) ⊆ closedBall 0 (1 / 2)) (l : List Axis) :
    TimeControl I (fun s => dirs (l.map Hill.axis) (curlAdj (F s) (G s))) := by
  have he (i : Axis) := weighted_dirs_time_control (G := fun s x => G s x i) hF
    (fun k => ((hG k).coord i).congr fun s hs x => by rw [dirs_coord (hg s hs)])
    hf (fun s hs => (contDiff_piLp 2).mp (hg s hs) i) h₀ (fun s hs => (tsupport_coord _ i).trans (h₁ s hs)) l
  exact TimeControl.of_coords fun i => (((he (i + 1)).coord (i + 2)).sub ((he (i + 2)).coord (i + 1))).congr
    fun s hs x => by rw [dirs_curlAdj_apply (hf s hs) (hg s hs) (h₀ s hs) (h₁ s hs)]

end Bogovskii

namespace Fourier

private theorem smooth_mul_pair {f g : Torus → ℝ} (hf : SmoothScalar f) (hg : SmoothScalar g) :
    SmoothScalar (fun x => f x * g x) := ContDiff.mul hf hg

private theorem mul_partials_control (hχ : ∀ l, TimeControl I (fun s => partials l (χ s)))
    (hψ : ∀ l, TimeControl I (fun s => partials l (ψ s)))
    (hf : ∀ s ∈ I, SmoothScalar (χ s)) (hg : ∀ s ∈ I, SmoothScalar (ψ s)) (l : List Axis) :
    TimeControl I (fun s => partials l (fun x => χ s x * ψ s x)) := by
  induction l using List.reverseRec generalizing χ ψ with
  | nil => exact (hχ []).mul (hψ [])
  | append_singleton l j ih =>
    have hsh {u : ℝ → Torus → ℝ} (hu : ∀ k, TimeControl I (fun s => partials k (u s))) (k : List Axis) :
        TimeControl I (fun s => partials k (partialX j (u s))) := by
      simpa only [partials_append, partials_cons, partials_nil] using hu (k ++ [j])
    refine ((ih (χ := fun s => partialX j (χ s)) (hsh hχ) hψ (fun s hs => (hf s hs).partialX j) hg).add
      (ih (ψ := fun s => partialX j (ψ s)) hχ (hsh hψ) hf (fun s hs => (hg s hs).partialX j))).congr fun s hs x => ?_
    have he : partialX j (fun y => χ s y * ψ s y) =
        (fun y => partialX j (χ s) y * ψ s y) + (fun y => χ s y * partialX j (ψ s) y) :=
      funext (partialX_mul (hf s hs) (hg s hs) j)
    rw [partials_append, partials_cons, partials_nil, he,
      partials_add (smooth_mul_pair ((hf s hs).partialX j) (hg s hs)) (smooth_mul_pair (hf s hs) ((hg s hs).partialX j)),
      Pi.add_apply]

namespace MovingCut

theorem lipschitz (h : MovingCut a b σ R R' χ ψ) (hl : TimeLipschitzOn V a b)
    (hs : ∀ s ∈ Icc a b, SmoothSlice (V s)) : TimeLipschitzOn (h.localInput V) a b := by
  have hctrl (l : List Axis) : TimeControl (Icc a b) (fun s => partialsSlice l (h.localInput V s)) := by
    obtain ⟨_, hr⟩ := h.lip
    have hV := hl.control hs
    have hcomp (i : Axis) (k : List Axis) : TimeControl (Icc a b) (fun t => partials k (fun x => V t x i)) :=
      ((hV k).coord i).congr fun _ _ x => partialsSlice_apply _ _ x i
    have hA : TimeControl (Icc a b) (fun s => partialsSlice l (fun x => χ s x • V s x)) :=
      TimeControl.of_coords fun i => (mul_partials_control h.control (hcomp i) h.smooth (fun s h' => hs s h' i) l).congr
        fun s _ x => by simp only [partialsSlice_apply, PiLp.smul_apply, smul_eq_mul]
    have hf s h' := cutoffCross_smooth (h.smooth s h') (hs s h')
    have hm s h' := cutoffCross_outside (h.support s h') (V s)
    have hcc (k : List Axis) : TimeControl (Icc a b) (fun s => partialsSlice k (cutoffCross (χ s) (V s))) := by
      have he (i j : Axis) := mul_partials_control (hcomp i)
        (fun m => by simpa only [partials_append, partials_cons, partials_nil] using h.control (m ++ [j]))
        (fun s h' => hs s h' i) (fun s h' => (h.smooth s h').partialX j) k
      exact TimeControl.of_coords fun i => ((he (i + 1) (i + 2)).sub (he (i + 2) (i + 1))).congr fun s h' x => by
        simp only [partialsSlice_apply, cutoffCross_apply]
        exact (congrFun (partials_sub (smooth_mul_pair (hs s h' (i + 1)) ((h.smooth s h').partialX (i + 2)))
          (smooth_mul_pair (hs s h' (i + 2)) ((h.smooth s h').partialX (i + 1))) k) x).symm
    have hcl (k : List Axis) :
        TimeControl (Icc a b) (fun s => dirs (k.map Hill.axis) (compactVectorLift (cutoffCross (χ s) (V s)))) :=
      (compactVectorLift_control (hcc k)).congr fun s h' x => by
        ext i
        rw [← congrFun (dirs_coord (compactVectorLift_smooth h.small (hf s h') (hm s h')) _ i) x]
        change compactLift (fun y => partialsSlice k (cutoffCross (χ s) (V s)) y i) x =
          dirs _ (compactLift (fun y => cutoffCross (χ s) (V s) y i)) x
        rw [← coordDerivs_eq_dirs, coordDerivs_compactLift h.small (hf s h' i) (component_outside (hm s h') i)]
        simp only [partialsSlice_apply]
    have hB : TimeControl (Icc a b) (fun s => partialsSlice l (unitCurlAdj (h.pos s) (cutoffCross (χ s) (V s)))) := by
      have hc s h' := compactVectorLift_smooth h.small (hf s h') (hm s h')
      refine ((curlAdj_dirs_time_control (fun k => density_derivatives_control h.pos hr h.radius (k.map Hill.axis))
        hcl (fun s _ => density_smooth (h.pos s)) hc
        (fun s h' => (density_tsupport (h.pos s)).subset.trans (closedBall_subset_closedBall ((h.radius s h').trans h.small.le)))
        (fun s h' => (compactVectorLift_support (hm s h')).trans (closedBall_subset_closedBall h.small.le)) l).comp rep).congr
        fun s h' x => ?_
      have hu := curlAdj_lift_support (h.pos s) (h.radius s h') (hm s h')
      have hg := contDiff_curlAdj (density_smooth (h.pos s)) (hc s h') (density_tsupport (h.pos s)).subset
        (compactVectorLift_support (hm s h'))
      rw [unitCurlAdj_eq_period (h.pos s) (h.radius s h') h.small (hm s h'), partialsSlice_period h.small hu hg,
        period_eq_rep h.small ((support_coordDerivs _ _).trans hu), coordDerivs_eq_dirs]
    refine (hA.add hB).congr fun s h' x => ?_
    have hg : SmoothSlice (fun y => χ s y • V s y) := fun i => ContDiff.mul (h.smooth s h') (hs s h' i)
    exact (congrFun (partialsSlice_add hg (unitCurlAdj_smooth (h.pos s) (h.radius s h') h.small (hf s h') (hm s h')) l) x).symm
  choose C _ hC using hctrl
  exact fun k => ⟨(words k).sup C, fun l hh x => (hC l x).weaken (Finset.le_sup (f := C) (mem_words.mpr hh))⟩

end MovingCut
end Fourier

end

/-!
## Primitives After Moving Cutoff

Pointwise Lipschitz functions of time are recovered from their left-endpoint values and derivatives. For derivatives in the space of continuous functions,
difference quotients converge uniformly across all spatial points on the same full-measure set of times.
-/

section

variable {a b σ : ℝ} {R R' : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ} {V H : Velocity}

namespace Damped

theorem TimeControl.primitive (hv : TimeControl (Icc a b) V) (hab : a ≤ b) (h₀ : V a = 0)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => V s x) (H t x) t) (x : Torus) :
    TimePrimitive (fun t => V t x) (fun t => H t x) a b := by
  obtain ⟨C, _, hl⟩ := hv
  refine TimePrimitive.of_components fun i => ?_
  have hlip : LipschitzOnWith C (fun t => V t x i) (Icc a b) := lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht => by
    rw [dist_eq_norm_sub]
    exact (PiLp.norm_apply_le (V s x - V t x) i).trans ((dist_eq_norm_sub _ _).symm.trans_le ((hl x).dist_le_mul s hs t ht))
  have hf t (ht : t ∈ Icc a b) : AbsolutelyContinuousOnInterval (fun s => V s x i) a t :=
    LipschitzOnWith.absolutelyContinuousOnInterval (hlip.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2))
  refine (show TimePrimitive (fun s => V s x i) (deriv fun s => V s x i) a b from
    ⟨by rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hf b ⟨hab, le_rfl⟩).intervalIntegrable_deriv,
      fun t ht => by rw [← intervalIntegral.integral_of_le ht.1, (hf t ht).integral_deriv_eq_sub, h₀]; simp⟩).congr
    (fun _ _ => rfl) (hd.mono fun t h => ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (h x)).deriv)

theorem TimeControl.strong_derivative (hv : TimeControl (Icc a b) V) (hab : a ≤ b)
    (hs : ∀ t ∈ Icc a b, Continuous (V t)) (hh : ∀ᵐ t ∂volume.restrict (Icc a b), Continuous (H t))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => V s x) (H t x) t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt (sliceMap V) (sliceMap H t) t := by
  have hc := hs a ⟨le_rfl, hab⟩
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hq := hv.sub (TimeControl.const fun x => hM x (mem_univ _))
  have ⟨C, _, hl⟩ := hq
  have hd' : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => V s x - V a x) (H t x) t :=
    hd.mono fun _ h x => (h x).sub_const _
  have hp : TimePrimitive (sliceMap fun t x => V t x - V a x) (sliceMap H) a b :=
    timePrimitive_sliceMap (fun t ht => (hs t ht).sub hc) hh
      (TimeControl.primitive (V := fun t x => V t x - V a x) hq hab (by ext x; simp) hd') (C := C) <| by
      filter_upwards [MovingCut.interior_ae a b, hd'] with t ht hd₀ x
      rw [← (hd₀ x).deriv]; exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) (hl x)
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mpr (hp.derivative hab), MovingCut.interior_ae a b] with t ht hm
  refine (ht.add_const (sliceMap V a)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hm.1 hm.2] with s hs'
  exact ContinuousMap.ext fun x => by
    rw [ContinuousMap.add_apply, sliceMap_apply (hs s hs'), sliceMap_apply hc, sliceMap_apply ((hs s hs').sub hc), sub_add_cancel]

end Damped

namespace Fourier.MovingCut

theorem initial (h : MovingCut a b σ R R' χ ψ) (h₀ : V a = 0) : h.localInput V a = 0 := by
  rw [localInput, h₀, unitLocal_zero]

theorem primitive (h : MovingCut a b σ R R' χ ψ) (hab : a ≤ b) (h₀ : V a = 0)
    (hv : TimeControl (Icc a b) V) (hs : ∀ s ∈ Icc a b, SmoothSlice (V s))
    (hh : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => V s x) (H t x) t) (x : Torus) :
    TimePrimitive (fun t => h.localInput V t x) (fun t => h.slope V H t x) a b :=
  (h.input_control hv hs).primitive hab (h.initial h₀) (h.hasDeriv hv hs hh hd) x

end Fourier.MovingCut

end

/-!
## Leray Projection Preserves Locally Uniform Limits of Time Difference Quotients

Send the uniform norm U of the error to zero while requiring only a uniform bound W on the curl. Fixing an arbitrary
small cutoff radius r, the low-frequency part converges at rate U, and the high-frequency bound 2 r C W vanishes as r → 0.
This argument uses only local hypotheses at the time of the difference quotient, without temporal continuity of the slope.
-/

section

variable {a b t D W : ℝ} {V H : Velocity} {u : Slice}

namespace Fourier

private theorem leray_derivAt (hD : 0 < D) (hs : ∀ᶠ s in 𝓝 t, SmoothSlice (V s)) (hu : SmoothSlice (H t))
    (hd : HasDerivAt (sliceMap V) (sliceMap H t) t)
    (hw : ∀ᶠ s in 𝓝[≠] t, ∀ x, ‖physicalCurl D (slope V t s) x‖ ≤ W) :
    HasDerivAt (sliceMap fun s => leray (V s)) (sliceMap (fun s => leray (H s)) t) t := by
  let U (s : ℝ) := ‖slope (sliceMap V) t s - sliceMap H t‖
  have hU : Tendsto U (𝓝[≠] t) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hd.tendsto_slope
  have ht := hs.self_of_nhds; have hs' := hs.filter_mono (nhdsWithin_le_nhds (s := {t}ᶜ))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (smooth_physicalCurl hu D).continuous.continuousOn
  refine hasDerivAt_iff_tendsto_slope.mpr (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  have h₀ : Tendsto (fun r : ℝ => 2 * r * (curlBandCost * (W + M))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (a := 0) (s := Ioi (0 : ℝ)) tendsto_id).const_mul (2 : ℝ)).mul_const _
  obtain ⟨r, hr, hrD, hW⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds hD).filter_mono nhdsWithin_le_nhds).and (h₀.eventually (eventually_lt_nhds (half_pos hε))))).exists
  have hg : Tendsto (fun s => lerayLog D r (U s) (W + M)) (𝓝[≠] t) (𝓝 (2 * r * (curlBandCost * (W + M)))) := by
    simpa only [lerayLog, mul_zero, zero_add] using
      (((hU.const_mul lerayBandCost).const_mul (1 + Real.log (D / r) / Real.log 2)).add_const _)
  filter_upwards [hs', hw, hg.eventually (eventually_lt_nhds hW)] with s hh hw' hlog
  rw [dist_eq_norm_sub]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun x => ?_) (half_lt_self hε)
  rw [ContinuousMap.sub_apply, slope_def_module, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    sliceMap_apply (smooth_leray hh).continuous, sliceMap_apply (smooth_leray ht).continuous,
    sliceMap_apply (smooth_leray hu).continuous]
  have hsm : SmoothSlice (slope V t s) := by rw [slope_def_module]; exact (hh.sub ht).smul _
  have herr : leray (slope V t s - H t) = slope (fun r => leray (V r)) t s - leray (H t) := by
    rw [slope_def_module, slope_def_module, leray_sub ((hh.sub ht).smul _) hu, leray_smul (hh.sub ht), leray_sub hh ht]
  rw [show (s - t)⁻¹ • (leray (V s) x - leray (V t) x) - leray (H t) x = leray (slope V t s - H t) x by
    rw [herr, slope_def_module]; rfl]
  refine (leray_point_log hr hrD.le (hsm.sub hu) (fun y => ?_) (fun y => ?_) x).trans hlog.le
  · have he := ContinuousMap.norm_coe_le_norm (slope (sliceMap V) t s - sliceMap H t) y
    rw [ContinuousMap.sub_apply, slope_def_module, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      sliceMap_apply hh.continuous, sliceMap_apply ht.continuous, sliceMap_apply hu.continuous] at he
    exact he
  · rw [physicalCurl_sub hsm hu, Pi.sub_apply]; exact (norm_sub_le _ _).trans (add_le_add (hw' y) (hM y (mem_univ _)))

end Fourier

namespace Damped

private theorem TimeLipschitzOn.curl_increment (hl : TimeLipschitzOn V a b) (hs : ∀ t ∈ Icc a b, SmoothSlice (V t)) :
    ∃ C : ℝ≥0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x, ‖physicalCurl 1 (V s - V t) x‖ ≤ C * dist s t := by
  obtain ⟨C, hC⟩ := hl 1
  refine ⟨3 * C, fun s hs' t ht' x => ?_⟩
  rw [physicalCurl, inv_one, one_smul]
  refine (norm_curlX_le _ _).trans ?_
  calc _ ≤ ∑ _ : Axis, (C : ℝ) * dist s t := Finset.sum_le_sum fun i _ => by
        change ‖partialsSlice [i] (V s - V t) x‖ ≤ _
        rw [partialsSlice_sub (hs s hs') (hs t ht'), Pi.sub_apply, ← dist_eq_norm_sub]
        exact (hC [i] le_rfl x).dist_le_mul s hs' t ht'
    _ = _ := by simp [Axis, mul_assoc]

theorem TimeLipschitzOn.leray (hl : TimeLipschitzOn V a b) (hs : ∀ t ∈ Icc a b, SmoothSlice (V t)) :
    TimeLipschitzOn (fun t => Fourier.leray (V t)) a b := by
  have hpart (j : List Axis) : ∃ C : ℝ≥0, ∀ x, LipschitzOnWith C (fun s => Fourier.leray (partialsSlice j (V s)) x) (Icc a b) := by
    have hlj : TimeLipschitzOn (fun t => partialsSlice j (V t)) a b := fun k => by
      obtain ⟨C, hC⟩ := hl (k + j.length)
      exact ⟨C, fun l hl' x => by simpa only [partialsSlice_append] using hC (l ++ j) (by rw [List.length_append]; omega) x⟩
    obtain ⟨C, hC⟩ := hlj.curl_increment fun t ht => smooth_partialsSlice (hs t ht) j
    have := curlBandCost_nonneg
    refine ⟨(1 / 2 * (curlBandCost * C)).toNNReal, fun x => lipschitzOnWith_iff_dist_le_mul.mpr fun s hs' t ht' => ?_⟩
    have hst := (smooth_partialsSlice (hs s hs') j).sub (smooth_partialsSlice (hs t ht') j)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hst.continuous.continuousOn
    rw [dist_eq_norm_sub, ← Pi.sub_apply, ← leray_sub (smooth_partialsSlice (hs s hs') j) (smooth_partialsSlice (hs t ht') j)]
    exact ((leray_point one_pos hst (fun y => hM y (mem_univ _)) (hC s hs' t ht') x).trans
      (lerayPrice_le_curl one_pos ((norm_nonneg _).trans (hM 0 (mem_univ _))) (by positivity))).trans_eq
      (by rw [Real.coe_toNNReal _ (by positivity)]; ring)
  choose C hC using hpart
  exact fun k => ⟨(words k).sup C, fun l hh x => lipschitzOnWith_iff_dist_le_mul.mpr fun s hs' t ht' => by
    rw [partialsSlice_leray (hs s hs'), partialsSlice_leray (hs t ht')]
    exact ((hC l x).weaken (Finset.le_sup (f := C) (mem_words.mpr hh))).dist_le_mul s hs' t ht'⟩

private theorem TimeLipschitzOn.leray_derivative (hl : TimeLipschitzOn V a b) (hab : a ≤ b)
    (hs : ∀ t ∈ Icc a b, SmoothSlice (V t)) (hh : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => V s x) (H t x) t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => Fourier.leray (V s) x) (Fourier.leray (H t) x) t := by
  have hstrong := (hl.control hs []).strong_derivative hab (fun t ht => (hs t ht).continuous)
    (hh.mono fun _ ht => ht.continuous) hd
  obtain ⟨B, hB⟩ := hl.curl_increment hs
  filter_upwards [hstrong, hh, MovingCut.interior_ae a b] with t hd' hh' ht x
  have hslope : ∀ᶠ s in 𝓝[≠] t, ∀ y, ‖physicalCurl 1 (slope V t s) y‖ ≤ B := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), eventually_mem_nhdsWithin] with s hs' hne y
    have hs₀ : ‖s - t‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    rw [slope_def_module, physicalCurl_smul ((hs s hs').sub (hs t (Ioo_subset_Icc_self ht))),
      Pi.smul_apply, norm_smul, norm_inv]
    exact (mul_le_mul_of_nonneg_left (hB s hs' t (Ioo_subset_Icc_self ht) y) (by positivity)).trans_eq
      (by rw [dist_eq_norm_sub, mul_left_comm, inv_mul_cancel₀ hs₀, mul_one])
  have hld := leray_derivAt one_pos ((show ∀ᶠ s in 𝓝 t, s ∈ Icc a b from Icc_mem_nhds ht.1 ht.2).mono hs) hh' hd' hslope
  have he := (ContinuousMap.evalCLM ℝ (M := Vec) x).hasFDerivAt.comp_hasDerivAt t hld
  rw [show (ContinuousMap.evalCLM ℝ (M := Vec) x) (sliceMap (fun s => Fourier.leray (H s)) t) = Fourier.leray (H t) x
    from sliceMap_apply (smooth_leray hh').continuous x] at he
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs'
  exact (sliceMap_apply (V := fun r => Fourier.leray (V r)) (smooth_leray (hs s hs')).continuous x).symm

end Damped

end

/-!
## Moving Localization of the Time Correction

Take time derivatives across all spatial points on a single full-measure set. Exact primitives on the closed interval are preserved
both before and after projection, without introducing additional temporal atoms either bandwise or in the total sum.
-/

section

variable {a b σ : ℝ} {R R' : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ} {V H : Velocity}

namespace Fourier.MovingCut

@[expose] def projected (m : MovingCut a b σ R R' χ ψ) (V : Velocity) (t : ℝ) : Slice := leray (m.localInput V t)

@[expose] def projectedSlope (m : MovingCut a b σ R R' χ ψ) (V H : Velocity) (t : ℝ) : Slice := leray (m.slope V H t)

private theorem localInput_sum {ι : Type*} [Fintype ι] {Z : ι → Velocity} (m : MovingCut a b σ R R' χ ψ)
    {t : ℝ} (ht : t ∈ Icc a b) (hs : ∀ i, SmoothSlice (Z i t)) :
    m.localInput (fun s => ∑ i, Z i s) t = ∑ i, m.localInput (Z i) t :=
  unitLocal_sum (m.pos t) (m.radius t ht) m.small (m.smooth t ht) (m.support t ht) Finset.univ (V := fun i => Z i t)
    fun i _ => hs i

theorem projected_sum {ι : Type*} [Fintype ι] {Z : ι → Velocity} (m : MovingCut a b σ R R' χ ψ)
    {t : ℝ} (ht : t ∈ Icc a b) (hs : ∀ i, SmoothSlice (Z i t)) :
    m.projected (fun s => ∑ i, Z i s) t = ∑ i, m.projected (Z i) t := by
  rw [projected, m.localInput_sum ht hs]; exact leray_sum _ fun i _ => m.smooth_input ht (hs i)

end Fourier.MovingCut

namespace Damped

structure TimeTrace (V H : Velocity) (a b : ℝ) : Prop where
  smooth : ∀ t ∈ Icc a b, SmoothSlice (V t)
  slope : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t)
  lip : TimeLipschitzOn V a b
  derivative : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => V s x) (H t x) t

namespace TimeTrace

theorem control (h : TimeTrace V H a b) : TimeControl (Icc a b) V := h.lip.control h.smooth []

theorem strong_derivative (h : TimeTrace V H a b) (hab : a ≤ b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt (sliceMap V) (sliceMap H t) t :=
  h.control.strong_derivative hab (fun t ht => (h.smooth t ht).continuous)
    (h.slope.mono fun _ ht => ht.continuous) h.derivative

theorem primitive (h : TimeTrace V H a b) (hab : a ≤ b) (h₀ : V a = 0) (x : Torus) :
    TimePrimitive (fun t => V t x) (fun t => H t x) a b := h.control.primitive hab h₀ h.derivative x

theorem leray (h : TimeTrace V H a b) (hab : a ≤ b) :
    TimeTrace (fun t => Fourier.leray (V t)) (fun t => Fourier.leray (H t)) a b :=
  ⟨fun t ht => smooth_leray (h.smooth t ht), h.slope.mono fun _ ht => smooth_leray ht,
    h.lip.leray h.smooth, h.lip.leray_derivative hab h.smooth h.slope h.derivative⟩

theorem localize (h : TimeTrace V H a b) (m : MovingCut a b σ R R' χ ψ) :
    TimeTrace (m.localInput V) (m.slope V H) a b :=
  ⟨fun t ht => m.smooth_input ht (h.smooth t ht), m.smooth_slope h.smooth h.slope,
    m.lipschitz h.lip h.smooth, m.hasDeriv h.control h.smooth h.slope h.derivative⟩

theorem projected (h : TimeTrace V H a b) (hab : a ≤ b) (m : MovingCut a b σ R R' χ ψ) :
    TimeTrace (m.projected V) (m.projectedSlope V H) a b := (h.localize m).leray hab

theorem moving (h : TimeTrace V H a b) (hab : a ≤ b) (h₀ : V a = 0) (m : MovingCut a b σ R R' χ ψ) :
    TimeTrace (m.localInput V) (m.slope V H) a b ∧ TimeTrace (m.projected V) (m.projectedSlope V H) a b ∧
    (∀ x, TimePrimitive (fun t => m.localInput V t x) (fun t => m.slope V H t x) a b) ∧
    (∀ x, TimePrimitive (fun t => m.projected V t x) (fun t => m.projectedSlope V H t x) a b) :=
  ⟨h.localize m, h.projected hab m, (h.localize m).primitive hab (m.initial h₀),
    (h.projected hab m).primitive hab (by rw [MovingCut.projected, m.initial h₀]; exact leray_const 0)⟩

private theorem unique_slope_sum {ι : Type*} [Fintype ι] {Z X : ι → Velocity}
    (h : TimeTrace V H a b) (hZ : ∀ i, TimeTrace (Z i) (X i) a b) (he : ∀ t ∈ Icc a b, V t = ∑ i, Z i t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), H t = ∑ i, X i t := by
  filter_upwards [h.derivative, ae_all_iff.mpr fun i => (hZ i).derivative, MovingCut.interior_ae a b] with t hV hW ht
  funext x; rw [Finset.sum_apply]
  refine (hV x).unique ((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hW i x)).congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs; rw [he s hs, Finset.sum_apply]

end TimeTrace

variable {L B ρ P Q K : ℝ} {hL : 0 < L} {n : ℕ} {v : Velocity}
  {F G : ℝ → Residual} {U X E : Bands L (wavelength L n) → Velocity}

namespace TimeCorrection

variable [CriticalNS.Scale.Exponents]

theorem trace_band (h : TimeCorrection hL n B ρ P Q K a b v F G U X E)
    (hX : ∀ w, BoundedPartialsOn (X w) a b) (w : Bands L (wavelength L n)) :
    TimeTrace (fun s => physicalCurl L (U w s)) (fun s => physicalCurl L (X w s)) a b :=
  ⟨fun t ht => smooth_physicalCurl ((h.evolution w).smooth t ht) L,
    (h.evolution w).slope.mono fun _ ht => smooth_physicalCurl ht L,
    ((h.regularity hX).1 w).2, (h.simultaneous hX).mono fun _ ht => (ht w).value⟩

theorem trace_total (h : TimeCorrection hL n B ρ P Q K a b v F G U X E)
    (hX : ∀ w, BoundedPartialsOn (X w) a b) : TimeTrace (totalVelocity L U) (totalVelocity L X) a b := by
  obtain ⟨_, hB, hT, hV⟩ := h.regularity hX
  have hS : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (totalVelocity L X t) :=
    (ae_all_iff.mpr fun w => (h.evolution w).slope).mono fun _ ht => smooth_totalVelocity L ht
  exact ⟨hV.smooth, hS, hT, (simultaneous_time_derivative hV.smooth hS h.primitive hB).mono fun _ ht => ht.value⟩

theorem moving_sum (h : TimeCorrection hL n B ρ P Q K a b v F G U X E)
    (hX : ∀ w, BoundedPartialsOn (X w) a b) (hab : a ≤ b) (m : MovingCut a b σ R R' χ ψ) :
    let z := fun w s => physicalCurl L (U w s); let Y := fun w s => physicalCurl L (X w s)
    let Z := totalVelocity L U; let T := totalVelocity L X
    (∀ t ∈ Icc a b, m.localInput Z t = ∑ w, m.localInput (z w) t) ∧
    (∀ t ∈ Icc a b, m.projected Z t = ∑ w, m.projected (z w) t) ∧
    ∀ᵐ t ∂volume.restrict (Icc a b),
      m.slope Z T t = ∑ w, m.slope (z w) (Y w) t ∧ m.motion Z t = ∑ w, m.motion (z w) t ∧
      m.projectedSlope Z T t = ∑ w, m.projectedSlope (z w) (Y w) t := by
  intro z Y Z T
  have ha t (ht : t ∈ Icc a b) := m.localInput_sum (Z := z) ht fun w => (h.trace_band hX w).smooth t ht
  have hb t (ht : t ∈ Icc a b) := m.projected_sum (Z := z) ht fun w => (h.trace_band hX w).smooth t ht
  refine ⟨ha, hb, ?_⟩
  filter_upwards [((h.trace_total hX).localize m).unique_slope_sum (fun w => (h.trace_band hX w).localize m) ha,
    ((h.trace_total hX).projected hab m).unique_slope_sum (fun w => (h.trace_band hX w).projected hab m) hb,
    ae_restrict_mem measurableSet_Icc, ae_all_iff.mpr fun w => (h.trace_band hX w).slope] with t he hp ht hh
  refine ⟨he, ?_, hp⟩
  change m.localInput T t + m.motion Z t = ∑ w, (m.localInput (Y w) t + m.motion (z w) t) at he
  rw [Finset.sum_add_distrib, ← m.localInput_sum (Z := Y) ht hh] at he; exact add_left_cancel he

end TimeCorrection
end Damped

end

/-!
## Testing Local Errors Against Pressure Projections

Pre-projection support yields a stress bound proportional to radius times mass. Only equivariance of the tested total field is required.
Even if individual directional commutators fail to be equivariant, spatial integration by parts still applies to the same averaged test.
-/

section

open Pulse Rotations
open scoped RealInnerProductSpace ENNReal

variable {a b σ D : ℝ} {R R' : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ} {V H : Velocity} {u : Slice}

namespace Fourier

private theorem MovingCut.motion_equivariant (m : MovingCut a b σ R R' χ ψ)
    (he : ∀ t ∈ Icc a b, ∀ g : Gamma, ∀ x, χ t (act g x) = χ t x) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ u, SmoothSlice u → Equivariant u →
      Equivariant (unitLocalMotion (m.pos t) (χ t) (ψ t) (R' t / R t) u) := by
  obtain ⟨_, hR⟩ := m.lip
  filter_upwards [m.derivative, MovingCut.interior_ae a b] with t ht hi u hu heq
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuous.continuousOn
  have hz : SmoothSlice 0 := fun _ => contDiff_const
  have hd (x : Torus) : HasDerivAt (fun s => unitLocal (m.pos s) (χ s) u x)
      (unitLocalMotion (m.pos t) (χ t) (ψ t) (R' t / R t) u x) t := by
    have h := unitLocal_time_deriv hi m.pos hR m.radius m.small (TimeControl.const fun y => hM y (mem_univ _))
      (fun _ _ => hu) (fun j => m.control [j]) m.smooth m.support hz ht.2.1 ht.1
      (fun y => hasDerivAt_const _ (u y)) ht.2.2.1 ht.2.2.2 x
    rwa [unitLocal_zero, Pi.zero_apply, zero_add] at h
  intro g x
  refine (hd (act g x)).unique (((rotate g).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hd x)).congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds hi.1 hi.2] with s hs
  exact unitLocal_equivariant _ (m.smooth s hs) (he s hs) heq g x

private theorem diffusionInput_equivariant {r : ℝ} {φ : Torus → ℝ} (D : ℝ) (hr : 0 < r) (h₀ : r / 16 ≤ b)
    (hb : b < 1 / 2) (hφ : SmoothScalar φ) (hc : ∀ x, b < flatDist x 0 → φ x = 0)
    (ha : ∀ g : Gamma, ∀ x, φ (act g x) = φ x) (hu : SmoothSlice u) (he : Equivariant u) :
    Equivariant (diffusionInput D hr φ u) := by
  have heqLap {v : Slice} (hv : SmoothSlice v) (hev : Equivariant v) : Equivariant (physicalLaplace D v) :=
    (equivariant_iff_push _).mpr fun g => by rw [← physicalLaplace_push hv, (equivariant_iff_push _).mp hev]
  have h₁ := heqLap (unitLocal_smooth hr h₀ hb hφ hc hu) (unitLocal_equivariant hr hφ ha he)
  have h₂ := unitLocal_equivariant hr hφ ha (heqLap hu he)
  intro g x; rw [diffusionInput, Pi.sub_apply, Pi.sub_apply, h₁, h₂, map_sub]

private theorem sliceResidual_equivariant (hD : 0 < D) (hu : SmoothSlice u) (he : Equivariant u) :
    EquivariantResidual (sliceResidual D hu) := fun g => by
  rw [sliceResidual, pushResidual_force_box hD hu]; ext φ
  rw [forceAction_apply, forceAction_apply, (equivariant_iff_push _).mp he]

private theorem boxPair_average_local (hD : 0 < D) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    {φ : SpatialTest} (hφ : ‖stressTest D φ‖ ≤ 1) : |boxPair D (averageTest φ) u| ≤ D * b * physicalL1 D u := by
  rw [boxPair, physicalL1_boxVolume hD, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    ((smooth_integrable_finite hu).norm.const_mul _) (.of_forall fun x => ?_))
  by_cases hx : b < flatDist x 0
  · simp [hs x hx]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((averageTest_bound hD hφ x).trans (mul_le_mul_of_nonneg_left (le_of_not_gt hx) hD.le)) (norm_nonneg _))

private theorem boxPair_partial_average (hD : 0 < D) (hu : SmoothSlice u)
    {φ : SpatialTest} (hφ : ‖stressTest D φ‖ ≤ 1) (j : Axis) :
    |boxPair D (averageTest φ) (partialSlice j u)| ≤ D * physicalL1 D u := by
  have hbp : boxPair D (averageTest φ) (partialSlice j u) =
      -∫ x, ⟪partialSlice j (averageTest φ).val x, u x⟫ ∂boxVolume D⁻¹ := by
    have hi {v w : Slice} (hv : SmoothSlice v) (hw : SmoothSlice w) (i : Axis) :
        Integrable (fun x => v x i * w x i) dx :=
      ((hv i).continuous.mul (hw i).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hp := test_smooth (averageTest φ)
    rw [boxPair, integral_boxVolume (inv_pos.mpr hD), integral_boxVolume (inv_pos.mpr hD), ← mul_neg]
    simp_rw [Hill.inner_sum]
    rw [integral_finsetSum _ fun i _ => hi hp (smooth_partialSlice hu j) i,
      integral_finsetSum _ fun i _ => hi (smooth_partialSlice hp j) hu i, ← Finset.sum_neg_distrib]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => by
      simpa only [partialSlice_apply, neg_neg] using (congrArg Neg.neg (integral_partialX_mul (hp i) (hu i) j)).symm)
  have hp := (stressTest_norm_le_iff D _).mp (averageTest_contracts (stressTest_push_le D) hφ)
  have h (x : Torus) : ‖partialSlice j (averageTest φ).val x‖ ≤ D := by
    have hg := (norm_diff_le_gradient D _ x j).trans (hp x)
    rwa [physicalDiff, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hD).le,
      inv_mul_le_iff₀ hD, mul_one] at hg
  rw [hbp, abs_neg, physicalL1_boxVolume hD, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    ((smooth_integrable_finite hu).norm.const_mul _) (.of_forall fun x =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))))

end Fourier

end

end CriticalNS

namespace CriticalNS.Fourier

open Damped Chart Bogovskii Pulse Rotations

/-!
## Explicit Costs of Single and Double Spatial Commutators

Normalization uses only r and local masses. The original density has unit total mass, and spatial derivatives use tensor masses
at unit scale. The costs invoke the second and third derivatives of the cutoff function, respectively.
-/

section

open scoped ContDiff

variable {D r : ℝ} {ρ : Vec → ℝ} {u : Slice} {χ : Torus → ℝ} {K : ℕ → ℝ}

@[expose] def cutSingleCost (K : ℕ → ℝ) : ℝ := K 1 + 17 / 32 * (K 2 + densityMass 1 * K 1)
@[expose] def cutDoubleCost (K : ℕ → ℝ) : ℝ := K 2 + 17 / 32 * (K 3 + 2 * densityMass 1 * K 2 + densityMass 2 * K 1)

section
variable [CriticalNS.Scale.Exponents]

@[expose] def cutMotionCost (n : ℕ) : ℝ :=
  Scale.movingCost n 0 + 17 / 32 * (Scale.movingCost n 1 + (1 / 2) * densityRateMass * layerCutCost n 13 17 1)

private theorem cutMotionCost_nonneg (n : ℕ) : 0 ≤ cutMotionCost n := by
  have := Scale.movingCost_nonneg n 0; have := Scale.movingCost_nonneg n 1
  have := densityRateMass_nonneg; have := layerCutCost_nonneg n (by norm_num : (13 : ℝ) < 17) 1
  unfold cutMotionCost; positivity

end

theorem cutSingleCost_nonneg (hK : ∀ k, 0 ≤ K k) : 0 ≤ cutSingleCost K := by
  have := densityMass_nonneg 1; have := hK 1; have := hK 2; unfold cutSingleCost; positivity

theorem cutDoubleCost_nonneg (hK : ∀ k, 0 ≤ K k) : 0 ≤ cutDoubleCost K := by
  have := densityMass_nonneg 1; have := densityMass_nonneg 2
  have := hK 1; have := hK 2; have := hK 3; unfold cutDoubleCost; positivity

private theorem AdjKernel.cross_bound (h : AdjKernel r ρ) (hD : 0 < D) (hr : 0 < r) (hb : r < 1 / 2)
    (hχ : SmoothScalar χ) (hc : ∀ x, r < flatDist x 0 → χ x = 0) (hu : SmoothSlice u)
    {G M : ℝ} (hg : ∀ x, ‖gradientX χ x‖ ≤ G) (hm : mass ρ ≤ M) :
    physicalL1 D (unitAdj ρ (cutoffCross χ u)) ≤ 17 / 32 * r * M * G * localBoxMass D r u := by
  have hG := (norm_nonneg _).trans (hg 0); have := localBoxMass_nonneg D r u
  refine (h.cross_mass hD hr (div_le_self hr.le (by norm_num)) hb hχ hc hu hg).trans ?_
  rw [show (1 : ℝ) / 2 * (r / 16 + r) = 17 / 32 * r by ring]; gcongr

namespace CutJet

private theorem commutator_mass (h : CutJet r K χ) (hD : 0 < D) (hr : 0 < r) (hb : r < 1 / 2)
    (hu : SmoothSlice u) (j : Axis) : physicalL1 D (cutCommutator hr χ j u) ≤ cutSingleCost K / r * localBoxMass D r u := by
  have h₀ : r / 16 ≤ r := div_le_self hr.le (by norm_num)
  have hp x (hx : r < flatDist x 0) := partialX_outside h.outside hx j
  have hk := (AdjKernel.center hr).deriv j
  refine (physicalL1_add hD (unitLocal_smooth hr h₀ hb (h.smooth.partialX j) hp hu)
    (hk.output h₀ hb (cutoffCross_smooth h.smooth hu) (cutoffCross_outside h.outside u))).trans
    ((add_le_add (physicalL1_unitLocal hD hr h₀ hb (h.smooth.partialX j) hp hu (h.value [j]) (h.grad [j]))
      (hk.cross_bound hD hr hb h.smooth h.outside hu (h.grad []) (mass_density_dir hr (Hill.axis_norm j).le))).trans_eq ?_)
  simp only [List.length_cons, List.length_nil, cutSingleCost]; field_simp; ring

private theorem double_mass (h : CutJet r K χ) (hD : 0 < D) (hr : 0 < r) (hb : r < 1 / 2)
    (hu : SmoothSlice u) (j : Axis) : physicalL1 D (cutDouble hr χ j u) ≤ cutDoubleCost K / r ^ 2 * localBoxMass D r u := by
  have h₀ : r / 16 ≤ r := div_le_self hr.le (by norm_num)
  have hp x (hx : r < flatDist x 0) := partialX_outside h.outside hx j
  have hq x (hx : r < flatDist x 0) := partialX_outside hp hx j
  have hk := (AdjKernel.center hr).deriv j; have hx := (h.smooth.partialX j).partialX j
  have ha := unitLocal_smooth hr h₀ hb hx hq hu
  have he := hk.output h₀ hb (cutoffCross_smooth (h.smooth.partialX j) hu) (cutoffCross_outside hp u)
  have hf := (hk.deriv j).output h₀ hb (cutoffCross_smooth h.smooth hu) (cutoffCross_outside h.outside u)
  have h₁ := physicalL1_unitLocal hD hr h₀ hb hx hq hu (h.value [j, j]) (h.grad [j, j])
  have h₂ := hk.cross_bound hD hr hb (h.smooth.partialX j) hp hu (h.grad [j]) (mass_density_dir hr (Hill.axis_norm j).le)
  have h₃ := (hk.deriv j).cross_bound hD hr hb h.smooth h.outside hu (h.grad [])
    (mass_density_dir_dir hr (Hill.axis_norm j).le (Hill.axis_norm j).le)
  refine (physicalL1_add hD (ha.add (he.smul 2)) hf).trans ((add_le_add (physicalL1_add hD ha (he.smul 2)) h₃).trans ?_)
  rw [physicalL1_smul_eq, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num))) le_rfl).trans_eq ?_
  simp only [List.length_cons, List.length_nil, cutDoubleCost]; field_simp; ring

end CutJet

end

/-!
## Force and Stress Bounds for the Diffusion Commutator

Actual radius R, unit radius R/D. The first expansion retains the local masses of the three physical directional derivatives.
The second uses only the zeroth-order mass, gaining a length factor by pairing with an averaged test field restricted to the ball.
-/

section

open scoped ContDiff ENNReal

variable {D R r b : ℝ} {u : Slice} {χ : Torus → ℝ} {K : ℕ → ℝ}

namespace CutJet

theorem smul (h : CutJet r K χ) {c : ℝ} (hc : |c| ≤ 1) : CutJet r K (fun x => c * χ x) :=
  ⟨ContDiff.mul contDiff_const h.smooth, fun x hx => by rw [h.outside x hx, mul_zero],
    fun l x => by rw [partials_const_mul h.smooth, abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (h.value l x),
    fun l x => by
      rw [partials_const_mul h.smooth, gradientX_const_mul (h.smooth.partials l), Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (h.grad l x)⟩

private theorem diffusion_mass (h : CutJet (R / D) K χ) (hD : 0 < D) (hR : 0 < R) (hs : R / D < 1 / 2)
    (hu : SmoothSlice u) :
    physicalL1 D (diffusionInput D (div_pos hR hD) χ u) ≤
      2 * cutSingleCost K / R * (∑ j, localBoxMass D (R / D) (physicalDiff D j u)) +
      3 * cutDoubleCost K / R ^ 2 * localBoxMass D (R / D) u := by
  have hr := div_pos hR hD; have h₀ : R / D / 16 ≤ R / D := div_le_self hr.le (by norm_num)
  have ha j := cutCommutator_smooth hr h₀ hs h.smooth h.outside (smooth_partialSlice hu j) j
  have hq j := cutDouble_smooth hr h₀ hs h.smooth h.outside hu j
  rw [diffusion_force_form D hr h₀ hs h.smooth h.outside hu, physicalL1_smul_eq, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((physicalL1_sum_le hD fun j => (((ha j).smul 2).add (hq j)).integrable).trans
    (Finset.sum_le_sum (s := Finset.univ)
      (g := fun j => 2 * (cutSingleCost K / (R / D) * localBoxMass D (R / D) (partialSlice j u)) +
        cutDoubleCost K / (R / D) ^ 2 * localBoxMass D (R / D) u) fun j _ => by
      refine (physicalL1_add hD ((ha j).smul 2) (hq j)).trans ?_
      rw [physicalL1_smul_eq, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add (mul_le_mul_of_nonneg_left (h.commutator_mass hD hr hs (smooth_partialSlice hu j) j) (by norm_num))
        (h.double_mass hD hr hs hu j))) (by positivity)).trans_eq ?_
  simp only [physicalDiff, localBoxMass_smul, abs_of_pos (inv_pos.mpr hD), Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show Fintype.card Axis = 3 by decide, Nat.cast_ofNat]
  field_simp

private theorem diffusion_stress (h : CutJet (R / D) K χ) (hD : 0 < D) (hR : 0 < R) (hs : R / D < 1 / 2)
    (ha : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (hu : SmoothSlice u) (he : Equivariant u) :
    stressNorm D (sliceResidual D (diffusionInput_smooth D (div_pos hR hD)
      (div_le_self (div_pos hR hD).le (by norm_num)) hs h.smooth h.outside hu)) ≤
      ENNReal.ofReal (3 * (2 * cutSingleCost K + cutDoubleCost K) / R * localBoxMass D (R / D) u) := by
  have hr := div_pos hR hD; have h₀ : R / D / 16 ≤ R / D := div_le_self hr.le (by norm_num)
  have hc₁ j := cutCommutator_smooth hr h₀ hs h.smooth h.outside hu j
  have hc₂ j := cutDouble_smooth hr h₀ hs h.smooth h.outside hu j
  have hv j := (smooth_partialSlice (hc₁ j) j).smul 2
  have hg := sliceResidual_equivariant hD (diffusionInput_smooth D hr h₀ hs h.smooth h.outside hu)
    (diffusionInput_equivariant D hr h₀ hs h.smooth h.outside ha hu he)
  have := cutSingleCost_nonneg (h.nonneg hr); have := cutDoubleCost_nonneg (h.nonneg hr)
  have := localBoxMass_nonneg D (R / D) u
  refine (stressNorm_le_iff (by positivity)).mpr fun φ hφ => ?_
  have hφ' := (stressTest_norm_le_iff D φ).mpr hφ
  rw [← hg.average_test, sliceResidual_apply, diffusion_stress_form D hr h₀ hs h.smooth h.outside hu,
    boxPair_smul, boxPair_finset D _ fun j _ => (hv j).sub (hc₂ j), abs_mul, abs_of_pos (by positivity : 0 < (D ^ 2)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ)
      (g := fun _ => 2 * (D * (cutSingleCost K / (R / D) * localBoxMass D (R / D) u)) +
        D * (R / D) * (cutDoubleCost K / (R / D) ^ 2 * localBoxMass D (R / D) u)) fun j _ => by
    rw [boxPair_sub _ _ (hv j) (hc₂ j), boxPair_smul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left ((boxPair_partial_average hD (hc₁ j) hφ' j).trans
        (mul_le_mul_of_nonneg_left (h.commutator_mass hD hr hs hu j) hD.le)) (by norm_num)
    · exact (boxPair_average_local hD (hc₂ j) (cutDouble_outside hr h₀ hs h.outside j u) hφ').trans
        (mul_le_mul_of_nonneg_left (h.double_mass hD hr hs hu j) (by positivity)))) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card Axis = 3 by decide, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

end CutJet

end

/-!
## Joint Commutation of Time and Diffusion with Localization

The linearized equation is first expanded before pressure projection, leaving the kinematic term minus viscosity times diffusion.
Both test pairings use the same input, and support and strong mass estimates hold for this representative.
-/

section

open scoped ENNReal

variable {D R r b ν q M : ℝ} {u X : Slice} {χ ψ : Torus → ℝ} {K : ℕ → ℝ}

@[expose] def linearInput (D ν : ℝ) (hr : 0 < r) (χ ψ : Torus → ℝ) (q : ℝ) (u : Slice) : Slice :=
  unitLocalMotion hr χ ψ q u - ν • diffusionInput D hr χ u

theorem linearInput_smooth (D ν : ℝ) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hχ : SmoothScalar χ) (hψ : SmoothScalar ψ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hd : ∀ x, b < flatDist x 0 → ψ x = 0)
    (hu : SmoothSlice u) (q : ℝ) : SmoothSlice (linearInput D ν hr χ ψ q u) :=
  (unitLocalMotion_smooth hr h₀ hb hχ hψ hc hd hu q).sub ((diffusionInput_smooth D hr h₀ hb hχ hc hu).smul ν)

private theorem linearInput_outside (D ν : ℝ) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hd : ∀ x, b < flatDist x 0 → ψ x = 0)
    (q : ℝ) (u : Slice) (x : Torus) (hx : b < flatDist x 0) : linearInput D ν hr χ ψ q u x = 0 := by
  rw [linearInput, Pi.sub_apply, Pi.smul_apply, unitLocalMotion_outside hr h₀ hb hc hd q u x hx,
    diffusionInput_outside D hr h₀ hb hc u x hx, smul_zero, sub_zero]

private theorem linearInput_equivariant (D ν : ℝ) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (ha : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (hu : SmoothSlice u) (he : Equivariant u) (hm : Equivariant (unitLocalMotion hr χ ψ q u)) :
    Equivariant (linearInput D ν hr χ ψ q u) := fun g x => by
  simp only [linearInput, Pi.sub_apply, Pi.smul_apply, hm g,
    diffusionInput_equivariant D hr h₀ hb hχ hc ha hu he g, map_sub, map_smul]

private theorem linearInput_raw (D ν : ℝ) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u) (hX : SmoothSlice X)
    (ψ : Torus → ℝ) (q : ℝ) :
    unitLocal hr χ X + unitLocalMotion hr χ ψ q u - ν • physicalLaplace D (unitLocal hr χ u) =
      unitLocal hr χ (X - ν • physicalLaplace D u) + linearInput D ν hr χ ψ q u := by
  have hsub : unitLocal hr χ (X - ν • physicalLaplace D u) =
      unitLocal hr χ X - unitLocal hr χ (ν • physicalLaplace D u) := by
    have hh := unitLocal_add hr h₀ hb hχ hc hX (((smooth_physicalLaplace hu D).smul ν).smul (-1))
    rw [unitLocal_smul, neg_one_smul, neg_one_smul] at hh; simpa only [sub_eq_add_neg] using hh
  rw [hsub, unitLocal_smul, linearInput, diffusionInput, smul_sub]; abel

private theorem linearInput_projected (D ν : ℝ) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hχ : SmoothScalar χ) (hψ : SmoothScalar ψ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hd : ∀ x, b < flatDist x 0 → ψ x = 0)
    (hu : SmoothSlice u) (hX : SmoothSlice X) (q : ℝ) :
    leray (unitLocal hr χ X + unitLocalMotion hr χ ψ q u) - ν • physicalLaplace D (leray (unitLocal hr χ u)) =
      leray (unitLocal hr χ (X - ν • physicalLaplace D u)) + leray (linearInput D ν hr χ ψ q u) := by
  have hV := unitLocal_smooth hr h₀ hb hχ hc hu
  have he : leray (physicalLaplace D (unitLocal hr χ u)) = physicalLaplace D (leray (unitLocal hr χ u)) := by
    rw [physicalLaplace, physicalLaplace, leray_smul (smooth_laplacianSlice hV), leray_laplacianSlice hV]
  rw [← he, ← leray_smul (smooth_physicalLaplace hV D),
    ← leray_sub ((unitLocal_smooth hr h₀ hb hχ hc hX).add (unitLocalMotion_smooth hr h₀ hb hχ hψ hc hd hu q))
      ((smooth_physicalLaplace hV D).smul _),
    linearInput_raw D ν hr h₀ hb hχ hc hu hX,
    leray_add (unitLocal_smooth hr h₀ hb hχ hc (hX.sub ((smooth_physicalLaplace hu D).smul ν)))
      (linearInput_smooth D ν hr h₀ hb hχ hψ hc hd hu q)]

@[expose] def linearStressCost (K : ℕ → ℝ) (M : ℝ) := M + 3 * (2 * cutSingleCost K + cutDoubleCost K)
@[expose] def linearForceCost (K : ℕ → ℝ) (M : ℝ) := max (M + 3 * cutDoubleCost K) (2 * cutSingleCost K)

private theorem linearStressCost_nonneg (hK : ∀ j, 0 ≤ K j) (hM : 0 ≤ M) : 0 ≤ linearStressCost K M := by
  have := cutSingleCost_nonneg hK; have := cutDoubleCost_nonneg hK; unfold linearStressCost; positivity

private theorem linearForceCost_nonneg (hK : ∀ j, 0 ≤ K j) : 0 ≤ linearForceCost K M :=
  le_max_of_le_right (mul_nonneg (by norm_num) (cutSingleCost_nonneg hK))

namespace CutJet

private theorem linear_mass (h : CutJet (R / D) K χ) (hD : 0 < D) (hR : 0 < R) (hs : R / D < 1 / 2)
    (hν : 0 ≤ ν) (hu : SmoothSlice u) (hψ : SmoothScalar ψ) (hp : ∀ x, R / D < flatDist x 0 → ψ x = 0)
    (hm : physicalL1 D (unitLocalMotion (div_pos hR hD) χ ψ q u) ≤ ν * M / R ^ 2 * localBoxMass D (R / D) u) :
    physicalL1 D (linearInput D ν (div_pos hR hD) χ ψ q u) ≤
      ν * ((M + 3 * cutDoubleCost K) / R ^ 2 * localBoxMass D (R / D) u +
        2 * cutSingleCost K / R * (∑ j, localBoxMass D (R / D) (physicalDiff D j u))) := by
  have hr := div_pos hR hD; have h₀ : R / D / 16 ≤ R / D := div_le_self hr.le (by norm_num)
  refine (physicalL1_sub hD (unitLocalMotion_smooth hr h₀ hs h.smooth hψ h.outside hp hu q)
    ((diffusionInput_smooth D hr h₀ hs h.smooth h.outside hu).smul ν)).trans ?_
  rw [physicalL1_smul_eq, abs_of_nonneg hν]
  exact (add_le_add hm (mul_le_mul_of_nonneg_left (h.diffusion_mass hD hR hs hu) hν)).trans_eq (by ring)

private theorem linear_stress (h : CutJet (R / D) K χ) (hD : 0 < D) (hR : 0 < R) (hs : R / D < 1 / 2)
    (hν : 0 ≤ ν) (hu : SmoothSlice u) (he : Equivariant u) (ha : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (hψ : SmoothScalar ψ) (hp : ∀ x, R / D < flatDist x 0 → ψ x = 0)
    (heq : Equivariant (unitLocalMotion (div_pos hR hD) χ ψ q u)) (hM : 0 ≤ M)
    (hm : physicalL1 D (unitLocalMotion (div_pos hR hD) χ ψ q u) ≤ ν * M / R ^ 2 * localBoxMass D (R / D) u) :
    stressNorm D (sliceResidual D (linearInput_smooth D ν (div_pos hR hD)
      (div_le_self (div_pos hR hD).le (by norm_num)) hs h.smooth hψ h.outside hp hu q)) ≤
      ENNReal.ofReal (ν * linearStressCost K M / R * localBoxMass D (R / D) u) := by
  have hr := div_pos hR hD; have h₀ : R / D / 16 ≤ R / D := div_le_self hr.le (by norm_num)
  have h₁ := unitLocalMotion_smooth hr h₀ hs h.smooth hψ h.outside hp hu q
  have h₂ := diffusionInput_smooth D hr h₀ hs h.smooth h.outside hu
  have := localBoxMass_nonneg D (R / D) u; have := cutSingleCost_nonneg (h.nonneg hr)
  have := cutDoubleCost_nonneg (h.nonneg hr); have := linearStressCost_nonneg (h.nonneg hr) hM
  refine (stressNorm_le_iff (by positivity)).mpr fun φ hφ => ?_
  rw [sliceResidual_apply, linearInput, boxPair_sub D φ h₁ (h₂.smul ν), boxPair_smul]
  refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg hν]
  have hf : |boxPair D φ (unitLocalMotion hr χ ψ q u)| ≤ D * (R / D) * physicalL1 D (unitLocalMotion hr χ ψ q u) := by
    have hse := sliceResidual_equivariant hD h₁ heq
    rw [← sliceResidual_apply D h₁, ← hse.average_test]
    exact boxPair_average_local hD h₁ (unitLocalMotion_outside hr h₀ hs h.outside hp q u)
      ((stressTest_norm_le_iff D φ).mpr hφ)
  have hg := (stressNorm_le_iff (by positivity)).mp (h.diffusion_stress hD hR hs ha hu he) φ hφ
  refine (add_le_add (hf.trans (mul_le_mul_of_nonneg_left hm (by positivity)))
    (mul_le_mul_of_nonneg_left hg hν)).trans_eq ?_
  unfold linearStressCost; field_simp

end CutJet

end

end CriticalNS.Fourier

/-!
## Full Gradient of the Radius Rate

Regard the gradient as the dual vector of the scalar differential and apply Euclidean bounds directly in any unit direction.
Time variation of the radius consumes only one additional cutoff derivative, with no coordinate factor when combining gradients.
-/

section

variable [CriticalNS.Scale.Exponents]

namespace CriticalNS.Scale

open Radial Rotations Damped Chart Bogovskii
open scoped ContDiff

variable {E : ℝ → ℝ} {b a c q t : ℝ} {K : ℝ≥0}

private theorem movingGate_act (n : ℕ) (E : ℝ → ℝ) (c b a q t : ℝ) (g : Gamma) (x : Torus) :
    movingGate n E c b a q t (act g x) = movingGate n E c b a q t x := by
  rw [movingGate, layerGate, layerGate, layerCut, cutoff_act]

private theorem movingGate_jet (n : ℕ) (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1 + supEnergy E) < 1 / 40) (hb : 0 < b) (ha : 0 < a) (hq : 0 < q)
    (hδ : a * q ≤ 1 + supEnergy E) (t : ℝ) :
    CutJet (extendedRadius E c b a q t / (b / a)) (layerCutCost n 13 17) (movingGate n E c b a q t) := by
  have hp := extendedRadius_floor hc hb ha hq E t; have hd := extendedRadius_upper hE hc hsmall hb ha hδ t
  exact (layerCut_jet n (hp.1.trans_le hp.2) (hd.1.trans hd.2.le)
    (by norm_num : (0 : ℝ) ≤ 13) (by norm_num : (13 : ℝ) < 17) (by norm_num)).smul (gateTime_abs E b a q t)

private theorem movingSlope_jet (n : ℕ) (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1 + supEnergy E) < 1 / 40) (hb : 0 < b) (ha : 0 < a) (hq : 0 < q)
    (hδ : a * q ≤ 1 + supEnergy E) :
    let D := b / a; let R := extendedRadius E c b a q; let r := relativeRadius D R
    let L := c ^ 2 * b ^ (-(1 / 2 : ℝ)) * K
    ∀ᵐ t, CutJet (r t) (fun k => movingCost n k * (L / R t ^ 2)) (movingSlope n E c b a q t) ∧
      |deriv r t / r t| ≤ (1 / 2) * (L / R t ^ 2) := by
  intro D R r L
  filter_upwards [extendedRadius_rate hK hc hb ha hq, movingSlope_all n hE hK hc hsmall hb ha hq hδ] with t ht hs
  have hp := extendedRadius_floor hc hb ha hq E t; have hr : 0 < R t := hp.1.trans_le hp.2
  have hd := extendedRadius_upper hE hc hsmall hb ha hδ t; have hD : R t ≤ D / 40 := hd.1.trans hd.2.le
  have hD₀ : 0 < D := div_pos hb ha; have hr' : 0 < r t := div_pos hr hD₀
  have h₀ : r t < 1 / 2 := (div_lt_iff₀ hD₀).mpr (by linarith)
  have hi : (0 : ℝ) ≤ 13 := by norm_num
  have hij : (13 : ℝ) < 17 := by norm_num
  have hj : (17 : ℝ) ≤ 20 := by norm_num
  have hpf := layerProfile_smooth n hi hij hj; have hps := layerProfile_support n hi hij hj
  refine ⟨⟨gatedSlope_smooth hpf hps hr' h₀ _, fun x hx => by
      rw [movingSlope, layerMotion, gatedSlope, Pi.add_apply, placed_outside hps hr' h₀ hx,
        placed_outside ((tsupport_motion _).trans hps) hr' h₀ hx, mul_zero, mul_zero, zero_add],
    hs, fun l x => ?_⟩, ?_⟩
  · have hpm : ‖gradientX (partials l (placed (motion (layerProfile n 13 17)) (r t))) x‖ ≤
        layerMotionCost n 13 17 (l.length + 1) / (r t) ^ (l.length + 1) := by
      have hf := smooth_motion hpf
      have hts := resize_tsupport ((tsupport_motion _).trans hps) hr'
      rw [placed, partials_period h₀ hts (smooth_resize hf _), ← innerSL_apply_norm ℝ,
        gradientX_period_dual h₀ ((tsupport_dirs _ _).trans hts) (contDiff_dirs (smooth_resize hf _) _)]
      refine ContinuousLinearMap.opNorm_le_of_unit_norm
        (div_nonneg (layerMotionCost_nonneg n hi hij hj _) (by positivity)) fun v hv => ?_
      let k := v :: l.map Hill.axis
      have hm : ∀ z ∈ k, ‖z‖ ≤ 1 := fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hv.le
        · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz; exact (Hill.axis_norm p).le
      change ‖dirs k (resize (motion (layerProfile n 13 17)) (r t)) (rep x)‖ ≤ _
      have hk : k.length = l.length + 1 := by simp [k]
      rw [dirs_resize hf, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity), hk, inv_pow, inv_mul_eq_div, resize]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      obtain ⟨h₁, h₂, _⟩ := layerProfile_data n hi hij hj
      refine (motion_shell_bound h₁ h₂ hm _).trans_eq ?_
      rw [show beta n + 13 * zeta n + (17 - 13) * zeta n = layerRatio n 17 by unfold layerRatio; ring, hk]
      simp only [layerMotionCost, layerCutCost, layerFactor, inv_pow, div_eq_mul_inv]
    have hgrad : gradientX (partials l (movingSlope n E c b a q t)) x =
        deriv (gateTime E b a q) t • gradientX (partials l (layerCut n D (R t) 13 17)) x +
        (gateTime E b a q t * (deriv R t / R t)) •
          gradientX (partials l (placed (motion (layerProfile n 13 17)) (r t))) x := by
      rw [← placed_layerProfile n hr hD hi hij hj, ← relativeRadius_rate ht.2.1 hD₀]
      ext p; exact gatedSlope_partials hpf hps hr' h₀ (gateTime E b a q) (p :: l) x
    rw [hgrad]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hr]
    have hg : |gateTime E b a q t| * (|deriv R t| / R t) ≤ L / (2 * R t ^ 2) :=
      (mul_le_of_le_one_left (by positivity) (gateTime_abs E b a q t)).trans ht.2.2.2.1
    have hlc := layerCutCost_nonneg n hij (l.length + 1); have hlm := layerMotionCost_nonneg n hi hij hj (l.length + 1)
    have hcj : ‖gradientX (partials l (layerCut n D (R t) 13 17)) x‖ ≤
        layerCutCost n 13 17 (l.length + 1) / r t ^ (l.length + 1) :=
      (layerCut_jet n hr hD hi hij hj).grad l x
    calc _ ≤ |deriv (gateTime E b a q) t| * (layerCutCost n 13 17 (l.length + 1) / r t ^ (l.length + 1)) +
              (|gateTime E b a q t| * (|deriv R t| / R t)) *
                (layerMotionCost n 13 17 (l.length + 1) / r t ^ (l.length + 1)) := by gcongr
      _ = (|deriv (gateTime E b a q) t| * layerCutCost n 13 17 (l.length + 1) +
            |gateTime E b a q t| * (|deriv R t| / R t) * layerMotionCost n 13 17 (l.length + 1)) /
            r t ^ (l.length + 1) := by ring
      _ ≤ (5 / 3 * transition_bound.choose * (L / R t ^ 2) * layerCutCost n 13 17 (l.length + 1) +
            L / (2 * R t ^ 2) * layerMotionCost n 13 17 (l.length + 1)) / r t ^ (l.length + 1) := by
            gcongr; exact ht.2.2.1
      _ = _ := by unfold movingCost R L; ring
  · rw [relativeRadius_rate ht.2.1 hD₀, abs_div, abs_of_pos hr]; exact ht.2.2.2.1.trans_eq (by unfold L R; ring)

end CriticalNS.Scale

end

namespace CriticalNS

open Damped Chart Bogovskii Pulse Rotations

/-!
## Pointwise-in-Time Identities for the Linear Time Commutator

Vanishing cutoff and cutoff slope force every input term to vanish, avoiding radius recovery at zeros of the energy.
The diffusion part commutes pointwise with the finite sum, while the time part uses a common full-measure set of times.
-/

section

variable {a b σ r : ℝ} {R R' : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ} {V H : Velocity}

namespace Fourier

theorem physicalLaplace_zero (D : ℝ) : physicalLaplace D 0 = 0 := by
  have hc : SmoothSlice 0 := fun _ => contDiff_const
  have h := physicalLaplace_add hc hc D; rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

namespace MovingCut

@[expose] def linear (m : MovingCut a b σ R R' χ ψ) (D ν : ℝ) (V : Velocity) (t : ℝ) : Slice :=
  linearInput D ν (m.pos t) (χ t) (ψ t) (R' t / R t) (V t)

private theorem linear_raw (m : MovingCut a b σ R R' χ ψ) (D ν : ℝ) {t : ℝ} (ht : t ∈ Icc a b)
    (hv : SmoothSlice (V t)) (hh : SmoothSlice (H t)) :
    m.slope V H t - ν • physicalLaplace D (m.localInput V t) =
      m.localInput (fun s => H s - ν • physicalLaplace D (V s)) t + m.linear D ν V t :=
  linearInput_raw D ν (m.pos t) (m.radius t ht) m.small (m.smooth t ht) (m.support t ht) hv hh _ _

theorem slope_outside (m : MovingCut a b σ R R' χ ψ) :
    ∀ᵐ t ∂volume.restrict (Icc a b), SmoothScalar (ψ t) ∧ ∀ x, σ < flatDist x 0 → ψ t x = 0 := by
  filter_upwards [m.derivative, interior_ae a b] with t hd ht
  refine ⟨hd.2.1, fun x hx => (hd.2.2.1 x).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)⟩
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs; exact m.support s hs x hx

private theorem linear_projected (m : MovingCut a b σ R R' χ ψ) (D ν : ℝ)
    (hv : ∀ t ∈ Icc a b, SmoothSlice (V t)) (hh : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t)) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      m.projectedSlope V H t - ν • physicalLaplace D (m.projected V t) =
        m.projected (fun s => H s - ν • physicalLaplace D (V s)) t + leray (m.linear D ν V t) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, m.slope_outside, hh] with t ht hs hh'
  exact linearInput_projected D ν (m.pos t) (m.radius t ht) m.small (m.smooth t ht) hs.1
    (m.support t ht) hs.2 (hv t ht) hh' _

end MovingCut
end Fourier

variable [CriticalNS.Scale.Exponents]

namespace Damped

theorem TimeCorrection.linear_sum {L B ρ P Q K : ℝ} {hL : 0 < L} {n : ℕ} {v : Velocity}
    {F G : ℝ → Residual} {U X E : Bands L (wavelength L n) → Velocity}
    (h : TimeCorrection hL n B ρ P Q K a b v F G U X E) (hX : ∀ w, BoundedPartialsOn (X w) a b)
    (hab : a ≤ b) (m : MovingCut a b σ R R' χ ψ) (ν : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc a b), m.linear L ν (totalVelocity L U) t =
      ∑ w, m.linear L ν (fun s => physicalCurl L (U w s)) t := by
  filter_upwards [(h.moving_sum hX hab m).2.2, ae_restrict_mem measurableSet_Icc] with t ht hs
  let z := fun w s => physicalCurl L (U w s)
  have hu w := (h.trace_band hX w).smooth t hs
  have hdiff : diffusionInput L (m.pos t) (χ t) (∑ w, z w t) = ∑ w, diffusionInput L (m.pos t) (χ t) (z w t) := by
    unfold diffusionInput
    rw [unitLocal_sum (m.pos t) (m.radius t hs) m.small (m.smooth t hs) (m.support t hs) _ fun i _ => hu i,
      physicalLaplace_sum (fun i => unitLocal_smooth (m.pos t) (m.radius t hs) m.small (m.smooth t hs) (m.support t hs) (hu i)),
      physicalLaplace_sum hu,
      unitLocal_sum (m.pos t) (m.radius t hs) m.small (m.smooth t hs) (m.support t hs) _ fun i _ => smooth_physicalLaplace (hu i) L,
      Finset.sum_sub_distrib]
  change m.motion (totalVelocity L U) t - ν • diffusionInput L (m.pos t) (χ t) (∑ w, z w t) =
    ∑ w, (m.motion (z w) t - ν • diffusionInput L (m.pos t) (χ t) (z w t))
  rw [ht.2.1, hdiff, Finset.sum_sub_distrib, Finset.smul_sum]

end Damped

end

/-!
## Bandwise Bounds for the Linear Commutator

Retain the exact maximum and the minimum of the two masses. The simplified form for summation keeps
the raw d⁻¹, using a single joint budget for the zeroth-order and directional-derivative terms.
-/

section

open Scale
open scoped ENNReal

variable {D R B d P Q ν q M : ℝ} {u : Slice} {χ ψ : Torus → ℝ} {K : ℕ → ℝ}

namespace Fourier

section
variable [CriticalNS.Scale.Exponents]

private theorem moving_mass (n : ℕ) (hD : 0 < D) (hR : 0 < R) (hs : R / D < 1 / 2)
    (hχ : CutJet (R / D) (layerCutCost n 13 17) χ)
    (hψ : CutJet (R / D) (fun k => movingCost n k * (M / R ^ 2)) ψ) (hq : |q| ≤ (1 / 2) * (M / R ^ 2))
    (hu : SmoothSlice u) :
    physicalL1 D (unitLocalMotion (div_pos hR hD) χ ψ q u) ≤ cutMotionCost n * (M / R ^ 2) * localBoxMass D (R / D) u := by
  have hr := div_pos hR hD
  have hh := unitLocalMotion_ball hD hr hs hχ.smooth hψ.smooth hχ.outside hψ.outside hu
    (hψ.value []) (hχ.grad []) (hψ.grad []) q
  simp only [List.length_nil, Nat.zero_add, pow_zero, pow_one, div_one] at hh
  have := hχ.nonneg hr 1; have := densityRateMass_nonneg
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (localBoxMass_nonneg _ _ _))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (by positivity)) (by positivity))) (by positivity))).trans_eq ?_
  unfold cutMotionCost; field_simp

end

end Fourier

namespace Damped.VelocityBounds

private theorem linear_mass (h : VelocityBounds D d B P Q u) (hD : 0 < D) (hd : 0 < d) (hB : 0 < B)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 < R) (hs : R / D < 1 / 2) (hχ : CutJet (R / D) K χ)
    (hψ : SmoothScalar ψ) (hp : ∀ x, R / D < flatDist x 0 → ψ x = 0) (hM : 0 ≤ M)
    (hm : physicalL1 D (unitLocalMotion (div_pos hR hD) χ ψ q u) ≤ (√B)⁻¹ * M / R ^ 2 * localBoxMass D (R / D) u) :
    physicalL1 D (linearInput D (√B)⁻¹ (div_pos hR hD) χ ψ q u) ≤
      (linearForceCost K M * max Q (π * 4 / 3 * P)) * linearForce B R d := by
  have hk := hχ.nonneg (div_pos hR hD); have hf := linearForceCost_nonneg (M := M) hk
  have := cutDoubleCost_nonneg hk
  have hb : 0 ≤ localBandBudget B R d P Q := (localBoxMass_nonneg _ _ _).trans (by
    simpa only [List.length_nil, pow_zero, div_one, physicalPartial_nil, localBandBudget] using
      h.localBox_exact hD hd hB hP hQ hR hs [] (by simp))
  have hsp : max ((M + 3 * cutDoubleCost K) / R ^ 2) (2 * cutSingleCost K / R / d) ≤
      linearForceCost K M * (R⁻¹ ^ 2 + R⁻¹ * d⁻¹) := by
    rw [inv_pow, mul_add]
    refine max_le ?_ ?_
    · rw [div_eq_mul_inv]; exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    · rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans (le_add_of_nonneg_left (by positivity))
  have hex := (hχ.linear_mass hD hR hs (by positivity) h.smooth hψ hp hm).trans
    (mul_le_mul_of_nonneg_left (h.localBox_linear hD hd hB hP hQ hR hs (by positivity) _) (by positivity))
  refine hex.trans ((mul_le_mul_of_nonneg_left (mul_le_mul hsp (localBandBudget_le hB hR hd P hQ) hb
    (by positivity)) (by positivity : 0 ≤ (√B)⁻¹)).trans_eq ?_)
  unfold linearForce; ring

private theorem linear_stress (h : VelocityBounds D d B P Q u) (hD : 0 < D) (hd : 0 < d) (hB : 0 < B)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 < R) (hs : R / D < 1 / 2) (hχ : CutJet (R / D) K χ)
    (hψ : SmoothScalar ψ) (hp : ∀ x, R / D < flatDist x 0 → ψ x = 0) (he : Equivariant u)
    (ha : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (heq : Equivariant (unitLocalMotion (div_pos hR hD) χ ψ q u)) (hM : 0 ≤ M)
    (hm : physicalL1 D (unitLocalMotion (div_pos hR hD) χ ψ q u) ≤ (√B)⁻¹ * M / R ^ 2 * localBoxMass D (R / D) u) :
    stressNorm D (sliceResidual D (linearInput_smooth D (√B)⁻¹ (div_pos hR hD)
      (div_le_self (div_pos hR hD).le (by norm_num)) hs hχ.smooth hψ hχ.outside hp h.smooth q)) ≤
      ENNReal.ofReal ((linearStressCost K M * max Q (π * 4 / 3 * P)) * linearStress B R d) := by
  have := linearStressCost_nonneg (hχ.nonneg (div_pos hR hD)) hM
  have hu : localBoxMass D (R / D) u ≤ max Q (π * 4 / 3 * P) * localMass B R d := by
    simpa only [List.length_nil, pow_zero, div_one, physicalPartial_nil] using h.localBox hD hd hB hP hQ hR hs [] (by simp)
  exact (hχ.linear_stress hD hR hs (by positivity) h.smooth he ha hψ hp heq hM hm).trans
    (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by unfold linearStress; ring)))

end Damped.VelocityBounds

end

end CriticalNS

namespace CriticalNS.Fourier

/-!
## Combined Interface for Bandwise Linear Remainders

Here s is the unit radius of the realized support, A bounds the pre-projection mass, and T is the stress cost on projected tests.
The finite sum shares a single support ball, and these representatives may be substituted outside any null set of times.
-/

open Damped Chart Pulse Rotations
open scoped ENNReal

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
  (by rw [physicalL1_boxVolume hD]; exact forceNorm_le_mass (smooth_integrable_finite h.smooth) fun _ => rfl :
    forceNorm (sliceResidual D h.smooth) ≤ ENNReal.ofReal (physicalL1 D u)).trans (ENNReal.ofReal_le_ofReal h.mass)

theorem project (h : LinearBounds D s A T u) (hD : 0 < D) :
    sliceResidual D (smooth_leray h.smooth) = sliceResidual D h.smooth := by ext φ; exact boxPair_leray hD φ h.smooth

theorem mono {s' A' T' : ℝ} (h : LinearBounds D s A T u) (hs : s ≤ s') (ha : A ≤ A') (ht : T ≤ T') :
    LinearBounds D s' A' T' u :=
  ⟨h.smooth, h.equivariant, fun x hx => h.outside x (hs.trans_lt hx), h.mass.trans ha,
    h.stress.trans (ENNReal.ofReal_le_ofReal ht)⟩

theorem sum {ι : Type} [Fintype ι] {U : ι → Slice} {A T : ι → ℝ} (hD : 0 < D) (hT : ∀ i, 0 ≤ T i)
    (h : ∀ i, LinearBounds D s (A i) (T i) (U i)) :
    LinearBounds D s (∑ i, A i) (∑ i, T i) (∑ i, U i) :=
  ⟨smoothSlice_sum Finset.univ (w := U) fun i _ => (h i).smooth, equivariant_sum fun i => (h i).equivariant,
    fun x hx => by rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i _ => (h i).outside x hx,
    (Fourier.physicalL1_sum_le hD fun i => (h i).smooth.integrable).trans (Finset.sum_le_sum fun i _ => (h i).mass),
    (stressNorm_le_iff (Finset.sum_nonneg fun i _ => hT i)).mpr fun φ hφ => by
      rw [sliceResidual_apply, boxPair_finset D φ (w := U) fun i _ => (h i).smooth]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (stressNorm_le_iff (hT i)).mp (h i).stress φ hφ)⟩

end LinearBounds

variable {a b σ : ℝ} {R R' S : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ}

namespace MovingCut

private theorem linear_support (m : MovingCut a b σ R R' χ ψ) (hS : ContinuousOn S (Icc a b))
    (h₀ : ∀ t ∈ Icc a b, R t / 16 ≤ S t) (hs : ∀ t ∈ Icc a b, S t < 1 / 2)
    (hc : ∀ t ∈ Icc a b, ∀ x, S t < flatDist x 0 → χ t x = 0) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ D ν V x, S t < flatDist x 0 → m.linear D ν V t x = 0 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, m.derivative, interior_ae a b] with t ht hd hint
  have hi := Icc_mem_nhds hint.1 hint.2
  have hp x (hx : S t < flatDist x 0) : ψ t x = 0 :=
    (hd.2.2.1 x).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [hi, (hS.continuousAt hi).eventually (eventually_lt_nhds hx)] with s h₁ h₂
      exact hc s h₁ x h₂)
  exact fun D ν V => linearInput_outside D ν (m.pos t) (h₀ t ht) (hs t ht) (hc t ht) hp _ (V t)

end MovingCut

end CriticalNS.Fourier

namespace CriticalNS.Scale

/-!
## Realized Time Switch and Bandwise Estimates for the Linear Commutator

The extended radius ensures the bound covers all energy levels on the closed window. In the inactive region, both the field and its time slope
vanish. The support moves along the realized layer 17, and the mass takes the full ball as the input region.
-/

variable [CriticalNS.Scale.Exponents]
open Damped Chart Radial Pulse Rotations
open scoped ENNReal

variable {E : ℝ → ℝ} {b a c q P Q : ℝ} {K : ℝ≥0}

@[expose] def motionFactor (n : ℕ) (c K : ℝ) := cutMotionCost n * (c ^ 2 * K)
@[expose] def linearForceFactor (n : ℕ) (c K P Q : ℝ) := linearForceCost (layerCutCost n 13 17) (motionFactor n c K) * max Q (π * 4 / 3 * P)
@[expose] def linearStressFactor (n : ℕ) (c K P Q : ℝ) := linearStressCost (layerCutCost n 13 17) (motionFactor n c K) * max Q (π * 4 / 3 * P)

theorem motionFactor_nonneg (n : ℕ) (c : ℝ) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ motionFactor n c K :=
  mul_nonneg (cutMotionCost_nonneg n) (mul_nonneg (sq_nonneg _) hK)
private theorem linearForceFactor_nonneg (n : ℕ) (c K P : ℝ) (hQ : 0 ≤ Q) : 0 ≤ linearForceFactor n c K P Q :=
  mul_nonneg (linearForceCost_nonneg (layerCutCost_nonneg n (by norm_num))) (le_max_of_le_left hQ)
theorem linearStressFactor_nonneg (n : ℕ) (c P : ℝ) {K : ℝ} (hK : 0 ≤ K) (hQ : 0 ≤ Q) : 0 ≤ linearStressFactor n c K P Q :=
  mul_nonneg (linearStressCost_nonneg (layerCutCost_nonneg n (by norm_num)) (motionFactor_nonneg n c hK)) (le_max_of_le_left hQ)

private theorem moving_linear (n : ℕ) (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1 + supEnergy E) < 1 / 40) (hb : 0 < b) (ha : 0 < a) (hq : 0 < q)
    (hδ : a * q ≤ 1 + supEnergy E) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (α β : ℝ) :
    let D := b / a; let R := extendedRadius E c b a q; let m := moving_cut n hE hc hsmall hb ha hq hδ α β
    ∀ᵐ t ∂volume.restrict (Icc α β), ∀ d, 0 < d → ∀ V : Velocity, VelocityBounds D d b P Q (V t) → Equivariant (V t) →
      LinearBounds D (layer n (R t) 17 / D) (linearForceFactor n c K P Q * linearForce b (R t) d)
        (linearStressFactor n c K P Q * linearStress b (R t) d) (m.linear D (√b)⁻¹ V t) := by
  intro D R m
  let r := relativeRadius D R; let S (s : ℝ) := layer n (R s) 17 / D
  let χ := movingGate n E c b a q; let ψ := movingSlope n E c b a q
  have hD : 0 < D := div_pos hb ha
  have hr (t : ℝ) : 0 < R t := (extendedRadius_floor hc hb ha hq E t).1.trans_le (extendedRadius_floor hc hb ha hq E t).2
  have hs (t : ℝ) : R t ≤ D / 40 := (extendedRadius_upper hE hc hsmall hb ha hδ t).1.trans (extendedRadius_upper hE hc hsmall hb ha hδ t).2.le
  have hS : Continuous S := (continuous_const.mul (extendedRadius_lipschitz hK hc hb ha hq).continuous).div_const _
  have hα := m.linear_support hS.continuousOn
    (fun t _ => (layer_bounds n (hr t) hD (by norm_num : (0 : ℝ) ≤ 17) (by norm_num)).1)
    (fun t _ => layer_small n (hr t) (hs t) (by norm_num) (by norm_num))
    (fun t _ x hx => (congrArg (gateTime E b a q t * ·) (layerCut_outside n (hr t) hD (by norm_num : (13 : ℝ) < 17) x hx)).trans (mul_zero _))
  filter_upwards [hα, m.motion_equivariant (fun t _ => movingGate_act n E c b a q t),
    ae_restrict_of_ae (movingSlope_jet n hE hK hc hsmall hb ha hq hδ)] with t hout heq hψ d hd V hv he
  have hχ' := movingGate_jet n hE hc hsmall hb ha hq hδ t
  have hR₀ := hr t; have hr₀ : 0 < R t / D := div_pos hR₀ hD
  have hr' : R t / D < 1 / 2 := (div_lt_iff₀ hD).mpr (by linarith [hs t])
  have hh := div_le_self hr₀.le (by norm_num : (1 : ℝ) ≤ 16)
  have hM := motionFactor_nonneg n c K.coe_nonneg
  have hmass : physicalL1 D (unitLocalMotion hr₀ (χ t) (ψ t) (deriv r t / r t) (V t)) ≤
      (√b)⁻¹ * motionFactor n c K / R t ^ 2 * localBoxMass D (R t / D) (V t) :=
    (moving_mass n hD hR₀ hr' hχ' hψ.1 hψ.2 hv.smooth).trans_eq
      (by rw [Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow, motionFactor]; ring)
  have hh' := heq (V t) hv.smooth he
  exact ⟨linearInput_smooth D _ hr₀ hh hr' hχ'.smooth hψ.1.smooth hχ'.outside hψ.1.outside hv.smooth _,
    linearInput_equivariant D _ hr₀ hh hr' hχ'.smooth hχ'.outside (movingGate_act n E c b a q t) hv.smooth he hh',
    hout _ _ V, hv.linear_mass hD hd hb hP hQ hR₀ hr' hχ' hψ.1.smooth hψ.1.outside hM hmass,
    hv.linear_stress hD hd hb hP hQ hR₀ hr' hχ' hψ.1.smooth hψ.1.outside he (movingGate_act n E c b a q t) hh' hM hmass⟩

end CriticalNS.Scale

namespace CriticalNS

/-!
## Linear Errors Across All Bands Within One Step

The stress sum is free of the band count. The derivative part of the force takes the minimum of the band-counting and geometric-sum bounds.
Both pre- and post-projection equations and temporal differentiation at every spatial point hold on the same full-measure set.
-/

open Damped Chart Radial Pulse Rotations Scale
open scoped ENNReal

variable {D b a c q R s α β P Q A T : ℝ} {k n : ℕ}

namespace Scale

@[expose] def linearStressSeries (b R : ℝ) := 22 / 7 * ((√b)⁻¹ * R ^ (-(1 / 4 : ℝ)))

@[expose] def linearForceSeries (b R : ℝ) (k : ℕ) :=
  linearStressSeries b R / R + min (((k : ℝ) + 1) / R) (4 * √(((√b)⁻¹ * R ^ (-(1 / 4 : ℝ))) / R))

theorem linearStressSeries_nonneg (hb : 0 < b) (hR : 0 < R) : 0 ≤ linearStressSeries b R := by
  unfold linearStressSeries; positivity

theorem linearForceSeries_nonneg (hb : 0 < b) (hR : 0 < R) (k : ℕ) : 0 ≤ linearForceSeries b R k := by
  unfold linearForceSeries linearStressSeries; positivity

end Scale

namespace Fourier.LinearBounds

theorem bands {U : Bands D (wavelength D k) → Slice} (hD : 0 < D) (hb : 0 < b) (hR : 0 < R) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (h : ∀ w : Bands D (wavelength D k), LinearBounds D s (A * linearForce b R (wavelength D w))
      (T * linearStress b R (wavelength D w)) (U w)) :
    LinearBounds D s (A * linearForceSeries b R k) (T * linearStressSeries b R) (∑ w, U w) := by
  refine (sum hD (fun w : Bands D (wavelength D k) => mul_nonneg hT (linearStress_pos hb hR (wavelength_pos hD w)).le) h).mono
    le_rfl ?_ ?_
  · rw [← Finset.mul_sum, Finset.sum_coe_sort _ (fun i => linearForce b R (wavelength D i))]
    have hc : (retained D (wavelength D k)).card = k + 1 := (Fintype.card_coe _).symm.trans (bands_card hD k)
    refine mul_le_mul_of_nonneg_left ?_ hA
    simpa only [hc, Nat.cast_add, Nat.cast_one, linearForceSeries, linearStressSeries] using
      sum_linearForce hb hR hD (retained D (wavelength D k))
  · rw [← Finset.mul_sum, Finset.sum_coe_sort _ (fun i => linearStress b R (wavelength D i))]
    exact mul_le_mul_of_nonneg_left (sum_linearStress hb hR hD _) hT

end Fourier.LinearBounds

variable [CriticalNS.Scale.Exponents]

namespace Damped.TimeCorrection

variable {E : ℝ → ℝ} {K : ℝ≥0} {ρ J : ℝ} {v : Velocity} {F G : ℝ → Residual}
  {hD : 0 < D} {U X Y : Bands D (wavelength D k) → Velocity}

theorem linear_step (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (hX : ∀ w, BoundedPartialsOn (X w) α β) (hab : α ≤ β)
    (he : ∀ t ∈ Icc α β, ∀ w, Equivariant (physicalCurl D (U w t))) (n : ℕ)
    (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c) (hsmall : c * √(1 + supEnergy E) < 1 / 40)
    (hb : 0 < b) (ha : 0 < a) (hq : 0 < q) (hδ : a * q ≤ 1 + supEnergy E) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (heq : D = b / a) :
    let R := extendedRadius E c b a q; let m := moving_cut n hE hc hsmall hb ha hq hδ α β
    let ν := (√b)⁻¹; let Z := totalVelocity D U; let H := totalVelocity D X
    ∀ᵐ t ∂volume.restrict (Icc α β),
      LinearBounds D (layer n (R t) 17 / D) (linearForceFactor n c K P Q * linearForceSeries b (R t) k)
        (linearStressFactor n c K P Q * linearStressSeries b (R t)) (m.linear D ν Z t) ∧
      m.slope Z H t - ν • physicalLaplace D (m.localInput Z t) =
        m.localInput (fun s => H s - ν • physicalLaplace D (Z s)) t + m.linear D ν Z t ∧
      m.projectedSlope Z H t - ν • physicalLaplace D (m.projected Z t) =
        m.projected (fun s => H s - ν • physicalLaplace D (Z s)) t + leray (m.linear D ν Z t) ∧
      (∀ x, HasDerivAt (fun s => m.localInput Z s x) (m.slope Z H t x) t) ∧
      (∀ x, HasDerivAt (fun s => m.projected Z s x) (m.projectedSlope Z H t x) t) := by
  subst D; intro R m ν Z H
  have hz := h.trace_total hX
  filter_upwards [moving_linear n hE hK hc hsmall hb ha hq hδ hP hQ α β, h.linear_sum hX hab m ν,
    ae_restrict_mem measurableSet_Icc, hz.slope, m.linear_projected (b / a) ν hz.smooth hz.slope,
    (hz.localize m).derivative, (hz.projected hab m).derivative] with t hbd hsum ht hxt hp h₁ h₂
  refine ⟨?_, m.linear_raw (b / a) ν ht (hz.smooth t ht) hxt, hp, h₁, h₂⟩
  have hr := extendedRadius_floor hc hb ha hq E t
  rw [hsum]
  exact LinearBounds.bands hD hb (hr.1.trans_le hr.2) (linearForceFactor_nonneg n c K P hQ)
    (linearStressFactor_nonneg n c P K.coe_nonneg hQ) fun w =>
      hbd _ (wavelength_pos hD w) (fun s => physicalCurl (b / a) (U w s)) (h.zall w ht).2 (he t ht w)

end Damped.TimeCorrection

end CriticalNS
