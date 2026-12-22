module

public import CriticalNS.Iteration.DampedLocalPrimitive
public import CriticalNS.Correction.LerayEndpoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leray 投影保持时间差商的局部一致极限

令误差的一致范数 U 趋零，只要求旋度的一致范数不超过某个 W。先固定
任意短的截断半径 r，低频项按 U 收敛。高频项界 2 r C W 随 r 趋零。
此论证只用差商所在时刻的局部假设，不需要斜率的时间连续性。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier MeasureTheory Set Filter
open scoped Topology NNReal

variable {a b t D W : ℝ} {V H : Velocity} {u : Slice}

namespace Fourier

theorem leray_uniform_limit {α : Type*} {l : Filter α} {v : α → Slice} {U : α → ℝ}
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

theorem leray_slope_error {s : ℝ} (hs : SmoothSlice (V s))
    (ht : SmoothSlice (V t)) (hu : SmoothSlice u) :
    leray (slope V t s - u) = slope (fun r => leray (V r)) t s - leray u := by
  rw [slope_def_module,slope_def_module,leray_sub ((hs.sub ht).smul _) hu,
    leray_smul (hs.sub ht),leray_sub hs ht]

theorem smooth_slope {s : ℝ} (hs : SmoothSlice (V s))
    (ht : SmoothSlice (V t)) : SmoothSlice (slope V t s) := by
  rw [slope_def_module]
  exact (hs.sub ht).smul _

theorem leray_derivAt (hD : 0 < D) (hs : ∀ᶠ s in 𝓝 t, SmoothSlice (V s))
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

theorem TimeLipschitzOn.curl_increment (hl : TimeLipschitzOn V a b)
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

theorem TimeLipschitzOn.curl_slope (hl : TimeLipschitzOn V a b)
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

theorem TimeLipschitzOn.partials (hl : TimeLipschitzOn V a b) (j : List Axis) :
    TimeLipschitzOn (fun t => partialsSlice j (V t)) a b := by
  intro k
  obtain ⟨C,hC⟩ := hl (k+j.length)
  refine ⟨C,fun l hl' x => ?_⟩
  simpa only [partialsSlice_append] using hC (l++j)
    (by rw [List.length_append]; exact Nat.add_le_add_right hl' _) x

theorem TimeLipschitzOn.leray_lipschitz (hl : TimeLipschitzOn V a b)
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

theorem TimeLipschitzOn.leray_strong_derivative (hl : TimeLipschitzOn V a b) (hab : a ≤ b)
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

theorem pointwise_of_strong_derivative (hs : ∀ t ∈ Icc a b, Continuous (V t))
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

theorem TimeLipschitzOn.leray_derivative (hl : TimeLipschitzOn V a b) (hab : a ≤ b)
    (hs : ∀ t ∈ Icc a b, SmoothSlice (V t))
    (hh : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => V s x) (H t x) t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x,
      HasDerivAt (fun s => Fourier.leray (V s) x) (Fourier.leray (H t) x) t :=
  pointwise_of_strong_derivative (fun t ht => (smooth_leray (hs t ht)).continuous)
    (hh.mono fun _ h => (smooth_leray h).continuous) (hl.leray_strong_derivative hab hs hh hd)

theorem TimeLipschitzOn.leray_primitive (hl : TimeLipschitzOn V a b) (hab : a ≤ b)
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
