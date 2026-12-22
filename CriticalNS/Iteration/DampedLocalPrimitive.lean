module

public import CriticalNS.Iteration.DampedMoving

/-!
# 移动截断后的原函数

逐点的 Lipschitz 时间函数从左端点值与导数恢复。连续函数空间中的
导数则在同一满测时间集上实现所有空间点的差商一致收敛。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier MeasureTheory Set Filter
open scoped Topology NNReal

variable {a b σ : ℝ} {R R' : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ} {V H : Velocity}

namespace Damped

theorem TimePrimitive.of_lipschitz_real {P G : ℝ → ℝ} {C : ℝ≥0} (hab : a ≤ b)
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

theorem TimePrimitive.of_lipschitz_vec {P G : ℝ → Vec} {C : ℝ≥0} (hab : a ≤ b)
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

theorem TimeControl.strong_primitive (hv : TimeControl (Icc a b) V) (hab : a ≤ b)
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

theorem strong_primitive (h : MovingCut a b σ R R' χ ψ) (hab : a ≤ b) (h₀ : V a = 0)
    (hv : TimeControl (Icc a b) V) (hs : ∀ s ∈ Icc a b, SmoothSlice (V s))
    (hh : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => V s x) (H t x) t) :
    TimePrimitive (sliceMap (h.localInput V)) (sliceMap (h.slope V H)) a b :=
  (h.input_control hv hs).strong_primitive hab (h.initial h₀)
    (fun t ht => (h.smooth_input ht (hs t ht)).continuous)
    ((h.smooth_slope hs hh).mono fun _ h => h.continuous) (h.hasDeriv hv hs hh hd)

end Fourier.MovingCut
end CriticalNS
