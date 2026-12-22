module

public import CriticalNS.Iteration.DampedLocalJets
public import CriticalNS.Iteration.DampedLerayTime

/-!
# 时间修正的移动局域化

在同一满测时间集上对所有空间点取导数。投影前和投影后均保留闭区间
的真实原函数，逐带或对总和使用都没有额外时间原子。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier MeasureTheory Set Filter
open scoped Topology NNReal

variable {a b σ : ℝ} {R R' : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ} {V H : Velocity}

namespace Fourier.MovingCut

def projected (m : MovingCut a b σ R R' χ ψ) (V : Velocity) (t : ℝ) : Slice :=
  leray (m.localInput V t)

def projectedSlope (m : MovingCut a b σ R R' χ ψ) (V H : Velocity) (t : ℝ) : Slice :=
  leray (m.slope V H t)

theorem projected_initial (m : MovingCut a b σ R R' χ ψ) (h₀ : V a = 0) :
    m.projected V a = 0 := by
  rw [projected,m.initial h₀]
  exact leray_const 0

theorem localInput_sum {ι : Type*} [Fintype ι] {Z : ι → Velocity}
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

theorem strong_primitive (h : TimeTrace V H a b) (hab : a ≤ b) (h₀ : V a = 0) :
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

theorem unique_slope_sum {ι : Type*} [Fintype ι] {Z X : ι → Velocity}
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

theorem moving_band (h : TimeCorrection hL n B ρ P Q K a b v F G U X E)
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

theorem moving_total (h : TimeCorrection hL n B ρ P Q K a b v F G U X E)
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
