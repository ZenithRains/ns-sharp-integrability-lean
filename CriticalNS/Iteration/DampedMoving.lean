module

public import CriticalNS.Iteration.DampedLocalTime

/-!
# 局域化移动窗口

R 是单位环面上的半径，σ 是全窗口统一的支撑上界。ψ 为 χ 的时间导数代表。
时间乘法公式只需 ψ 与其空间首导数满足逐点等式。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open CriticalNS.Damped Bogovskii Chart MeasureTheory Set Filter Metric
open scoped Topology NNReal

structure MovingCut (a b σ : ℝ) (R R' : ℝ → ℝ) (χ ψ : ℝ → Torus → ℝ) : Prop where
  small : σ < 1/2
  pos : ∀ s, 0 < R s
  lip : ∃ K : ℝ≥0, LipschitzOnWith K R (Icc a b)
  radius : ∀ s ∈ Icc a b, R s / 16 ≤ σ
  smooth : ∀ s ∈ Icc a b, SmoothScalar (χ s)
  support : ∀ s ∈ Icc a b, ∀ x, σ < flatDist x 0 → χ s x = 0
  control : ∀ l : List Axis, TimeControl (Icc a b) (fun s => partials l (χ s))
  derivative : ∀ᵐ t ∂volume.restrict (Icc a b),
    HasDerivAt R (R' t) t ∧ SmoothScalar (ψ t) ∧
    (∀ x, HasDerivAt (fun s => χ s x) (ψ t x) t) ∧
    ∀ j x, HasDerivAt (fun s => partialX j (χ s) x) (partialX j (ψ t) x) t

variable {a b σ : ℝ} {R R' : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ} {V H : Velocity}

namespace MovingCut

def localInput (h : MovingCut a b σ R R' χ ψ) (V : Velocity) (t : ℝ) : Slice :=
  unitLocal (h.pos t) (χ t) (V t)

def motion (h : MovingCut a b σ R R' χ ψ) (V : Velocity) (t : ℝ) : Slice :=
  unitLocalMotion (h.pos t) (χ t) (ψ t) (R' t / R t) (V t)

def slope (h : MovingCut a b σ R R' χ ψ) (V H : Velocity) (t : ℝ) : Slice :=
  h.localInput H t + h.motion V t

theorem smooth_input (h : MovingCut a b σ R R' χ ψ) {t : ℝ}
    (ht : t ∈ Icc a b) (hv : SmoothSlice (V t)) : SmoothSlice (h.localInput V t) :=
  unitLocal_smooth (h.pos t) (h.radius t ht) h.small (h.smooth t ht) (h.support t ht) hv

theorem input_outside (h : MovingCut a b σ R R' χ ψ) {t : ℝ}
    (ht : t ∈ Icc a b) (V : Velocity) (x : Torus) (hx : σ < flatDist x 0) :
    h.localInput V t x = 0 :=
  unitLocal_outside (h.pos t) (h.radius t ht) h.small (h.support t ht) (V t) x hx

theorem input_control (h : MovingCut a b σ R R' χ ψ)
    (hv : TimeControl (Icc a b) V) (hs : ∀ s ∈ Icc a b, SmoothSlice (V s)) :
    TimeControl (Icc a b) (h.localInput V) := by
  obtain ⟨_,hr⟩ := h.lip
  exact unitLocal_time_control h.pos hr h.radius h.small hv hs (h.control [])
    (fun j => h.control [j]) h.smooth h.support

theorem interior_ae (a b : ℝ) : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioo

theorem smooth_motion (h : MovingCut a b σ R R' χ ψ)
    (hs : ∀ s ∈ Icc a b, SmoothSlice (V s)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (h.motion V t) := by
  filter_upwards [h.derivative,interior_ae a b] with t hd ht
  have ht' := Ioo_subset_Icc_self ht
  have hm (y) (hy : σ < flatDist y 0) : ψ t y = 0 := by
    have hz : (fun s => χ s y) =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s h'
      exact h.support s h' y hy
    exact (hd.2.2.1 y).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hz)
  exact unitLocalMotion_smooth (h.pos t) (h.radius t ht') h.small (h.smooth t ht') hd.2.1
    (h.support t ht') hm (hs t ht') _

theorem smooth_slope (h : MovingCut a b σ R R' χ ψ)
    (hs : ∀ s ∈ Icc a b, SmoothSlice (V s))
    (hh : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (h.slope V H t) := by
  filter_upwards [h.smooth_motion hs,hh,ae_restrict_mem measurableSet_Icc] with t hm hH ht
  exact (h.smooth_input ht hH).add hm

theorem hasDeriv (h : MovingCut a b σ R R' χ ψ)
    (hv : TimeControl (Icc a b) V) (hs : ∀ s ∈ Icc a b, SmoothSlice (V s))
    (hh : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, HasDerivAt (fun s => V s x) (H t x) t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x,
      HasDerivAt (fun s => h.localInput V s x) (h.slope V H t x) t := by
  obtain ⟨_,hr⟩ := h.lip
  filter_upwards [h.derivative,interior_ae a b,hh,hd] with t ht hm hH hV
  exact unitLocal_time_deriv hm h.pos hr h.radius h.small hv hs (fun j => h.control [j])
    h.smooth h.support hH ht.2.1 ht.1 hV ht.2.2.1 ht.2.2.2

end MovingCut
end CriticalNS.Fourier
