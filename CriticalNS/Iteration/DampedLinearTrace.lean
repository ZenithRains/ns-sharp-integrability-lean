module

public import CriticalNS.Iteration.DampedLinearCut

/-!
# 线性时间交换子的逐时恒等式

零截断与零截断斜率推出每个输入都消失，无需在能量的零点回收半径。
扩散部分逐时与有限和交换，时间部分使用共同的满测时间集。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Bogovskii Pulse Rotations MeasureTheory Set Filter

variable {a b σ r : ℝ} {R R' : ℝ → ℝ} {χ ψ : ℝ → Torus → ℝ}
  {V H : Velocity}

namespace Fourier

theorem unitAdj_zero (ρ : Vec → ℝ) : unitAdj ρ 0 = 0 := by
  have hz : curlAdj ρ (compactVectorLift 0) = 0 := by
    ext x i
    simp [curlAdj_apply,weighted,Bogovskii.slab,Bogovskii.fiber,compactVectorLift_apply]
  funext x
  simp [unitAdj,hz,period,periodSum]

theorem cutoffCross_zero_cut (u : Slice) : cutoffCross 0 u = 0 := by
  ext x i
  simp [cutoffCross,gradientX_zero,cross_coord]

theorem unitLocal_zero_cut (hr : 0 < r) (u : Slice) : unitLocal hr 0 u = 0 := by
  funext x
  simp [unitLocal,cutoffCross_zero_cut,unitCurlAdj_zero]

theorem unitLocalMotion_zero_cut (hr : 0 < r) (q : ℝ) (u : Slice) :
    unitLocalMotion hr 0 0 q u = 0 := by
  rw [unitLocalMotion,unitLocal_zero_cut,cutoffCross_zero_cut,unitCurlAdjRate_eq_adj,
    unitAdj_zero,smul_zero,add_zero]

theorem physicalLaplace_zero (D : ℝ) : physicalLaplace D 0 = 0 := by
  have hc : SmoothSlice 0 := fun _ => contDiff_const
  have h := physicalLaplace_add hc hc D
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem linearInput_zero_cut (D ν : ℝ) (hr : 0 < r) (q : ℝ) (u : Slice) :
    linearInput D ν hr 0 0 q u = 0 := by
  rw [linearInput,unitLocalMotion_zero_cut,diffusionInput,unitLocal_zero_cut,
    unitLocal_zero_cut,physicalLaplace_zero,sub_zero,smul_zero,sub_zero]

theorem diffusionInput_sum {ι : Type} [Fintype ι] {Z : ι → Slice} {φ : Torus → ℝ}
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

def linear (m : MovingCut a b σ R R' χ ψ) (D ν : ℝ) (V : Velocity) (t : ℝ) : Slice :=
  linearInput D ν (m.pos t) (χ t) (ψ t) (R' t / R t) (V t)

theorem linear_raw (m : MovingCut a b σ R R' χ ψ) (D ν : ℝ) {t : ℝ}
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

theorem linear_projected (m : MovingCut a b σ R R' χ ψ) (D ν : ℝ)
    (hv : ∀ t ∈ Icc a b, SmoothSlice (V t))
    (hh : ∀ᵐ t ∂volume.restrict (Icc a b), SmoothSlice (H t)) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      m.projectedSlope V H t - ν • physicalLaplace D (m.projected V t) =
        m.projected (fun s => H s - ν • physicalLaplace D (V s)) t +
          leray (m.linear D ν V t) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,m.slope_outside,hh] with t ht hs hh'
  exact linearInput_projected D ν (m.pos t) (m.radius t ht) m.small (m.smooth t ht) hs.1
    (m.support t ht) hs.2 (hv t ht) hh' _

theorem off (m : MovingCut a b σ R R' χ ψ) {t : ℝ} (hχ : χ t = 0) (hψ : ψ t = 0)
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
