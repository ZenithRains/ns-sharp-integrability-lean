module

public import CriticalNS.Iteration.DampedLinearTrace
public import CriticalNS.Iteration.DampedBandLinear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# 逐带线性余项的合并接口

s 是真实支撑的单位半径，A 是压力投影前质量的上界，T 是投影测试上的
应力代价。有限和使用同一支撑球。任意零测时间集外都可以换用这些代表。
-/

@[expose] public section
noncomputable section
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

theorem invariant (h : LinearBounds D s A T u) (hD : 0 < D) :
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

theorem slope_support (m : MovingCut a b σ R R' χ ψ)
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

theorem linear_support (m : MovingCut a b σ R R' χ ψ)
    (hS : ContinuousOn S (Icc a b)) (h₀ : ∀ t ∈ Icc a b, R t/16 ≤ S t)
    (hs : ∀ t ∈ Icc a b, S t < 1/2)
    (hc : ∀ t ∈ Icc a b, ∀ x, S t < flatDist x 0 → χ t x = 0) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ D ν V x, S t < flatDist x 0 → m.linear D ν V t x = 0 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,m.slope_support hS hc] with t ht hp
  exact fun D ν V => linearInput_outside D ν (m.pos t) (h₀ t ht) (hs t ht)
    (hc t ht) hp _ (V t)

end MovingCut
end CriticalNS.Fourier
