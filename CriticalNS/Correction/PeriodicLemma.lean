module

public import CriticalNS.Correction.GreenEstimate
public import CriticalNS.Correction.GreenHessian
public import CriticalNS.Vortex.PeriodicCost
public import CriticalNS.Correction.ProjectedEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
公开引理 2.4 的五项结论。空间变量属于单位环面，物理长度为 D 倍，
体积为 D³ dx。平滑项保留二次阶，能量的周期项无需对数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill
open MeasureTheory Chart CriticalNS.Fourier Pulse
open scoped Real

def velocityCost := valueTailCost greenCost + gradientTailCost greenCost

theorem velocityCost_pos : 0 < velocityCost := by
  have h₀ := greenCost_nonneg 0
  have h₁ := greenCost_nonneg 1
  unfold velocityCost valueTailCost gradientTailCost
  positivity

theorem periodic_lemma {r D : ℝ} {K : Kernel} {ξ : Vec}
    (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    let W := periodVelocity (r/D) K ξ
    let Q := periodError (r/D) K ξ
    let μ := boxVolume D⁻¹
    let s := fun x => D * flatDist x 0
    let L := 1 + Real.log (D/r)
    (∀ x, ‖W x‖ + (r + s x) * ‖spatialGradient D W x‖ ≤
      velocityCost * (1 + s x / r)⁻¹ ^ 3) ∧
    (∫ x, ‖W x‖ ∂μ) + (∫ x, s x * ‖spatialGradient D W x‖ ∂μ) ≤
      4*π * velocityCost * r^3 * L ∧
    (∫ x, ‖spatialGradient D W x‖ ∂μ) + r * (∫ x, ‖velocityHessian D W x‖ ∂μ) ≤
      gradientMassCost greenCost * r^2 ∧
    tensorMass μ Q + r * tensorGradientMass D Q ≤
      r^3 * (smoothingErrorCost * K.rOut^2 + periodicErrorCost greenCost * (r/D)^3 * L) ∧
    |(∫ x, ‖W x‖^2 ∂μ) - CV * r^3| ≤
      r^3 * (smoothingEnergyCost * K.rOut^2 + periodicEnergyCost greenCost * (r/D)^3) := by
  have ha := div_pos hr hD
  have ha' : r/D ≤ 1/100 := (div_le_iff₀ hD).mpr (by linarith)
  have h := green_comparison ha ha' hK hξ
  exact ⟨h.tail_physical hD hr hr' hK hξ, h.massw hD hr hr' hK hξ, h.gradw hD hr hr' hK hξ,
    h.errorw hD hr hr' hK hξ, h.energyw hD hr (by nlinarith) hξ⟩

end CriticalNS.Hill
