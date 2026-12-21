module

public import Hexagon.PathIdentity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 把理想脉冲的两份测度送到缩放环面。测试中保留空间导数的缩放，质量只乘 2πr³。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Pulse

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations
open scoped ENNReal RealInnerProductSpace ContDiff Topology Real

variable {a b r : ℝ} {A : ℝ → ℝ} {X : ℝ → Vec} {ξ : Vec}

def orbitPath (D : ℝ) (y : Torus) (X : ℝ → Vec) (t : ℝ) := y + scaledWrap D⁻¹ (X t)

theorem orbitPath_continuous (hX : IdealMotion (Icc a b) A ξ X) (D : ℝ) (y : Torus) :
    ContinuousOn (orbitPath D y X) (Icc a b) :=
  continuousOn_const.add
    (wrap_continuous.comp_continuousOn ((motion_continuous hX).const_smul D⁻¹))

theorem orbitPath_force (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : AbsolutelyContinuousOnInterval A a b) (D r : ℝ) (y : Torus) (φ : SpatialTest) :
    vectorPairing (impulseMeasure hab (orbitPath D y X) A ξ (2*π*r^3)) φ.val =
      windowImpulse hab hX hA D r y φ := by
  rw [impulseMeasure_pair hab (orbitPath_continuous hX D y) hA ξ _ (test_smooth φ).continuous]
  rfl

theorem orbitPath_stress (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : AbsolutelyContinuousOnInterval A a b) (ha : A a = 0) (hb : A b = 0)
    (D r : ℝ) (y : Torus) (φ : SpatialTest) :
    vectorPairing (pathStress hab (orbitPath D y X) A ξ (2*π*r^3)) (stressTest D φ) =
      windowImpulse hab hX hA D r y φ := by
  rw [pathStress_pair hab (orbitPath_continuous hX D y) hA ξ _ (stressTest D φ).continuous,
    windowImpulse_stress hab hX hA ha hb]
  simp only [rankTensor_test,orbitPath]

theorem orbitPath_variation (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : AbsolutelyContinuousOnInterval A a b) (hξ : ‖ξ‖ = 1) (hr : 0 ≤ r)
    (D : ℝ) (y : Torus) :
    (impulseMeasure hab (orbitPath D y X) A ξ (2*π*r^3)).variation univ ≤
        ENNReal.ofReal (2*π*r^3 * ∫ t in Ioc a b, |deriv A t|) ∧
      (pathStress hab (orbitPath D y X) A ξ (2*π*r^3)).variation univ =
        ENNReal.ofReal (2*π*r^3 * ∫ t in Ioc a b, A t^2) :=
  ⟨impulseMeasure_tv hab (orbitPath_continuous hX D y) hA hξ (by positivity),
    pathStress_tv_eq hab (orbitPath_continuous hX D y) hA hξ (by positivity)⟩

end Hexagon.Pulse
