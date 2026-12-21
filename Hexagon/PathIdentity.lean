module

public import Hexagon.PathImpulse
public import Hexagon.ResidualCutoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 沿欧氏轨道的动量测度等于正应力测度的散度。测试允许任意 C¹ 向量场。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Pulse

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations
open scoped ENNReal RealInnerProductSpace ContDiff Topology Real

variable {a b : ℝ} {A : ℝ → ℝ} {X : ℝ → Vec} {ξ : Vec}

/-- 应力以列存储，两次指标收缩得到方向导数在 ξ 上的投影。 -/
def testMatrix (T : Vec →L[ℝ] Vec) : StressSpace := WithLp.toLp 2 fun j => T (Hill.axis j)

theorem testMatrix_rank (T : Vec →L[ℝ] Vec) (ξ : Vec) :
    ⟪testMatrix T,rankTensor ξ⟫ = ⟪ξ,T ξ⟫ := by
  rw [PiLp.inner_apply,real_inner_comm (T ξ) ξ]
  have he := congrArg T (axis_decomposition ξ)
  rw [map_sum] at he
  rw [← he,sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ⟪T (Hill.axis j),ξ j • ξ⟫ = _
  rw [map_smul,real_inner_smul_left,real_inner_smul_right]

theorem impulse_eq_div (hab : a ≤ b) (hX : IdealMotion (Icc a b) A ξ X)
    (hA : AbsolutelyContinuousOnInterval A a b) (ha : A a = 0) (hb : A b = 0)
    (m : ℝ) {φ : Vec → Vec} (hφ : ContDiff ℝ 1 φ) :
    vectorPairing (impulseMeasure hab X A ξ m) φ =
      vectorPairing (pathStress hab X A ξ m) (fun x => -testMatrix (fderiv ℝ φ x)) := by
  have hc := hφ.continuous_fderiv one_ne_zero
  have hcont : Continuous (fun x => -testMatrix (fderiv ℝ φ x)) :=
    ((PiLp.continuous_toLp 2 (fun _ : Axis => Vec)).comp (continuous_pi fun j =>
      hc.clm_apply (continuous_const (y := Hill.axis j)))).neg
  have hi := ideal_impulse hab hX hA ha hb ((innerSL ℝ ξ).contDiff.comp hφ)
  simp_rw [intervalIntegral.integral_of_le hab] at hi
  rw [impulseMeasure_pair hab (motion_continuous hX) hA ξ m hφ.continuous,
    pathStress_pair hab (motion_continuous hX) hA ξ m hcont]
  refine congrArg (m * ·) (hi.trans ?_)
  rw [← integral_neg]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [inner_neg_left,testMatrix_rank,mul_neg,
    ((innerSL ℝ ξ).hasFDerivAt.comp _ ((hφ.differentiable one_ne_zero _).hasFDerivAt)).fderiv]
  rfl

end Hexagon.Pulse
