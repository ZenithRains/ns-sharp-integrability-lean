module

public import CriticalNS.Vortex.OtherCopies
public import CriticalNS.Vortex.HillCommutator
public import CriticalNS.Vortex.HillPeriodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 周期张量中其他副本的误差。物理半径 a=Lr，保留零阶 a⁶ 和加权一阶 a⁷ 两项。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Chart
open scoped Real

variable {ξ : Vec} {K : Kernel} {a : ℝ}

def tensorUnit (ξ : Vec) (i j : Axis) (x : Vec) := component ξ i x * component ξ j x
def tensorPartial (ξ : Vec) (i j l : Axis) (x : Vec) :=
  component ξ i x * partialV ξ l j x + component ξ j x * partialV ξ l i x

theorem tensor_partial_integrable (hξ : ‖ξ‖ = 1) (i j l : Axis) :
    Integrable (tensorPartial ξ i j l) :=
  ((partial_integrable hξ l j).mul_of_top_right (component_top hξ i)).add
    ((partial_integrable hξ l i).mul_of_top_right (component_top hξ j))

theorem tensor_decay (hξ : ‖ξ‖ = 1) (i j : Axis) (x : Vec) :
    ‖tensorUnit ξ i j x‖ ≤ 36 / R x^6 := by
  rw [Real.norm_eq_abs, tensorUnit, abs_mul]
  have h (q : Axis) := (coord_le (V ξ x) q).trans (V_decay hξ x)
  refine (mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))).trans_eq ?_
  rw [div_mul_div_comm]
  ring

theorem tensor_partial_decay (hξ : ‖ξ‖ = 1) (i j l : Axis) (x : Vec) :
    ‖tensorPartial ξ i j l x‖ ≤ 264 / R x^7 := by
  have h (p q : Axis) : |component ξ p x * partialV ξ l q x| ≤ 132 / R x^7 := by
    have hv := (coord_le (V ξ x) p).trans (V_decay hξ x)
    have hd := (coord_le (dV ξ x (axis l)) q).trans (dV_decay hξ x (axis_norm l))
    rw [abs_mul]
    refine (mul_le_mul hv hd (abs_nonneg _) ((abs_nonneg _).trans hv)).trans_eq ?_
    rw [div_mul_div_comm]
    ring
  rw [Real.norm_eq_abs, tensorPartial]
  exact (abs_add_le _ _).trans ((add_le_add (h i j) (h j i)).trans_eq (by ring))

theorem weighted_partial_averaged {f g : Vec → ℝ} (ha : 0 < a) (hk : a*K.rOut < 1/2)
    (hf : Integrable f) (l : Axis)
    (hd : ∀ ψ : Vec → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ x, f x * fderiv ℝ ψ x (axis l)) = -(∫ x, g x * ψ x)) (x : Vec) :
    a * partialX l (averaged a K f) (wrap x) = periodSum (scaled a (average K g)) x := by
  rw [partialX_averaged ha hk hf, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [scaled_deriv ((average_smooth K hf.locallyIntegrable).differentiable (by simp)),
    smul_eq_mul, mul_inv_cancel_left₀ ha.ne', average_weak_partial K hf.locallyIntegrable hd]
  rfl


/-- 单个张量分量的中心副本与周期化之差。这里用带权一阶偏导，尚未加入换元后的体积。 -/
theorem tensor_copies (ha : 0 < a) (hk : a*K.rOut < 1/2)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (i j l : Axis) :
    (∫ x in cube, ‖periodTensor a K ξ i j (wrap x) -
      scaled a (average K (tensorUnit ξ i j)) x‖) ≤ 24576 * π * a^6 ∧
    (∫ x in cube, ‖a * partialX l (periodTensor a K ξ i j) (wrap x) -
      scaled a (average K (tensorPartial ξ i j l)) x‖) ≤ 540672 * π * a^7 := by
  have hf : Integrable (tensorUnit ξ i j) := tensor_integrable hξ i j
  have hg := tensor_partial_integrable hξ i j l
  have h0 := average_decay (by norm_num : (0:ℝ) ≤ 36)
    hf.locallyIntegrable (tensor_decay hξ i j) hK
  have h1 := average_decay (by norm_num : (0:ℝ) ≤ 264)
    hg.locallyIntegrable (tensor_partial_decay hξ i j l) hK
  change (∫ x in cube, ‖averaged a K (tensorUnit ξ i j) (wrap x) - _‖) ≤ _ ∧
    (∫ x in cube, ‖a * partialX l (averaged a K (tensorUnit ξ i j)) (wrap x) - _‖) ≤ _
  simp_rw [averaged_wrap, weighted_partial_averaged (g := tensorPartial ξ i j l) ha hk
    hf l (tensor_weak_partial hξ i j l)]
  constructor
  · refine (other_scaled_decay ha (average_isIntegrable K hf) 2 (by positivity) h0).trans_eq ?_
    norm_num
    ring
  · refine (other_scaled_decay ha (average_isIntegrable K hg) 3 (by positivity) h1).trans_eq ?_
    norm_num
    ring


end CriticalNS.Hill
