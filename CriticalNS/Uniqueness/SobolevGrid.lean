module

public import CriticalNS.Foundation.TorusAxis
public import CriticalNS.Foundation.CoreGeometry
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! 单位三维环面上的 W¹,¹ 不等式。沿一周期以中点为零点分部积分，每轴导数的系数为 1/2，再用乘积空间的网格线不等式。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Sobolev

open MeasureTheory Set Filter CriticalNS.Damped
open scoped Real ENNReal RealInnerProductSpace Topology


variable {f g H : Torus → ℝ} {j : Axis}

/-- 任意一个周期，左右端点值相同。 -/
theorem interval_repr {F G : ℝ → ℝ} {a : ℝ} (hF : Continuous F) (hG : Continuous G)
    (hd : ∀ t, HasDerivAt F (G t) t) (hp : F (a+1) = F a) :
    (∫ t in a..a+1, F t + (t-a-1/2) * G t) = F a := by
  have hder (t : ℝ) : HasDerivAt (fun s => (s-a-1/2)*F s) (F t + (t-a-1/2)*G t) t := by
    simpa only [one_mul] using
      (((hasDerivAt_id' t).sub_const a).sub_const (1/2)).fun_mul (hd t)
  have hc : Continuous (fun t => F t + (t-a-1/2) * G t) :=
    hF.add (((continuous_id.sub continuous_const).sub continuous_const).mul hG)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    (hc.intervalIntegrable _ _), hp]
  ring

theorem line_bound (hf : Continuous f) (hg : Continuous g) (hH : Continuous H)
    (hd : ∀ x t, HasDerivAt (fun s => f (axisSet j x s)) (g (axisSet j x t)) t)
    (hm : ∀ x, |f x| + 1/2 * |g x| ≤ H x) (x : Torus) :
    |f x| ≤ ∫ y : UnitAddCircle, H (Function.update x j y) := by
  let a := (AddCircle.equivIoc (1:ℝ) 1 (x j)).val
  have hax : axisSet j x a = x := Function.update_eq_self_iff.mpr AddCircle.coe_equivIoc
  have hper : axisSet j x (a+1) = x := by
    unfold axisSet
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    exact hax
  have hc : Continuous (axisSet j x) :=
    continuous_const.update j (AddCircle.continuous_mk' 1)
  let F (t : ℝ) := f (axisSet j x t)
  let G (t : ℝ) := g (axisSet j x t)
  have hF : Continuous F := hf.comp hc
  have hG : Continuous G := hg.comp hc
  have hv : Continuous (fun t => F t + (t-a-1/2) * G t) :=
    hF.add (((continuous_id.sub continuous_const).sub continuous_const).mul hG)
  have hr : (∫ t in a..a+1, F t + (t-a-1/2) * G t) = f x := by
    rw [interval_repr hF hG (hd x) (by simp only [F, hax, hper])]
    simp only [F, hax]
  have hl : a ≤ a+1 := by linarith
  rw [← hr, ← UnitAddCircle.intervalIntegral_preimage a (fun y => H (Function.update x j y))]
  refine (intervalIntegral.abs_integral_le_integral_abs hl).trans
    (intervalIntegral.integral_mono_on hl (hv.abs.intervalIntegrable _ _)
      ((hH.comp hc).intervalIntegrable _ _) ?_)
  intro t ht
  refine (abs_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) (hm (axisSet j x t)))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) (abs_nonneg _)

/-- 逐轴平均估计自动给出三维环面的 3/2 次范数控制。 -/
theorem grid_bound {E : Type*} [NormedAddCommGroup E] {u : Torus → E}
    (hu : AEStronglyMeasurable u dx) (hH : Continuous H) (hpos : ∀ x, 0 ≤ H x)
    (hb : ∀ x j, ‖u x‖ ≤ ∫ y : UnitAddCircle, H (Function.update x j y)) :
    eLpNorm u (3 / 2) dx ≤ ENNReal.ofReal (∫ x, H x ∂dx) := by
  have hp : Real.HolderConjugate (Fintype.card Axis : ℝ) (3/2) := by
    norm_num [Axis, Real.holderConjugate_iff]
  have hg := lintegral_prod_lintegral_pow_le
    (fun _ : Axis => (volume : Measure UnitAddCircle)) hp hH.measurable.ennreal_ofReal
  have he : Measure.pi (fun _ : Axis => (volume : Measure UnitAddCircle)) = dx := by
    unfold dx
    simp_rw [haar_unit_eq_volume]
  rw [he, ← ofReal_integral_eq_lintegral_ofReal
    (hH.integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ hpos)] at hg
  have hi : (∫⁻ x, ‖u x‖ₑ ^ (3 / 2 : ℝ) ∂dx) ≤
      ENNReal.ofReal (∫ x, H x ∂dx) ^ (3/2:ℝ) := by
    refine le_trans ?_ hg
    refine lintegral_mono fun x => ?_
    have hx : ‖u x‖ₑ ^ (3 / 2 : ℝ) =
        ∏ _i : Axis, ‖u x‖ₑ ^ (1 / ((Fintype.card Axis:ℝ) - 1)) := by
      rw [Finset.prod_const, Finset.card_univ, ← ENNReal.rpow_mul_natCast]
      norm_num [Axis]
    rw [hx]
    refine Finset.prod_le_prod fun i _ => ?_
    refine ENNReal.rpow_le_rpow ?_ (by norm_num [Axis])
    have hc : Continuous (fun y : UnitAddCircle => H (Function.update x i y)) :=
      hH.comp (continuous_const.update i continuous_id)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (ae_of_all _ (fun y => hpos (Function.update x i y))), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb x i)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num)
    (ENNReal.div_ne_top (by norm_num) (by norm_num)) hu]
  norm_num only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
  refine (ENNReal.rpow_le_rpow hi (by norm_num : (0:ℝ) ≤ 2/3)).trans_eq ?_
  rw [← ENNReal.rpow_mul]
  norm_num

/-- 带连续偏导数的周期函数，导数以任意逐轴表达式给定。 -/
theorem first_order {G : Axis → Torus → ℝ} (hf : Continuous f) (hg : ∀ j, Continuous (G j))
    (hd : ∀ j x t, HasDerivAt (fun s => f (axisSet j x s)) (G j (axisSet j x t)) t) :
    eLpNorm f (3 / 2) dx ≤ ENNReal.ofReal
      ((∫ x, |f x| ∂dx) + 1/2 * ∑ j, ∫ x, |G j x| ∂dx) := by
  let H (x : Torus) := |f x| + 1/2 * ∑ j, |G j x|
  have hsum : Continuous (fun x => ∑ j, |G j x|) :=
    continuous_finsetSum _ fun j _ => (hg j).abs
  have hc : Continuous H := hf.abs.add (continuous_const.mul hsum)
  have hp : ∀ x, 0 ≤ H x := by intro x; unfold H; positivity
  have he : (∫ x, H x ∂dx) = (∫ x, |f x| ∂dx) + 1/2 * ∑ j, ∫ x, |G j x| ∂dx := by
    unfold H
    rw [integral_add (g := fun x => 1/2 * ∑ j, |G j x|)
      (hf.abs.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((continuous_const.mul hsum).integrable_of_hasCompactSupport (.of_compactSpace _)),
      integral_const_mul, integral_finsetSum _ fun j _ =>
        (hg j).abs.integrable_of_hasCompactSupport (.of_compactSpace _)]
  rw [← he]
  refine grid_bound hf.aestronglyMeasurable hc hp fun x j => ?_
  rw [Real.norm_eq_abs]
  refine line_bound hf (hg j) hc (hd j) (fun y => ?_) x
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun i => |G i y|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)) (by norm_num))

theorem smooth_scalar (hf : SmoothScalar f) :
    eLpNorm f (3 / 2) dx ≤ ENNReal.ofReal
      ((∫ x, |f x| ∂dx) + 1/2 * ∑ j, ∫ x, |partialX j f x| ∂dx) :=
  first_order hf.continuous (fun j => (hf.partialX j).continuous) (hasDerivAt_axisSet hf)

end CriticalNS.Sobolev
