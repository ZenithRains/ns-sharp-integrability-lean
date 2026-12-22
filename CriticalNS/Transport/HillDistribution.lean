module

public import CriticalNS.Transport.HillDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 引理 2.3 的分布恒等式与张量积分。沿坐标线分部积分，允许测试一次矩。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

variable {ξ : Vec} {f g ψ : Vec → ℝ}

/-- 逐分量弱偏导。跨球面的连续性在分段积分中使用。 -/
theorem weak_axis (j : Axis) (hc : Continuous f) (hi : Integrable g) (hm : Measurable g)
    (hd : ∀ (u : ℝ → Vec) (t : ℝ), HasDerivAt u (axis j) t → ‖u t‖ ≠ 1 →
      HasDerivAt (fun r => f (u r)) (g (u t)) t)
    (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    (∫ x, f x * fderiv ℝ ψ x (axis j)) = -(∫ x, g x * ψ x) := by
  have h1 : Integrable (fun x => f x * ψ x) :=
    (hc.mul hψ.continuous).integrable_of_hasCompactSupport hs.mul_left
  have h2 : Integrable (fun x => g x * ψ x) :=
    (memLp_one_iff_integrable.mpr hi).integrable_mul
      (hψ.continuous.memLp_of_hasCompactSupport (p := ∞) hs)
  have h3 : Continuous (fun x => f x * fderiv ℝ ψ x (axis j)) :=
    hc.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have h4 := h3.integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.mul_left (f := f) (hs.fderiv_apply ℝ (axis j)))
  have h5 := integral_axis_zero j (hc.mul hψ.continuous) h1 (h2.add h4)
    ((hm.mul hψ.continuous.measurable).add h3.measurable)
    (fun u t hu hx => (hd u t hu hx).mul
      (((hψ.differentiable one_ne_zero) (u t)).hasFDerivAt.comp_hasDerivAt t hu))
  simp only [Pi.add_apply, integral_add h2 h4] at h5
  exact eq_neg_of_add_eq_zero_right h5

theorem V_weak_partial (hξ : ‖ξ‖ = 1) (i j : Axis)
    (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    (∫ x, V ξ x i * fderiv ℝ ψ x (axis j)) =
      -(∫ x, dV ξ x (axis j) i * ψ x) := by
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  exact weak_axis j (L.continuous.comp (V_continuous ξ))
    (L.integrable_comp (dV_integrable hξ (axis_norm j)))
    (L.continuous.measurable.comp (dV_measurable ξ (axis j)))
    (fun _ _ hu hx => deriv_coord (deriv_V hu hx ξ) i) hψ hs

theorem V_weak_div (hξ : ‖ξ‖ = 1) (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    (∑ j, ∫ x, V ξ x j * fderiv ℝ ψ x (axis j)) = 0 := by
  have hi (j : Axis) : Integrable (fun x => dV ξ x (axis j) j * ψ x) := by
    have h := (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).integrable_comp
      (dV_integrable hξ (axis_norm j))
    exact (memLp_one_iff_integrable.mpr h).integrable_mul
      (hψ.continuous.memLp_of_hasCompactSupport (p := ∞) hs)
  simp_rw [fun j => V_weak_partial hξ j j hψ hs]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun j _ => hi j)]
  simp only [← Finset.sum_mul, div_V, zero_mul, integral_zero, neg_zero]

/-- 对每一行，允许 ψ 为非常数线性函数，只需三个乘积可积。 -/
theorem flux_test (hξ : ‖ξ‖ = 1) (i : Axis) (hψ : Continuous ψ)
    {D : Axis → Vec → ℝ} (hm : ∀ j, Measurable (D j))
    (hd : ∀ j (u : ℝ → Vec) (t : ℝ), HasDerivAt u (axis j) t → ‖u t‖ ≠ 1 →
      HasDerivAt (fun r => ψ (u r)) (D j (u t)) t)
    (hi : ∀ j, Integrable (fun x => flux ξ i j x * ψ x))
    (hi' : ∀ j, Integrable (fun x => dflux ξ i j x (axis j) * ψ x))
    (hi'' : ∀ j, Integrable (fun x => flux ξ i j x * D j x)) :
    (∑ j, ∫ x, flux ξ i j x * D j x) = 0 := by
  have he (j : Axis) : (∫ x, flux ξ i j x * D j x) =
      -(∫ x, dflux ξ i j x (axis j) * ψ x) := by
    have hf := flux_continuous ξ i j
    have hz := integral_axis_zero j (hf.mul hψ) (hi j) ((hi' j).add (hi'' j))
      (((dflux_measurable ξ (axis j) i j).mul hψ.measurable).add
        (hf.measurable.mul (hm j)))
      (fun u t hu hx => (deriv_flux hu hx ξ i j).mul (hd j u t hu hx))
    simp only [Pi.add_apply, integral_add (hi' j) (hi'' j)] at hz
    exact eq_neg_of_add_eq_zero_right hz
  simp_rw [he]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun j _ => hi' j)]
  simp only [← Finset.sum_mul, div_flux hξ, zero_mul, integral_zero, neg_zero]

/-- (2.32) 的分布形式。q 的梯度已移入 flux 的对角元。 -/
theorem traveling (hξ : ‖ξ‖ = 1) (i : Axis)
    (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    (∑ j, ∫ x, flux ξ i j x * fderiv ℝ ψ x (axis j)) = 0 := by
  have hD (j : Axis) : Continuous (fun x => fderiv ℝ ψ x (axis j)) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact flux_test (D := fun j x => fderiv ℝ ψ x (axis j)) hξ i hψ.continuous
    (fun j => (hD j).measurable)
    (fun _ _ t hu _ => ((hψ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t hu)
    (fun j => ((flux_continuous ξ i j).mul hψ.continuous).integrable_of_hasCompactSupport
      hs.mul_left)
    (fun j => (memLp_one_iff_integrable.mpr
      (dflux_integrable hξ (axis_norm j) i j)).integrable_mul
        (hψ.continuous.memLp_of_hasCompactSupport (p := ∞) hs))
    (fun j => ((flux_continuous ξ i j).mul (hD j)).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ (axis j)).mul_left)

theorem flux_moment_integrable (hξ : ‖ξ‖ = 1) (i j l : Axis) :
    Integrable (fun x => flux ξ i j x * x l) := by
  have hc := (EuclideanSpace.proj l : Vec →L[ℝ] ℝ).continuous
  refine integrable_decay (n := 5) (C := 68) (by decide) (by norm_num)
    (((flux_continuous ξ i j).mul hc).aestronglyMeasurable) (fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have := R_pos x
  refine (mul_le_mul (flux_decay hξ i j x) ((coord_le x l).trans (norm_le_R x))
    (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

theorem dflux_moment_integrable (hξ : ‖ξ‖ = 1) (i j l : Axis) :
    Integrable (fun x => dflux ξ i j x (axis j) * x l) := by
  have hc := (EuclideanSpace.proj l : Vec →L[ℝ] ℝ).continuous
  refine integrable_decay (n := 6) (C := 448) (by decide) (by norm_num)
    (((dflux_measurable ξ (axis j) i j).mul hc.measurable).aestronglyMeasurable) (fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have := R_pos x
  refine (mul_le_mul (dflux_decay hξ i j x (axis_norm j)) ((coord_le x l).trans (norm_le_R x))
    (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

/-- 直接以坐标函数测试，无需无穷远截断。 -/
theorem integral_flux (hξ : ‖ξ‖ = 1) (i l : Axis) : (∫ x, flux ξ i l x) = 0 := by
  have hz := flux_test (ψ := fun x => x l) (D := fun j _ => axis j l) hξ i
    (EuclideanSpace.proj l : Vec →L[ℝ] ℝ).continuous (fun _ => measurable_const)
    (fun _ _ _ hu _ => deriv_coord hu l)
    (fun j => flux_moment_integrable hξ i j l) (fun j => dflux_moment_integrable hξ i j l)
    (fun j => (flux_integrable hξ i j).mul_const _)
  simp_rw [integral_mul_const] at hz
  simpa [mul_ite] using hz


end CriticalNS.Hill
