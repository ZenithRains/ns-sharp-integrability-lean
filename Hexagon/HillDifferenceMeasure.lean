module

public import Hexagon.HillLimitMeasure
public import Hexagon.GradientL1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 从 L¹ 平移差恢复未平滑分布导数

方向差商的真实极限只需在光滑紧支撑函数上识别。所得测度作用在所有
C¹ 紧支撑测试上，没有忽略穿过球面的差商。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Hill

open MeasureTheory Set Filter
open scoped Topology ENNReal CompactlySupported ContDiff

variable {f ψ : Vec → ℝ} {v : Vec} {A : ℝ}

def backwardQuotient (f : Vec → ℝ) (v : Vec) (r : ℝ) (x : Vec) : ℝ :=
  r⁻¹ * (f x - f (x - r • v))

theorem backwardQuotient_integrable (hf : Integrable f) (v : Vec) (r : ℝ) :
    Integrable (backwardQuotient f v r) :=
  (hf.sub' (hf.comp_sub_right (r • v))).const_mul _

theorem backwardQuotient_mass (hv : ‖v‖ = 1)
    (h : ∀ y : Vec, ‖y‖ ≤ 1 → (∫ x, |f (x-y) - f x|) ≤ A * ‖y‖) :
    ∀ᶠ r in 𝓝[≠] (0:ℝ), (∫ x, |backwardQuotient f v r x|) ≤ A := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 zero_lt_one),
    self_mem_nhdsWithin] with r hr hne
  have hn : r ≠ 0 := hne
  have he : ‖r • v‖ = |r| := by rw [norm_smul,hv,mul_one,Real.norm_eq_abs]
  have h₀ := h (r • v) (by
    rw [he,← Real.norm_eq_abs,← dist_zero_right]
    exact (Metric.mem_ball.mp hr).le)
  rw [he] at h₀
  have hs (x : Vec) : |f x - f (x - r • v)| = |f (x - r • v) - f x| := abs_sub_comm _ _
  simp only [backwardQuotient,abs_mul,abs_inv,hs,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ |r|⁻¹)).trans_eq (by
    rw [mul_comm A,inv_mul_cancel_left₀ (abs_ne_zero.mpr hn)])

theorem translated_test_deriv (hf : Integrable f) (v : Vec)
    (hc : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    HasDerivAt (fun r : ℝ => ∫ x, f x * ψ (x + r • v)) (∫ x, f x * fderiv ℝ ψ x v) 0 := by
  let η := fun x => fderiv ℝ ψ x v
  have hη : Continuous η := (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C,hC⟩ := (hs.fderiv_apply ℝ v).exists_bound_of_continuous hη
  have hg := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r : ℝ => fun x => f x * ψ (x + r • v))
    (F' := fun r : ℝ => fun x => f x * η (x + r • v))
    (bound := fun x => ‖f x‖ * C) (x₀ := 0) (μ := volume) univ_mem
    (Eventually.of_forall fun r => hf.aestronglyMeasurable.mul
      (hc.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (by simp only [zero_smul,add_zero]
        exact test_mul_integrable hf (⟨⟨ψ,hc.continuous⟩,hs⟩ : C_c(Vec,ℝ)))
    (hf.aestronglyMeasurable.mul
      (hη.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (ae_of_all _ fun x r _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
    (hf.norm.mul_const C)
    (ae_of_all _ fun x r _ => (((hc.differentiable one_ne_zero _).hasFDerivAt
      ).comp_hasDerivAt r (line_deriv x v r)).const_mul (f x))
  simpa only [η,zero_smul,add_zero] using hg.2

theorem backwardQuotient_test (hf : Integrable f) (v : Vec)
    (hc : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    Tendsto (fun r => ∫ x, backwardQuotient f v r x * ψ x) (𝓝[≠] 0)
      (𝓝 (-(∫ x, f x * fderiv ℝ ψ x v))) := by
  have h := (translated_test_deriv hf v hc hs).tendsto_slope_zero.neg
  refine h.congr' (Eventually.of_forall fun r => ?_)
  let φ : C_c(Vec,ℝ) := ⟨⟨ψ,hc.continuous⟩,hs⟩
  have hi : Integrable (fun x => f x * ψ x) := test_mul_integrable hf φ
  have hj : Integrable (fun x => f (x - r • v) * ψ x) :=
    test_mul_integrable (hf.comp_sub_right (r • v)) φ
  have ht : (∫ x, f (x - r • v) * ψ x) = ∫ x, f x * ψ (x + r • v) := by
    rw [← integral_add_right_eq_self (fun x => f (x - r • v) * ψ x) (r • v)]
    simp only [add_sub_cancel_right]
  simp only [backwardQuotient,zero_add,zero_smul,add_zero,smul_eq_mul,mul_assoc,sub_mul,
    integral_const_mul,integral_sub hi hj,ht]
  ring

/-- 表示为两份有限正则正测度之差，二者总质量之和仍受 A 控制。 -/
theorem finite_measure_of_translation (hf : Integrable f) (hv : ‖v‖ = 1)
    (h : ∀ y : Vec, ‖y‖ ≤ 1 → (∫ x, |f (x-y) - f x|) ≤ A * ‖y‖) :
    ∃ μ ν : Measure Vec, μ.Regular ∧ ν.Regular ∧ IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      μ.real univ + ν.real univ ≤ A ∧
      ∀ ψ : Vec → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
        -(∫ x, f x * fderiv ℝ ψ x v) = (∫ x, ψ x ∂μ) - ∫ x, ψ x ∂ν := by
  let U := Ultrafilter.of (𝓝[≠] (0:ℝ))
  have hU : (U : Filter ℝ) ≤ 𝓝[≠] 0 := Ultrafilter.of_le _
  obtain ⟨μ,ν,hμ,hν,hi,hj,hM,ht⟩ := limit_signed (U := U)
    (backwardQuotient_integrable hf v) ((backwardQuotient_mass hv h).filter_mono hU)
  refine ⟨μ,ν,hμ,hν,hi,hj,hM,fun ψ hc hs => ?_⟩
  exact tendsto_nhds_unique ((backwardQuotient_test hf v hc hs).mono_left hU)
    (ht ⟨⟨ψ,hc.continuous⟩,hs⟩)

/-- 分量 i，先取坐标方向 j 的弱导数，再取任意单位方向 v 的分布导数。 -/
theorem V_second_measure :
    ∃ A : ℝ, 0 < A ∧ ∀ {ξ : Vec}, ‖ξ‖ = 1 → ∀ (i j : Axis) (v : Vec), ‖v‖ = 1 →
    ∃ μ ν : Measure Vec, μ.Regular ∧ ν.Regular ∧ IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      μ.real univ + ν.real univ ≤ A ∧
      (∀ ψ : Vec → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
        -(∫ x, dV ξ x (axis j) i * fderiv ℝ ψ x v) = (∫ x, ψ x ∂μ) - ∫ x, ψ x ∂ν) ∧
      ∀ ψ : Vec → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        (∫ x, V ξ x i * fderiv ℝ (fun y => fderiv ℝ ψ y v) x (axis j)) =
          (∫ x, ψ x ∂μ) - ∫ x, ψ x ∂ν := by
  obtain ⟨A,hA,ht⟩ := dV_translation_L1
  refine ⟨A,hA,?_⟩
  intro ξ hξ i j v hv
  let g := fun x => dV ξ x (axis j) i
  have hd := dV_integrable hξ (axis_norm j)
  have hg : Integrable g := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integrable_comp hd
  have hh (y : Vec) (hy : ‖y‖ ≤ 1) : (∫ x, |g (x-y) - g x|) ≤ A * ‖y‖ := by
    refine (integral_mono ((hg.comp_sub_right y).sub' hg).abs
      ((hd.comp_sub_right y).sub' hd).norm ?_).trans (ht hξ (axis_norm j) hy)
    intro x
    exact coord_le (dV ξ (x-y) (axis j) - dV ξ x (axis j)) i
  obtain ⟨μ,ν,hμ,hν,hi,hj,hM,he⟩ := finite_measure_of_translation hg hv hh
  refine ⟨μ,ν,hμ,hν,hi,hj,hM,he,fun ψ hc hs => ?_⟩
  have hψ : ContDiff ℝ 1 (fun y => fderiv ℝ ψ y v) :=
    (hc.fderiv_right (by norm_num)).clm_apply contDiff_const
  exact (V_weak_partial hξ i j hψ (hs.fderiv_apply ℝ v)).trans
    (he ψ (hc.of_le (by norm_num)) hs)

end Hexagon.Hill
