module

public import CriticalNS.Vortex.GradientL1
public import CriticalNS.Transport.ScaledAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 以梯度平移和 Fatou 引理取得平滑后二阶导数的统一质量界，不对平滑核付出导数损失。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open ContinuousLinearMap
open scoped Convolution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Vec → F}

theorem derivative_L1_of_translation {A : ℝ} (hA : 0 ≤ A) (hf : Integrable f)
    (hc : ContDiff ℝ 1 f) {h : Vec} (hh : ‖h‖ = 1)
    (htr : ∀ y : Vec, ‖y‖ ≤ 1 → (∫ x, ‖f (x-y) - f x‖) ≤ A * ‖y‖) :
    Integrable (fun x => fderiv ℝ f x h) ∧ (∫ x, ‖fderiv ℝ f x h‖) ≤ A := by
  let g (t : ℝ) (x : Vec) := t⁻¹ • (f (x+t • h) - f x)
  have hi (t : ℝ) : Integrable (g t) :=
    ((hf.comp_add_right (t • h)).sub hf).smul t⁻¹
  have hlim (x : Vec) : Tendsto (fun t => g t x) (𝓝[≠] 0) (𝓝 (fderiv ℝ f x h)) :=
    (((hc.differentiable one_ne_zero x).hasFDerivAt).hasLineDerivAt h).tendsto_slope_zero
  have hg : ∀ᶠ t in 𝓝[≠] (0:ℝ), (∫⁻ x, ‖g t x‖ₑ) ≤ ENNReal.ofReal A := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 zero_lt_one),
      self_mem_nhdsWithin] with t ht ht'
    have ht0 : t ≠ 0 := ht'
    have hnorm : ‖-(t • h)‖ = ‖t‖ := by rw [norm_neg, norm_smul, hh, mul_one]
    have hb := htr (-(t • h)) (by
      rw [hnorm]
      simpa only [Metric.mem_ball, dist_zero_right] using (show dist t 0 ≤ 1 from
        (Metric.mem_ball.mp ht).le))
    simp only [sub_neg_eq_add, hnorm] at hb
    have hu : (∫ x, ‖g t x‖) ≤ A := by
      simp only [g, norm_smul, norm_inv, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ‖t‖⁻¹)).trans_eq
        (by rw [mul_comm A, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr ht0)])
    rw [integral_norm_eq_lintegral_eNorm (hi t).aestronglyMeasurable] at hu
    have hn := ENNReal.ofReal_le_ofReal hu
    rw [ENNReal.ofReal_toReal (hi t).hasFiniteIntegral.ne] at hn
    exact hn
  have hd : (∫⁻ x, ‖fderiv ℝ f x h‖ₑ) ≤ ENNReal.ofReal A := by
    have he (x : Vec) :
        liminf (fun t => ‖g t x‖ₑ) (𝓝[≠] (0 : ℝ)) = ‖fderiv ℝ f x h‖ₑ :=
      (hlim x).eNorm.liminf_eq
    simp_rw [← he]
    exact (lintegral_liminf_le' (fun t => (hi t).aestronglyMeasurable.eNorm)).trans
      ((liminf_le_liminf (u := fun _ => ENNReal.ofReal A) hg).trans_eq (liminf_const _))
  have hm : AEStronglyMeasurable (fun x => fderiv ℝ f x h) volume :=
    ((hc.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := h))).aestronglyMeasurable
  refine ⟨⟨hm, hd.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_norm_eq_lintegral_eNorm hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hd).trans_eq (ENNReal.toReal_ofReal hA)



theorem average_L1 (K : Kernel) (hf : Integrable f) :
    (∫ x, ‖average K f x‖) ≤ ∫ x, ‖f x‖ := by
  have hi := ((K.integrable_normed (μ := volume)).convolution_integrand (lsmul ℝ ℝ) hf)
  refine (integral_mono hi.integral_prod_left.norm hi.norm.integral_prod_left
    (fun x => norm_integral_le_integral_norm _)).trans_eq ?_
  rw [integral_integral_swap hi.norm]
  simp only [lsmul_apply, norm_smul, Real.norm_of_nonneg (K.nonneg_normed _), integral_const_mul,
    integral_sub_right_eq_self (fun z => ‖f z‖), integral_mul_const,
    K.integral_normed, one_mul]

theorem average_translation_L1 (K : Kernel) (hf : Integrable f) (y : Vec) :
    (∫ x, ‖average K f (x-y) - average K f x‖) ≤ ∫ x, ‖f (x-y) - f x‖ := by
  have he (x : Vec) : average K f (x-y) - average K f x =
      average K (fun z => f (z-y) - f z) x := by
    rw [average_eq, average_eq, ← integral_sub (average_integrable K hf.locallyIntegrable _)
      (average_integrable K hf.locallyIntegrable _), average_eq]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [sub_right_comm x y z, smul_sub]
  simp_rw [he]
  exact average_L1 K ((hf.comp_sub_right y).sub hf)

theorem hessian_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ {ξ : Vec}, ‖ξ‖ = 1 → ∀ (K : Kernel) (i j : Axis),
      let W := fun x => fderiv ℝ (average K (V ξ)) x (axis i)
      Integrable (fun x => fderiv ℝ W x (axis j)) ∧
      (∫ x, ‖fderiv ℝ W x (axis j)‖) ≤ C := by
  obtain ⟨C,hC,hL⟩ := dV_translation_L1
  refine ⟨C,hC,?_⟩
  intro ξ hξ K i j
  dsimp only
  simp_rw [average_V_deriv hξ]
  have hi := dV_integrable hξ (axis_norm i)
  exact derivative_L1_of_translation hC.le (average_isIntegrable K hi)
    ((average_smooth K hi.locallyIntegrable).of_le (by simp)) (axis_norm j)
    (fun y hy => (average_translation_L1 K hi y).trans (hL hξ (axis_norm i) hy))


end CriticalNS.Hill
