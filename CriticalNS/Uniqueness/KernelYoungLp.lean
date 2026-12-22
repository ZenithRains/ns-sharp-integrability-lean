module

public import CriticalNS.Foundation.SobolevApprox
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! 有限指数 Young 不等式。以核的绝对值作权，逐点使用有限质量测度上的指数比较，再交换积分。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Fourier

open MeasureTheory Set Filter
open scoped Real ENNReal RealInnerProductSpace Topology


section Weighted

variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] {f : A → E}
  {μ : Measure A} {p : ℝ≥0∞}

theorem eLpNorm_rpow_integral (hp : 1 ≤ p) (ht : p ≠ ∞) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  have h0 := (zero_lt_one.trans_le hp).ne'
  rw [eLpNorm_eq_eLpNorm' h0 ht hf,
    lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos h0 ht)]

theorem weighted_jensen (hp : 1 ≤ p) (ht : p ≠ ∞) (hf : AEStronglyMeasurable f μ)
    {K : A → ℝ≥0∞} (hK : Measurable K) :
    (∫⁻ x, K x * ‖f x‖ₑ ∂μ) ^ p.toReal ≤
      (∫⁻ x, K x * ‖f x‖ₑ ^ p.toReal ∂μ) * (∫⁻ x, K x ∂μ) ^ (p.toReal - 1) := by
  have hfm := hf.mono_ac (withDensity_absolutelyContinuous μ K)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hfm
  have h0 := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' ht
  rw [eLpNorm_one_eq_lintegral_eNorm hfm, lintegral_withDensity_eq_lintegral_mul₀
      hK.aemeasurable hf.eNorm, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ENNReal.toReal_one, div_one] at h
  refine (ENNReal.rpow_le_rpow h h0.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, eLpNorm_rpow_integral hp ht hfm,
    lintegral_withDensity_eq_lintegral_mul₀ hK.aemeasurable (hf.eNorm.pow_const _),
    ← ENNReal.rpow_mul, show (1 - 1 / p.toReal) * p.toReal = p.toReal - 1 by field_simp]
  rfl

end Weighted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Torus → E}
  {K : Torus → ℝ} {p : ℝ≥0∞}

theorem eLpNorm_convolution_le (hp : 1 ≤ p) (ht : p ≠ ∞)
    (hK : Continuous K) (hu : Integrable u dx) :
    eLpNorm (fun x => ∫ y, K (x-y) • u y ∂dx) p dx ≤
      ENNReal.ofReal (∫ z, |K z| ∂dx) * eLpNorm u p dx := by
  let _ : Measure.IsAddHaarMeasure dx := by unfold dx; infer_instance
  let _ : Measure.IsNegInvariant dx := Measure.IsAddHaarMeasure.isNegInvariant_of_regular dx
  have h0 := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' ht
  have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
  have hi : Integrable K dx := hK.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm := hu.aestronglyMeasurable
  let W (z : Torus) := ‖K z‖ₑ
  let M := ∫⁻ z, W z ∂dx
  have hW : Measurable W := hK.measurable.eNorm
  have hF : AEMeasurable
      (fun z : Torus × Torus => W (z.1-z.2) * ‖u z.2‖ₑ ^ p.toReal) (dx.prod dx) :=
    ((hW.comp (measurable_fst.sub measurable_snd)).aemeasurable).mul
      ((hm.eNorm.pow_const _).comp_snd)
  have hb (x : Torus) : ‖∫ y, K (x-y) • u y ∂dx‖ₑ ^ p.toReal ≤
      (∫⁻ y, W (x-y) * ‖u y‖ₑ ^ p.toReal ∂dx) * M ^ (p.toReal - 1) := by
    refine (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) h0.le).trans ?_
    simp_rw [eNorm_smul]
    have hw : Measurable (fun y => W (x-y)) := hW.comp (measurable_const.sub measurable_id)
    simpa only [lintegral_sub_left_eq_self W] using weighted_jensen hp ht hm hw
  have hmass : ENNReal.ofReal (∫ z, |K z| ∂dx) = M := by
    simp_rw [← Real.norm_eq_abs]
    exact ofReal_integral_norm_eq_lintegral_eNorm hi
  rw [← ENNReal.rpow_le_rpow_iff h0,
    eLpNorm_rpow_integral hp ht (integrable_smul_prod hK hu).integral_prod_left.aestronglyMeasurable,
    hmass, ENNReal.mul_rpow_of_nonneg _ _ h0.le, eLpNorm_rpow_integral hp ht hm]
  refine (lintegral_mono hb).trans_eq ?_
  rw [lintegral_mul_const'' _ hF.lintegral_prod_right', lintegral_lintegral_swap hF]
  have he (y : Torus) : (∫⁻ x, W (x-y) * ‖u y‖ₑ ^ p.toReal ∂dx) =
      M * ‖u y‖ₑ ^ p.toReal := by
    rw [lintegral_mul_const _ (f := fun x => W (x-y)) (hW.comp (measurable_id.sub measurable_const)),
      lintegral_sub_right_eq_self]
  simp_rw [he]
  have hs := ENNReal.rpow_add_of_nonneg (x := M) 1 (p.toReal-1)
    zero_le_one (sub_nonneg.mpr h1)
  rw [show 1+(p.toReal-1) = p.toReal by ring, ENNReal.rpow_one] at hs
  rw [lintegral_const_mul'' M (hm.eNorm.pow_const p.toReal), mul_right_comm, ← hs]

theorem FiniteSymbol.eLpNorm_vector_le {m : (Axis → ℤ) → ℂ} {v : Slice}
    (hm : FiniteSymbol m) (hp : 1 ≤ p) (ht : p ≠ ∞) (hv : Integrable v dx) :
    eLpNorm (vectorMultiplier m v) p dx ≤
      ENNReal.ofReal (∫ z, |kernel m z| ∂dx) * eLpNorm v p dx := by
  rw [funext (hm.vector_eq_integral hv)]
  exact eLpNorm_convolution_le hp ht hm.smooth_kernel.continuous hv

theorem FiniteSymbol.eLpNorm_scalar_le {m : (Axis → ℤ) → ℂ} {v : Torus → ℝ}
    (hm : FiniteSymbol m) (hp : 1 ≤ p) (ht : p ≠ ∞) (hv : Integrable v dx) :
    eLpNorm (scalarMultiplier m v) p dx ≤
      ENNReal.ofReal (∫ z, |kernel m z| ∂dx) * eLpNorm v p dx := by
  rw [funext (hm.scalar_eq_integral hv)]
  exact eLpNorm_convolution_le hp ht hm.smooth_kernel.continuous hv

end CriticalNS.Fourier
