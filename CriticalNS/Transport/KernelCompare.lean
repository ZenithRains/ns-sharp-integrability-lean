module

public import CriticalNS.Foundation.KernelTransfer
public import CriticalNS.Transport.Period
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 以连续非负函数测试，得到两个尺度的有限频谱核的逐点比较。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus Rotations Chart Set Filter
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate

theorem le_of_continuous_tests {u v : Torus → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ w : Torus → ℝ, Continuous w → (∀ x, 0 ≤ w x) →
      (∫ x, u x * w x ∂dx) ≤ ∫ x, v x * w x ∂dx) (x : Torus) : u x ≤ v x := by
  let _ : Measure.IsAddHaarMeasure dx := by unfold dx; infer_instance
  let w (y) := max (u y - v y) 0
  have hw : Continuous w := (hu.sub hv).max continuous_const
  have hw0 : ∀ y, 0 ≤ w y := fun _ => le_max_right _ _
  by_contra! hx
  have hp : 0 < ∫ y, (u y - v y) * w y ∂dx := by
    refine ((hu.sub hv).mul hw).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (.of_compactSpace _) (fun y => ?_) (x := x) ?_
    · change 0 ≤ (u y - v y) * max (u y - v y) 0
      rcases le_total (u y - v y) 0 with hy | hy
      · rw [max_eq_right hy, mul_zero]
      · exact mul_nonneg hy (hw0 y)
    · exact (mul_pos (sub_pos.mpr hx) ((sub_pos.mpr hx).trans_le (le_max_left _ _))).ne'
  simp_rw [sub_mul] at hp
  rw [integral_sub (f := fun x => u x * w x) (g := fun x => v x * w x) ((hu.mul hw).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hv.mul hw).integrable_of_hasCompactSupport (.of_compactSpace _))] at hp
  exact (not_lt.mpr (h w hw hw0)) (sub_pos.mp hp)

variable {m σ : (Axis → ℤ) → ℂ} {K : Vec → ℂ} {W : Vec → ℝ} {a b : ℝ}

theorem FiniteSymbol.real_transfer (hm : FiniteSymbol m) (hW : Integrable W)
    (hs : ∀ k, 𝓕 (fun y => (W y : ℂ)) (a • frequency k) = m k)
    {w : Torus → ℝ} (hw : Continuous w) :
    (∫ x, kernel m x * w x ∂dx) = ∫ y, W y * w (wrap (a • y)) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  simp_rw [Complex.ofReal_mul]
  exact hm.integral_test_eq (Complex.ofRealCLM.integrable_comp hW)
    (p := fun y => wrap (a • y)) (wrap_continuous.comp (continuous_id.const_smul a)).measurable
    (fun k => (fourier_scaled_wrap _ a k).trans (hs k))
    ⟨_,Complex.continuous_ofReal.comp hw⟩

theorem integrable_wrapped_test (hW : Integrable W) (a : ℝ) {w : Torus → ℝ}
    (hw : Continuous w) : Integrable (fun y => W y * w (wrap (a • y))) := by
  let f : C(Torus, ℝ) := ⟨w,hw⟩
  exact hW.mul_bdd (hw.comp (wrap_continuous.comp (continuous_id.const_smul a))).aestronglyMeasurable
    (ae_of_all _ fun y => f.norm_coe_le_norm _)

theorem FiniteSymbol.compare_scaled (hm : FiniteSymbol m) (hσ : FiniteSymbol σ)
    (hK : Integrable K) (hW : Integrable W) (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ k, 𝓕 K (a • frequency k) = m k)
    (ht : ∀ k, 𝓕 (fun y => (W y : ℂ)) (b • frequency k) = σ k)
    {C : ℝ} (hbound : ∀ z, ‖K z‖ ≤ C * ((a/b)^3 * W ((a/b) • z)))
    (x : Torus) : |kernel m x| ≤ C * kernel σ x := by
  refine le_of_continuous_tests hm.smooth_kernel.continuous.abs
    (continuous_const.mul hσ.smooth_kernel.continuous) ?_ x
  intro w hw hw0
  let G (z : Vec) := W z * w (wrap (b • z))
  have hG : Integrable G := integrable_wrapped_test hW b hw
  have hq := div_pos ha hb
  have hi := (hG.comp_smul hq.ne').const_mul (C * (a/b)^3)
  change (∫ x, |kernel m x| * w x ∂dx) ≤ ∫ x, C * kernel σ x * w x ∂dx
  simp_rw [mul_assoc C (kernel σ _)]
  rw [integral_const_mul, hσ.real_transfer hW ht hw]
  refine (hm.weighted_transfer hK hs hw hw0 hi ?_).trans_eq ?_
  · intro z
    have he : b • ((a/b) • z) = a • z := by rw [smul_smul, mul_div_cancel₀ _ hb.ne']
    change _ ≤ C * (a/b)^3 * (W _ * w (wrap (b • ((a/b) • z))))
    rw [he]
    exact (mul_le_mul_of_nonneg_right (hbound z) (hw0 _)).trans_eq (by ring)
  · have he := integral_scaled (inv_pos.mpr hq) G
    simp only [scaled, inv_inv] at he
    change (∫ z, C * (a/b)^3 * G ((a/b) • z)) = C * ∫ z, G z
    rw [integral_const_mul, he, inv_pow, smul_eq_mul]
    field_simp

theorem FiniteSymbol.nonneg_transfer (hm : FiniteSymbol m) (hW : Integrable W)
    (hs : ∀ k, 𝓕 (fun y => (W y : ℂ)) (a • frequency k) = m k)
    (hpos : ∀ y, 0 ≤ W y) (x : Torus) : 0 ≤ kernel m x := by
  refine le_of_continuous_tests (u := fun _ => 0) continuous_const hm.smooth_kernel.continuous ?_ x
  intro w hw hw0
  rw [hm.real_transfer hW hs hw]
  simp only [zero_mul, integral_zero]
  exact integral_nonneg fun _ => mul_nonneg (hpos _) (hw0 _)

theorem FiniteSymbol.slow_transfer (hm : FiniteSymbol m) (hW : Integrable W) (ha : 0 < a)
    (hs : ∀ k, 𝓕 (fun y => (W y : ℂ)) (a • frequency k) = m k)
    {p : ℕ} (hslow : ∀ u v, W (u-v) ≤ (1+‖v‖)^p * W u)
    (x y : Torus) : kernel m (x-y) ≤ (1+flatDist y 0/a)^p * kernel m x := by
  let _ : Measure.IsAddHaarMeasure dx := by unfold dx; infer_instance
  let v := a⁻¹ • rep y
  have hrep : wrap (a • v) = y := by
    unfold v
    rw [smul_inv_smul₀ ha.ne', wrap_rep]
  have hnorm : ‖v‖ = flatDist y 0/a := by
    unfold v
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, rep_norm, div_eq_inv_mul]
  have hm' := hm.smooth_kernel.continuous
  refine le_of_continuous_tests (u := fun z => kernel m (z-y))
    (hm'.comp (continuous_id.sub continuous_const))
    (v := fun z => (1+flatDist y 0/a)^p * kernel m z) (continuous_const.mul hm') ?_ x
  intro w hw hw0
  have hsub : (∫ z, kernel m (z-y) * w z ∂dx) = ∫ z, kernel m z * w (z+y) ∂dx := by
    rw [← integral_add_right_eq_self (fun z => kernel m (z-y) * w z) y]
    simp only [add_sub_cancel_right]
  have hw' : Continuous (fun z => w (z+y)) := hw.comp (continuous_id.add continuous_const)
  simp_rw [mul_assoc _ (kernel m _)]
  rw [hsub, hm.real_transfer hW hs hw', integral_const_mul, hm.real_transfer hW hs hw,
    ← integral_sub_right_eq_self (fun z => W z * w (wrap (a • z) + y)) v,
    ← integral_const_mul]
  have he (z : Vec) : wrap (a • (z-v)) + y = wrap (a • z) := by
    rw [smul_sub, wrap_sub, hrep, sub_add_cancel]
  simp_rw [he]
  refine integral_mono (integrable_wrapped_test (hW.comp_sub_right v) a hw)
    ((integrable_wrapped_test hW a hw).const_mul _) (fun z => ?_)
  have hb := hslow z v
  rw [hnorm] at hb
  exact (mul_le_mul_of_nonneg_right hb (hw0 _)).trans_eq (mul_assoc _ _ _)


end CriticalNS.Fourier
