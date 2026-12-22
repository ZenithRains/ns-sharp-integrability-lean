module

public import CriticalNS.Correction.HarmonicPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 双尺度均值。固定核在半球内恒定，减去伸缩后的核恰得非负环带权重，质量为七分之八，因此向内传递上界不损失常数。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.HarmonicMean

open Set Metric MeasureTheory Hill Bogovskii Chart CriticalNS.Fourier Filter
open scoped RealInnerProductSpace ContDiff Topology


theorem weight_top (x : Vec) : weight x ≤ 1 / ∫ y, unitKernel.raw y := by
  apply div_le_div_of_nonneg_right _ (integral_nonneg unitKernel.nonneg)
  exact ((ContDiffBumpBase.ofInnerProductSpace Vec).mem_Icc 2 _).2

theorem weight_plateau {x : Vec} (hx : ‖x‖ ≤ 1/2) : weight x = 1 / ∫ y, unitKernel.raw y := by
  unfold weight Kernel.normed
  congr 1
  change radialShape ((1 : ℝ)⁻¹ • x) = 1
  rw [inv_one,one_smul,radialShape]
  apply (ContDiffBumpBase.ofInnerProductSpace Vec).eq_one 2 (by norm_num)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith

theorem weight_zero {x : Vec} (hx : 1 ≤ ‖x‖) : weight x = 0 := by
  by_contra h
  have hi : x ∈ Function.support weight := h
  rw [weight_support,mem_ball_zero_iff] at hi
  exact not_lt_of_ge hx hi

def annulus (x : Vec) := weight x - weight ((2:ℝ) • x)

theorem annulus_nonneg (x : Vec) : 0 ≤ annulus x := by
  apply sub_nonneg.mpr
  rcases le_or_gt ‖x‖ (1/2) with hx | hx
  · rw [weight_plateau hx]
    exact weight_top _
  rw [weight_zero (x := (2:ℝ) • x) (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith)]
  exact weight_nonneg x

theorem annulus_region {x : Vec} (h : annulus x ≠ 0) : 1/4 < ‖x‖ ∧ ‖x‖ < 1 := by
  have hi : ‖(2:ℝ) • x‖ = 2 * ‖x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  constructor
  · by_contra! hx
    apply h
    rw [annulus,weight_plateau (by linarith),weight_plateau (by linarith),sub_self]
  by_contra! hx
  apply h
  rw [annulus,weight_zero hx,weight_zero (by linarith),sub_self]

theorem integral_double (g : Vec → ℝ) : (∫ x, g ((2:ℝ) • x)) = (1/8:ℝ) * ∫ y, g y := by
  convert integral_scaled (show (0:ℝ) < 1/2 by norm_num) g using 1 <;>
    norm_num [scaled,smul_eq_mul]

theorem annulus_integrable : Integrable annulus :=
  (unitKernel.integrable_normed (μ := volume)).sub
    (unitKernel.integrable_normed.comp_smul (by norm_num : (2:ℝ) ≠ 0))

theorem annulus_integral : (∫ x, annulus x) = 7/8 := by
  have hi : Integrable weight := unitKernel.integrable_normed
  unfold annulus
  rw [integral_sub hi (hi.comp_smul (by norm_num : (2:ℝ) ≠ 0)),
    integral_double weight,weight_integral]
  norm_num

theorem annulus_bound {f : Vec → ℝ} {m C : ℝ} (hf : Continuous f)
    (h₁ : (∫ x, weight x * f x) = m)
    (h₂ : (∫ x, weight x * f ((2:ℝ)⁻¹ • x)) = m)
    (hb : ∀ x, 1/4 < ‖x‖ → ‖x‖ < 1 → ‖f x‖ ≤ C) : ‖m‖ ≤ C := by
  have hi : Integrable (fun x => weight x * f x) := (weight_smooth.continuous.mul hf).integrable_of_hasCompactSupport
    (μ := volume) (weight_compact.mul_right)
  have hj : Integrable (fun x => weight x * f ((2:ℝ)⁻¹ • x)) := (weight_smooth.continuous.mul (hf.comp (continuous_id.const_smul ((2:ℝ)⁻¹) :
    Continuous (fun y : Vec => (2:ℝ)⁻¹ • y)))).integrable_of_hasCompactSupport
    (μ := volume) weight_compact.mul_right
  have hk : Integrable (fun x => weight ((2:ℝ) • x) * f x) := by
    simpa only [Function.comp_def, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
      using hj.comp_smul (by norm_num : (2:ℝ) ≠ 0)
  have he := integral_double (fun y => weight y * f ((2:ℝ)⁻¹ • y))
  simp only [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0),h₂] at he
  have hd : (∫ x, annulus x * f x) = (7/8:ℝ) * m := by
    simp_rw [annulus,sub_mul]
    rw [integral_sub hi hk,h₁,he]
    ring
  have h : ‖∫ x, annulus x * f x‖ ≤ ∫ x, annulus x * C := by
    refine norm_integral_le_of_norm_le (annulus_integrable.mul_const C) (ae_of_all _ fun x => ?_)
    rw [norm_mul,Real.norm_of_nonneg (annulus_nonneg x)]
    by_cases hx : annulus x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left (hb x (annulus_region hx).1 (annulus_region hx).2)
      (annulus_nonneg x)
  rw [hd,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 7/8),
    integral_mul_const,annulus_integral] at h
  linarith


theorem euclidean_annulus {f : Vec → ℝ} {x : Vec} {C t : ℝ} (hf : ContDiff ℝ ∞ f)
    (ht : 0 < t) (ht' : t < 1/3) (hh : ∀ y : Vec, ‖y‖ < t → euclideanLaplace f (x+y) = 0)
    (hb : ∀ y : Vec, t/4 < ‖y‖ → ‖y‖ < t → ‖f (x+y)‖ ≤ C) : ‖f x‖ ≤ C := by
  refine annulus_bound (f := fun y => f (x + t • y))
    (hf.continuous.comp (continuous_const.add (continuous_id.const_smul t)))
    (euclidean_mean hf ht ht' hh) ?_ ?_
  · have ht₂ : 0 < t/2 := by positivity
    have hh₂ := euclidean_mean hf ht₂ (by linarith) (x := x)
      (fun y hy => hh y (by linarith))
    simpa only [smul_smul, ← div_eq_mul_inv] using hh₂
  intro y hy hy'
  apply hb
  · rw [norm_smul,Real.norm_of_nonneg ht.le]
    linarith [mul_lt_mul_of_pos_left hy ht]
  rw [norm_smul,Real.norm_of_nonneg ht.le]
  exact mul_lt_of_lt_one_right ht hy'


end CriticalNS.HarmonicMean
