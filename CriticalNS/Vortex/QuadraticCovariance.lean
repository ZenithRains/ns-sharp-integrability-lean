module

public import CriticalNS.Vortex.HillCommutator
public import CriticalNS.Vortex.GradientL1
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
第 2.4 节卷积交换子的二次误差。先利用消去常数的恒等式，
再把一个因子的振荡与另一个因子的 L¹ 平移模相乘。
这一步只用差分，速度自身不要求全空间可积。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill
open MeasureTheory
open scoped Real ContDiff

variable {K : Kernel} {f g : Vec → ℝ} {ξ : Vec}

theorem covariance_increment (K : Kernel) (hf : Continuous f)
    (hg : LocallyIntegrable g) (x : Vec) :
    covariance K f g x = ∫ y, K.normed volume y *
      (average K f x - f (x-y)) * (g (x-y) - g x) := by
  let u := average K f x
  let k := K.normed volume
  have hi := (average_integrable K hg x).const_mul u
  have hj := average_integrable K (hg.continuous_mul hf) x
  have hk := (K.integrable_normed (μ := volume)).const_mul u
  have hl := average_integrable K hf.locallyIntegrable x
  have h₁ : (∫ y, u * (k y • g (x-y)) - k y • (f (x-y) * g (x-y))) =
      covariance K f g x := by
    rw [integral_sub hi hj, integral_const_mul]
    rfl
  have h₂ : (∫ y, u * k y - k y • f (x-y)) = 0 := by
    rw [integral_sub hk hl, integral_const_mul, show (∫ y, k y) = 1 from K.integral_normed,
      mul_one, sub_eq_zero]
    rfl
  rw [← h₁, ← sub_zero (∫ y, u * (k y • g (x-y)) - k y • (f (x-y) * g (x-y))),
    ← zero_mul (g x), ← h₂, ← integral_mul_const]
  have hi' : Integrable (fun y => u * (k y • g (x-y)) - k y • (f (x-y) * g (x-y))) :=
    hi.sub hj
  have hj' : Integrable (fun y => (u * k y - k y • f (x-y)) * g x) :=
    (hk.sub hl).mul_const _
  rw [← integral_sub hi' hj']
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [u, k, smul_eq_mul]; ring)

theorem covariance_integral_increment {A B : ℝ}
    (hf : Continuous f) (hg : LocallyIntegrable g) (hm : Measurable g)
    (ha : 0 ≤ A)
    (hosc : ∀ x y, ‖y‖ < K.rOut → |average K f x - f (x-y)| ≤ A)
    (htr : ∀ y, ‖y‖ < K.rOut → Integrable (fun x => g (x-y)-g x) ∧
      (∫ x, |g (x-y)-g x|) ≤ B) :
    Integrable (covariance K f g) ∧ (∫ x, ‖covariance K f g x‖) ≤ A*B := by
  let F : Vec × Vec → ℝ := fun z => K.normed volume z.1 *
    (average K f z.2 - f (z.2-z.1)) * (g (z.2-z.1) - g z.2)
  have hc := (average_smooth K hf.locallyIntegrable).continuous
  have hmeas : Measurable F :=
    ((K.continuous_normed.measurable.comp measurable_fst).mul
      ((hc.measurable.comp measurable_snd).sub
        (hf.measurable.comp (measurable_snd.sub measurable_fst)))).mul
      ((hm.comp (measurable_snd.sub measurable_fst)).sub (hm.comp measurable_snd))
  have hinner (y : Vec) : Integrable (fun x => F (y,x)) ∧
      (∫ x, ‖F (y,x)‖) ≤ K.normed volume y * (A*B) := by
    by_cases hy : K.normed volume y = 0
    · simp [F, hy]
    have h : y ∈ Function.support (K.normed volume) := hy
    rw [K.support_normed_eq, Metric.mem_ball, dist_zero_right] at h
    obtain ⟨hi, hL⟩ := htr y h
    have hdom := hi.abs.const_mul (K.normed volume y * A)
    have hpt (x : Vec) : ‖F (y,x)‖ ≤ K.normed volume y * A * |g (x-y)-g x| := by
      simp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (K.nonneg_normed y)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hosc x y h)
        (K.nonneg_normed y)) (abs_nonneg _)
    have hm' : Measurable (fun x => F (y,x)) :=
      hmeas.comp (measurable_const.prodMk measurable_id)
    have hint := hdom.mono' hm'.aestronglyMeasurable (ae_of_all _ hpt)
    refine ⟨hint, (integral_mono hint.norm hdom hpt).trans ?_⟩
    rw [integral_const_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hL (mul_nonneg (K.nonneg_normed y) ha)
  have hdom := (K.integrable_normed (μ := volume)).mul_const (A*B)
  have hi : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun y => (hinner y).1), hdom.mono' ?_ ?_⟩
    · exact hmeas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · refine ae_of_all _ fun y => ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hinner y).2
  have he : covariance K f g = fun x => ∫ y, F (y,x) := funext (covariance_increment K hf hg)
  rw [he]
  refine ⟨hi.integral_prod_right, (integral_mono hi.integral_prod_right.norm
    hi.norm.integral_prod_right (fun x => norm_integral_le_integral_norm _)).trans ?_⟩
  rw [integral_integral_swap]
  refine (integral_mono hi.norm.integral_prod_left hdom (fun y => (hinner y).2)).trans_eq ?_
  rw [integral_mul_const, K.integral_normed, one_mul]
  exact hi.norm.swap

theorem V_translation_L1 (hξ : ‖ξ‖ = 1) (y : Vec) :
    Integrable (fun x => V ξ (x-y) - V ξ x) ∧
      (∫ x, ‖V ξ (x-y) - V ξ x‖) ≤ 22 * decayMass 4 * ‖y‖ := by
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨v, hv, he⟩ := segment_direction (show (0:Vec) ≠ -y by simpa)
  rw [sub_zero, norm_neg, zero_add] at he
  let μ := volume.restrict (Set.Ioc 0 ‖y‖)
  let F : ℝ × Vec → Vec := fun z => dV ξ (z.2 + z.1 • v) v
  have hmeas : Measurable F := (dV_measurable ξ v).comp
    (measurable_snd.add (measurable_fst.smul measurable_const))
  have hL := integral_norm_decay (by decide : 3 < 4) (by norm_num : (0:ℝ) ≤ 22)
    (dV_measurable ξ v).aestronglyMeasurable (fun x => dV_decay hξ x hv)
  have hi (r : ℝ) : (∫ x, ‖F (r,x)‖) = ∫ x, ‖dV ξ x v‖ :=
    integral_add_right_eq_self (fun x => ‖dV ξ x v‖) (r • v)
  have hint : Integrable F (μ.prod volume) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun r => hL.1.comp_add_right (r • v)), ?_⟩
    simp_rw [hi]
    exact integrable_const _
  have heq (x : Vec) : V ξ (x-y) - V ξ x = ∫ r, F (r,x) ∂μ := by
    rw [sub_eq_add_neg x y, he, ← line_formula hξ hv x (norm_nonneg _),
      intervalIntegral.integral_of_le (norm_nonneg _)]
  simp_rw [heq]
  refine ⟨hint.integral_prod_right, (integral_mono hint.integral_prod_right.norm
    hint.norm.integral_prod_right (fun x => norm_integral_le_integral_norm _)).trans ?_⟩
  rw [integral_integral_swap]
  swap
  · exact hint.norm.swap
  simp_rw [hi]
  rw [integral_const, smul_eq_mul, mul_comm]
  simpa [μ, measureReal_def, Real.volume_Ioc] using
    mul_le_mul_of_nonneg_right hL.2 (norm_nonneg y)

theorem component_oscillation_uniform (hξ : ‖ξ‖ = 1) (i : Axis)
    (x y : Vec) (hy : ‖y‖ < K.rOut) :
    |average K (component ξ i) x - component ξ i (x-y)| ≤ 44 * K.rOut := by
  rw [component_average]
  refine (coord_le (average K (V ξ) x - V ξ (x-y)) i).trans ?_
  have hk := K.rOut_pos
  rw [← dist_eq_norm]
  refine dist_convolution_le (by positivity) K.support_normed_eq.subset
    K.nonneg_normed K.integral_normed (V_continuous ξ).aestronglyMeasurable ?_
  intro z hz
  rw [Metric.mem_ball] at hz
  refine ((V_lipschitz hξ).dist_le_mul z (x-y)).trans ?_
  have hd := dist_triangle z x (x-y)
  rw [dist_eq_norm x (x-y), sub_sub_cancel] at hd
  change (22:ℝ) * dist z (x-y) ≤ 44 * K.rOut
  linarith

def covarianceValueCost : ℝ := 44 * (22 * decayMass 4)
def covarianceFirstCost : ℝ := 2 * (44 * dV_translation_L1.choose)

theorem covarianceValueCost_nonneg : 0 ≤ covarianceValueCost := by
  have h : 0 ≤ decayMass 4 := integral_nonneg (fun x => by
    have := R_pos x
    positivity)
  unfold covarianceValueCost
  positivity

theorem covarianceFirstCost_pos : 0 < covarianceFirstCost := by
  have h := dV_translation_L1.choose_spec.1
  unfold covarianceFirstCost
  positivity

theorem covariance_V_quadratic (hξ : ‖ξ‖ = 1) (K : Kernel) (i j : Axis) :
    let Q := covariance K (component ξ i) (component ξ j)
    Integrable Q ∧ (∫ x, ‖Q x‖) ≤ covarianceValueCost * K.rOut^2 := by
  have hk := K.rOut_pos
  have hD : 0 ≤ decayMass 4 := integral_nonneg (fun x => by
    have := R_pos x
    positivity)
  have he : covarianceValueCost * K.rOut^2 =
      (44 * K.rOut) * (22 * decayMass 4 * K.rOut) := by unfold covarianceValueCost; ring
  rw [he]
  refine covariance_integral_increment (component_continuous ξ i)
    (component_continuous ξ j).locallyIntegrable (component_continuous ξ j).measurable
    (by positivity) (component_oscillation_uniform hξ i) ?_
  intro y hy
  obtain ⟨hi, hb⟩ := V_translation_L1 hξ y
  have hj : Integrable (fun x => component ξ j (x-y) - component ξ j x) :=
    (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).integrable_comp hi
  refine ⟨hj, (integral_mono hj.abs hi.norm fun x => coord_le (V ξ (x-y) - V ξ x) j).trans
    (hb.trans (mul_le_mul_of_nonneg_left hy.le (by positivity)))⟩

theorem covariance_dV_quadratic (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1) (i j l : Axis) :
    let Q := covariance K (component ξ i) (partialV ξ l j)
    Integrable Q ∧ (∫ x, ‖Q x‖) ≤ (44 * dV_translation_L1.choose) * K.rOut^2 := by
  have hk := K.rOut_pos
  have hd := dV_translation_L1.choose_spec
  have he : (44 * dV_translation_L1.choose) * K.rOut^2 =
      (44 * K.rOut) * (dV_translation_L1.choose * K.rOut) := by ring
  rw [he]
  refine covariance_integral_increment (component_continuous ξ i)
    (partial_integrable hξ l j).locallyIntegrable (partial_measurable ξ l j)
    (by positivity) (component_oscillation_uniform hξ i) ?_
  intro y hy
  have hf := dV_integrable hξ (axis_norm l)
  have hi : Integrable (fun x => dV ξ (x-y) (axis l) - dV ξ x (axis l)) :=
    (hf.comp_sub_right y).sub hf
  have hj : Integrable (fun x => partialV ξ l j (x-y) - partialV ξ l j x) :=
    (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).integrable_comp hi
  refine ⟨hj, (integral_mono hj.abs hi.norm fun x => coord_le (dV ξ (x-y) (axis l) - dV ξ x (axis l)) j).trans
    ((hd.2 hξ (axis_norm l) (hy.le.trans hK)).trans (mul_le_mul_of_nonneg_left hy.le hd.1.le))⟩

theorem covariance_deriv_quadratic (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1) (i j l : Axis) :
    let Q := fun x => fderiv ℝ (covariance K (component ξ i) (component ξ j)) x (axis l)
    Integrable Q ∧ (∫ x, ‖Q x‖) ≤ covarianceFirstCost * K.rOut^2 := by
  dsimp only
  simp_rw [covariance_deriv hξ]
  obtain ⟨hi, h₁⟩ := covariance_dV_quadratic hξ hK i j l
  obtain ⟨hj, h₂⟩ := covariance_dV_quadratic hξ hK j i l
  have he := (hi.add hj).norm
  refine ⟨hi.add hj, (integral_mono he (hi.norm.add hj.norm) fun _ => norm_add_le _ _).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi.norm hj.norm]
  exact (add_le_add h₁ h₂).trans_eq (by unfold covarianceFirstCost; ring)

end CriticalNS.Hill
