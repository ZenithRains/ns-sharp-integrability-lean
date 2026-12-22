module

public import CriticalNS.Vortex.HillTranslation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 单位尺度的卷积交换子。把导数留在一个因子，仅估计另一个因子的振荡。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

variable {ξ x : Vec} {K : Kernel}

theorem average_mul_error {f g : Vec → ℝ} {A B : ℝ}
    (hf : Continuous f) (hg : LocallyIntegrable g)
    (ha : ∀ y, ‖y - x‖ < K.rOut → |average K f x - f y| ≤ A)
    (hb : ∀ y, ‖y - x‖ < K.rOut → |g y| ≤ B) :
    |average K f x * average K g x - average K (fun y => f y * g y) x| ≤ A * B := by
  let c := average K f x
  have hi : LocallyIntegrable (fun y => (c - f y) * g y) :=
    hg.continuous_mul (continuous_const.sub hf)
  have he : average K (fun y => (c - f y) * g y) x =
      c * average K g x - average K (fun y => f y * g y) x := by
    rw [average_eq, average_eq, average_eq, ← integral_const_mul,
      ← integral_sub ((average_integrable K hg x).const_mul _)
        (average_integrable K (hg.continuous_mul hf) x)]
    apply integral_congr_ae
    filter_upwards with y
    simp only [smul_eq_mul]
    ring
  change |c * _ - _| ≤ _
  rw [← he, ← Real.norm_eq_abs]
  apply average_bound hi
  intro y hy
  have hs : ‖x - y - x‖ < K.rOut := by simpa using hy
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (ha _ hs) (hb _ hs) (abs_nonneg _) ((abs_nonneg _).trans (ha _ hs))

theorem near_decay {n : ℕ} {C d : ℝ} {y : Vec} (hy : ‖y - x‖ ≤ 1)
    (hc : 0 ≤ C) (hd : d ≤ C / R y ^ n) : d ≤ C * 2 ^ n / R x ^ n := by
  have hr := R_shift x (y - x) hy
  rw [add_sub_cancel] at hr
  refine hd.trans ?_
  rw [div_le_div_iff₀ (pow_pos (R_pos _) _) (pow_pos (R_pos _) _), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (R_pos x).le hr _) hc

def component (ξ : Vec) (i : Axis) (x : Vec) : ℝ := V ξ x i
def partialV (ξ : Vec) (j i : Axis) (x : Vec) : ℝ := dV ξ x (axis j) i

theorem component_continuous (ξ : Vec) (i : Axis) : Continuous (component ξ i) :=
  (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.comp (V_continuous ξ)

theorem partial_integrable (hξ : ‖ξ‖ = 1) (j i : Axis) : Integrable (partialV ξ j i) :=
  (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integrable_comp (dV_integrable hξ (axis_norm j))

theorem component_average (K : Kernel) (ξ : Vec) (i : Axis) (x : Vec) :
    average K (component ξ i) x = average K (V ξ) x i :=
  (congrFun (average_coord K (V_continuous ξ).locallyIntegrable i) x).symm

theorem component_oscillation (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1) (i : Axis)
    {y : Vec} (hy : ‖y - x‖ < K.rOut) :
    |average K (component ξ i) x - component ξ i y| ≤ 704 / R x ^ 4 * K.rOut := by
  rw [component_average]
  have hp := R_pos x
  have h1 := average_V_error hξ hK x
  have h2 := (V_translate hξ (hy.le.trans hK)).trans
    (mul_le_mul_of_nonneg_left hy.le (by positivity))
  refine (coord_le (average K (V ξ) x - V ξ y) i).trans ?_
  have h3 := norm_sub_le_norm_sub_add_norm_sub (average K (V ξ) x) (V ξ x) (V ξ y)
  rw [norm_sub_rev (V ξ x)] at h3
  rw [show (704 : ℝ) / R x ^ 4 = 352 / R x ^ 4 + 352 / R x ^ 4 by ring]
  linarith

def covariance (K : Kernel) (f g : Vec → ℝ) (x : Vec) : ℝ :=
  average K f x * average K g x - average K (fun y => f y * g y) x

theorem covariance_V (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1) (i j : Axis) (x : Vec) :
    |covariance K (component ξ i) (component ξ j) x| ≤ 33792 * K.rOut / R x ^ 7 := by
  have hb (y : Vec) (hy : ‖y - x‖ < K.rOut) : |component ξ j y| ≤ 6 * 2 ^ 3 / R x ^ 3 :=
    (coord_le _ _).trans (near_decay (hy.le.trans hK) (by norm_num) (V_decay hξ y))
  refine (average_mul_error (component_continuous ξ i)
    (component_continuous ξ j).locallyIntegrable (fun y => component_oscillation hξ hK i) hb).trans ?_
  have := R_pos x
  exact le_of_eq (by field_simp; ring)

theorem covariance_dV (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1) (i j l : Axis) (x : Vec) :
    |covariance K (component ξ i) (partialV ξ l j) x| ≤ 247808 * K.rOut / R x ^ 8 := by
  have hb (y : Vec) (hy : ‖y - x‖ < K.rOut) : |partialV ξ l j y| ≤ 22 * 2 ^ 4 / R x ^ 4 :=
    (coord_le _ _).trans (near_decay (hy.le.trans hK) (by norm_num) (dV_decay hξ y (axis_norm l)))
  refine (average_mul_error (component_continuous ξ i)
    (partial_integrable hξ l j).locallyIntegrable (fun y => component_oscillation hξ hK i) hb).trans ?_
  have := R_pos x
  exact le_of_eq (by field_simp; ring)

theorem component_top (hξ : ‖ξ‖ = 1) (i : Axis) : MemLp (component ξ i) ∞ volume := by
  refine memLp_top_of_bound (component_continuous ξ i).aestronglyMeasurable 6 ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact (coord_le _ _).trans ((V_decay hξ x).trans
    (div_le_self (by norm_num) (one_le_pow₀ (R_one _))))

theorem partial_measurable (ξ : Vec) (l i : Axis) : Measurable (partialV ξ l i) :=
  (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).continuous.measurable.comp (dV_measurable ξ (axis l))

theorem tensor_weak_partial (hξ : ‖ξ‖ = 1) (i j l : Axis)
    (ψ : Vec → ℝ) (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    (∫ x, (component ξ i x * component ξ j x) * fderiv ℝ ψ x (axis l)) =
      -(∫ x, (component ξ i x * partialV ξ l j x + component ξ j x * partialV ξ l i x) *
        ψ x) := by
  have hi := (partial_integrable hξ l j).mul_of_top_right (component_top hξ i)
  have hj := (partial_integrable hξ l i).mul_of_top_right (component_top hξ j)
  have hm := (component_continuous ξ i).measurable.mul (partial_measurable ξ l j)
  have hn := (component_continuous ξ j).measurable.mul (partial_measurable ξ l i)
  refine weak_axis l ((component_continuous ξ i).mul (component_continuous ξ j))
    (hi.add hj) (hm.add hn) ?_ hψ hs
  intro u t hu hx
  have h := deriv_V hu hx ξ
  convert (deriv_coord h i).mul (deriv_coord h j) using 1
  · rfl
  unfold component partialV
  ring

theorem average_add (K : Kernel) {f g : Vec → ℝ} (hf : LocallyIntegrable f)
    (hg : LocallyIntegrable g) (x : Vec) :
    average K (fun y => f y + g y) x = average K f x + average K g x := by
  simp only [average_eq, smul_add]
  exact integral_add (average_integrable K hf x) (average_integrable K hg x)

theorem covariance_deriv (hξ : ‖ξ‖ = 1) (K : Kernel) (i j l : Axis) (x : Vec) :
    fderiv ℝ (covariance K (component ξ i) (component ξ j)) x (axis l) =
      covariance K (component ξ i) (partialV ξ l j) x +
        covariance K (component ξ j) (partialV ξ l i) x := by
  have hi := (component_continuous ξ i).locallyIntegrable (μ := volume)
  have hj := (component_continuous ξ j).locallyIntegrable (μ := volume)
  have hij : LocallyIntegrable (fun y => component ξ i y * component ξ j y) :=
    ((component_continuous ξ i).mul (component_continuous ξ j)).locallyIntegrable
  have ha := (average_smooth K hi).differentiable (by simp) x
  have hb := (average_smooth K hj).differentiable (by simp) x
  have hc := (average_smooth K hij).differentiable (by simp) x
  have hd := ((ha.hasFDerivAt.mul hb.hasFDerivAt).sub hc.hasFDerivAt).fderiv
  change fderiv ℝ (average K (component ξ i) * average K (component ξ j) -
    average K (fun y => component ξ i y * component ξ j y)) x (axis l) = _
  rw [hd]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  have h1 : LocallyIntegrable (fun y => component ξ i y * partialV ξ l j y) :=
    ((partial_integrable hξ l j).mul_of_top_right (component_top hξ i)).locallyIntegrable
  have h2 : LocallyIntegrable (fun y => component ξ j y * partialV ξ l i y) :=
    ((partial_integrable hξ l i).mul_of_top_right (component_top hξ j)).locallyIntegrable
  rw [average_weak_partial K hi (g := partialV ξ l i) (j := l)
        (fun _ => V_weak_partial hξ i l),
      average_weak_partial K hj (g := partialV ξ l j) (j := l)
        (fun _ => V_weak_partial hξ j l),
      average_weak_partial K hij (tensor_weak_partial hξ i j l), average_add K h1 h2]
  unfold covariance
  ring

theorem covariance_deriv_decay (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1) (i j l : Axis) (x : Vec) :
    |fderiv ℝ (covariance K (component ξ i) (component ξ j)) x (axis l)| ≤
      495616 * K.rOut / R x ^ 8 := by
  rw [covariance_deriv hξ]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (covariance_dV hξ hK i j l x)
    (covariance_dV hξ hK j i l x)).trans (le_of_eq ?_)
  ring


def decayMass (n : ℕ) : ℝ := ∫ x : Vec, 1 / R x ^ n

theorem decay_integrable {n : ℕ} (hn : 3 < n) :
    Integrable (fun x : Vec => 1 / R x ^ n) := by
  have hc : Continuous (fun x : Vec => (1 : ℝ) / R x ^ n) :=
    continuous_const.div (R_continuous.pow n) (fun x => (pow_pos (R_pos x) _).ne')
  refine integrable_decay hn (by norm_num : (0 : ℝ) ≤ 1) hc.aestronglyMeasurable ?_
  intro x
  exact (Real.norm_of_nonneg (one_div_nonneg.mpr (pow_nonneg (R_pos x).le _))).le

theorem integral_norm_decay {F : Type*} [NormedAddCommGroup F] {f : Vec → F} {C : ℝ} {n : ℕ}
    (hn : 3 < n) (hc : 0 ≤ C) (hm : AEStronglyMeasurable f)
    (hf : ∀ x, ‖f x‖ ≤ C / R x ^ n) :
    Integrable f ∧ (∫ x, ‖f x‖) ≤ C * decayMass n := by
  have hi := integrable_decay hn hc hm hf
  refine ⟨hi, ?_⟩
  rw [decayMass, ← integral_const_mul]
  refine integral_mono hi.norm ((decay_integrable hn).const_mul C) (fun x => ?_)
  simpa only [← mul_div_assoc, mul_one] using (show ‖f x‖ ≤ C / R x ^ n from hf x)

theorem smooth_covariance (K : Kernel) {f g : Vec → ℝ} (hf : Continuous f)
    (hg : Continuous g) : ContDiff ℝ ∞ (covariance K f g) :=
  ((average_smooth K hf.locallyIntegrable).mul (average_smooth K hg.locallyIntegrable)).sub
    (average_smooth K (hf.mul hg).locallyIntegrable)

/-- 单位尺度 N 的零阶和一阶分量同时控制，常数与轴向和核的形状无关。 -/
theorem covariance_L1 (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1) (i j l : Axis) :
    let Q := covariance K (component ξ i) (component ξ j)
    Integrable Q ∧ Integrable (fun x => fderiv ℝ Q x (axis l)) ∧
      (∫ x, ‖Q x‖) + (∫ x, ‖fderiv ℝ Q x (axis l)‖) ≤
      (33792 * decayMass 7 + 495616 * decayMass 8) * K.rOut := by
  have hs := smooth_covariance K (component_continuous ξ i) (component_continuous ξ j)
  have hd := (hs.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis l))
  have hk := K.rOut_pos
  have h := integral_norm_decay (by decide : 3 < 7) (by positivity : 0 ≤ 33792 * K.rOut)
    hs.continuous.aestronglyMeasurable
    (fun x => by rw [Real.norm_eq_abs]; exact covariance_V hξ hK i j x)
  have h' := integral_norm_decay (by decide : 3 < 8) (by positivity : 0 ≤ 495616 * K.rOut)
    hd.aestronglyMeasurable
    (fun x => by rw [Real.norm_eq_abs]; exact covariance_deriv_decay hξ hK i j l x)
  exact ⟨h.1, h'.1, (add_le_add h.2 h'.2).trans (le_of_eq (by ring))⟩

theorem average_V_L1_error (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1) :
    Integrable (fun x => average K (V ξ) x - V ξ x) ∧
    (∫ x, ‖average K (V ξ) x - V ξ x‖) ≤ 352 * K.rOut * decayMass 4 := by
  have hk := K.rOut_pos
  refine integral_norm_decay (by decide : 3 < 4) (by positivity)
    ((smooth_V K ξ).continuous.sub (V_continuous ξ)).aestronglyMeasurable ?_
  intro x
  simpa only [div_mul_eq_mul_div] using average_V_error hξ hK x


end CriticalNS.Hill
