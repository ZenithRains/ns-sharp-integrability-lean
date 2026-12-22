module

public import CriticalNS.Vortex.GreenMass
public import CriticalNS.Vortex.TensorCopies
import CriticalNS.Vortex.ProductCost
import CriticalNS.Foundation.Profile
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
第 2.4 节中心副本的平方差。零阶与半径加权的一阶分别估计。
中心副本只在半开立方体中求导，避免把接缝处的跳跃当作周期导数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill
open MeasureTheory Chart CriticalNS.Fourier
open scoped Real ContDiff

variable {a : ℝ} {K : Kernel} {ξ : Vec} {H : ℕ → ℝ}

/-- 先在欧氏空间平滑和缩放，再选择中心副本。 -/
def central (a : ℝ) (K : Kernel) (f : Vec → ℝ) (x : Torus) :=
  scaled a (average K f) (rep x)

theorem central_integrable {f : Vec → ℝ} (hf : LocallyIntegrable f) (a : ℝ) (K : Kernel) :
    Integrable (central a K f) dx := by
  have hc : Continuous (scaled a (average K f)) :=
    (average_smooth K hf).continuous.comp (continuous_id.const_smul a⁻¹)
  apply integrable_rep.mpr
  refine (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0:Vec) 1)).mono_set ?_
  exact fun x hx => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact cube_norm_le hx)

def centerValueCost (a : ℝ) (K : Kernel) :=
  6 * (2+K.rOut)^3 * (4*π * profileLog a)

def centerFirstCost (a : ℝ) (K : Kernel) :=
  22 * (2+K.rOut)^4 * (4*π/3 * (1/(a+1))^3)

theorem central_component_mass (ha : 0 < a) (hξ : ‖ξ‖ = 1) (K : Kernel) (i : Axis) :
    (∫ x, |central a K (component ξ i) x| ∂dx) ≤ a^3 * centerValueCost a K := by
  have hk := K.rOut_pos
  have he : a^3 * centerValueCost a K =
      6 * (2+K.rOut)^3 * (4*π * (a^3 * profileLog a)) + 0 := by
    unfold centerValueCost
    ring
  rw [he]
  refine integral_le_tail ha (by positivity) (fun _ => abs_nonneg _) ?_ (torus_mass ha 0)
  intro x
  rw [central, scaled, component_average, add_zero, ← rep_norm]
  exact (coord_le _ _).trans (scaled_value_bound ha hξ K _)

theorem central_partial_mass (ha : 0 < a) (hξ : ‖ξ‖ = 1) (K : Kernel) (l i : Axis) :
    (∫ x, |central a K (partialV ξ l i) x| ∂dx) ≤ a^3 * centerFirstCost a K := by
  have hk := K.rOut_pos
  have he : a^3 * centerFirstCost a K =
      (a * (22 * (2+K.rOut)^4)) * (4*π * (a^2/3 * (1/(a+1))^3)) + 0 := by
    unfold centerFirstCost
    ring
  rw [he]
  refine integral_le_tail ha (by positivity) (fun _ => abs_nonneg _) ?_ (torus_gradient ha 0)
  intro x
  rw [central, scaled, add_zero, ← rep_norm, ← Real.norm_eq_abs]
  have hb : ∀ y, ‖partialV ξ l i y‖ ≤ 22 / R y^4 := fun y => by
    rw [partialV, Real.norm_eq_abs]
    exact (coord_le _ _).trans (dV_decay hξ _ (axis_norm l))
  refine (average_decay_one_add (by norm_num : (0:ℝ) ≤ 22)
    (partial_integrable hξ l i).locallyIntegrable hb K _).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹), Chart.tail,
    show 1 + a⁻¹ * ‖rep x‖ = (a+‖rep x‖)/a by field_simp]
  field_simp

theorem GreenComparison.component_diff (h : GreenComparison a K ξ H) (i : Axis) (x : Torus) :
    |periodVelocity a K ξ x i - central a K (component ξ i) x| ≤ H 0 * a^3 := by
  have he := h.value i (rep_mem x)
  rw [wrap_rep, Real.norm_eq_abs] at he
  exact he

theorem GreenComparison.partial_diff (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hξ : ‖ξ‖ = 1) (l i : Axis) (x : Torus) :
    |a * partialX l (fun y => periodVelocity a K ξ y i) x -
      central a K (partialV ξ l i) x| ≤ H 1 * a^4 := by
  have he := h.first i l (rep_mem x)
  have hi := (component_continuous ξ i).locallyIntegrable (μ := volume)
  rw [wrap_rep, scaled_deriv ((average_smooth K hi).differentiable (by simp)),
    smul_eq_mul, average_weak_partial K hi (g := partialV ξ l i) (j := l)
      (fun _ => V_weak_partial hξ i l), Real.norm_eq_abs] at he
  have hb := mul_le_mul_of_nonneg_left he ha.le
  rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha, mul_sub, mul_inv_cancel_left₀ ha.ne',
    show a * (H 1 * a^3) = H 1 * a^4 by ring] at hb
  exact hb

def squareGap (a : ℝ) (K : Kernel) (H : ℕ → ℝ) : ℝ :=
  H 0 * (2 * centerValueCost a K + H 0)

def squareFirstGap (a : ℝ) (K : Kernel) (H : ℕ → ℝ) : ℝ :=
  2 * (a * H 1 * (centerValueCost a K + H 0) + H 0 * centerFirstCost a K)

theorem GreenComparison.component_mass (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hξ : ‖ξ‖ = 1) (i : Axis) :
    (∫ x, |periodVelocity a K ξ x i| ∂dx) ≤ a^3 * (centerValueCost a K + H 0) := by
  have hi := (central_integrable (component_continuous ξ i).locallyIntegrable a K).abs
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (hi.add (integrable_const (H 0 * a^3))) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Pi.add_apply, add_comm]
    exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (h.component_diff i x))
  simp only [Pi.add_apply]
  rw [integral_add hi (integrable_const _), integral_const, volume_one, one_smul, mul_add,
    mul_comm (H 0)]
  exact add_le_add (central_component_mass ha hξ K i) le_rfl

theorem GreenComparison.square_value (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hk : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) (i j : Axis) :
    let f := fun x => squareTensor (periodVelocity a K ξ) i j x -
      central a K (component ξ i) x * central a K (component ξ j) x
    Integrable f dx ∧ (∫ x, |f x| ∂dx) ≤ a^6 * squareGap a K H := by
  have hw := smooth_periodVelocity ha hk ξ
  have hc (j : Axis) := central_integrable (component_continuous ξ j).locallyIntegrable a K
  have hv := ((hw j).memLp 1).integrable le_rfl
  have he := product_perturbation (hw i).continuous.aestronglyMeasurable
    (hc j).aestronglyMeasurable hv (hc i) (ae_of_all _ (h.component_diff i))
    (ae_of_all _ (h.component_diff j))
  have h₀ := h.nonneg ha 0
  refine ⟨he.1, he.2.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (h.component_mass ha hξ j) (by positivity))
    (mul_le_mul_of_nonneg_left (central_component_mass ha hξ K i) (by positivity))).trans_eq ?_)⟩
  unfold squareGap
  ring

def squarePart (a : ℝ) (K : Kernel) (ξ : Vec) (l i j : Axis) (x : Torus) :=
  a * partialX l (fun y => periodVelocity a K ξ y i) x * periodVelocity a K ξ x j -
    central a K (partialV ξ l i) x * central a K (component ξ j) x

theorem GreenComparison.square_part (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hk : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) (l i j : Axis) :
    Integrable (squarePart a K ξ l i j) dx ∧
      (∫ x, |squarePart a K ξ l i j x| ∂dx) ≤ a^6 * (squareFirstGap a K H / 2) := by
  have hw := smooth_periodVelocity ha hk ξ
  have hu : Continuous (fun x => a * partialX l (fun y => periodVelocity a K ξ y i) x) :=
    continuous_const.mul ((hw i).partialX l).continuous
  have hf := central_integrable (partial_integrable hξ l i).locallyIntegrable a K
  have hg := central_integrable (component_continuous ξ j).locallyIntegrable a K
  have hv := ((hw j).memLp 1).integrable le_rfl
  have he := product_perturbation hu.aestronglyMeasurable hg.aestronglyMeasurable hv hf
    (ae_of_all _ (h.partial_diff ha hξ l i)) (ae_of_all _ (h.component_diff j))
  have h₀ := h.nonneg ha 0
  have h₁ := h.nonneg ha 1
  refine ⟨he.1, he.2.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (h.component_mass ha hξ j) (by positivity))
    (mul_le_mul_of_nonneg_left (central_partial_mass ha hξ K l i) (by positivity))).trans_eq ?_)⟩
  unfold squareFirstGap
  ring

theorem GreenComparison.square_first (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hk : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) (l i j : Axis) :
    let f := fun x => a * partialX l (squareTensor (periodVelocity a K ξ) i j) x -
      (central a K (component ξ i) x * central a K (partialV ξ l j) x +
       central a K (component ξ j) x * central a K (partialV ξ l i) x)
    Integrable f dx ∧ (∫ x, |f x| ∂dx) ≤ a^6 * squareFirstGap a K H := by
  intro f
  have hw := smooth_periodVelocity ha hk ξ
  have he : f = squarePart a K ξ l i j + squarePart a K ξ l j i := by
    funext x
    unfold f squareTensor
    rw [partialX_mul (hw i) (hw j), Pi.add_apply, squarePart, squarePart]
    ring
  rw [he]
  obtain ⟨hi, h₁⟩ := h.square_part ha hk hξ l i j
  obtain ⟨hj, h₂⟩ := h.square_part ha hk hξ l j i
  refine ⟨hi.add hj, (integral_mono (hi.add hj).abs (hi.abs.add hj.abs)
    fun x => abs_add_le _ _).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi.abs hj.abs]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end CriticalNS.Hill
