module

public import CriticalNS.Vortex.GreenTail
import CriticalNS.Foundation.Profile
import CriticalNS.Vortex.DampedOrders
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
第 2.4 节周期速度的质量及梯度质量。
先对中心副本和 Green 误差分别积分，保留球面积分余项。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill
open MeasureTheory Chart Bogovskii CriticalNS.Fourier
open scoped Real ContDiff

variable {a r D : ℝ} {K : Kernel} {ξ : Vec} {H : ℕ → ℝ}

def profileLog (a : ℝ) : ℝ :=
  Real.log ((a+1)/a) - 1/(a+1) - (1/(a+1))^2/2

theorem profileLog_le (ha : 0 < a) (ha' : a ≤ 1) :
    profileLog a ≤ 1 + Real.log (1/a) := by
  unfold profileLog
  rw [Real.log_div (by positivity) ha.ne', Real.log_div one_ne_zero ha.ne', Real.log_one]
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < a+1), sq_nonneg (1/(a+1)),
    show 0 < 1/(a+1) by positivity]

theorem tail_integrable (ha : 0 < a) (k : ℕ) :
    Integrable (fun x => Chart.tail a k (flatDist x 0)) dx := by
  have hc : Continuous (fun x => Chart.tail a k (flatDist x 0)) :=
    (tail_continuous ha k).comp_continuous (continuous_flatDist 0)
      (fun x => flatDist_nonneg x 0)
  exact hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem integral_le_tail {f : Torus → ℝ} {k : ℕ} {A B I : ℝ}
    (ha : 0 < a) (hA : 0 ≤ A) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x, f x ≤ A * Chart.tail a k (flatDist x 0) + B)
    (ht : (∫ x, Chart.tail a k (flatDist x 0) ∂dx) ≤ I) :
    (∫ x, f x ∂dx) ≤ A * I + B := by
  have hi := (tail_integrable ha k).const_mul A
  refine (integral_mono_of_nonneg (ae_of_all _ hf) (hi.add (integrable_const B))
    (ae_of_all _ h)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi (integrable_const B), integral_const_mul, integral_const,
    volume_one, one_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left ht hA) le_rfl

theorem GreenComparison.value_integral (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖periodVelocity a K ξ x‖ ∂dx) ≤
      6 * (2+K.rOut)^3 * (4*π * (a^3 * profileLog a)) + √3 * (H 0 * a^3) := by
  have hk := K.rOut_pos
  exact integral_le_tail ha (by positivity) (fun x => norm_nonneg _) (h.value_le ha hξ)
    (torus_mass ha 0)

theorem GreenComparison.gradient_integral (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖spatialGradient 1 (periodVelocity a K ξ) x‖ ∂dx) ≤
      √3 * (22 * (2+K.rOut)^4 * (4*π * (a^2/3 * (1/(a+1))^3)) + √3 * (H 1 * a^3)) := by
  have hk := K.rOut_pos
  rw [mul_add, ← mul_assoc √3 (22 * _)]
  refine integral_le_tail ha (by positivity) (fun x => norm_nonneg _) ?_ (torus_gradient ha 0)
  intro x
  rw [mul_assoc, ← mul_add]
  exact h.gradient_le ha hξ x

theorem GreenComparison.moment_integral (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hξ : ‖ξ‖ = 1) :
    (∫ x, flatDist x 0 * ‖spatialGradient 1 (periodVelocity a K ξ) x‖ ∂dx) ≤
      √3 * (22 * (2+K.rOut)^4 * (4*π * (a^3 * profileLog a)) +
      √3 / 2 * (√3 * (H 1 * a^3))) := by
  have hk := K.rOut_pos
  have h₁ := h.nonneg ha 1
  rw [mul_add, ← mul_assoc √3 (22 * _)]
  refine integral_le_tail ha (by positivity)
    (fun x => mul_nonneg (flatDist_nonneg x 0) (norm_nonneg _)) ?_ (torus_mass ha 0)
  intro x
  have hx := Damped.norm_le_sqrt_three (by norm_num : (0:ℝ) ≤ 1/2) (cube_coord (rep_mem x))
  rw [rep_norm] at hx
  refine (mul_le_mul_of_nonneg_left (h.gradient_le ha hξ x) (flatDist_nonneg x 0)).trans ?_
  rw [mul_left_comm, mul_assoc √3 (22 * _), ← mul_add, mul_add (flatDist x 0),
    mul_left_comm (flatDist x 0) (22 * _)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (tail_moment ha (flatDist_nonneg x 0)) (by positivity))
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) (by positivity)

theorem GreenComparison.value_cost_nonneg (h : GreenComparison a K ξ H) (ha : 0 < a) :
    0 ≤ valueTailCost H := by
  have h₀ := h.nonneg ha 0
  unfold valueTailCost
  positivity

theorem GreenComparison.gradient_cost_nonneg (h : GreenComparison a K ξ H) (ha : 0 < a) :
    0 ≤ gradientTailCost H := by
  have h₁ := h.nonneg ha 1
  unfold gradientTailCost
  positivity

theorem GreenComparison.massw_unit (h : GreenComparison a K ξ H)
    (ha : 0 < a) (ha' : a ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖periodVelocity a K ξ x‖ ∂dx) +
      (∫ x, flatDist x 0 * ‖spatialGradient 1 (periodVelocity a K ξ) x‖ ∂dx) ≤
      (valueTailCost H + gradientTailCost H) * (4*π * (a^3 * profileLog a)) := by
  have hs := smooth_periodVelocity ha (by nlinarith : a*K.rOut < 1/2) ξ
  have hi := hs.continuous.norm.integrable_of_hasCompactSupport (μ := dx)
    (isClosed_tsupport _).isCompact
  have hj : Integrable (fun x => flatDist x 0 * ‖spatialGradient 1 (periodVelocity a K ξ) x‖) dx :=
    ((continuous_flatDist 0).mul
    (continuous_spatialGradient 1 hs).norm).integrable_of_hasCompactSupport (μ := dx)
      (isClosed_tsupport _).isCompact
  rw [← integral_add hi hj]
  have hc := add_nonneg (h.value_cost_nonneg ha) (h.gradient_cost_nonneg ha)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (torus_mass ha 0) hc)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x =>
    add_nonneg (norm_nonneg _) (mul_nonneg (flatDist_nonneg x 0) (norm_nonneg _)))
    ((tail_integrable ha 3).const_mul _) (ae_of_all _ fun x => ?_)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le)
    (norm_nonneg _))).trans (h.tail ha ha' hK hξ x)

theorem GreenComparison.gradient_mass_unit (h : GreenComparison a K ξ H)
    (ha : 0 < a) (ha' : a ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖spatialGradient 1 (periodVelocity a K ξ) x‖ ∂dx) ≤
      gradientTailCost H * (4*π * (a^2/3 * (1/(a+1))^3)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (torus_gradient ha 0)
    (h.gradient_cost_nonneg ha))
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((tail_integrable ha 4).const_mul _) (ae_of_all _ (h.gradient_tail ha ha' hK hξ))

theorem GreenComparison.massw (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖periodVelocity (r/D) K ξ x‖ ∂boxVolume D⁻¹) +
      (∫ x, D * flatDist x 0 * ‖spatialGradient D (periodVelocity (r/D) K ξ) x‖
        ∂boxVolume D⁻¹) ≤
      4*π * (valueTailCost H + gradientTailCost H) * r^3 * (1 + Real.log (D/r)) := by
  have ha := div_pos hr hD
  have ha' : r/D ≤ 1/100 := (div_le_iff₀ hD).mpr (by linarith)
  have he (x : Torus) : D * flatDist x 0 * ‖spatialGradient D (periodVelocity (r/D) K ξ) x‖ =
      flatDist x 0 * ‖spatialGradient 1 (periodVelocity (r/D) K ξ) x‖ := by
    rw [gradient_unit_scale hD]
    field_simp
  simp_rw [he]
  rw [integral_boxVolume (inv_pos.mpr hD), integral_boxVolume (inv_pos.mpr hD),
    inv_pow, inv_inv, ← mul_add]
  refine (mul_le_mul_of_nonneg_left (h.massw_unit ha ha' hK hξ) (by positivity)).trans ?_
  have hl := profileLog_le ha (by linarith)
  rw [one_div, inv_div] at hl
  have hc := add_nonneg (h.value_cost_nonneg ha) (h.gradient_cost_nonneg ha)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 4*π * (valueTailCost H + gradientTailCost H) * r^3))
  field_simp

theorem GreenComparison.gradient_mass (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖spatialGradient D (periodVelocity (r/D) K ξ) x‖ ∂boxVolume D⁻¹) ≤
      4*π/3 * gradientTailCost H * r^2 * (1/(r/D+1))^3 := by
  have ha := div_pos hr hD
  have ha' : r/D ≤ 1/100 := (div_le_iff₀ hD).mpr (by linarith)
  simp_rw [gradient_unit_scale hD]
  rw [integral_boxVolume (inv_pos.mpr hD), inv_pow, inv_inv, integral_const_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (h.gradient_mass_unit ha ha' hK hξ)
    (by positivity)).trans_eq ?_
  field_simp

end CriticalNS.Hill
