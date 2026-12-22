module

public import CriticalNS.Iteration.PulseEntries
public import CriticalNS.Correction.DampedStress
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
先对每个张量分量估计该分量及散度中出现的唯一方向导数，再对分量求和。
无需对整个三阶张量付出范数损失。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Damped
open scoped Real

variable {l r a A B : ℝ} {K : Hill.Kernel} {ξ : Vec} {M : TensorField}

theorem tensor_mass_entries (hM : SmoothTensor M) (l : ℝ) :
    tensorMass (boxVolume l) M ≤ ∑ i, ∑ j, mass (boxVolume l) (M i j) := by
  have hi (i j : Axis) := integrable_abs (boxVolume l) (hM i j).continuous
  have hj (i : Axis) := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  simp only [mass, ← integral_finsetSum _ (fun j _ => hi _ j),
    ← integral_finsetSum _ (fun i _ => hj i)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun i _ => hj i)) (ae_of_all _ fun x => ?_)
  have h := norm_tensorValue_entries M x
  rw [Finset.sum_comm] at h
  simpa only [Real.norm_eq_abs] using h

theorem div_mass_entries (hl : 0 < l) (hM : SmoothTensor M) :
    physicalL1 l⁻¹ (physicalDiv l⁻¹ M) ≤
      ∑ i, ∑ j, mass (boxVolume l) (spatialD l j (M i j)) := by
  have hi (i j : Axis) := integrable_abs (boxVolume l) (spatialD_continuous (hM i j) l j)
  have hj (i : Axis) := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  rw [physicalL1_boxVolume (inv_pos.mpr hl), inv_inv]
  simp only [mass, ← integral_finsetSum _ (fun j _ => hi _ j),
    ← integral_finsetSum _ (fun i _ => hj i)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun i _ => hj i)) (ae_of_all _ fun x => ?_)
  refine (norm_three_le_sum _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [physicalDiv_apply, inv_inv, Real.norm_eq_abs]
  exact Finset.abs_sum_le_sum_abs _ _

theorem stress_entries (hl : 0 < l) (ha : 0 ≤ a) (hM : SmoothTensor M)
    (h : ∀ i j, mass (boxVolume l) (M i j) +
      a * mass (boxVolume l) (spatialD l j (M i j)) ≤ B) :
    tensorMass (boxVolume l) M + a * physicalL1 l⁻¹ (physicalDiv l⁻¹ M) ≤ 9 * B := by
  refine (add_le_add (tensor_mass_entries hM l)
    (mul_le_mul_of_nonneg_left (div_mass_entries hl hM) ha)).trans ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans_eq ?_
  simp [Axis]
  ring

theorem centered_mass (hl : 0 < l) (f : Torus → ℝ) (y : Torus) (A : ℝ) :
    mass (boxVolume l) (fun x => A * f (x-y)) =
      (l^3)⁻¹ * (|A| * (∫ x, |f x| ∂dx)) := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  rw [mass, integral_boxVolume hl]
  simp_rw [abs_mul, integral_const_mul, integral_sub_right_eq_self (fun x => |f x|)]

theorem centered_slope_mass {f : Torus → ℝ} (hl : 0 < l) (hr : 0 < r) (hf : SmoothScalar f)
    (y : Torus) (A : ℝ) (j : Axis) :
    r * mass (boxVolume l) (spatialD l j (fun x => A * f (x-y))) =
      (l^3)⁻¹ * (|A| * (∫ x, |l*r * partialX j f x| ∂dx)) := by
  have he : spatialD l j (fun x => A * f (x-y)) =
      fun x => A * (l * partialX j f (x-y)) := by
    funext x
    simp only [sub_eq_add_neg, spatialD, partialX_const_mul (smooth_translate hf (-y)),
      partialX_translate]
    ring
  rw [he, centered_mass hl (fun x => l * partialX j f x)]
  simp_rw [abs_mul, abs_of_pos hl, abs_of_pos hr, integral_const_mul]
  ring

def shiftedError (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (y : Torus) (A : ℝ) : TensorField :=
  fun i j x => A^2 * periodError (l*r) K ξ i j (x-y)

theorem smooth_shiftedError (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2) (hξ : ‖ξ‖ = 1)
    (y : Torus) (A : ℝ) : SmoothTensor (shiftedError l r K ξ y A) := by
  intro i j
  have h : SmoothScalar (fun x => periodError (l*r) K ξ i j (x-y)) := by
    simpa only [sub_eq_add_neg] using
      smooth_translate (smooth_periodError (mul_pos hl hr) hk hξ i j) (-y)
  exact contDiff_const.mul h

theorem shifted_error_sharp (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) :
    let M := shiftedError l r K ξ y A
    tensorMass (boxVolume l) M + r * physicalL1 l⁻¹ (physicalDiv l⁻¹ M) ≤
      9 * ((l^3)⁻¹ * (A^2 * (errorValueScale (l*r) K greenCost +
        errorFirstScale (l*r) K greenCost))) := by
  have ha := mul_pos hl hr
  have hk : l*r*K.rOut < 1/2 := by nlinarith
  have h := green_comparison ha hr' hK hξ
  refine stress_entries hl hr.le (smooth_shiftedError hl hr hk hξ y A) fun i j => ?_
  have hs := smooth_periodError ha hk hξ i j
  change mass (boxVolume l) (fun x => A^2 * periodError (l*r) K ξ i j (x-y)) +
    r * mass (boxVolume l) (spatialD l j (fun x => A^2 * periodError (l*r) K ξ i j (x-y))) ≤ _
  rw [centered_mass hl, centered_slope_mass hl hr hs, abs_of_nonneg (sq_nonneg _),
    ← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (h.error_value ha hk hK hξ i j) (h.error_first ha hk hK hξ i j j))
    (sq_nonneg A)) (by positivity)

def defectSmoothingCost := 9 * (covarianceValueCost + covarianceFirstCost)
def defectPeriodicCost := 9 * (periodValueCost greenCost + periodFirstCost greenCost)

theorem defectSmoothingCost_pos : 0 < defectSmoothingCost := by
  have hi := covarianceValueCost_nonneg
  have hj := covarianceFirstCost_pos
  unfold defectSmoothingCost
  positivity

theorem defectPeriodicCost_pos : 0 < defectPeriodicCost := by
  have hi := greenCost_nonneg 0
  have hj := greenCost_nonneg 1
  unfold defectPeriodicCost periodValueCost periodFirstCost
  positivity

theorem shifted_error {L : ℝ} (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hL : 1 ≤ L) (hlog : profileLog (l*r) ≤ L)
    (y : Torus) (A : ℝ) :
    let M := shiftedError l r K ξ y A
    tensorMass (boxVolume l) M + r * physicalL1 l⁻¹ (physicalDiv l⁻¹ M) ≤
      A^2 * r^3 * (defectSmoothingCost * K.rOut^2 + defectPeriodicCost * (l*r)^3 * L) := by
  have ha := mul_pos hl hr
  have h := green_comparison ha hr' hK hξ
  refine (shifted_error_sharp hl hr hr' hK hξ y A).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (h.value_scale_le ha hK hL hlog) (h.first_scale_le ha hr' hK hL hlog))
      (sq_nonneg A)) (show 0 ≤ (l^3)⁻¹ by positivity)) (show (0:ℝ) ≤ 9 by norm_num)).trans_eq ?_)
  unfold defectSmoothingCost defectPeriodicCost
  field_simp
  ring

end CriticalNS.Pulse
