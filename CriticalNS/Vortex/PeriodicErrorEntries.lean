module

public import CriticalNS.Vortex.GreenProducts
public import CriticalNS.Vortex.QuadraticCovariance
public import CriticalNS.Vortex.PeriodicTravel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
把周期误差分成中心平方差、中心卷积交换子及其余副本。
零阶和半径加权的一阶保留不同的副本幂次。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill
open MeasureTheory Chart CriticalNS.Fourier
open scoped Real ContDiff

variable {a : ℝ} {K : Kernel} {ξ : Vec} {H : ℕ → ℝ}

theorem integral_three_term {F P C Z : Torus → ℝ} {A B J : ℝ}
    (hF : Integrable F dx) (hp : Integrable P dx) (hc : Integrable C dx)
    (he : ∀ x, F x = P x + C x - Z x)
    (ha : (∫ x, |P x| ∂dx) ≤ A) (hb : (∫ x, ‖C x‖ ∂dx) ≤ B)
    (hz : (∫ x, ‖Z x‖ ∂dx) ≤ J) :
    (∫ x, |F x| ∂dx) ≤ A+B+J := by
  have hZ : Integrable Z dx := by
    rw [show Z = P + C - F by ext x; rw [Pi.sub_apply, Pi.add_apply, he x]; ring]
    exact (hp.add hc).sub hF
  refine (integral_mono hF.abs ((hp.abs.add hc.norm).add hZ.norm) fun x => ?_).trans ?_
  · rw [he, Pi.add_apply, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  simp only [Pi.add_apply]
  rw [integral_add (f := fun x => |P x| + ‖C x‖) (hp.abs.add hc.norm) hZ.norm,
    integral_add hp.abs hc.norm]
  exact add_le_add (add_le_add ha hb) hz

theorem scaled_center_integral {f : Vec → ℝ} {B : ℝ} (ha : 0 < a)
    (hf : Integrable f) (hb : (∫ x, ‖f x‖) ≤ B) :
    Integrable (fun x => scaled a f (rep x)) dx ∧
      (∫ x, ‖scaled a f (rep x)‖ ∂dx) ≤ a^3 * B := by
  have hi : Integrable (scaled a f) := hf.comp_smul (inv_ne_zero ha.ne')
  refine ⟨integrable_rep.mpr hi.integrableOn, ?_⟩
  rw [integral_rep (fun x => ‖scaled a f x‖)]
  refine (setIntegral_le_integral hi.norm (Filter.Eventually.of_forall fun _ =>
    norm_nonneg _)).trans ?_
  exact (integral_scaled ha (fun x => ‖f x‖)).trans_le
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ a^3))

theorem central_covariance_first (hξ : ‖ξ‖ = 1) (a : ℝ) (K : Kernel) (i j l : Axis) (x : Torus) :
    scaled a (fun y => fderiv ℝ (covariance K (component ξ i) (component ξ j)) y
      (axis l)) (rep x) =
      central a K (component ξ i) x * central a K (partialV ξ l j) x +
      central a K (component ξ j) x * central a K (partialV ξ l i) x -
      central a K (tensorPartial ξ i j l) x := by
  have h1 : LocallyIntegrable (fun y => component ξ i y * partialV ξ l j y) :=
    ((partial_integrable hξ l j).mul_of_top_right (component_top hξ i)).locallyIntegrable
  have h2 : LocallyIntegrable (fun y => component ξ j y * partialV ξ l i y) :=
    ((partial_integrable hξ l i).mul_of_top_right (component_top hξ j)).locallyIntegrable
  simp only [central, scaled, covariance_deriv hξ, covariance]
  unfold tensorPartial
  rw [average_add K h1 h2]
  ring

def errorValueScale (a : ℝ) (K : Kernel) (H : ℕ → ℝ) :=
  a^6 * squareGap a K H + a^3 * (covarianceValueCost * K.rOut^2) + 24576 * π * a^6

def errorFirstScale (a : ℝ) (K : Kernel) (H : ℕ → ℝ) :=
  a^6 * squareFirstGap a K H + a^3 * (covarianceFirstCost * K.rOut^2) + 540672 * π * a^7

theorem GreenComparison.error_value (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hk : a*K.rOut < 1/2) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (i j : Axis) :
    (∫ x, |periodError a K ξ i j x| ∂dx) ≤ errorValueScale a K H := by
  have hf := ((smooth_periodError ha hk hξ i j).memLp 1).integrable le_rfl
  have hp := h.square_value ha hk hξ i j
  have hC := covariance_V_quadratic hξ K i j
  have hc := scaled_center_integral ha hC.1 hC.2
  let Z := fun x => periodTensor a K ξ i j x - central a K (tensorUnit ξ i j) x
  have hz : (∫ x, ‖Z x‖ ∂dx) ≤ 24576 * π * a^6 := by
    rw [integral_wrap]
    refine (integral_congr_ae ((ae_restrict_mem cube_measurable).mono fun x hx => ?_)).trans_le
      (tensor_copies ha hk hK hξ i j 0).1
    simp only [Z, central, rep_wrap hx]
  refine integral_three_term hf hp.1 hc.1 ?_ hp.2 hc.2 hz
  intro x
  simp only [periodError, Pi.sub_apply, Z, central, scaled, covariance]
  unfold tensorUnit
  ring

theorem GreenComparison.error_first (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hk : a*K.rOut < 1/2) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (i j l : Axis) :
    (∫ x, |a * partialX l (periodError a K ξ i j) x| ∂dx) ≤ errorFirstScale a K H := by
  have hf := ((((smooth_periodError ha hk hξ i j).partialX l).memLp 1).integrable le_rfl).const_mul a
  have hp := h.square_first ha hk hξ l i j
  have hC := covariance_deriv_quadratic hξ hK i j l
  have hc := scaled_center_integral ha hC.1 hC.2
  let Z := fun x => a * partialX l (periodTensor a K ξ i j) x -
    central a K (tensorPartial ξ i j l) x
  have hz : (∫ x, ‖Z x‖ ∂dx) ≤ 540672 * π * a^7 := by
    rw [integral_wrap]
    refine (integral_congr_ae ((ae_restrict_mem cube_measurable).mono fun x hx => ?_)).trans_le
      (tensor_copies ha hk hK hξ i j l).2
    simp only [Z, central, rep_wrap hx]
  refine integral_three_term hf hp.1 hc.1 ?_ hp.2 hc.2 hz
  intro x
  have hs := smooth_squareTensor (smooth_periodVelocity ha hk ξ) i j
  have hm := smooth_periodTensor ha hk hξ i j
  have he : partialX l (periodError a K ξ i j) =
      fun x => partialX l (squareTensor (periodVelocity a K ξ) i j) x -
        partialX l (periodTensor a K ξ i j) x := partialX_sub hs hm l
  rw [he, central_covariance_first hξ]
  unfold Z
  ring

end CriticalNS.Hill
