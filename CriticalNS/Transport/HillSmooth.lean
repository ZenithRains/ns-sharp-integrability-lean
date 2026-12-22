module

public import CriticalNS.Transport.HillAverage
import Mathlib.Tactic.Linarith

/-! 用同一个归一化核平滑速度、输入和通量。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open ContinuousLinearMap
open scoped Convolution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integral_average [CompleteSpace F] (K : Kernel) {f : Vec → F} (hf : Integrable f) :
    (∫ x, average K f x) = ∫ x, f x := by
  unfold average
  rw [integral_convolution (lsmul ℝ ℝ) K.integrable_normed hf,
    K.integral_normed, lsmul_apply, one_smul]

theorem average_isIntegrable (K : Kernel) {f : Vec → F} (hf : Integrable f) :
    Integrable (average K f) :=
  (K.integrable_normed.convolution_integrand (lsmul ℝ ℝ) hf).integral_prod_left

theorem average_derivative (K : Kernel) {f : Vec → F} (hf : LocallyIntegrable f) (x h : Vec) :
    fderiv ℝ (average K f) x h = ∫ y, fderiv ℝ (K.normed volume) (x - y) h • f y := by
  let L : ℝ →L[ℝ] F →L[ℝ] F := lsmul ℝ ℝ
  have hc : ContDiff ℝ 1 (K.normed volume) := K.contDiff_normed (n := 1)
  have hs := K.hasCompactSupport_normed (μ := volume)
  have hd := hs.hasFDerivAt_convolution_left L hc hf x
  have hi := ((hs.fderiv ℝ).convolutionExists_left (L.precompL Vec)
    (hc.continuous_fderiv one_ne_zero) hf x).integrable_swap
  rw [show average K f = K.normed volume ⋆[L, volume] f by rfl,
    hd.fderiv, convolution_eq_swap, ContinuousLinearMap.integral_apply hi]
  rfl

theorem translated_kernel (K : Kernel) (x : Vec) :
    ContDiff ℝ 1 (fun y => K.normed volume (x - y)) ∧
    HasCompactSupport (fun y => K.normed volume (x - y)) :=
  ⟨(K.contDiff_normed (μ := volume) (n := 1)).comp (contDiff_const.sub contDiff_id),
    (K.hasCompactSupport_normed (μ := volume)).comp_homeomorph (Homeomorph.subLeft x)⟩

theorem translated_kernel_deriv (K : Kernel) (x y h : Vec) :
    fderiv ℝ (fun t => K.normed volume (x - t)) y h =
      -fderiv ℝ (K.normed volume) (x - y) h := by
  have hc : ContDiff ℝ 1 (K.normed volume) := K.contDiff_normed (n := 1)
  have hd := ((hc.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
  rw [show (fun t => K.normed volume (x - t)) = K.normed volume ∘ (fun t => x - t)
    by rfl, hd.fderiv]
  simp

theorem average_deriv_test (K : Kernel) {f : Vec → ℝ} (hf : LocallyIntegrable f) (x h : Vec) :
    fderiv ℝ (average K f) x h =
      -(∫ y, f y * fderiv ℝ (fun t => K.normed volume (x - t)) y h) := by
  simp_rw [average_derivative K hf, translated_kernel_deriv, mul_neg, integral_neg, neg_neg]
  exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)

theorem average_weak_partial (K : Kernel) {f g : Vec → ℝ} {j : Axis} (hf : LocallyIntegrable f)
    (hd : ∀ ψ : Vec → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ x, f x * fderiv ℝ ψ x (axis j)) = -(∫ x, g x * ψ x)) (x : Vec) :
    fderiv ℝ (average K f) x (axis j) = average K g x := by
  obtain ⟨hc, hs⟩ := translated_kernel K x
  rw [average_deriv_test K hf, hd _ hc hs, neg_neg, average_swap]
  exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)

theorem average_div_free (K : Kernel) {F : Axis → Vec → ℝ} (hf : ∀ j, LocallyIntegrable (F j))
    (hd : ∀ ψ : Vec → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∑ j, ∫ x, F j x * fderiv ℝ ψ x (axis j)) = 0) (x : Vec) :
    ∑ j, fderiv ℝ (average K (F j)) x (axis j) = 0 := by
  obtain ⟨hc, hs⟩ := translated_kernel K x
  simp_rw [fun j => average_deriv_test K (hf j)]
  rw [Finset.sum_neg_distrib, hd _ hc hs, neg_zero]

theorem average_flux_div {ξ : Vec} (hξ : ‖ξ‖ = 1) (K : Kernel) (i : Axis) (x : Vec) :
    ∑ j, fderiv ℝ (average K (flux ξ i j)) x (axis j) = 0 :=
  average_div_free K (fun j => (flux_integrable hξ i j).locallyIntegrable)
    (fun _ => traveling hξ i) x

theorem average_coord (K : Kernel) {f : Vec → Vec} (hf : LocallyIntegrable f) (i : Axis) :
    (fun x => average K f x i) = average K (fun x => f x i) := by
  let A : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  funext x
  rw [average_eq, average_eq]
  exact (A.integral_comp_comm (average_integrable K hf x)).symm.trans
    (integral_congr_ae (ae_of_all _ fun y => A.map_smul _ _))

theorem average_V_deriv {ξ : Vec} (hξ : ‖ξ‖ = 1) (K : Kernel) (x : Vec) (j : Axis) :
    fderiv ℝ (average K (V ξ)) x (axis j) = average K (fun y => dV ξ y (axis j)) x := by
  ext i
  let A : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  have hc : LocallyIntegrable (fun y => V ξ y i) :=
    (A.continuous.comp (V_continuous ξ)).locallyIntegrable
  have hf := ((smooth_V K ξ).differentiable (by simp)) x
  have hA := (A.hasFDerivAt (x := average K (V ξ) x)).comp x hf.hasFDerivAt
  have he : A ∘ average K (V ξ) = average K (fun y => V ξ y i) :=
    average_coord K (V_continuous ξ).locallyIntegrable i
  have hD := congrArg (fun l : Vec →L[ℝ] ℝ => l (axis j)) hA.fderiv.symm
  rw [he] at hD
  exact hD.trans ((average_weak_partial K hc (fun _ => V_weak_partial hξ i j) x).trans
    (congrFun (average_coord K (dV_integrable hξ (axis_norm j)).locallyIntegrable i).symm x))

theorem average_V_div {ξ : Vec} (hξ : ‖ξ‖ = 1) (K : Kernel) (x : Vec) :
    ∑ j, fderiv ℝ (average K (V ξ)) x (axis j) j = 0 := by
  have he (j : Axis) : fderiv ℝ (average K (V ξ)) x (axis j) j =
      average K (fun y => dV ξ y (axis j) j) x := by
    rw [average_V_deriv hξ]
    exact congrFun (average_coord K (dV_integrable hξ (axis_norm j)).locallyIntegrable j) x
  have hi (j : Axis) : LocallyIntegrable (fun y => V ξ y j) :=
    ((EuclideanSpace.proj j : Vec →L[ℝ] ℝ).continuous.comp (V_continuous ξ)).locallyIntegrable
  simp_rw [he, fun j => (average_weak_partial K (hi j) (fun _ => V_weak_partial hξ j j) x).symm]
  exact average_div_free K (F := fun j y => V ξ y j) hi (fun _ => V_weak_div hξ) x

theorem average_dV_decay {ξ : Vec} (hξ : ‖ξ‖ = 1) {K : Kernel} (hK : K.rOut ≤ 1)
    (x : Vec) (j : Axis) :
    ‖fderiv ℝ (average K (V ξ)) x (axis j)‖ ≤ 352 / R x ^ 4 := by
  rw [average_V_deriv hξ]
  simpa only [show (22 : ℝ) * 2 ^ 4 = 352 by norm_num] using
    average_decay (by norm_num : (0 : ℝ) ≤ 22)
      (dV_integrable hξ (axis_norm j)).locallyIntegrable
      (fun y => dV_decay hξ y (axis_norm j)) hK x

theorem smooth_mass (ξ : Vec) (K : Kernel) :
    (∫ x, average K (input ξ) x) = (2 * Real.pi) • ξ :=
  (integral_average K (input_integrable ξ)).trans (integral_input ξ)

theorem smooth_tensor {ξ : Vec} (hξ : ‖ξ‖ = 1) (K : Kernel) (i j : Axis) :
    (∫ x, average K (fun y => V ξ y i * V ξ y j) x) =
      2 * Real.pi * ξ i * ξ j + (2 * Real.pi / 7) * axis i j :=
  (integral_average K (tensor_integrable hξ i j)).trans (integral_tensor hξ i j)


end CriticalNS.Hill
