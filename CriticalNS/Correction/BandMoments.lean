module

public import CriticalNS.Correction.MomentConvolution
public import CriticalNS.Vortex.DampedFine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
旧速度长波端的 Green 带核。消去仿射矩后，波长平方换成实际支撑半径平方。
高阶导数仍只按真实波长计费。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Damped
open scoped Real

variable {f : Torus → ℝ} {L r R : ℝ} {v : Slice}

theorem hessian_integral_le_entries (hf : SmoothScalar f) :
    (∫ x, ‖spatialGradient 1 (gradientX f) x‖ ∂dx) ≤
      ∑ j, ∑ i, partialMass [j,i] f := by
  have hi (j i : Axis) := integrable_partialMass hf [j,i]
  have hj (j : Axis) := integrable_finsetSum Finset.univ (fun i _ => hi j i)
  simp only [partialMass, ← integral_finsetSum _ (fun i _ => hi _ i),
    ← integral_finsetSum _ (fun j _ => hj j)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun j _ => hj j)) (ae_of_all _ fun x => ?_)
  change ‖spatialGradient 1 (gradientX f) x‖ ≤ ∑ j, ∑ i, ‖partials [j,i] f x‖
  rw [spatialGradient, inv_one, one_smul]
  exact (norm_three_le_sum _).trans (Finset.sum_le_sum fun j _ =>
    norm_three_le_sum (partialSlice j (gradientX f) x))

def greenTaylorCost (js : List Axis) : ℝ :=
  (∑ j : Axis, ∑ i : Axis, kernelMoment (derivsProfile (j::i::js) (greenProfile bandProfile)) 0) / 2

theorem greenTaylorCost_nonneg (js : List Axis) : 0 ≤ greenTaylorCost js :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => kernelMoment_nonneg _ _)
    (by norm_num)

theorem green_band_hessian (hr : 0 < r) (js : List Axis) :
    (∫ x, ‖spatialGradient 1
      (gradientX (kernel (derivsSymbol js (greenSymbol (bandSymbol r))))) x‖ ∂dx) / 2 ≤
      greenTaylorCost js / r^js.length := by
  have hm := (finite_bandSymbol hr).green.derivs js
  have h (j i : Axis) : partialMass [j,i] (kernel (derivsSymbol js (greenSymbol (bandSymbol r)))) ≤
      kernelMoment (derivsProfile (j::i::js) (greenProfile bandProfile)) 0 / r^js.length := by
    rw [partialMass, hm.partialXs_kernel]
    simp only [Real.norm_eq_abs]
    refine (green_band_kernel_L1 hr (j::i::js)).trans_eq ?_
    rw [List.length_cons, List.length_cons]
    field_simp
    ring
  refine (div_le_div_of_nonneg_right ((hessian_integral_le_entries hm.smooth_kernel).trans
    (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => h j i)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  simp only [greenTaylorCost, ← Finset.sum_div]
  ring

theorem priorBand_partials_moment (hr : 0 < r) (hL : 0 < L) (hb : R/L < 1/2)
    (hv : SmoothSlice v) (hd : divergenceX v = 0)
    (hs : ∀ x, R/L < flatDist x 0 → curlX v x = 0) (js : List Axis) :
    physicalL1 L (physicalPartial L js (vectorMultiplier (bandSymbol (r/L)) v)) ≤
      greenTaylorCost js * (L * ∫ x, ‖laplacianSlice v x‖ ∂dx) * R^2 / r^js.length := by
  have ht := div_pos hr hL
  have hm := finite_bandSymbol ht
  have hg := hm.green.derivs js
  have h := (hg.vector_laplacian_moment hb hv hd hs).trans
    (mul_le_mul_of_nonneg_left (green_band_hessian ht js)
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => norm_nonneg _)))
  simp only [physicalL1, physicalPartial, Pi.smul_apply, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (L^js.length)⁻¹),
    hm.norm_partials_laplacian (bandSymbol_zero _) hv, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
    (by positivity)).trans_eq ?_
  rw [div_pow, div_pow]
  field_simp

theorem coarse_velocity_moment {A : ℝ} (hL : 0 < L) (hb : R/L < 1/2)
    (hv : SmoothSlice v) (hd : divergenceX v = 0)
    (hs : ∀ x, R/L < flatDist x 0 → curlX v x = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ A) (r : ℝ) (js : List Axis) :
    physicalL1 L (physicalPartial L js (coarseVelocity L r v)) ≤
      greenTaylorCost js * A * R^2 * ∑ i ∈ retained L r, ((wavelength L i)^js.length)⁻¹ := by
  rw [coarseVelocity, physicalPartial_sum (u := fun i => priorBand L i v)
    (fun i _ => smooth_oldBand hL i v), Finset.mul_sum]
  refine (Damped.physicalL1_sum_le hL (fun i _ =>
    physicalPartial_integrable (smooth_oldBand hL i v) L js)).trans (Finset.sum_le_sum fun i _ => ?_)
  have hi := wavelength_pos hL i
  refine (priorBand_partials_moment hi hL hb hv hd hs js).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hΔ (greenTaylorCost_nonneg js)) (sq_nonneg _))
    (inv_pos.mpr (pow_pos hi _)).le

theorem retained_card_log (hr : 0 < r) (hrL : r ≤ L) :
    ((retained L r).card : ℝ) ≤ 1 + Real.log (L/r) / Real.log 2 := by
  have hs : (retained L r).Nonempty :=
    ⟨0,(mem_retained hr).mpr (by simpa only [wavelength,pow_zero,div_one] using hrL)⟩
  let k := (retained L r).max' hs
  have hk : r ≤ wavelength L k := (mem_retained hr).mp (Finset.max'_mem _ hs)
  have hu : (retained L r).card ≤ k+1 := by
    refine (Finset.card_le_card (t := Finset.range (k+1)) ?_).trans_eq (Finset.card_range _)
    exact fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ _ hi))
  have hv : (2:ℝ)^k ≤ L/r :=
    (le_div_iff₀ hr).mpr ((mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp hk))
  have he := Real.log_le_log (by positivity) hv
  rw [Real.log_pow] at he
  have ht := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr he
  rw [add_comm]
  exact (show ((retained L r).card : ℝ) ≤ k+1 by exact_mod_cast hu).trans
    (add_le_add_left ht _)

end CriticalNS.Fourier
