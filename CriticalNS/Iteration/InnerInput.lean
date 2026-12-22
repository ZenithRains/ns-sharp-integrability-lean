module

public import CriticalNS.Correction.LayerDual
public import CriticalNS.Vortex.SliceMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! 第十三至十七层的投影前局域化差。只在线段算子的输入处使用分离条件。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii Radial
open scoped Real

variable {D R r b : ℝ} {u z : Slice}

theorem integral_norm_components (hu : SmoothSlice u) :
    (∑ j, ∫ x, ‖u x j‖ ∂dx) ≤ Real.sqrt 3 * ∫ x, ‖u x‖ ∂dx := by
  have hi (j : Axis) := ((hu j).memLp 1).integrable le_rfl
  rw [← integral_finsetSum _ (fun j _ => (hi j).norm), ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (hu.integrable.norm.const_mul _) (ae_of_all _ fun x => ?_)
  change (∑ j, ‖u x j‖) ≤ Real.sqrt 3 * ‖u x‖
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), EuclideanSpace.norm_sq_eq]
  simpa [Axis] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Axis => (1:ℝ))
    (fun j => ‖u x j‖)

theorem unitCurlAdj_mass (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    (∫ x, ‖unitCurlAdj hr u x‖ ∂dx) ≤
      (1/2) * (r/16+b) * (Real.sqrt 3 * ∫ x, ‖u x‖ ∂dx) := by
  refine (sliceMass_unitCurlAdj hr h₀ hb hu hs []).trans ?_
  have h (j : Axis) := localSegment_mass hr h₀ hb contDiff_id (hu j) (component_outside hs j)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)).trans ?_
  rw [integral_weight_id, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (integral_norm_components hu) (by linarith)

def innerInput (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (z : Slice) : Slice :=
  unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z - z

def innerInputCost (n : ℕ) :=
  1 + (1/2) * (1/16 + layerRatio n 17) * (Real.sqrt 3 * layerCutCost n 13 17 1)

theorem innerInput_eq (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (z : Slice) (x : Torus)
    (hx : D * flatDist x 0 ≤ layer n R 13) :
    innerInput n hR hD z x = unitCurlAdj (div_pos hR (by linarith : 0 < D))
      (cutoffCross (layerCut n D R 13 17) z) x := by
  rw [innerInput, Pi.sub_apply, unitLocal, layerCut_one n hR (by norm_num : (13:ℝ) < 17) hx,
    one_smul, add_sub_cancel_left]

theorem innerCross_inside (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (z : Slice) (x : Torus)
    (hx : D * flatDist x 0 ≤ layer n R 13) :
    cutoffCross (layerCut n D R 13 17) z x = 0 := by
  have hd : 0 < D := by linarith
  have hi : (0:ℝ) ≤ 13 := by norm_num
  have hij : (13:ℝ) < 17 := by norm_num
  have ha := (half_pos hR).trans_le (layer_range n hR hi (by norm_num)).1
  have hg := (cutoff_closed_inside (div_pos ha hd) (layerCut_smooth n hR hD hi hij (by norm_num))
    (fun y hy => layerCut_inside n hR hd hij y hy.le) x ((le_div_iff₀' hd).mpr hx)).2
  rw [cutoffCross, hg]
  ext j
  change crossProduct (z x).ofLp (0 : Vec).ofLp j = _
  simp only [cross_apply_cyclic, PiLp.zero_apply, mul_zero, sub_zero]

theorem innerCross_outside (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (z : Slice) (x : Torus)
    (hx : layer n R 17 / D < flatDist x 0) :
    cutoffCross (layerCut n D R 13 17) z x = 0 :=
  cutoffCross_outside (layerCut_outside n hR (by linarith : 0 < D)
    (by norm_num : (13:ℝ) < 17)) z x hx

theorem innerCross_mass (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z) :
    (∫ x, ‖cutoffCross (layerCut n D R 13 17) z x‖ ∂dx) ≤
      layerCutCost n 13 17 1 / (R/D) * ∫ x, ‖z x‖ ∂dx := by
  have hd : 0 < D := by linarith
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hz.integrable.norm.const_mul _)
    (ae_of_all _ fun x => ?_)
  have h := layerCut_gradient n hR hD (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num) x
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le, inv_mul_le_iff₀ hd] at h
  exact (norm_crossVec_le _ _).trans ((mul_le_mul_of_nonneg_left h
    (norm_nonneg (z x))).trans_eq (by field_simp))

theorem innerInput_smooth (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z) :
    SmoothSlice (innerInput n hR hD z) := by
  have hd : 0 < D := by linarith
  have h₀ := (layer_bounds n hR hd (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
  exact (unitLocal_smooth (div_pos hR hd) h₀ (layer_small n hR hD (by norm_num) (by norm_num))
    (layerCut_smooth n hR hD (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 17) (by norm_num))
    (layerCut_outside n hR hd (by norm_num)) hz).sub hz

theorem innerInputCost_nonneg (n : ℕ) : 0 ≤ innerInputCost n := by
  have h := (layerRatio_mem n (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
  have hu : 0 ≤ layerRatio n 17 := by linarith
  have hc := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17) 1
  unfold innerInputCost
  positivity

theorem innerInput_mass (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z) :
    (∫ x, ‖innerInput n hR hD z x‖ ∂dx) ≤ innerInputCost n * ∫ x, ‖z x‖ ∂dx := by
  have hd : 0 < D := by linarith
  have hr := div_pos hR hd
  have h₀ := (layer_bounds n hR hd (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
  have hb := layer_small n hR hD (by norm_num : (0:ℝ) ≤ 17) (by norm_num)
  let χ := layerCut n D R 13 17
  let u := cutoffCross χ z
  have hu : SmoothSlice u := cutoffCross_smooth
    (layerCut_smooth n hR hD (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 17) (by norm_num)) hz
  have hc := innerCross_outside n hR hD z
  have hi := (unitCurlAdj_smooth hr h₀ hb hu hc).integrable.norm
  have h (x : Torus) : ‖innerInput n hR hD z x‖ ≤ ‖z x‖ + ‖unitCurlAdj hr u x‖ := by
    have he : innerInput n hR hD z x = (χ x - 1) • z x + unitCurlAdj hr u x := by
      rw [innerInput, Pi.sub_apply, unitLocal, sub_smul, one_smul, add_sub_right_comm]
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_smul, Real.norm_eq_abs]
    have hp : χ x ∈ Set.Icc (0:ℝ) 1 := cutoff_mem _ _ _ _
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith [hp.1],by linarith [hp.2]⟩)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hz.integrable.norm.add hi) (ae_of_all _ h)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hz.integrable.norm hi]
  have hA := (unitCurlAdj_mass hr h₀ hb hu hc).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (innerCross_mass n hR hD hz)
      (Real.sqrt_nonneg _)) (by linarith))
  refine (add_le_add_right hA _).trans_eq ?_
  unfold innerInputCost layer layerRatio
  field_simp

end CriticalNS.Fourier
