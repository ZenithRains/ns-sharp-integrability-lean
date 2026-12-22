module

public import CriticalNS.Correction.UnitCurlGap
public import CriticalNS.Iteration.InnerInput
public import CriticalNS.Correction.HarmonicLeray
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 速度局域化的内层二阶导数界。中间层 a 保持可选，前两阶之外也给出任意方向版本。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open Set Metric MeasureTheory Hill Bogovskii Chart Radial HarmonicMean
open scoped ContDiff Real

variable {D R a : ℝ} {z : Slice} {x : Torus}

def innerGap (n : ℕ) (a : ℝ) := (13-a)*zeta n / (1/16 + layerRatio n 17)

def innerJetCost (n : ℕ) (a : ℝ) (k : ℕ) :=
  2 * gapCost id (innerGap n a) (layerRatio n 17) 0 k * layerCutCost n 13 17 1

theorem innerRatio_pos (n : ℕ) : 0 < layerRatio n 17 :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (layerRatio_mem n (by norm_num) (by norm_num)).1

theorem innerGap_mem (n : ℕ) (ha : 0 ≤ a) (ha' : a < 13) : innerGap n a ∈ Ioc (0:ℝ) 1 := by
  have hq := innerRatio_pos n
  have h := (layer_width n zero_lt_one ha ha' (by norm_num)).2.trans
    ((layer_strict n zero_lt_one).monotone (a := a) (b := 17) (by linarith))
  change (13-a) * zeta n * 1 ≤ layerRatio n 17 * 1 at h
  rw [mul_one,mul_one] at h
  unfold innerGap
  have hζ := zeta_pos n
  exact ⟨div_pos (mul_pos (by linarith) hζ) (by positivity),
    (div_le_one (by positivity)).mpr (by linarith)⟩

theorem innerJetCost_nonneg (n : ℕ) (ha : 0 ≤ a) (ha' : a < 13) (k : ℕ) :
    0 ≤ innerJetCost n a k := by
  obtain ⟨hδ,h₁⟩ := innerGap_mem n ha ha'
  exact mul_nonneg (mul_nonneg (by norm_num)
    (gapCost_nonneg (innerRatio_pos n).le hδ h₁ _ _ _))
    (layerCutCost_nonneg n (by norm_num) _)

theorem innerGap_eq (n : ℕ) (a : ℝ) (R D : ℝ) :
    innerGap n a * (R/D/16 + layer n R 17/D) = (13-a)*zeta n*R/D := by
  have hq := innerRatio_pos n
  have he : R/D/16 + layer n R 17/D = (1/16 + layerRatio n 17) * (R/D) := by
    unfold layer layerRatio
    ring
  rw [he,innerGap,← mul_assoc,div_mul_cancel₀ _ (by positivity),← mul_div_assoc]

theorem innerCross_gap (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (z : Slice)
    (hx : D * flatDist x 0 ≤ layer n R a) :
    ∀ y, flatDist y x < innerGap n a * (R/D/16 + layer n R 17/D) →
      cutoffCross (layerCut n D R 13 17) z y = 0 := by
  intro y hy
  have hd : 0 < D := by linarith
  rw [innerGap_eq,lt_div_iff₀' hd] at hy
  exact innerCross_inside n hR hD z y
    (le_of_not_gt fun h => hy.not_ge (layer_distance n hd h.le hx))

theorem dirs_innerInput (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (ha : 0 ≤ a) (ha' : a < 13) (hx : D * flatDist x 0 ≤ layer n R a)
    (l : List Vec) (i : Axis) :
    ‖dirs l (innerInput n hR hD z ∘ wrap) (rep x) i‖ ≤
      innerJetCost n a l.length * (l.map norm).prod / (R/D)^(l.length+3) *
        ∫ y, ‖z y‖ ∂dx := by
  have hd : 0 < D := by linarith
  have hr := div_pos hR hd
  have h₀ := (layer_bounds n hR hd (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
  have hb := layer_small n hR hD (by norm_num : (0:ℝ) ≤ 17) (by norm_num)
  have hχ := layerCut_smooth n hR hD (by norm_num : (0:ℝ) ≤ 13)
    (by norm_num : (13:ℝ) < 17) (by norm_num)
  obtain ⟨hδ,h₁⟩ := innerGap_mem n ha ha'
  have he := dirs_congr_ball (u := innerInput n hR hD z) (a := layer n R 13/D)
    (v := unitCurlAdj hr (cutoffCross (layerCut n D R 13 17) z))
    (fun y hy => innerInput_eq n hR hD z y ((le_div_iff₀' hd).mp hy))
    ((lt_div_iff₀' hd).mpr (hx.trans_lt (layer_strict n hR ha'))) l
  rw [he]
  have h := dirs_unitCurlAdj_gap hr h₀ hb (cutoffCross_smooth hχ hz)
    (innerCross_outside n hR hD z) hδ h₁ (innerCross_gap n hR hD z hx) l i
  rw [show (layer n R 17/D) / (R/D) = layerRatio n 17 by
    unfold layer layerRatio
    field_simp] at h
  have hnn := gapCost_nonneg (innerRatio_pos n).le hδ h₁ id 0 l.length
  refine (h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (innerCross_mass n hR hD hz) (by norm_num : (0:ℝ) ≤ 2))
    (div_nonneg (mul_nonneg hnn (norm_product_nonneg _)) (by positivity)))).trans_eq ?_
  rw [innerJetCost,show l.length+3 = l.length+2+1 by omega,pow_succ _ (l.length+2)]
  field_simp

theorem partials_innerInput (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (ha : 0 ≤ a) (ha' : a < 13) (hx : D * flatDist x 0 ≤ layer n R a)
    (js : List Axis) (i : Axis) :
    ‖partialsSlice js (innerInput n hR hD z) x i‖ ≤
      innerJetCost n a js.length / (R/D)^(js.length+3) * ∫ y, ‖z y‖ ∂dx := by
  have h := dirs_innerInput n hR hD hz ha ha' hx (js.map axis) i
  rwa [dirs_axis_wrap (innerInput_smooth n hR hD hz),Function.comp_apply,wrap_rep,
    List.length_map,product_axes,mul_one] at h

theorem physical_dirs_innerInput (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (ha : 0 ≤ a) (ha' : a < 13) (hx : D * flatDist x 0 ≤ layer n R a)
    (l : List Vec) (i : Axis) :
    ‖dirs l (innerInput n hR hD z ∘ wrap) (rep x) i‖ / D^l.length ≤
      innerJetCost n a l.length * (l.map norm).prod / R^(l.length+3) * physicalL1 D z := by
  have hd : 0 < D := by linarith
  refine (div_le_div_of_nonneg_right (dirs_innerInput n hR hD hz ha ha' hx l i)
    (pow_nonneg hd.le _)).trans_eq ?_
  rw [physicalL1,div_pow,pow_add D]
  field_simp

theorem innerInput_laplacian_bound (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (ha : 0 ≤ a) (ha' : a < 13) (hx : D * flatDist x 0 ≤ layer n R a) :
    ‖laplacianSlice (leray (innerInput n hR hD z)) x‖ ≤
      D^2 * (4*√3 * innerJetCost n a 2 / R^5 * physicalL1 D z) := by
  have hd : 0 < D := by linarith
  have h (i j k : Axis) :=
    partials_innerInput n hR hD hz ha ha' hx [i,j] k
  simp only [List.length_cons,List.length_nil,zero_add,partialsSlice_cons,partialsSlice_nil,
    partialSlice_apply,Real.norm_eq_abs] at h
  refine (norm_laplacian_leray (innerInput_smooth n hR hD hz) h).trans_eq ?_
  rw [physicalL1,div_pow]
  norm_num
  field_simp
end CriticalNS.Fourier
