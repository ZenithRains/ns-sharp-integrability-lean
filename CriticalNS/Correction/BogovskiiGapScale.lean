module

public import CriticalNS.Correction.BogovskiiMoments
public import CriticalNS.Vortex.BogovskiiCurlAdj
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 分离时的精确尺度和方向因子，允许将密度换成归一化的任意阶方向导数。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff Real

variable {δ R B : ℝ} {w : ℝ → ℝ} {f : Vec → ℝ} {x : Vec}

def gapCost (w : ℝ → ℝ) (δ q : ℝ) (j k : ℕ) :=
  gapMoment w δ k * ((1/16+q)*densityTop (k+j) + k * densityTop (k-1+j))

theorem gapCost_nonneg {q : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (h₁ : δ ≤ 1) (w : ℝ → ℝ) (j k : ℕ) :
    0 ≤ gapCost w δ q j k :=
  mul_nonneg (gapMoment_nonneg hδ h₁ _ _) (add_nonneg
    (mul_nonneg (by positivity) (densityTop_nonneg _))
    (mul_nonneg (by positivity) (densityTop_nonneg _)))

theorem gapCost_le {q : ℝ} (hq : 0 ≤ q) (hw : Continuous w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (j k : ℕ) :
    gapCost w δ q j k ≤ (((δ^(k+2))⁻¹ - 1) / (k + 2 : ℝ)) *
      ((1/16+q)*densityTop (k+j) + k * densityTop (k-1+j)) :=
  mul_le_mul_of_nonneg_right (gapMoment_le hw hw₁ hδ h₁ k) (add_nonneg
    (mul_nonneg (by positivity) (densityTop_nonneg _))
    (mul_nonneg (by positivity) (densityTop_nonneg _)))

theorem norm_product_nonneg (l : List Vec) : 0 ≤ (l.map norm).prod := by
  refine List.prod_nonneg fun a ha => ?_
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
  exact norm_nonneg _

theorem norm_dirs_scaledDensity_raw (hR : 0 < R) (d l : List Vec) (y : Vec) :
    ‖dirs l (scaledDensity hR d) y‖ ≤
      (l.map norm).prod * ((d.map norm).prod * densityTop (l.length+d.length) / R^(l.length+3)) := by
  rw [dirs_scaledDensity,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R^d.length)]
  have hp := norm_product_nonneg (l++d)
  have he := norm_dirs (density_smooth hR) (l++d) y
  rw [norm_density_deriv hR] at he
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_densityTop _ _) (by positivity)) hp))
    (by positivity : 0 ≤ R^d.length)).trans_eq ?_
  rw [List.map_append,List.prod_append,List.length_append,pow_add,pow_add]
  field_simp

theorem scaled_gap_identity (hR : 0 < R) (k : ℕ) (p q : ℝ) :
    (R / 16 + B) * (p / R^(k+3)) + k * (q / R^(k-1+3)) =
      ((1/16+B/R)*p + k*q) / R^(k+2) := by
  cases k with
  | zero =>
    norm_num
    field_simp
  | succ k =>
    rw [Nat.succ_sub_one,show k.succ + 3 = k+3+1 by omega,
      show k.succ+2 = k+3 by omega,pow_succ]
    field_simp

theorem norm_dirs_weighted_scaled_gap (hR : 0 < R) (hB : 0 ≤ B) (hf : ContDiff ℝ ∞ f)
    (hsf : tsupport f ⊆ closedBall 0 B) (hw : ContDiff ℝ ∞ w)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hsep : ∀ y ∈ tsupport f, δ*(R/16+B) ≤ ‖y-x‖)
    (d l : List Vec) :
    ‖dirs l (weighted w (scaledDensity hR d) f id) x‖ ≤
      gapCost w δ (B/R) d.length l.length * (d.map norm).prod * (l.map norm).prod /
        R^(l.length+2) * mass f := by
  have hM := norm_dirs_scaledDensity_raw hR d l
  have hN (m : List Vec) (hm : m.length+1 = l.length) (y : Vec) :
      ‖dirs m (scaledDensity hR d) y‖ ≤
        (m.map norm).prod * ((d.map norm).prod * densityTop (l.length-1+d.length) /
          R^(l.length-1+3)) := by
    rw [show l.length-1 = m.length by omega]
    exact norm_dirs_scaledDensity_raw hR d m y
  refine (norm_dirs_weighted_gap (contDiff_scaledDensity hR d) hf (tsupport_scaledDensity hR d)
    hsf (by positivity) l hM hN hw hδ h₁ hsep).trans_eq ?_
  rw [scaled_gap_identity hR,gapCost]
  ring

theorem norm_dirs_weighted_density_gap (hR : 0 < R) (hB : 0 ≤ B) (hf : ContDiff ℝ ∞ f)
    (hsf : tsupport f ⊆ closedBall 0 B) (hw : ContDiff ℝ ∞ w)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hsep : ∀ y ∈ tsupport f, δ*(R/16+B) ≤ ‖y-x‖)
    (l : List Vec) :
    ‖dirs l (weighted w (density hR) f id) x‖ ≤
      gapCost w δ (B/R) 0 l.length * (l.map norm).prod / R^(l.length+2) * mass f := by
  simpa only [scaledDensity_nil,List.length_nil,List.map_nil,List.prod_nil,mul_one] using
    norm_dirs_weighted_scaled_gap hR hB hf hsf hw hδ h₁ hsep [] l

theorem norm_dirs_curlAdj_gap_pair {g : Vec → Vec}
    (hR : 0 < R) (hB : 0 ≤ B) (hg : ContDiff ℝ ∞ g)
    (hsg : tsupport g ⊆ closedBall 0 B)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hsep : ∀ y ∈ tsupport g, δ*(R/16+B) ≤ ‖y-x‖)
    (l : List Vec) (i : Axis) :
    ‖dirs l (curlAdj (density hR) g) x i‖ ≤
      gapCost id δ (B/R) 0 l.length * (l.map norm).prod / R^(l.length+2) *
        (mass (fun y => g y (i+1)) + mass (fun y => g y (i+2))) := by
  have he (j : Axis) := norm_dirs_weighted_density_gap hR hB ((contDiff_piLp 2).mp hg j)
    ((tsupport_coord _ j).trans hsg) contDiff_id hδ h₁
    (fun y hy => hsep y (tsupport_coord _ _ hy)) l
  rw [mul_add]
  exact (norm_dirs_curlAdj_apply (density_smooth hR) hg (density_tsupport hR).subset hsg l x i).trans
    (add_le_add (he (i+1)) (he (i+2)))

theorem norm_dirs_curlAdj_gap {g : Vec → Vec}
    (hR : 0 < R) (hB : 0 ≤ B) (hg : ContDiff ℝ ∞ g)
    (hsg : tsupport g ⊆ closedBall 0 B)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hsep : ∀ y ∈ tsupport g, δ*(R/16+B) ≤ ‖y-x‖)
    (l : List Vec) (i : Axis) :
    ‖dirs l (curlAdj (density hR) g) x i‖ ≤
      gapCost id δ (B/R) 0 l.length * (l.map norm).prod / R^(l.length+2) * (2 * mass g) := by
  have hi : Integrable g := hg.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      ((subset_tsupport _).trans hsg))
  have hc (j : Axis) : mass (fun y => g y j) ≤ mass g :=
    integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi.norm
      (ae_of_all _ fun y => PiLp.norm_apply_le (g y) j)
  refine (norm_dirs_curlAdj_gap_pair hR hB hg hsg hδ h₁ hsep l i).trans ?_
  rw [two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hc _) (hc _)) (div_nonneg
    (mul_nonneg (gapCost_nonneg (div_nonneg hB hR.le) hδ h₁ _ _ _) (norm_product_nonneg _))
    (by positivity))
end CriticalNS.Bogovskii
