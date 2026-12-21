module

public import Hexagon.SegmentCurlJet
public import Hexagon.SegmentHigherLog
public import Hexagon.SliceMass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! 引理 5.1 的线段转置对数界。按坐标轴叉积合并，只在输入处损失 √3。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Segment

open Set Metric MeasureTheory Filter Hexagon.Fourier
open scoped ContDiff Real

variable {A B R s : ℝ} {ρ : Vec → ℝ} {f : Vec → Vec} {d l : List Vec} {v : Vec}


theorem sum_mass_coord_le (hf : Integrable f) :
    (∑ j : Axis, mass (fun y => f y j)) ≤ √3 * mass f := by
  have hi (j : Axis) : Integrable (fun a => ‖f a j‖) :=
    ((EuclideanSpace.proj j : Vec →L[ℝ] ℝ).integrable_comp hf).norm
  simp only [mass]
  rw [← integral_const_mul,← integral_finsetSum _ (fun j _ => hi j)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (hf.norm.const_mul _) (ae_of_all _ fun x => ?_)
  change (∑ j, ‖f x j‖) ≤ √3 * ‖f x‖
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), PiLp.norm_sq_eq_of_L2]
  simpa [Axis] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Axis => (1:ℝ)) (fun j => ‖f x j‖)

theorem mass_dirs_curlAdj_le (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) (l : List Vec) :
    mass (dirs l (curlAdj ρ f)) ≤
      ∑ j : Axis, mass (dirs l (weighted id ρ (fun y => f y j) id)) := by
  have hi (j : Axis) := (integrable_dirs_weighted hρ ((contDiff_piLp 2).mp hf j) hsρ
    ((tsupport_coord _ j).trans hsf) contDiff_id contDiff_id l).norm
  unfold mass
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun j _ => hi j)) (ae_of_all _ fun x => ?_)
  let w := fun j : Axis => dirs l (weighted id ρ (fun y => f y j) id) x
  have he : dirs l (curlAdj ρ f) x = ∑ j, crossVec (Hill.axis j) (w j) := by
    ext i
    rw [dirs_curlAdj_apply hρ hf hsρ hsf, sum_axis_cross_apply]
  change ‖dirs l (curlAdj ρ f) x‖ ≤ ∑ j, ‖w j‖
  rw [he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (norm_crossVec_le _ _).trans_eq (by rw [Hill.axis_norm,one_mul])

theorem mass_scaled_input_log {g : Vec → ℝ} {w : ℝ → ℝ} (hR : 0 < R)
    (hg : ContDiff ℝ ∞ g) (hsf : tsupport g ⊆ closedBall 0 R) (hw : Continuous w)
    (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hd : ∀ v ∈ d, ‖v‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hs : 0 < s) (hsR : s ≤ R) :
    mass (weighted w (scaledDensity hR d) (dir v g) id) ≤
      (1+17/16) * derivativeCost d.length *
        (Real.log (R/s) * mass g + s * mass (dir v g)) := by
  have h := mass_profile_input_log hR (contDiff_dirs (contDiff_scaledDensity hR d) []) hg
    (tsupport_scaledDensity hR d) hsf hw hw₁ (mass_dirs_profile hR hd (l := []) (by simp))
    (mass_dir_dirs_profile hR hd (l := []) (by simp) hv) hv hs hsR
  simpa only [dirs_nil,List.length_nil,Nat.zero_add,pow_zero,inv_one,one_mul] using h

theorem mass_curlAdj_input_log (hR : 0 < R)
    (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hd : ∀ v ∈ d, ‖v‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hs : 0 < s) (hsR : s ≤ R) :
    mass (curlAdj (scaledDensity hR d) (dir v f)) ≤
      (1+17/16) * derivativeCost d.length * √3 *
        (Real.log (R/s) * mass f + s * mass (dir v f)) := by
  let K := (1+17/16) * derivativeCost d.length
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (derivativeCost_nonneg _)
  have hL := Real.log_nonneg ((one_le_div hs).2 hsR)
  have hdv := contDiff_dir v hf
  have hdvs := (tsupport_dir v f).trans hsf
  refine (mass_dirs_curlAdj_le (contDiff_scaledDensity hR d) hdv (tsupport_scaledDensity hR d)
    hdvs []).trans ?_
  simp only [dirs_nil]
  have hh (j : Axis) :
      mass (weighted id (scaledDensity hR d) (fun y => dir v f y j) id) ≤
        K * (Real.log (R/s) * mass (fun y => f y j) + s * mass (fun y => dir v f y j)) := by
    have he : dir v (fun y => f y j) = fun y => dir v f y j := dirs_coord hf [v] j
    rw [← he]
    exact mass_scaled_input_log hR ((contDiff_piLp 2).mp hf j) ((tsupport_coord _ j).trans hsf)
      continuous_id (fun t ht => (Real.norm_of_nonneg ht.1).le.trans ht.2) hd hv hs hsR
  refine (Finset.sum_le_sum (fun j _ => hh j)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have ha := sum_mass_coord_le (integrable_supported hf.continuous hsf)
  have hb := sum_mass_coord_le (integrable_supported hdv.continuous hdvs)
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ha hL)
    (mul_le_mul_of_nonneg_left hb hs.le)) hK).trans_eq ?_
  unfold K
  ring

theorem mass_dir_curlAdj_scaled (hR : 0 < R)
    (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hd : ∀ v ∈ d, ‖v‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    mass (dir v (curlAdj (scaledDensity hR d) f)) ≤
      mass (curlAdj (scaledDensity hR d) (dir v f)) +
      (17/32)*densityMass (1+d.length) * mass f := by
  have hρ := contDiff_scaledDensity hR d
  have hsρ := tsupport_scaledDensity hR d
  have he := dirs_dir_curlAdj hρ hf hsρ hsf v []
  simp only [List.nil_append,dirs_cons,dirs_nil] at he
  have hsρ' := (tsupport_dir v _).trans hsρ
  rw [he]
  refine (mass_add_le (integrable_dirs_curlAdj hρ (contDiff_dir v hf) hsρ
    ((tsupport_dir v _).trans hsf) []) (integrable_dirs_curlAdj (contDiff_dir v hρ) hf
      hsρ' hsf [])).trans (add_le_add le_rfl ?_)
  have hρ' := mass_dirs_scaledDensity (l := [v]) hR hd (by simpa)
  simp only [List.length_singleton,dirs_cons,dirs_nil,pow_one] at hρ'
  refine (mass_curlAdj (contDiff_dir v hρ) hf hsρ' hsf (by positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ' (by positivity :
    0 ≤ (1/2)*(R/16+R))) (mass_nonneg f)).trans_eq (by field_simp; ring)

theorem mass_scaled_both_log {g : Vec → ℝ} {w : ℝ → ℝ} (hR : 0 < R)
    (hg : ContDiff ℝ ∞ g) (hsg : tsupport g ⊆ closedBall 0 R) (hw : ContDiff ℝ ∞ w)
    (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hd : ∀ v ∈ d, ‖v‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hs : 0 < s) (hsR : s ≤ R) :
    mass (weighted w (scaledDensity hR d) (dir v g) id) +
      mass (dir v (weighted w (scaledDensity hR d) g id)) ≤
      (1+17/16) * derivativeCost d.length *
        ((1 + 2*Real.log (R/s)) * mass g + 2*s * mass (dir v g)) :=
  (add_le_add (mass_scaled_input_log hR hg hsg hw.continuous hw₁ hd hv hs hsR)
    (mass_dir_scaledDensity_log hR hg hsg hw hw₁ hd hv hs hsR)).trans_eq (by ring)

theorem mass_curlAdj_both_log (hR : 0 < R)
    (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hd : ∀ v ∈ d, ‖v‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hs : 0 < s) (hsR : s ≤ R) :
    mass (curlAdj (scaledDensity hR d) (dir v f)) +
      mass (dir v (curlAdj (scaledDensity hR d) f)) ≤
      2 * (1+17/16) * derivativeCost d.length * √3 *
        (Real.log (R/s) * mass f + s * mass (dir v f)) +
      (17/32)*densityMass (1+d.length) * mass f := by
  have ha := mass_curlAdj_input_log hR hf hsf hd hv hs hsR
  have hb := mass_dir_curlAdj_scaled hR hf hsf hd hv
  exact (add_le_add ha (hb.trans (add_le_add_left ha _))).trans_eq (by ring)

end Hexagon.Segment
