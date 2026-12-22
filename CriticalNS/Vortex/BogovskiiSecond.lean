module

public import CriticalNS.Vortex.BogovskiiFirst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 对称张量的两次求逆分别使用无损界和对数界。
首个方向导数落到密度后，导数质量仍只损失一阶 R⁻¹。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii

open Set Metric MeasureTheory
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ρ f : Vec → ℝ} {K : Vec → F} {A B R s : ℝ} {w : ℝ → ℝ} {v u : Vec}

theorem dirs_add {g h : Vec → F} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (l : List Vec) :
    dirs l (g+h) = dirs l g + dirs l h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [dirs_cons,ih,dirs_cons,dirs_cons]
    funext x
    unfold dir
    rw [fderiv_add ((contDiff_dirs hg l).differentiable (by simp) x)
      ((contDiff_dirs hh l).differentiable (by simp) x)]
    rfl

theorem integrable_dirs_weighted (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) (l : List Vec) :
    Integrable (dirs l (weighted w ρ f K)) := by
  have hρc : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsρ)
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsf)
  refine (contDiff_dirs (contDiff_weighted hρ hf hsρ hsf hK hw) l).continuous.integrable_of_hasCompactSupport ?_
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_segJoin hρc hfc)
    (((subset_tsupport _).trans (tsupport_dirs _ l)).trans (tsupport_weighted w hρc hfc K))

theorem dirs_dir_weighted [CompleteSpace F] (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) (v : Vec) (l : List Vec) :
    dirs l (dir v (weighted w ρ f K)) =
      dirs l (weighted w ρ (dir v f) K) + dirs l (weighted w (dir v ρ) f K) := by
  have he : dir v (weighted w ρ f K) =
      weighted w ρ (dir v f) K + weighted w (dir v ρ) f K :=
    funext (dir_weighted hρ hf hsρ hsf hK hw v)
  rw [he]
  exact dirs_add (contDiff_weighted hρ (contDiff_dir v hf) hsρ
    ((tsupport_dir v f).trans hsf) hK hw)
    (contDiff_weighted (contDiff_dir v hρ) hf ((tsupport_dir v ρ).trans hsρ) hsf hK hw) l

theorem mass_dirs_dir_weighted (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hw : ContDiff ℝ ∞ w) (v : Vec) (l : List Vec) :
    mass (dirs l (dir v (weighted w ρ f id))) ≤
      mass (dirs l (weighted w ρ (dir v f) id)) + mass (dirs l (weighted w (dir v ρ) f id)) := by
  rw [dirs_dir_weighted hρ hf hsρ hsf contDiff_id hw]
  exact mass_add_le (integrable_dirs_weighted hρ (contDiff_dir v hf) hsρ
    ((tsupport_dir v f).trans hsf) contDiff_id hw l)
    (integrable_dirs_weighted (contDiff_dir v hρ) hf ((tsupport_dir v ρ).trans hsρ)
      hsf contDiff_id hw l)

theorem mass_second_raw (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    mass (dir u (dir v (weighted w (density hR) f id))) ≤
      inverseCost * (R * mass (dir u (dir v f)) + mass (dir v f) +
        mass (dir u f) + R⁻¹ * mass f) := by
  have h := mass_dirs_dir_weighted (density_smooth hR) hf (density_tsupport hR).subset
    hsf hw v [u]
  have h₁ := mass_first_raw hR (contDiff_dir v hf) ((tsupport_dir v f).trans hsf) hw hw₁ hu
  have h₂ := mass_profile_raw hR (contDiff_dir v (density_smooth hR)) hf
    ((tsupport_dir v _).trans (density_tsupport hR).subset) hsf hw hw₁
    (mass_density_dir_le hR hv) (mass_density_dir_dir_le hR hv hu)
  refine (h.trans (add_le_add h₁ h₂)).trans_eq ?_
  unfold inverseCost
  field_simp
  ring

theorem mass_second_log (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hs : 0 < s) (hsR : s ≤ R) :
    mass (dir u (dir v (weighted w (density hR) f id))) ≤
      inverseCost * ((1+Real.log (R/s)) * (mass (dir v f) + R⁻¹ * mass f)
        + s * (mass (dir u (dir v f)) + R⁻¹ * mass (dir u f))) := by
  have h := mass_dirs_dir_weighted (density_smooth hR) hf (density_tsupport hR).subset
    hsf hw v [u]
  have h₁ := mass_first_log hR (contDiff_dir v hf) ((tsupport_dir v f).trans hsf) hw hw₁ hu hs hsR
  have h₂ := mass_profile_log hR (contDiff_dir v (density_smooth hR)) hf
    ((tsupport_dir v _).trans (density_tsupport hR).subset) hsf hw hw₁
    (mass_density_dir_le hR hv) (mass_density_dir_dir_le hR hv hu) hu hs hsR
  refine (h.trans (add_le_add h₁ h₂)).trans_eq ?_
  unfold inverseCost
  ring

end CriticalNS.Bogovskii
