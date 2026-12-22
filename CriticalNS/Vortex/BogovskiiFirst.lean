module

public import CriticalNS.Vortex.BogovskiiDirections
public import CriticalNS.Vortex.BogovskiiLog
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 三维归一化后的方向导数质量。无损界与对数界分别保留。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff

variable {ρ f : Vec → ℝ} {v u : Vec} {R s P : ℝ} {w : ℝ → ℝ}

/-- 两次方向导数所需的固定密度常数。 -/
def profileCost := 1 + densityMass 1 + densityMass 2

def inverseCost := (1 + 17/16) * profileCost

theorem one_le_profileCost : 1 ≤ profileCost := by
  unfold profileCost
  linarith [densityMass_nonneg 1,densityMass_nonneg 2]

theorem profileCost_pos : 0 < profileCost := zero_lt_one.trans_le one_le_profileCost

theorem inverseCost_pos : 0 < inverseCost := mul_pos (by norm_num) profileCost_pos

theorem weight_bounds (hw : Continuous w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1) :
    (∫ t in (0:ℝ)..1, ‖w t‖) ∈ Icc (0:ℝ) 1 := by
  refine ⟨intervalIntegral.integral_nonneg zero_le_one (fun _ _ => norm_nonneg _),?_⟩
  refine (intervalIntegral.integral_mono_on zero_le_one (hw.norm.intervalIntegrable _ _)
    intervalIntegrable_const hw₁).trans_eq ?_
  simp

theorem mass_profile_raw (hR : 0 < R) (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 (R/16)) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hP : mass ρ ≤ P) (hP' : mass (dir v ρ) ≤ R⁻¹ * P) :
    mass (dir v (weighted w ρ f id)) ≤
      (1+17/16)*P * (R * mass (dir v f) + mass f) := by
  have hpos := (mass_nonneg _).trans hP
  have h₁ := mass_nonneg f
  have h₂ := mass_nonneg (dir v f)
  have h₃ := mass_nonneg ρ
  have h₄ := mass_nonneg (dir v ρ)
  have hW := (weight_bounds hw.continuous hw₁).2
  refine (mass_dir_weighted_raw hρ hf hsρ hsf (by positivity) hw v).trans ?_
  calc
    _ ≤ 1 * (R/16+R) * (P * mass (dir v f) + R⁻¹ * P * mass f) := by gcongr
    _ = (17/16)*P * (R * mass (dir v f) + mass f) := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

theorem mass_profile_log (hR : 0 < R) (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 (R/16)) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hP : mass ρ ≤ P) (hP' : mass (dir v ρ) ≤ R⁻¹ * P)
    (hv : ‖v‖ ≤ 1) (hs : 0 < s) (hsR : s ≤ R) :
    mass (dir v (weighted w ρ f id)) ≤
      (1+17/16)*P * ((1+Real.log (R/s)) * mass f + s * mass (dir v f)) := by
  have hpos := (mass_nonneg _).trans hP
  have h₁ := mass_nonneg f
  have h₂ := mass_nonneg (dir v f)
  have h₃ := mass_nonneg ρ
  have h₄ := mass_nonneg (dir v ρ)
  have hW := (weight_bounds hw.continuous hw₁).2
  have hδ := (div_le_one hR).2 hsR
  have hL := Real.log_nonneg ((one_le_div hs).2 hsR)
  have h := mass_dir_weighted_log hρ hf hsρ hsf (by positivity) hw hw₁ (div_pos hs hR) hδ v
  rw [one_div,inv_div] at h
  refine h.trans ?_
  have hc : Real.log (R/s) - 1 + s/R + (∫ t in (0:ℝ)..1, ‖w t‖) ≤ 1 + Real.log (R/s) := by
    linarith
  calc
    _ ≤ (1+Real.log (R/s)) * (P * 1 * mass f) +
        (1+Real.log (R/s)) * ((R/16+R) * (R⁻¹ * P) * mass f) +
        s/R * (P * mass (dir v f) * (R/16+R)) := by
      gcongr
      linarith
    _ = (1+17/16)*P * ((1+Real.log (R/s)) * mass f) + (17/16)*P * (s * mass (dir v f)) := by
      field_simp
      ring
    _ ≤ _ := by
      rw [mul_add ((1+17/16)*P)]
      gcongr
      norm_num

theorem mass_density_le (hR : 0 < R) : mass (density hR) ≤ profileCost :=
  (integral_norm_density hR).trans_le one_le_profileCost

theorem mass_density_dir_le (hR : 0 < R) (hv : ‖v‖ ≤ 1) :
    mass (dir v (density hR)) ≤ R⁻¹ * profileCost := by
  refine (mass_density_dir hR hv).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold profileCost
  linarith [densityMass_nonneg 2]

theorem mass_density_dir_dir_le (hR : 0 < R) (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    mass (dir u (dir v (density hR))) ≤ R⁻¹ * (R⁻¹ * profileCost) := by
  refine (mass_density_dir_dir hR hv hu).trans ?_
  rw [← mul_assoc,← mul_inv,← sq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold profileCost
  linarith [densityMass_nonneg 1]

theorem mass_first_raw (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    mass (dir v (weighted w (density hR) f id)) ≤
      inverseCost * (R * mass (dir v f) + mass f) :=
  mass_profile_raw hR (density_smooth hR) hf (density_tsupport hR).subset hsf
    hw hw₁ (mass_density_le hR) (mass_density_dir_le hR hv)

theorem mass_first_log (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) (hs : 0 < s) (hsR : s ≤ R) :
    mass (dir v (weighted w (density hR) f id)) ≤
      inverseCost * ((1 + Real.log (R/s)) * mass f + s * mass (dir v f)) :=
  mass_profile_log hR (density_smooth hR) hf (density_tsupport hR).subset hsf
    hw hw₁ (mass_density_le hR) (mass_density_dir_le hR hv) hv hs hsR

end CriticalNS.Bogovskii
