module

public import CriticalNS.Vortex.BogovskiiHigher
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 将一个输入偏导留给位移分部积分，其余方向偏导按各自真实阶数计量。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory ContinuousLinearMap
open scoped ContDiff

variable {f ρ : Vec → ℝ} {R s P : ℝ} {u v : Vec} {w : ℝ → ℝ} {d l : List Vec}

theorem dir_comm (hf : ContDiff ℝ ∞ f) (v u : Vec) :
    dir v (dir u f) = dir u (dir v f) := by
  funext x
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (show ContDiff ℝ ∞ (fderiv ℝ f) from hf.fderiv_right (by simp)).differentiable (by simp) x
  have hsym := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hu : DifferentiableAt ℝ (fun _ : Vec => u) x := differentiableAt_const _
  have hv : DifferentiableAt ℝ (fun _ : Vec => v) x := differentiableAt_const _
  unfold dir
  rw [fderiv_clm_apply hD hu,fderiv_clm_apply hD hv]
  simp only [add_apply,comp_apply,flip_apply,fderiv_const_apply,zero_apply,map_zero,
    zero_add,hsym.eq v u]

theorem dirs_dir_comm (hf : ContDiff ℝ ∞ f) (v : Vec) (l : List Vec) :
    dirs l (dir v f) = dir v (dirs l f) := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [dirs_cons,dirs_cons,ih,dir_comm (contDiff_dirs hf l) u v]

theorem mass_profile_input_log (hR : 0 < R) (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 (R/16)) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : Continuous w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hP : mass ρ ≤ P) (hP' : mass (dir v ρ) ≤ R⁻¹ * P)
    (hv : ‖v‖ ≤ 1) (hs : 0 < s) (hsR : s ≤ R) :
    mass (weighted w ρ (dir v f) id) ≤
      (1+17/16)*P * (Real.log (R/s) * mass f + s * mass (dir v f)) := by
  have hpos := (mass_nonneg _).trans hP
  have h₁ := mass_nonneg f
  have h₂ := mass_nonneg (dir v f)
  have h₃ := mass_nonneg ρ
  have h₄ := mass_nonneg (dir v ρ)
  have hδ := (div_le_one hR).2 hsR
  have hL := Real.log_nonneg ((one_le_div hs).2 hsR)
  have h := mass_weighted_dir_input hρ hf hsρ hsf (by positivity) hw hw₁ (div_pos hs hR) hδ v
  rw [one_div,inv_div] at h
  refine h.trans ?_
  have hc : Real.log (R/s) - 1 + s/R ≤ Real.log (R/s) := by linarith
  calc
    _ ≤ Real.log (R/s) * (P * 1 * mass f) +
        Real.log (R/s) * ((R/16+R) * (R⁻¹ * P) * mass f) +
        s/R * (P * mass (dir v f) * (R/16+R)) := by gcongr
    _ = (1+17/16)*P * (Real.log (R/s) * mass f) + (17/16)*P * (s * mass (dir v f)) := by
      field_simp
      ring
    _ ≤ _ := by
      rw [mul_add ((1+17/16)*P)]
      gcongr
      norm_num

def derivativeCost (n : ℕ) : ℝ := densityMass n + densityMass (n+1)

theorem derivativeCost_nonneg (n : ℕ) : 0 ≤ derivativeCost n :=
  add_nonneg (densityMass_nonneg _) (densityMass_nonneg _)

theorem mass_dirs_profile (hR : 0 < R) (hd : ∀ v ∈ d, ‖v‖ ≤ 1)
    (hl : ∀ v ∈ l, ‖v‖ ≤ 1) :
    mass (dirs l (scaledDensity hR d)) ≤ (R^l.length)⁻¹ * derivativeCost (l.length+d.length) :=
  (mass_dirs_scaledDensity hR hd hl).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (densityMass_nonneg _)) (by positivity))

theorem mass_dir_dirs_profile (hR : 0 < R) (hd : ∀ v ∈ d, ‖v‖ ≤ 1)
    (hl : ∀ v ∈ l, ‖v‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    mass (dir v (dirs l (scaledDensity hR d))) ≤
      R⁻¹ * ((R^l.length)⁻¹ * derivativeCost (l.length+d.length)) := by
  have h := mass_dirs_scaledDensity (l := v::l) hR hd (by simp [hv]; exact hl)
  rw [dirs_cons,List.length_cons,pow_succ,mul_inv,mul_comm _ R⁻¹,
    show l.length+1+d.length=l.length+d.length+1 by omega,mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (densityMass_nonneg _)) (by positivity))
      (by positivity))

/-- 所需的方向可限于 E，例如三个坐标轴。 -/
theorem mass_higher_input_log_on {E : Set Vec} (hE : ∀ v ∈ E, ‖v‖ ≤ 1)
    (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hd : ∀ v ∈ d, ‖v‖ ≤ 1) (hl : ∀ v ∈ l, v ∈ E)
    (hv : v ∈ E) (hs : 0 < s) (hsR : s ≤ R)
    (N : ℕ → ℝ)
    (hN : ∀ b : List Vec, b.length ≤ l.length+1 → (∀ v ∈ b, v ∈ E) → mass (dirs b f) ≤ N b.length) :
    mass (dirs l (weighted w (scaledDensity hR d) (dir v f) id)) ≤
      leibnizSum l.length (fun a b =>
        (1+17/16) * ((R^a)⁻¹ * derivativeCost (a+d.length)) *
          (Real.log (R/s) * N b + s * N (b+1))) := by
  refine dirs_weighted_le_on E mass mass_add_le (contDiff_scaledDensity hR d) (contDiff_dir v hf)
    (tsupport_scaledDensity hR d) ((tsupport_dir v f).trans hsf) contDiff_id hw _ hl ?_
  intro a b hab ha hb
  have ha₁ : ∀ v ∈ a, ‖v‖ ≤ 1 := fun v h => hE v (ha v h)
  rw [dirs_dir_comm hf]
  refine (mass_profile_input_log hR (contDiff_dirs (contDiff_scaledDensity hR d) a)
    (contDiff_dirs hf b) ((tsupport_dirs _ a).trans (tsupport_scaledDensity hR d))
    ((tsupport_dirs _ b).trans hsf) hw.continuous hw₁ (mass_dirs_profile hR hd ha₁)
    (mass_dir_dirs_profile hR hd ha₁ (hE v hv)) (hE v hv) hs hsR).trans ?_
  have h₀ := derivativeCost_nonneg (a.length+d.length)
  have h₁ := hN b (by omega) hb
  have h₂ := hN (v::b) (by rw [List.length_cons]; omega) (by simp [hv]; exact hb)
  rw [dirs_cons,List.length_cons] at h₂
  have hL := Real.log_nonneg ((one_le_div hs).2 hsR)
  gcongr

theorem mass_higher_input_log (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hd : ∀ v ∈ d, ‖v‖ ≤ 1) (hl : ∀ v ∈ l, ‖v‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) (hs : 0 < s) (hsR : s ≤ R)
    (N : ℕ → ℝ)
    (hN : ∀ b : List Vec, b.length ≤ l.length+1 → (∀ v ∈ b, ‖v‖ ≤ 1) → mass (dirs b f) ≤ N b.length) :
    mass (dirs l (weighted w (scaledDensity hR d) (dir v f) id)) ≤
      leibnizSum l.length (fun a b =>
        (1+17/16) * ((R^a)⁻¹ * derivativeCost (a+d.length)) *
          (Real.log (R/s) * N b + s * N (b+1))) :=
  mass_higher_input_log_on (E := {v | ‖v‖ ≤ 1}) (fun _ h => h) hR hf hsf hw hw₁ hd hl hv hs hsR N hN

theorem mass_dir_scaledDensity_log (hR : 0 < R) (hf : ContDiff ℝ ∞ f)
    (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hd : ∀ v ∈ d, ‖v‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hs : 0 < s) (hsR : s ≤ R) :
    mass (dir v (weighted w (scaledDensity hR d) f id)) ≤
      (1+17/16) * derivativeCost d.length *
        ((1 + Real.log (R/s)) * mass f + s * mass (dir v f)) := by
  have h := mass_profile_log hR (contDiff_dirs (contDiff_scaledDensity hR d) []) hf
    (tsupport_scaledDensity hR d) hsf hw hw₁ (mass_dirs_profile hR hd (l := []) (by simp))
    (mass_dir_dirs_profile hR hd (l := []) (by simp) hv) hv hs hsR
  simpa only [dirs_nil,List.length_nil,Nat.zero_add,pow_zero,inv_one,one_mul] using h

end CriticalNS.Bogovskii
