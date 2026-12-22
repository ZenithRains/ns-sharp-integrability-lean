module

public import CriticalNS.Vortex.BogovskiiLeibniz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 归一化导数密度的任意阶端点估计，保留每阶密度常数与方向数。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff Real

variable {R : ℝ} {f : Vec → ℝ} {w : ℝ → ℝ} {d l : List Vec}

def scaledDensity (hR : 0 < R) (d : List Vec) : Vec → ℝ :=
  R ^ d.length • dirs d (density hR)

theorem scaledDensity_nil (hR : 0 < R) : scaledDensity hR [] = density hR := by
  simp only [scaledDensity,List.length_nil,pow_zero,one_smul,dirs_nil]

theorem contDiff_scaledDensity (hR : 0 < R) (d : List Vec) : ContDiff ℝ ∞ (scaledDensity hR d) :=
  (contDiff_dirs (density_smooth hR) d).const_smul (R^d.length)

theorem tsupport_scaledDensity (hR : 0 < R) (d : List Vec) :
    tsupport (scaledDensity hR d) ⊆ closedBall 0 (R/16) :=
  (tsupport_comp_subset (g := fun t : ℝ => R ^ d.length • t) (smul_zero _) _).trans
    ((tsupport_dirs _ _).trans (density_tsupport hR).subset)

theorem dirs_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Vec → F}
    (hg : ContDiff ℝ ∞ g) (a : ℝ) (l : List Vec) : dirs l (a • g) = a • dirs l g := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [dirs_cons,ih,dirs_cons]
    funext x
    unfold dir
    rw [(((contDiff_dirs hg l).differentiable (by simp) x).hasFDerivAt.const_smul a).fderiv]
    rfl

theorem dirs_scaledDensity (hR : 0 < R) (d l : List Vec) :
    dirs l (scaledDensity hR d) = R ^ d.length • dirs (l++d) (density hR) := by
  rw [scaledDensity,dirs_smul (contDiff_dirs (density_smooth _) _),dirs_append]

theorem mass_dirs_scaledDensity (hR : 0 < R) (hd : ∀ v ∈ d, ‖v‖ ≤ 1)
    (hl : ∀ v ∈ l, ‖v‖ ≤ 1) :
    mass (dirs l (scaledDensity hR d)) ≤
      (R^l.length)⁻¹ * densityMass (l.length+d.length) := by
  have h := mass_density_dirs (l := l++d) hR (by rw [List.forall_mem_append]; exact ⟨hl,hd⟩)
  rw [dirs_scaledDensity,mass_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R^d.length)]
  rw [List.length_append,pow_add] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ R^d.length)).trans_eq (by field_simp)

theorem norm_dirs_scaledDensity (hR : 0 < R) (hd : ∀ v ∈ d, ‖v‖ ≤ 1)
    (hl : ∀ v ∈ l, ‖v‖ ≤ 1) (x : Vec) :
    ‖dirs l (scaledDensity hR d) x‖ ≤
      ((R^3)⁻¹ * (R^l.length)⁻¹) * densityTop (l.length+d.length) := by
  have h := norm_density_dirs (l := l++d) hR (by rw [List.forall_mem_append]; exact ⟨hl,hd⟩) x
  rw [dirs_scaledDensity,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R^d.length)]
  rw [List.length_append,pow_add] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ R^d.length)).trans_eq (by field_simp)

/-- 所需的方向可限于 E，例如三个坐标轴。 -/
theorem mass_higher_on {E : Set Vec} (hE : ∀ v ∈ E, ‖v‖ ≤ 1)
    (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hd : ∀ v ∈ d, ‖v‖ ≤ 1) (hl : ∀ v ∈ l, v ∈ E)
    (N : ℕ → ℝ)
    (hN : ∀ b : List Vec, b.length ≤ l.length → (∀ v ∈ b, v ∈ E) → mass (dirs b f) ≤ N b.length) :
    mass (dirs l (weighted w (scaledDensity hR d) f id)) ≤
      leibnizSum l.length (fun a b =>
        (∫ t in (0:ℝ)..1, ‖w t‖) * (17/16) * R *
        ((R^a)⁻¹ * densityMass (a+d.length) * N b)) := by
  refine dirs_weighted_le_on E mass mass_add_le (contDiff_scaledDensity hR d) hf
    (tsupport_scaledDensity hR d) hsf contDiff_id hw _ hl ?_
  intro a b hab ha hb
  have ha₁ : ∀ v ∈ a, ‖v‖ ≤ 1 := fun v h => hE v (ha v h)
  have hA := mass_dirs_scaledDensity hR hd ha₁
  have hB := hN b (by omega) hb
  have hC := integral_norm_weighted_id (contDiff_dirs (contDiff_scaledDensity hR d) a)
    (contDiff_dirs hf b) ((tsupport_dirs _ a).trans (tsupport_scaledDensity hR d))
    ((tsupport_dirs _ b).trans hsf) (by positivity) hw.continuous
  have hw₀ := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    (f := fun t => ‖w t‖) (fun _ _ => norm_nonneg _)
  have hA₀ := (mass_nonneg _).trans hA
  refine hC.trans ?_
  change _ * (mass _ * mass _ * _) ≤ _
  calc
    _ ≤ (∫ t in (0:ℝ)..1, ‖w t‖) *
        (((R^a.length)⁻¹ * densityMass (a.length+d.length)) * N b.length * (R/16+R)) := by
      have hB₀ := mass_nonneg (dirs b f)
      gcongr
    _ = _ := by ring

theorem mass_higher (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hd : ∀ v ∈ d, ‖v‖ ≤ 1) (hl : ∀ v ∈ l, ‖v‖ ≤ 1)
    (N : ℕ → ℝ)
    (hN : ∀ b : List Vec, b.length ≤ l.length → (∀ v ∈ b, ‖v‖ ≤ 1) → mass (dirs b f) ≤ N b.length) :
    mass (dirs l (weighted w (scaledDensity hR d) f id)) ≤
      leibnizSum l.length (fun a b =>
        (∫ t in (0:ℝ)..1, ‖w t‖) * (17/16) * R *
        ((R^a)⁻¹ * densityMass (a+d.length) * N b)) :=
  mass_higher_on (E := {v | ‖v‖ ≤ 1}) (fun _ h => h) hR hf hsf hw hd hl N hN

theorem norm_higher (hR : 0 < R) (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ closedBall 0 R)
    (hw : ContDiff ℝ ∞ w) (hd : ∀ v ∈ d, ‖v‖ ≤ 1) (hl : ∀ v ∈ l, ‖v‖ ≤ 1)
    (N : ℕ → ℝ)
    (hN : ∀ b : List Vec, b.length ≤ l.length → (∀ v ∈ b, ‖v‖ ≤ 1) →
      ∀ x, ‖dirs b f x‖ ≤ N b.length) (x : Vec) :
    ‖dirs l (weighted w (scaledDensity hR d) f id) x‖ ≤
      leibnizSum l.length (fun a b =>
        (∫ t in (0:ℝ)..1, ‖w t‖) * (π*(17/16)^4) * R *
        ((R^a)⁻¹ * densityTop (a+d.length) * N b)) := by
  refine dirs_weighted_le (fun g => ‖g x‖) (fun _ _ => norm_add_le _ _)
    (contDiff_scaledDensity hR d) hf (tsupport_scaledDensity hR d) hsf contDiff_id hw _ hl ?_
  intro a b hab ha hb
  refine (norm_weighted_id ((tsupport_dirs _ a).trans (tsupport_scaledDensity hR d))
    ((tsupport_dirs _ b).trans hsf) (by positivity) (norm_dirs_scaledDensity hR hd ha)
    (hN b (by omega) hb) hw.continuous x).trans_eq ?_
  field_simp
  ring

end CriticalNS.Bogovskii
