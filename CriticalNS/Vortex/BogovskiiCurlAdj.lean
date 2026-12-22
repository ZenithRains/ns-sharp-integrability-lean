module

public import CriticalNS.Vortex.BogovskiiSecond
public import CriticalNS.Foundation.VectorPotential
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! 旋度原像的转置。位移为 z=u−y，因此 (y−u)×f(y) = f(y)×z。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff

variable {ρ : Vec → ℝ} {f : Vec → Vec} {A B : ℝ}

def curlAdj (ρ : Vec → ℝ) (f : Vec → Vec) (x : Vec) : Vec :=
  WithLp.toLp 2 fun i =>
    weighted id ρ (fun y => f y (i+1)) id x (i+2) -
    weighted id ρ (fun y => f y (i+2)) id x (i+1)

theorem curlAdj_apply (ρ : Vec → ℝ) (f : Vec → Vec) (x : Vec) (i : Axis) :
    curlAdj ρ f x i =
      weighted id ρ (fun y => f y (i+1)) id x (i+2) -
      weighted id ρ (fun y => f y (i+2)) id x (i+1) := rfl

theorem tsupport_coord (g : Vec → Vec) (i : Axis) :
    tsupport (fun x => g x i) ⊆ tsupport g :=
  tsupport_comp_subset (g := fun z : Vec => z i) rfl _

theorem tsupport_curlAdj (hρ : HasCompactSupport ρ) (hf : HasCompactSupport f) :
    tsupport (curlAdj ρ f) ⊆ segJoin (tsupport ρ) (tsupport f) := by
  refine closure_minimal ?_ (isCompact_segJoin hρ hf).isClosed
  intro x hx
  by_contra h
  have hz (j : Axis) : weighted id ρ (fun y => f y j) id x = 0 := by
    by_contra hn
    obtain ⟨p,⟨⟨h₁,h₂⟩,ht⟩,he⟩ := support_weighted id ρ (fun y => f y j) id hn
    exact h ⟨p,⟨⟨h₁,tsupport_coord f j h₂⟩,ht⟩,he⟩
  apply hx
  ext i
  simp only [curlAdj_apply,hz,PiLp.zero_apply,sub_zero]

theorem contDiff_curlAdj (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) :
    ContDiff ℝ ∞ (curlAdj ρ f) := by
  have hc (j : Axis) := contDiff_weighted hρ ((contDiff_piLp 2).mp hf j) hsρ
    ((tsupport_coord _ j).trans hsf) contDiff_id contDiff_id
  exact (contDiff_piLp 2).mpr fun i =>
    ((contDiff_piLp 2).mp (hc (i+1)) (i+2)).sub ((contDiff_piLp 2).mp (hc (i+2)) (i+1))

theorem dirs_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g h : Vec → F} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (l : List Vec) :
    dirs l (g-h) = dirs l g - dirs l h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [dirs_cons,ih,dirs_cons,dirs_cons]
    funext x
    unfold dir
    rw [fderiv_sub ((contDiff_dirs hg l).differentiable (by simp) x)
      ((contDiff_dirs hh l).differentiable (by simp) x)]
    rfl

theorem dirs_coord (hf : ContDiff ℝ ∞ f) (l : List Vec) (i : Axis) :
    dirs l (fun x => f x i) = fun x => dirs l f x i := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [dirs_cons,ih,dirs_cons]
    funext x
    let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
    have h := ((contDiff_dirs hf l).differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun T : Vec →L[ℝ] ℝ => T a) ((L.hasFDerivAt.comp x h).fderiv)

theorem dirs_curlAdj_apply (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (l : List Vec) (x : Vec) (i : Axis) :
    dirs l (curlAdj ρ f) x i =
      dirs l (weighted id ρ (fun y => f y (i+1)) id) x (i+2) -
      dirs l (weighted id ρ (fun y => f y (i+2)) id) x (i+1) := by
  have hc (j : Axis) := contDiff_weighted hρ ((contDiff_piLp 2).mp hf j) hsρ
    ((tsupport_coord _ j).trans hsf) contDiff_id contDiff_id
  rw [← congrFun (dirs_coord (contDiff_curlAdj hρ hf hsρ hsf) l i) x]
  change dirs l ((fun y => weighted id ρ (fun z => f z (i+1)) id y (i+2)) -
    (fun y => weighted id ρ (fun z => f z (i+2)) id y (i+1))) x = _
  rw [dirs_sub ((contDiff_piLp 2).mp (hc (i+1)) (i+2)) ((contDiff_piLp 2).mp (hc (i+2)) (i+1)),
    dirs_coord (hc (i+1)),dirs_coord (hc (i+2))]
  rfl

theorem norm_dirs_curlAdj_apply (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (l : List Vec) (x : Vec) (i : Axis) :
    ‖dirs l (curlAdj ρ f) x i‖ ≤
      ‖dirs l (weighted id ρ (fun y => f y (i+1)) id) x‖ +
      ‖dirs l (weighted id ρ (fun y => f y (i+2)) id) x‖ := by
  rw [dirs_curlAdj_apply hρ hf hsρ hsf]
  exact (norm_sub_le _ _).trans (add_le_add (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _))

theorem mass_dirs_curlAdj_apply (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (l : List Vec) (i : Axis) :
    mass (dirs l (fun x => curlAdj ρ f x i)) ≤
      mass (dirs l (weighted id ρ (fun y => f y (i+1)) id)) +
      mass (dirs l (weighted id ρ (fun y => f y (i+2)) id)) := by
  have hi (j : Axis) := integrable_dirs_weighted hρ ((contDiff_piLp 2).mp hf j) hsρ
    ((tsupport_coord _ j).trans hsf) contDiff_id contDiff_id l
  rw [dirs_coord (contDiff_curlAdj hρ hf hsρ hsf)]
  unfold mass
  rw [← integral_add (hi _).norm (hi _).norm]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ((hi _).norm.add (hi _).norm)
    (Filter.Eventually.of_forall fun x => norm_dirs_curlAdj_apply hρ hf hsρ hsf l x i)

end CriticalNS.Bogovskii
