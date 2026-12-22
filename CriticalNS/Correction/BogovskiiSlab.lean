module

public import CriticalNS.Vortex.BogovskiiHigher
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! 对固定线段参数将输入上的全部空间导数移到密度和位移上，避免输入导数损失。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ f : Vec → ℝ} {A B : ℝ} {w : ℝ → ℝ} {K : Vec → F}

theorem slab_parts_const (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (v w : Vec) (t : ℝ) (x : Vec) :
    (1-t) • slab ρ (dir v f) (fun _ => w) t x =
      t • slab (dir v ρ) f (fun _ => w) t x := by
  let a := fun z : Vec => f (x+(t-1) • z)
  let b := fun z : Vec => ρ (x+t • z) • w
  have ha : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have hb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have ha' : (fun z => fderiv ℝ a z v • b z) =
      fun z => (t-1) • fiber ρ (dir v f) (fun _ => w) t x z := by
    funext z
    change dir v a z • b z = _
    unfold a b
    rw [dir_shift hf]
    simp only [fiber,smul_smul]
    ring_nf
  have hb' : (fun z => a z • fderiv ℝ b z v) =
      fun z => t • fiber (dir v ρ) f (fun _ => w) t x z := by
    funext z
    let g := fun y => ρ (x+t • y)
    have hg : DifferentiableAt ℝ g z :=
      (hρ.differentiable (by simp) _).comp z (by fun_prop)
    change a z • fderiv ℝ (fun y => g y • w) z v = _
    rw [fderiv_smul_const hg]
    change a z • dir v g z • w = _
    unfold a g
    rw [dir_shift hρ]
    simp only [fiber,smul_smul]
    ring_nf
  have hab : (fun z => a z • b z) = fiber ρ f (fun _ => w) t x := by
    funext z
    simp only [a,b,fiber,smul_smul,mul_comm]
  have hK : ContDiff ℝ ∞ (fun _ : Vec => w) := contDiff_const
  have h₁ := integrable_fiber hρ (contDiff_dir v hf) hsρ
    ((tsupport_dir v f).trans hsf) hK t x
  have h₂ := integrable_fiber (contDiff_dir v hρ) hf
    ((tsupport_dir v ρ).trans hsρ) hsf hK t x
  have hp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (f := a) (g := b)
    (v := v) (μ := volume) (by rw [ha']; exact h₁.smul (t-1))
    (by rw [hb']; exact h₂.smul t)
    (by rw [hab]; exact integrable_fiber hρ hf hsρ hsf hK t x)
    (fun z _ => ha.differentiable (by simp) z) (fun z _ => hb.differentiable (by simp) z)
  rw [ha',hb',integral_smul,integral_smul,← neg_smul,neg_sub] at hp
  exact hp.symm

theorem dir_slab_id_scaled (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (v : Vec) (t : ℝ) :
    (1-t) • dir v (slab ρ f id t) =
      slab ρ f (fun _ => v) t + slab (dir v ρ) f id t := by
  funext x
  rw [Pi.smul_apply,Pi.add_apply,dir_slab hρ hf hsρ hsf contDiff_id,smul_add,
    slab_parts hρ hf hsρ hsf]
  module

theorem dir_slab_const_scaled (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (v w : Vec) (t : ℝ) :
    (1-t) • dir v (slab ρ f (fun _ => w) t) =
      slab (dir v ρ) f (fun _ => w) t := by
  funext x
  rw [Pi.smul_apply,dir_slab hρ hf hsρ hsf contDiff_const,smul_add,
    slab_parts_const hρ hf hsρ hsf]
  module

theorem smooth_slab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (t : ℝ) : ContDiff ℝ ∞ (slab ρ f K t) :=
  (contDiff_slab hρ hf hsρ hsf hK).comp (contDiff_id.prodMk contDiff_const)

theorem dirs_slab_id_scaled (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (l : List Vec) (v : Vec) (t : ℝ) :
    (1-t) • dirs (l++[v]) (slab ρ f id t) =
      dirs l (slab ρ f (fun _ => v) t) + dirs l (slab (dir v ρ) f id t) := by
  rw [dirs_append,dirs_cons,dirs_nil,
    ← dirs_smul (contDiff_dir v (smooth_slab hρ hf hsρ hsf contDiff_id t)),
    dir_slab_id_scaled hρ hf hsρ hsf]
  exact dirs_add (smooth_slab hρ hf hsρ hsf contDiff_const t)
    (smooth_slab (contDiff_dir v hρ) hf ((tsupport_dir _ _).trans hsρ) hsf contDiff_id t) l

theorem dirs_slab_const_scaled (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (l : List Vec) (w : Vec) (t : ℝ) :
    ((1-t)^l.length) • dirs l (slab ρ f (fun _ => w) t) =
      slab (dirs l ρ) f (fun _ => w) t := by
  induction l using List.reverseRec generalizing ρ with
  | nil => simp [dirs_nil]
  | append_singleton l v ih =>
    have hc := smooth_slab hρ hf hsρ hsf
      (show ContDiff ℝ ∞ (fun _ : Vec => w) from contDiff_const) t
    rw [List.length_append,List.length_singleton,pow_succ,mul_smul,
      dirs_append,dirs_cons,dirs_nil,← dirs_smul (contDiff_dir v hc),
      dir_slab_const_scaled hρ hf hsρ hsf,dirs_append,dirs_cons,dirs_nil]
    exact ih (contDiff_dir v hρ) ((tsupport_dir _ _).trans hsρ)

variable [CompleteSpace F]

theorem dirs_dir_slab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (l : List Vec) (v : Vec) (t : ℝ) :
    dirs (l++[v]) (slab ρ f K t) =
      dirs l (slab ρ (dir v f) K t) + dirs l (slab (dir v ρ) f K t) := by
  have he : dir v (slab ρ f K t) =
      slab ρ (dir v f) K t + slab (dir v ρ) f K t :=
    funext (dir_slab hρ hf hsρ hsf hK v t)
  rw [dirs_append,dirs_cons,dirs_nil,he]
  exact dirs_add
    (smooth_slab hρ (contDiff_dir v hf) hsρ ((tsupport_dir _ _).trans hsf) hK t)
    (smooth_slab (contDiff_dir v hρ) hf ((tsupport_dir _ _).trans hsρ) hsf hK t) l

theorem continuous_dirs_slab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (l : List Vec) (x : Vec) :
    Continuous (fun t => dirs l (slab ρ f K t) x) := by
  induction l using List.reverseRec generalizing ρ f with
  | nil => exact continuous_slab_time hρ hf hsρ hsf hK x
  | append_singleton l v ih =>
    simp only [dirs_dir_slab hρ hf hsρ hsf hK,Pi.add_apply]
    exact (ih hρ (contDiff_dir v hf) hsρ ((tsupport_dir _ _).trans hsf)).add
      (ih (contDiff_dir v hρ) hf ((tsupport_dir _ _).trans hsρ) hsf)

theorem dirs_weighted_eq (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hK : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ w) (l : List Vec) (x : Vec) :
    dirs l (weighted w ρ f K) x = ∫ t in (0:ℝ)..1, w t • dirs l (slab ρ f K t) x := by
  induction l using List.reverseRec generalizing ρ f with
  | nil => rfl
  | append_singleton l v ih =>
    have hs := (tsupport_dir v f).trans hsf
    have hs' := (tsupport_dir v ρ).trans hsρ
    rw [dirs_append,dirs_cons,dirs_nil,dirs_dir_weighted hρ hf hsρ hsf hK hw,
      Pi.add_apply,ih hρ (contDiff_dir v hf) hsρ hs,ih (contDiff_dir v hρ) hf hs' hsf]
    simp only [dirs_dir_slab hρ hf hsρ hsf hK,Pi.add_apply,smul_add]
    exact (intervalIntegral.integral_add
      ((hw.continuous.smul (continuous_dirs_slab hρ (contDiff_dir v hf) hsρ hs hK l x)).intervalIntegrable _ _)
      ((hw.continuous.smul (continuous_dirs_slab (contDiff_dir v hρ) hf hs' hsf hK l x)).intervalIntegrable _ _)).symm
end CriticalNS.Bogovskii
