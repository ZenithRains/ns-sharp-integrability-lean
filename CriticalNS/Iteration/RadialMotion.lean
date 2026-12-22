module

public import CriticalNS.Vortex.RadialCutoff
public import CriticalNS.Vortex.BogovskiiHigher
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 欧氏剖面按半径伸缩。对数半径的导数与每个有序偏导交换时，
出现精确的阶数因子。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Radial

open MeasureTheory Set Filter Metric
open scoped Real Topology ContDiff


open Bogovskii ContinuousLinearMap
variable {f : Vec → ℝ} {r d t : ℝ} {R : ℝ → ℝ}

def resize (f : Vec → ℝ) (r : ℝ) (x : Vec) := f (r⁻¹ • x)

def motion (f : Vec → ℝ) (x : Vec) := -(fderiv ℝ f x x)

theorem smooth_resize (hf : ContDiff ℝ ∞ f) (r : ℝ) : ContDiff ℝ ∞ (resize f r) :=
  hf.comp (contDiff_id.const_smul r⁻¹)

theorem smooth_motion (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (motion f) :=
  ((hf.fderiv_right (by simp)).clm_apply contDiff_id).neg

theorem tsupport_motion (f : Vec → ℝ) : tsupport (motion f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx => by_contra fun h => hx ?_) (isClosed_tsupport _)
  simp [motion,fderiv_of_notMem_tsupport ℝ h]

theorem dir_motion (hf : ContDiff ℝ ∞ f) (v : Vec) :
    dir v (motion f) = motion (dir v f) - dir v f := by
  funext x
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (show ContDiff ℝ ∞ (fderiv ℝ f) from hf.fderiv_right (by simp)).differentiable (by simp) x
  have hsym := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hv : DifferentiableAt ℝ (fun _ : Vec => v) x := differentiableAt_const _
  have hi : DifferentiableAt ℝ (fun y : Vec => y) x := differentiableAt_id
  simp only [Pi.sub_apply]
  unfold motion dir
  rw [fderiv_fun_neg, fderiv_clm_apply hD hi, fderiv_clm_apply hD hv]
  simp only [add_apply, comp_apply, flip_apply, fderiv_const_apply, zero_apply, map_zero,
    zero_add, neg_apply, fderiv_fun_id, id_apply, hsym.eq v x]
  ring

theorem dirs_motion (hf : ContDiff ℝ ∞ f) (l : List Vec) :
    dirs l (motion f) = motion (dirs l f) - (l.length:ℝ) • dirs l f := by
  induction l with
  | nil => simp [dirs_nil]
  | cons v l ih =>
    have h := contDiff_dirs hf l
    rw [dirs_cons,ih,dirs_cons,List.length_cons, Nat.cast_add,Nat.cast_one]
    have hs : dir v (motion (dirs l f) - (l.length:ℝ) • dirs l f) =
        dir v (motion (dirs l f)) - (l.length:ℝ) • dir v (dirs l f) := by
      funext x
      have h₁ := ((smooth_motion h).differentiable (by simp) x).hasFDerivAt
      have h₂ := (h.differentiable (by simp) x).hasFDerivAt.const_smul (l.length:ℝ)
      unfold dir
      rw [(h₁.sub h₂).fderiv]
      rfl
    rw [hs,dir_motion h,add_smul,one_smul]
    ext
    simp only [Pi.sub_apply,Pi.add_apply]
    ring

theorem dirs_resize (hf : ContDiff ℝ ∞ f) (l : List Vec) (r : ℝ) :
    dirs l (resize f r) = r⁻¹ ^ l.length • resize (dirs l f) r := by
  induction l with
  | nil => simp [dirs_nil]
  | cons v l ih =>
    have h := contDiff_dirs hf l
    rw [dirs_cons,ih,dirs_cons,List.length_cons,pow_succ,mul_smul]
    have h₁ : dir v (resize (dirs l f) r) = r⁻¹ • resize (dir v (dirs l f)) r := by
      funext x
      simpa [resize] using! dir_shift h v 0 x r⁻¹
    rw [← h₁]
    exact dirs_smul (smooth_resize h r) _ [v]


theorem resize_hasDerivAt (hf : ContDiff ℝ ∞ f) (hR : 0 < R t)
    (ht : HasDerivAt R d t) (x : Vec) :
    HasDerivAt (fun s => resize f (R s) x) (d / R t * resize (motion f) (R t) x) t := by
  have h := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    ((ht.inv hR.ne').smul_const x)
  refine h.congr_deriv ?_
  simp only [resize,motion,map_smul,smul_eq_mul,Pi.inv_apply]
  field_simp

theorem inverse_pow_rate (hR : 0 < R t) (ht : HasDerivAt R d t) (k : ℕ) :
    HasDerivAt (fun s => (R s)⁻¹^k) (-(k:ℝ)*(d/R t)*(R t)⁻¹^k) t := by
  induction k with
  | zero => simpa using hasDerivAt_const t (1:ℝ)
  | succ k ih =>
    simp only [pow_succ, Nat.cast_succ]
    refine (ih.mul (ht.inv hR.ne')).congr_deriv ?_
    simp only [Pi.inv_apply]
    field_simp
    ring

theorem dirs_resize_hasDerivAt (hf : ContDiff ℝ ∞ f) (hR : 0 < R t)
    (ht : HasDerivAt R d t) (l : List Vec) (x : Vec) :
    HasDerivAt (fun s => dirs l (resize f (R s)) x)
      (d / R t * dirs l (resize (motion f) (R t)) x) t := by
  simp only [dirs_resize hf, dirs_resize (smooth_motion hf), Pi.smul_apply,smul_eq_mul]
  refine ((inverse_pow_rate hR ht l.length).mul
    (resize_hasDerivAt (contDiff_dirs hf l) hR ht x)).congr_deriv ?_
  simp only [dirs_motion hf,resize,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring


theorem motion_eq_resize (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    motion (resize f r) = resize (motion f) r := by
  funext x
  have h := dir_shift hf x 0 x r⁻¹
  simp only [zero_add,dir] at h
  unfold motion resize
  simpa only [map_smul,smul_eq_mul] using congrArg Neg.neg h

theorem norm_motion_dirs (hf : ContDiff ℝ ∞ f) {l : List Vec}
    (hl : ∀ v ∈ l, ‖v‖ ≤ 1) (x : Vec) :
    ‖dirs l (motion f) x‖ ≤
      ‖x‖ * ‖iteratedFDeriv ℝ (l.length+1) f x‖ + l.length * ‖iteratedFDeriv ℝ l.length f x‖ := by
  have hm : (l.map norm).prod ≤ 1 := by
    induction l with
    | nil => simp
    | cons v l ih =>
      simp only [List.map_cons,List.prod_cons]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (ih (fun w hw => hl _ (List.mem_cons_of_mem v hw)))).trans (hl _ (by simp))
  rw [dirs_motion hf,Pi.sub_apply]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [motion,norm_neg]
    have h := norm_dirs hf (x::l) x
    simp only [List.map_cons,List.prod_cons,List.length_cons] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hm)
      (norm_nonneg _))
  · rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (norm_dirs_unit hf hl x) (Nat.cast_nonneg _)

theorem motion_shell_bound {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {l : List Vec} (hl : ∀ v ∈ l, ‖v‖ ≤ 1) (x : Vec) :
    ‖dirs l (motion (shell a b)) x‖ ≤
      (a+b) * (cost (l.length+1) / b^(l.length+1)) + l.length * (cost l.length / b^l.length) := by
  have ha := hb.trans_le hba
  have hc := cost_nonneg (l.length+1)
  have hc' := cost_nonneg l.length
  by_cases hx : ‖x‖ ≤ a+b
  · exact (norm_motion_dirs (shell_smooth ha hb) hl x).trans
      (add_le_add (mul_le_mul hx (shell_bound hb hba x _) (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left (shell_bound hb hba x _) (Nat.cast_nonneg _)))
  have hs := (tsupport_dirs (motion (shell a b)) l).trans
    ((tsupport_motion _).trans (shell_support hb))
  have ht : x ∉ tsupport (dirs l (motion (shell a b))) := fun h => hx (by simpa using hs h)
  rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]
  positivity


end CriticalNS.Radial
