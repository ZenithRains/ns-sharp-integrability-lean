module

public import CriticalNS.Vortex.BogovskiiParts
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 有序方向导数及归一化密度的尺度。常数取单位尺度的真实导数质量。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Vec → F} {R : ℝ}

def dirs : List Vec → (Vec → F) → Vec → F
  | [] => id
  | v :: l => fun f => dir v (dirs l f)

theorem dirs_nil (g : Vec → F) : dirs [] g = g := rfl

theorem dirs_cons (v : Vec) (l : List Vec) (g : Vec → F) :
    dirs (v::l) g = dir v (dirs l g) := rfl

theorem contDiff_dirs (hg : ContDiff ℝ ∞ g) (l : List Vec) : ContDiff ℝ ∞ (dirs l g) := by
  induction l with
  | nil => exact hg
  | cons v _ ih => exact contDiff_dir v ih

theorem tsupport_dirs (g : Vec → F) (l : List Vec) : tsupport (dirs l g) ⊆ tsupport g := by
  induction l with
  | nil => exact Subset.rfl
  | cons v _ ih => exact (tsupport_dir v _).trans ih

theorem norm_iterated_dirs (hg : ContDiff ℝ ∞ g) (l : List Vec) (n : ℕ) (x : Vec) :
    ‖iteratedFDeriv ℝ n (dirs l g) x‖ ≤
      (l.map norm).prod * ‖iteratedFDeriv ℝ (n+l.length) g x‖ := by
  induction l generalizing n with
  | nil => simp [dirs]
  | cons v l ih =>
    have hd : ContDiff ℝ ∞ (fderiv ℝ (dirs l g)) :=
      (contDiff_dirs hg l).fderiv_right (by simp)
    have h := norm_iteratedFDeriv_clm_apply_const (c := v) (n := n) (x := x)
      hd.contDiffAt (by simp)
    rw [norm_iteratedFDeriv_fderiv] at h
    refine (h.trans (mul_le_mul_of_nonneg_left (ih (n+1)) (norm_nonneg _))).trans_eq ?_
    simp only [List.map_cons,List.prod_cons,List.length_cons,mul_assoc]
    rw [show n+1+l.length = n+(l.length+1) by omega]

theorem norm_dirs (hg : ContDiff ℝ ∞ g) (l : List Vec) (x : Vec) :
    ‖dirs l g x‖ ≤ (l.map norm).prod * ‖iteratedFDeriv ℝ l.length g x‖ := by
  have h := norm_iterated_dirs hg l 0 x
  rw [norm_iteratedFDeriv_zero,Nat.zero_add] at h
  exact h

theorem norm_dirs_unit (hg : ContDiff ℝ ∞ g) {l : List Vec}
    (hl : ∀ v ∈ l, ‖v‖ ≤ 1) (x : Vec) : ‖dirs l g x‖ ≤ ‖iteratedFDeriv ℝ l.length g x‖ := by
  have hm : (l.map norm).prod ≤ 1 := by
    induction l with
    | nil => exact le_rfl
    | cons v l ih =>
      rw [List.map_cons,List.prod_cons]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))).trans
        (hl _ List.mem_cons_self)
  exact (norm_dirs hg l x).trans (mul_le_of_le_one_left (norm_nonneg _) hm)

def densityMass (n : ℕ) : ℝ := mass (iteratedFDeriv ℝ n (density zero_lt_one))

theorem densityMass_nonneg (n : ℕ) : 0 ≤ densityMass n := mass_nonneg _

theorem densityMass_zero : densityMass 0 = 1 := by
  simp only [densityMass,mass,norm_iteratedFDeriv_zero,integral_norm_density]

theorem norm_density_deriv (hR : 0 < R) (n : ℕ) (x : Vec) :
    ‖iteratedFDeriv ℝ n (density hR) x‖ =
      ((R^3)⁻¹ * (R^n)⁻¹) * ‖iteratedFDeriv ℝ n (density zero_lt_one) (R⁻¹ • x)‖ := by
  have hd : ContDiff ℝ n (density zero_lt_one) := (density_smooth _).of_le (by simp)
  have hg : ContDiff ℝ n (fun y => density zero_lt_one (R⁻¹ • y)) :=
    hd.comp (contDiff_id.const_smul _)
  rw [show density hR = (R^3)⁻¹ • (fun y => density zero_lt_one (R⁻¹ • y)) from
    funext (density_rescale hR),iteratedFDeriv_const_smul_apply hg.contDiffAt,
    iteratedFDeriv_comp_const_smul _ hd,norm_smul,norm_smul,inv_pow,
    Real.norm_of_nonneg (by positivity : 0 ≤ (R^3)⁻¹),
    Real.norm_of_nonneg (by positivity : 0 ≤ (R^n)⁻¹),mul_assoc]

theorem mass_density_deriv (hR : 0 < R) (n : ℕ) :
    mass (iteratedFDeriv ℝ n (density hR)) = (R^n)⁻¹ * densityMass n := by
  unfold densityMass mass
  simp_rw [norm_density_deriv hR n]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y => ‖iteratedFDeriv ℝ n (density zero_lt_one) y‖) hR.le]
  simp only [Vec,Axis,finrank_euclideanSpace_fin,smul_eq_mul]
  field_simp

theorem mass_density_dirs (hR : 0 < R) {l : List Vec}
    (hl : ∀ v ∈ l, ‖v‖ ≤ 1) :
    mass (dirs l (density hR)) ≤ (R^l.length)⁻¹ * densityMass l.length := by
  rw [← mass_density_deriv hR]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
  · exact (integrable_supported
      ((density_smooth hR).continuous_iteratedFDeriv (by simp))
      ((tsupport_iteratedFDeriv_subset _).trans (density_tsupport hR).subset)).norm
  · exact Filter.Eventually.of_forall (norm_dirs_unit (density_smooth _) hl)

theorem mass_density_dir (hR : 0 < R) {v : Vec} (hv : ‖v‖ ≤ 1) :
    mass (dir v (density hR)) ≤ R⁻¹ * densityMass 1 := by
  simpa only [dirs_cons,dirs_nil,List.length_cons,List.length_nil,Nat.zero_add,pow_one] using
    mass_density_dirs (l := [v]) hR (by simpa only [List.mem_singleton,forall_eq] using hv)

theorem mass_density_dir_dir (hR : 0 < R) {v u : Vec} (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    mass (dir u (dir v (density hR))) ≤ (R^2)⁻¹ * densityMass 2 := by
  exact mass_density_dirs (l := [u,v]) hR (by simp [hu,hv])

def densityTop (n : ℕ) : ℝ :=
  sSup (Set.range (fun y => ‖iteratedFDeriv ℝ n (density zero_lt_one) y‖))

theorem le_densityTop (n : ℕ) (x : Vec) :
    ‖iteratedFDeriv ℝ n (density zero_lt_one) x‖ ≤ densityTop n := by
  have hs : HasCompactSupport (iteratedFDeriv ℝ n (density zero_lt_one)) :=
    HasCompactSupport.of_support_subset_isCompact (density_compact zero_lt_one).isCompact
      ((subset_tsupport _).trans (tsupport_iteratedFDeriv_subset n))
  have hc : Continuous (iteratedFDeriv ℝ n (density zero_lt_one)) :=
    (density_smooth zero_lt_one).continuous_iteratedFDeriv (by simp)
  have h : IsCompact (Set.range (fun y => ‖iteratedFDeriv ℝ n (density zero_lt_one) y‖)) :=
    (hs.comp_left (g := fun z => ‖z‖) norm_zero).isCompact_range hc.norm
  exact le_csSup h.bddAbove ⟨x,rfl⟩

theorem densityTop_nonneg (n : ℕ) : 0 ≤ densityTop n :=
  (norm_nonneg _).trans (le_densityTop n 0)

theorem norm_density_dirs (hR : 0 < R) {l : List Vec}
    (hl : ∀ v ∈ l, ‖v‖ ≤ 1) (x : Vec) :
    ‖dirs l (density hR) x‖ ≤ ((R^3)⁻¹ * (R^l.length)⁻¹) * densityTop l.length := by
  refine (norm_dirs_unit (density_smooth hR) hl x).trans ?_
  rw [norm_density_deriv]
  exact mul_le_mul_of_nonneg_left (le_densityTop _ _) (by positivity)

end CriticalNS.Bogovskii
