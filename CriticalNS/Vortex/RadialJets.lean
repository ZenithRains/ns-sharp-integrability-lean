module

public import CriticalNS.Vortex.LocalPeriod
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 过渡带上的欧氏高阶微分。齐次缩放只在去心域使用，原点另作局部常数处理。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Radial

open MeasureTheory Set Filter Metric
open scoped Real Topology ContDiff


def profile (t : ℝ) := 1 - Real.smoothTransition t

theorem profile_smooth : ContDiff ℝ ∞ profile :=
  contDiff_const.sub Real.smoothTransition.contDiff

theorem profile_mem (t : ℝ) : profile t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one t), sub_le_self _ (Real.smoothTransition.nonneg t)⟩

theorem profile_derivatives :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖iteratedDeriv (k+1) profile t‖ ≤ C := by
  intro k
  have hsmooth := profile_smooth
  have hcont : Continuous (fun t => ‖iteratedDeriv (k + 1) profile t‖) :=
    (hsmooth.continuous_iteratedDeriv (k + 1) (by simp)).norm
  obtain ⟨t₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  refine ⟨‖iteratedDeriv (k + 1) profile t₀‖, norm_nonneg _, fun t => ?_⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have heq : profile =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      simp [profile, Real.smoothTransition.zero_of_nonpos (le_of_lt hs)]
    rw [heq.iteratedDeriv_eq]
    simp [iteratedDeriv_const]
  · exact hmax (left_mem_Icc.mpr zero_le_one)
  · rcases le_or_gt t 1 with ht1 | ht1
    · exact hmax ⟨le_of_lt ht, ht1⟩
    · have heq : profile =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr ht1)] with s hs
        simp [profile, Real.smoothTransition.one_of_one_le (le_of_lt (mem_Ioi.mp hs))]
      rw [heq.iteratedDeriv_eq]
      simp

theorem local_dilation {f : Vec → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x) (k : ℕ) {x : Vec} (hx : x ≠ 0) :
    iteratedFDeriv ℝ k (fun y => f (a • y)) x = a ^ k • iteratedFDeriv ℝ k f (a • x) := by
  let s : Set Vec := {0}ᶜ
  have hs : IsOpen s := isOpen_compl_singleton
  let g : Vec →L[ℝ] Vec := a • ContinuousLinearMap.id ℝ Vec
  have hgs : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  have hgx : g x ∈ s := smul_ne_zero ha.ne' hx
  have h1 : iteratedFDeriv ℝ k (f ∘ g) x = iteratedFDerivWithin ℝ k (f ∘ g) (g ⁻¹' s) x :=
    (iteratedFDerivWithin_of_isOpen k hgs hgx).symm
  have h2 := g.iteratedFDerivWithin_comp_right (n := ∞)
    (fun y hy => (hf y hy).contDiffWithinAt) hs.uniqueDiffOn hgs.uniqueDiffOn hgx
    (i := k) (by simp)
  have h3 : iteratedFDerivWithin ℝ k f s (g x) = iteratedFDeriv ℝ k f (g x) :=
    iteratedFDerivWithin_of_isOpen k hs hgx
  change iteratedFDeriv ℝ k (f ∘ g) x = a ^ k • iteratedFDeriv ℝ k f (g x)
  rw [h1, h2, h3]
  ext m
  simp [g, ContinuousMultilinearMap.map_smul_univ]
theorem radial_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec, x ≠ 0 →
      ‖iteratedFDeriv ℝ (n+1) (fun y : Vec => ‖y‖) x‖ * ‖x‖^n ≤ C := by
  let f : Vec → ℝ := fun y => ‖y‖
  have hf : ∀ x : Vec, x ≠ 0 → ContDiffAt ℝ ∞ f x := fun x hx => contDiffAt_norm ℝ hx
  have hcomp : IsCompact (sphere (0 : Vec) 1) := isCompact_sphere (0 : Vec) 1
  have hcont : ContinuousOn (iteratedFDeriv ℝ (n + 1) f) (sphere (0 : Vec) 1) := by
    intro u hu
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at hu
      norm_num at hu
    exact ((hf u hu0).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right M 0, fun x hx => ?_⟩
  have ha : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : Vec := ‖x‖⁻¹ • x
  have hu_mem : u ∈ sphere (0 : Vec) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp [u, norm_smul, ha.ne']
  have hu0 : u ≠ 0 := smul_ne_zero (inv_ne_zero ha.ne') hx
  have hau : ‖x‖ • u = x := smul_inv_smul₀ ha.ne' x
  have hdil := local_dilation ha hf (n + 1) hu0
  have hfun : (fun y : Vec => f (‖x‖ • y)) = fun y : Vec => ‖x‖ • f y := by
    ext y
    simp [f, norm_smul]
  rw [hfun, hau] at hdil
  have hsmul : iteratedFDeriv ℝ (n + 1) (fun y : Vec => ‖x‖ • f y) u =
      ‖x‖ • iteratedFDeriv ℝ (n + 1) f u :=
    iteratedFDeriv_const_smul_apply (a := ‖x‖) ((hf u hu0).of_le (by simp))
  rw [hsmul] at hdil
  have hnorm : ‖‖x‖ • iteratedFDeriv ℝ (n + 1) f u‖ =
      ‖‖x‖ ^ (n + 1) • iteratedFDeriv ℝ (n + 1) f x‖ := congrArg norm hdil
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos (pow_pos ha (n + 1))] at hnorm
  have h_eq : ‖iteratedFDeriv ℝ (n + 1) f x‖ * ‖x‖ ^ n = ‖iteratedFDeriv ℝ (n + 1) f u‖ := by
    apply mul_left_cancel₀ ha.ne'
    calc ‖x‖ * (‖iteratedFDeriv ℝ (n + 1) f x‖ * ‖x‖ ^ n)
        = (‖x‖ ^ n * ‖x‖) * ‖iteratedFDeriv ℝ (n + 1) f x‖ := by ring
      _ = ‖x‖ ^ (n + 1) * ‖iteratedFDeriv ℝ (n + 1) f x‖ := by rw [← pow_succ]
      _ = ‖x‖ * ‖iteratedFDeriv ℝ (n + 1) f u‖ := hnorm.symm
  calc ‖iteratedFDeriv ℝ (n + 1) f x‖ * ‖x‖ ^ n
      = ‖iteratedFDeriv ℝ (n + 1) f u‖ := h_eq
    _ ≤ M := hM u hu_mem
    _ ≤ max M 0 := le_max_left M 0

theorem affine_norm_jet (n : ℕ) (a b : ℝ) {x : Vec} (hx : x ≠ 0) :
    iteratedFDeriv ℝ (n+1) (fun y : Vec => (‖y‖ - a) / b) x =
      b⁻¹ • iteratedFDeriv ℝ (n+1) (fun y : Vec => ‖y‖) x := by
  have hfn : (fun y : Vec => (‖y‖ - a) / b) = b⁻¹ • fun y : Vec => ‖y‖ - a := by
    ext y
    simp [div_eq_inv_mul]
  have hsub : (fun y : Vec => ‖y‖ - a) = (fun y : Vec => ‖y‖) - fun _ : Vec => a := rfl
  have hnorm : ContDiffAt ℝ ((n + 1 : ℕ)) (fun y : Vec => ‖y‖) x := contDiffAt_norm ℝ hx
  have hconst : ContDiffAt ℝ ((n + 1 : ℕ)) (fun _ : Vec => a) x := contDiffAt_const
  rw [hfn, iteratedFDeriv_const_smul_apply (a := b⁻¹) (hnorm.sub hconst), hsub,
    iteratedFDeriv_sub_apply hnorm hconst,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, sub_zero]


end CriticalNS.Radial
