module

public import CriticalNS.Correction.HarmonicPatch
public import CriticalNS.Correction.HarmonicLeray
public import CriticalNS.Vortex.GreenTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 把中心副本误差提到欧氏空间。扩大后的立方体内没有其他输入副本，故误差是散度为零的梯度加常量。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Chart Bogovskii CriticalNS.Fourier HarmonicMean
open scoped Real

variable {a : ℝ} {K : Kernel} {ξ x : Vec}

def inside (x : Vec) := ∀ i : Axis, |x i| < 3/4

theorem inside_nhds (hx : inside x) : ∀ᶠ z in 𝓝 x, inside z := by
  apply eventually_all.mpr
  intro i
  exact ((EuclideanSpace.proj i).continuous.abs.continuousAt).eventually (gt_mem_nhds (hx i))

theorem inside_cube_add (hx : x ∈ cube) {y : Vec} (hy : ‖y‖ ≤ 1/8) : inside (x+y) := by
  intro i
  have hi := PiLp.norm_apply_le y i
  rw [Real.norm_eq_abs] at hi
  rw [PiLp.add_apply]
  exact (abs_add_le _ _).trans_lt (by linarith [cube_coord hx i])

theorem inside_of_small (hx : ‖x‖ ≤ 1/2) : inside x := by
  intro i
  have hi := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at hi
  linarith

theorem near_wrap (hx : inside x) {s : ℝ} (hs : s ≤ 1/4)
    (h : flatDist (wrap x) 0 < s) : ‖x‖ < s := by
  rw [← rep_norm] at h
  obtain ⟨k,hk⟩ := (wrap_eq_iff (rep (wrap x)) x).mp (wrap_rep _)
  by_cases he : k = 0
  · simpa [hk,he] using h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have hi' : (1:ℝ) ≤ |(k i:ℝ)| := by exact_mod_cast Int.one_le_abs (show k i ≠ 0 from hi)
  have hw := (PiLp.norm_apply_le (rep (wrap x)) i).trans_lt (h.trans_le hs)
  rw [hk,PiLp.add_apply,lattice_apply,Real.norm_eq_abs] at hw
  have hh := abs_sub (x i + (k i:ℝ)) (x i)
  rw [add_sub_cancel_left] at hh
  linarith [hx i]

theorem periodInput_inside (ha : 0 < a) (hk : a*(1+K.rOut) ≤ 1/4) (ξ : Vec)
    (hx : inside x) : periodInput a K ξ (wrap x) = average K (input ξ) (a⁻¹ • x) := by
  by_cases h : flatDist (wrap x) 0 < a*(1+K.rOut)
  · exact periodInput_on_cube ha (by linarith) ξ (cube_of_norm_lt
      ((near_wrap hx hk h).trans (by linarith)))
  rw [periodInput_zero ha K ξ (le_of_not_gt h), average_input_support ξ K]
  have h' := Rotations.flatDist_wrap_le x 0
  rw [wrap_zero,dist_zero_right] at h'
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, le_inv_mul_iff₀ ha]
  exact (le_of_not_gt h).trans h'

def defect (a : ℝ) (K : Kernel) (ξ : Vec) (i : Axis) : Vec → ℝ :=
  ((fun z => periodVelocity a K ξ z i) ∘ wrap) - scaled a (average K (component ξ i))

theorem defect_smooth (ha : 0 < a) (hk : a*K.rOut < 1/2) (ξ : Vec) (i : Axis) :
    ContDiff ℝ ∞ (defect a K ξ i) :=
  (smooth_wrap (smooth_periodVelocity ha hk ξ i)).sub
    (scaled_smooth a (average_smooth K (component_continuous ξ i).locallyIntegrable))

theorem dirs_wrap {f : Torus → ℝ} (hf : SmoothScalar f) (js : List Axis) :
    dirs (js.map axis) (f ∘ wrap) = partials js f ∘ wrap := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    rw [List.map_cons,dirs_cons,ih,partials_cons]
    exact funext (dir_wrap (hf.partials js) i)

theorem defect_dirs (ha : 0 < a) (hk : a*K.rOut < 1/2) (ξ : Vec) (i : Axis)
    (js : List Axis) (x : Vec) :
    dirs (js.map axis) (defect a K ξ i) x =
      partials js (fun z => periodVelocity a K ξ z i) (wrap x) -
      dirs (js.map axis) (scaled a (average K (component ξ i))) x := by
  have hp := smooth_periodVelocity ha hk ξ i
  rw [defect,dirs_sub (smooth_wrap hp) (scaled_smooth a
    (average_smooth K (component_continuous ξ i).locallyIntegrable)),dirs_wrap hp]
  rfl

theorem defect_div (ha : 0 < a) (hk : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) (x : Vec) :
    ∑ j, dir (axis j) (defect a K ξ j) x = 0 := by
  have he (j : Axis) : dir (axis j) (defect a K ξ j) x =
      partialX j (fun z => periodVelocity a K ξ z j) (wrap x) -
      a⁻¹ * fderiv ℝ (average K (V ξ)) (a⁻¹ • x) (axis j) j := by
    refine (defect_dirs ha hk ξ j [j] x).trans (congrArg (partialX j (fun z => periodVelocity a K ξ z j) (wrap x) - ·) ?_)
    change fderiv ℝ (scaled a (average K (component ξ j))) x (axis j) = _
    rw [scaled_deriv ((average_smooth K (component_continuous ξ j).locallyIntegrable).differentiable
      (by simp)), smul_eq_mul, funext (component_average K ξ j)]
    exact congrArg (a⁻¹ * ·) (congrFun (dirs_coord (smooth_V K ξ) [axis j] j) (a⁻¹ • x))
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,average_V_div hξ,mul_zero,sub_zero]
  exact congrFun (periodVelocity_div ha hk ξ) (wrap x)


theorem average_potential_dir (ξ : Vec) (K : Kernel) (i : Axis) (x : Vec) :
    fderiv ℝ (average K (pot ξ)) x (axis i) =
    average K (input ξ) x i - average K (component ξ i) x := by
  have hi : Continuous (fun z => input ξ z i) :=
    (EuclideanSpace.proj i).continuous.comp (input_continuous ξ)
  rw [average_weak_partial K (pot_continuous ξ).locallyIntegrable
    (fun _ => pot_weak_gradient ξ i),congrFun (average_coord K
      (input_continuous ξ).locallyIntegrable i) x,average_eq, average_eq, average_eq,
    ← integral_sub (average_integrable K hi.locallyIntegrable x)
      (average_integrable K (component_continuous ξ i).locallyIntegrable x)]
  simp only [component,smul_sub]

def pressureGap (a : ℝ) (K : Kernel) (ξ : Vec) : Vec → ℝ :=
  (fun y => a • scaled a (average K (pot ξ)) y) -
  (solvePoisson (divergenceX (periodInput a K ξ)) ∘ wrap)

theorem pressureGap_smooth (ha : 0 < a) (hk : a*K.rOut < 1/2) (ξ : Vec) :
    ContDiff ℝ ∞ (pressureGap a K ξ) :=
  ((scaled_smooth a (average_smooth K (pot_continuous ξ).locallyIntegrable)).const_smul a).sub
    (smooth_wrap (smooth_solvePoisson (smooth_divergenceX (smooth_periodInput ha hk ξ))))

theorem defect_gradient (ha : 0 < a) (hk : a*(1+K.rOut) ≤ 1/4) (ξ : Vec)
    (hx : inside x) (i : Axis) : defect a K ξ i x = dir (axis i) (pressureGap a K ξ) x -
      (∫ y, periodInput a K ξ y ∂dx) i := by
  have hk' : a*K.rOut < 1/2 := by linarith
  have hp := smooth_solvePoisson (smooth_divergenceX (smooth_periodInput ha hk' ξ))
  have hq := average_smooth K (pot_continuous ξ).locallyIntegrable
  have hs := scaled_smooth a hq
  have hd := congrFun (dirs_sub (hs.const_smul a) (smooth_wrap hp) [axis i]) x
  simp only [dirs_cons,dirs_nil,Pi.sub_apply] at hd
  rw [pressureGap,hd,dir_wrap hp,dir,show (fun y => a • scaled a (average K (pot ξ)) y) =
    a • scaled a (average K (pot ξ)) from rfl,((hs.differentiable (by simp) x).hasFDerivAt.const_smul
    a).fderiv,smul_apply,scaled_deriv (hq.differentiable (by simp)),smul_smul,
    mul_inv_cancel₀ ha.ne',one_smul,average_potential_dir]
  change (periodInput a K ξ (wrap x) i - (∫ y, periodInput a K ξ y ∂dx) i -
    partialX i (solvePoisson (divergenceX (periodInput a K ξ))) (wrap x)) -
    average K (component ξ i) (a⁻¹ • x) = _
  rw [periodInput_inside ha hk ξ hx]
  ring

theorem defect_harmonic (ha : 0 < a) (hk : a*(1+K.rOut) ≤ 1/4) (hξ : ‖ξ‖ = 1)
    (hx : inside x) (i : Axis) : euclideanLaplace (defect a K ξ i) x = 0 := by
  have hk' : a*K.rOut < 1/2 := by linarith
  apply harmonic_of_symm_div (defect_smooth ha hk' ξ) _ (defect_div ha hk' hξ)
  apply dir_symm_of_gradient (c := fun j => (∫ y, periodInput a K ξ y ∂dx) j)
    (pressureGap_smooth ha hk' ξ)
  intro j
  filter_upwards [inside_nhds hx] with z hz
  exact defect_gradient ha hk ξ hz j


end CriticalNS.Hill
