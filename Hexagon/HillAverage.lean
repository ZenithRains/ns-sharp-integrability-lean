module

public import Hexagon.HillMass
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! 统一处理紧支撑输入和无界区域上的速度。核为 Mathlib 的非负归一化光滑截断。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open ContinuousLinearMap
open scoped Convolution

abbrev Kernel := ContDiffBump (0 : Vec)

def bump {ε : ℝ} (hε : 0 < ε) : Kernel :=
  ⟨ε / 2, ε, by positivity, by linarith⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {ξ x : Vec} {K : Kernel}

def average (K : Kernel) (f : Vec → F) : Vec → F :=
  K.normed volume ⋆[lsmul ℝ ℝ, volume] f

theorem average_integrable (K : Kernel) {f : Vec → F} (hf : LocallyIntegrable f) (x : Vec) :
    Integrable (fun y => K.normed volume y • f (x - y)) :=
  K.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) K.continuous_normed hf x

theorem average_smooth (K : Kernel) {f : Vec → F} (hf : LocallyIntegrable f) :
    ContDiff ℝ ∞ (average K f) :=
  K.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) K.contDiff_normed hf

theorem average_eq (K : Kernel) (f : Vec → F) (x : Vec) :
    average K f x = ∫ y, K.normed volume y • f (x - y) := rfl

theorem average_swap (K : Kernel) (f : Vec → F) (x : Vec) :
    average K f x = ∫ y, K.normed volume (x - y) • f y :=
  MeasureTheory.convolution_eq_swap (lsmul ℝ ℝ)

theorem smooth_V (K : Kernel) (ξ : Vec) : ContDiff ℝ ∞ (average K (V ξ)) :=
  average_smooth K (V_continuous ξ).locallyIntegrable

theorem smooth_input (K : Kernel) (ξ : Vec) : ContDiff ℝ ∞ (average K (input ξ)) :=
  average_smooth K (input_integrable ξ).locallyIntegrable

theorem average_core_direction (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1 / 4) (hx : ‖x‖ ≤ 1 / 4) :
    7 / 4 ≤ ⟪average K (V ξ) x, ξ⟫ := by
  let A : Vec →L[ℝ] ℝ := innerSL ℝ ξ
  have hi := average_integrable K (V_continuous ξ).locallyIntegrable x
  rw [real_inner_comm, average_eq]
  change (7 : ℝ) / 4 ≤ A (∫ y, K.normed volume y • V ξ (x - y))
  rw [← A.integral_comp_comm hi]
  calc
    (7 : ℝ) / 4 = ∫ y, K.normed volume y * (7 / 4) := by
      rw [integral_mul_const, K.integral_normed, one_mul]
    _ ≤ _ := by
      refine integral_mono ((K.integrable_normed (μ := volume)).mul_const _)
        (A.integrable_comp hi) (fun y => ?_)
      rw [map_smul, smul_eq_mul]
      by_cases hy : K.normed volume y = 0
      · rw [hy, zero_mul, zero_mul]
      · have h : y ∈ Function.support (K.normed volume) := hy
        rw [K.support_normed_eq, Metric.mem_ball, dist_zero_right] at h
        refine mul_le_mul_of_nonneg_left ?_ (K.nonneg_normed y)
        change (7 : ℝ) / 4 ≤ ⟪ξ, V ξ (x - y)⟫
        rw [real_inner_comm]
        exact core_direction hξ (by linarith [norm_sub_le x y])

/-- 任意额外误差至多 1/4 时，核内速度仍至少 3/2。 -/
theorem core_stable (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1 / 4) (hx : ‖x‖ ≤ 1 / 4)
    {W : Vec} (he : ‖W - average K (V ξ) x‖ ≤ 1 / 4) : 3 / 2 ≤ ‖W‖ := by
  have h := (average_core_direction hξ hK hx).trans
    ((le_abs_self _).trans (z_bound hξ (average K (V ξ) x)))
  rw [norm_sub_rev] at he
  linarith [norm_sub_norm_le (average K (V ξ) x) W]

theorem average_bound {f : Vec → F} (hf : LocallyIntegrable f)
    {M : ℝ} (hb : ∀ y : Vec, ‖y‖ < K.rOut → ‖f (x - y)‖ ≤ M) :
    ‖average K f x‖ ≤ M := by
  have hi := average_integrable K hf x
  rw [average_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ y, K.normed volume y * M := by
      refine integral_mono hi.norm (K.integrable_normed.mul_const _) (fun y => ?_)
      rw [norm_smul, Real.norm_of_nonneg (K.nonneg_normed y)]
      by_cases hy : K.normed volume y = 0
      · rw [hy, zero_mul, zero_mul]
      · have h : y ∈ Function.support (K.normed volume) := hy
        rw [K.support_normed_eq, Metric.mem_ball, dist_zero_right] at h
        exact mul_le_mul_of_nonneg_left (hb y h) (K.nonneg_normed y)
    _ = M := by rw [integral_mul_const, K.integral_normed, one_mul]

theorem average_support {f : Vec → F} {r : ℝ} (K : Kernel)
    (hf : ∀ y, r ≤ ‖y‖ → f y = 0) (hx : r + K.rOut ≤ ‖x‖) :
    average K f x = 0 := by
  rw [average_eq]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  change K.normed volume y • f (x - y) = 0
  by_cases hy : K.normed volume y = 0
  · rw [hy, zero_smul]
  have h : y ∈ Function.support (K.normed volume) := hy
  rw [K.support_normed_eq, Metric.mem_ball, dist_zero_right] at h
  rw [hf _ (by linarith [norm_sub_norm_le x y]), smul_zero]

theorem average_input_support (ξ : Vec) (K : Kernel) (hx : 1 + K.rOut ≤ ‖x‖) :
    average K (input ξ) x = 0 :=
  average_support K (fun _ hy => by simp [input, k, cut_outside hy]) hx

theorem average_decay {f : Vec → F} {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hf : LocallyIntegrable f) (hdec : ∀ x, ‖f x‖ ≤ C / R x ^ n)
    (hK : K.rOut ≤ 1) (x : Vec) :
    ‖average K f x‖ ≤ C * 2 ^ n / R x ^ n := by
  apply average_bound hf
  intro y hy
  have hR : R x ≤ 2 * R (x - y) := by
    rw [R]
    exact max_le (by linarith [R_one (x - y)])
      (by linarith [norm_le_R (x - y), R_one (x - y), norm_sub_norm_le x y])
  refine (hdec _).trans ?_
  rw [div_le_div_iff₀ (pow_pos (R_pos _) _) (pow_pos (R_pos _) _), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (R_pos x).le hR n) hC

theorem average_V_decay (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1) (x : Vec) :
    ‖average K (V ξ) x‖ ≤ 48 / R x ^ 3 := by
  simpa only [show (6 : ℝ) * 2 ^ 3 = 48 by norm_num] using average_decay (by norm_num : (0 : ℝ) ≤ 6)
    (V_continuous ξ).locallyIntegrable (V_decay hξ) hK x


end Hexagon.Hill
