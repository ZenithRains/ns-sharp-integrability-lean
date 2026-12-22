module

public import CriticalNS.Vortex.CompactLift
public import CriticalNS.Vortex.BogovskiiDivergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
单位环面的局域线段算子。密度半径为 r/16，原函数半径为 b。
只需 r/16 ≤ b < 1/2 即可保持支撑并得到散度恒等式。
质量常数保留两半径之和，时间权重 1 与 t 分别对应散度逆与旋度原像的转置。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii Set Metric
open scoped Real ContDiff

variable {b r : ℝ} {f : Torus → ℝ} {w : ℝ → ℝ}

def localSegment (hr : 0 < r) (w : ℝ → ℝ) (f : Torus → ℝ) : Slice :=
  period (weighted w (density hr) (compactLift f) id)

def segmentInverse (hr : 0 < r) (f : Torus → ℝ) : Slice := localSegment hr (fun _ => 1) f

theorem localSegment_neg (hr : 0 < r) (w : ℝ → ℝ) (f : Torus → ℝ) :
    localSegment hr w (-f) = -localSegment hr w f := by
  funext x
  simp only [localSegment, period, periodSum, compactLift_neg, weighted, slab, fiber,
    Pi.neg_apply, mul_neg, neg_smul, integral_neg, smul_neg, intervalIntegral.integral_neg, tsum_neg]

theorem segmentInverse_neg (hr : 0 < r) (f : Torus → ℝ) :
    segmentInverse hr (-f) = -segmentInverse hr f := localSegment_neg hr _ _

theorem segmentLift_support (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (w : ℝ → ℝ) :
    tsupport (weighted w (density hr) (compactLift f) id) ⊆ closedBall 0 b :=
  (tsupport_weighted w (density_compact hr) (compactLift_compact hs) id).trans
    (segJoin_subset_convex (convex_closedBall _ _)
      ((density_tsupport hr).subset.trans (closedBall_subset_closedBall h₀)) (compactLift_support hs))

theorem segmentLift_smooth (hr : 0 < r) (hb : b < 1/2) (hw : ContDiff ℝ ∞ w)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    ContDiff ℝ ∞ (weighted w (density hr) (compactLift f) id) :=
  contDiff_weighted (density_smooth hr) (compactLift_smooth hb hf hs)
    (density_tsupport hr).subset (compactLift_support hs) contDiff_id hw

theorem localSegment_outside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (w : ℝ → ℝ)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (x : Torus) (hx : b < flatDist x 0) :
    localSegment hr w f x = 0 :=
  period_zero_of_dist_gt hb (segmentLift_support hr h₀ hs w) hx

theorem localSegment_smooth (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hw : ContDiff ℝ ∞ w)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    SmoothSlice (localSegment hr w f) :=
  smooth_period_slice hb (segmentLift_support hr h₀ hs w) (segmentLift_smooth hr hb hw hf hs)

theorem segmentInverse_smooth (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    SmoothSlice (segmentInverse hr f) :=
  localSegment_smooth hr h₀ hb contDiff_const hf hs

theorem segmentInverse_outside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (x : Torus) (hx : b < flatDist x 0) :
    segmentInverse hr f x = 0 := localSegment_outside hr h₀ hb _ hs x hx

theorem segmentInverse_div_mean (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) (x : Torus) :
    divergenceX (segmentInverse hr f) x = f x - density hr (rep x) * ∫ y, f y ∂dx := by
  rw [segmentInverse, localSegment, divergence_period_slice hb (segmentLift_support hr h₀ hs _)
    (segmentLift_smooth hr hb contDiff_const hf hs),
    div_weighted_one (density_smooth hr) (compactLift_smooth hb hf hs)
      (density_tsupport hr).subset (compactLift_support hs), density_unit, one_mul,
    compactLift_rep hb hs, compactLift_integral hb hf hs]

theorem segmentInverse_div (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0)
    (hz : (∫ x, f x ∂dx) = 0) : divergenceX (segmentInverse hr f) = f := by
  funext x
  rw [segmentInverse_div_mean hr h₀ hb hf hs, hz, mul_zero, sub_zero]

theorem localSegment_deriv_mass (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hw : ContDiff ℝ ∞ w)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) (js : List Axis) :
    (∫ x, ‖partialsSlice js (localSegment hr w f) x‖ ∂dx) =
      ∫ x, ‖coordDerivs js (weighted w (density hr) (compactLift f) id) x‖ :=
  partialsSlice_period_mass hb (segmentLift_support hr h₀ hs w) (segmentLift_smooth hr hb hw hf hs) js

theorem localSegment_mass (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hw : ContDiff ℝ ∞ w)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    (∫ x, ‖localSegment hr w f x‖ ∂dx) ≤
      (∫ t in (0:ℝ)..1, ‖w t‖) * (r/16 + b) * ∫ x, ‖f x‖ ∂dx := by
  have h := integral_norm_weighted_id (density_smooth hr) (compactLift_smooth hb hf hs)
    (density_tsupport hr).subset (compactLift_support hs) (by linarith) hw.continuous
  rw [integral_norm_density, compactLift_mass hb hf hs] at h
  exact (localSegment_deriv_mass hr h₀ hb hw hf hs []).le.trans (h.trans_eq (by ring))

theorem segmentInverse_mass (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) :
    (∫ x, ‖segmentInverse hr f x‖ ∂dx) ≤ (r/16 + b) * ∫ x, ‖f x‖ ∂dx := by
  simpa only [integral_weight_one, one_mul, segmentInverse] using
    localSegment_mass hr h₀ hb (w := fun _ => 1) contDiff_const hf hs

end CriticalNS.Fourier
