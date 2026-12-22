module

public import CriticalNS.Transport.HillSmooth
public import CriticalNS.Vortex.BogovskiiParts
public import CriticalNS.Vortex.ResidualCutoff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 取固定平滑球核 K，构造紧支撑势 Q，使 ∇Q(y) = −y K(y)。
半径平方作积分下端点，避免在原点对半径求导。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.HarmonicMean
open Set Metric MeasureTheory Hill Bogovskii
open scoped RealInnerProductSpace ContDiff Topology

def weight := unitKernel.normed (volume : Measure Vec)

theorem weight_smooth : ContDiff ℝ ∞ weight := unitKernel.contDiff_normed

theorem weight_integral : (∫ y, weight y) = 1 := unitKernel.integral_normed

theorem weight_nonneg (y : Vec) : 0 ≤ weight y := unitKernel.nonneg_normed y

theorem weight_support : Function.support weight = ball 0 1 := unitKernel.support_normed_eq

theorem weight_compact : HasCompactSupport weight := unitKernel.hasCompactSupport_normed

theorem weight_radial {x y : Vec} (h : ‖x‖ = ‖y‖) : weight x = weight y := by
  unfold weight Kernel.normed
  congr 1
  simp only [unitKernel,bump,radialShape,ContDiffBumpBase.ofInnerProductSpace,norm_smul,h]

def radialValue (s : ℝ) := weight (Real.sqrt s • axis 0) / 2

theorem radialValue_continuous : Continuous radialValue :=
  (weight_smooth.continuous.comp (Real.continuous_sqrt.smul continuous_const)).div_const _

theorem radialValue_norm_sq (y : Vec) : radialValue (‖y‖^2) = weight y / 2 := by
  unfold radialValue
  congr 1
  apply weight_radial
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_sq (norm_nonneg _),
    axis_norm,mul_one]

def potential (y : Vec) := ∫ s in ‖y‖^2..1, radialValue s

theorem potential_deriv (y : Vec) :
    HasFDerivAt potential ((-weight y) • innerSL ℝ y) y := by
  have h := intervalIntegral.integral_hasDerivAt_left
    (radialValue_continuous.intervalIntegrable (‖y‖^2) 1)
    radialValue_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    radialValue_continuous.continuousAt
  have hd := h.comp_hasFDerivAt y (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  refine hd.congr_fderiv ?_
  ext1 v
  simp only [smul_apply,radialValue_norm_sq,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem potential_smooth : ContDiff ℝ ∞ potential := by
  rw [contDiff_infty_iff_fderiv]
  refine ⟨fun y => (potential_deriv _).differentiableAt,?_⟩
  rw [show fderiv ℝ potential = (fun y => (-weight y) • innerSL ℝ y)
    from funext fun y => (potential_deriv y).fderiv]
  exact weight_smooth.neg.smul (innerSL ℝ).contDiff

theorem dir_potential (v y : Vec) : dir v potential y = -weight y * ⟪y,v⟫ := by
  rw [dir,(potential_deriv _).fderiv,smul_apply,innerSL_apply_apply,smul_eq_mul]

theorem radialValue_zero {s : ℝ} (hs : 1 ≤ s) : radialValue s = 0 := by
  have h : Real.sqrt s • axis 0 ∉ Function.support weight := by
    rw [weight_support,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      axis_norm,mul_one,not_lt]
    exact Real.one_le_sqrt.mpr hs
  rw [radialValue,Function.notMem_support.mp h,zero_div]

theorem potential_zero {y : Vec} (hy : 1 ≤ ‖y‖) : potential y = 0 := by
  have hs := one_le_pow₀ hy (n := 2)
  unfold potential
  have h : (∫ s in ‖y‖^2..1, radialValue s) = ∫ _ in ‖y‖^2..1, (0:ℝ) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_ge hs]
    exact fun _ hh => radialValue_zero hh.1
  rw [h]
  simp

theorem potential_compact : HasCompactSupport potential :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Vec) 1)
    (fun y hy => by
      rw [mem_closedBall,dist_zero_right]
      exact le_of_not_gt fun h => hy (potential_zero h.le))

theorem radialValue_nonneg (s : ℝ) : 0 ≤ radialValue s :=
  div_nonneg (weight_nonneg _) (by norm_num)

theorem potential_nonneg (y : Vec) : 0 ≤ potential y := by
  rcases le_or_gt ‖y‖ 1 with h | h
  · exact intervalIntegral.integral_nonneg
      (pow_le_one₀ (norm_nonneg _) h) (fun s _ => radialValue_nonneg s)
  rw [potential_zero h.le]

theorem potential_support : tsupport potential ⊆ closedBall 0 1 := by
  refine closure_minimal (fun y hy => ?_) isClosed_closedBall
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hy (potential_zero h.le)

theorem weight_tsupport : tsupport weight = closedBall 0 1 := by
  rw [tsupport,weight_support,closure_ball _ one_ne_zero]

theorem zero_outside {K : Vec → ℝ} (hs : tsupport K ⊆ closedBall 0 1)
    {y : Vec} (hy : 1 < ‖y‖) : K y = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hy.not_ge
    (by simpa only [mem_closedBall,dist_zero_right] using hs h))
end CriticalNS.HarmonicMean
