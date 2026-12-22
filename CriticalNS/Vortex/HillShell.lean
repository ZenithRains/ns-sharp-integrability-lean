module

public import CriticalNS.Vortex.HillCommutator
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 平移线段可能越过单位球面的壳层及其精确体积。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Metric
open scoped Real NNReal

theorem unit_shell_volume {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    volume.real (closedBall (0 : Vec) (1+h) \ ball 0 (1-h)) =
      8*π*h*(1+h^2/3) := by
  have hsub : ball (0 : Vec) (1 - h) ⊆ closedBall (0 : Vec) (1 + h) :=
    (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  rw [measureReal_sdiff (μ := volume) hsub measurableSet_ball measure_closedBall_lt_top.ne]
  rw [Measure.real, Measure.real,
      EuclideanSpace.volume_closedBall_fin_three,
      EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow]
  repeat rw [ENNReal.toReal_ofReal (by positivity)]
  ring

theorem unit_shell_volume_le {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    volume.real (closedBall (0 : Vec) (1+h) \ ball 0 (1-h)) ≤
      (32/3)*π*h := by
  rw [unit_shell_volume h0 h1]
  have hsq : h ^ 2 ≤ 1 := by nlinarith
  have hpi : 0 ≤ π * h := by positivity
  nlinarith

def crossing (h : ℝ) := closedBall (0 : Vec) (1+h) \ ball 0 (1-h)

theorem crossing_measurable (h : ℝ) : MeasurableSet (crossing h) :=
  isClosed_closedBall.measurableSet.diff measurableSet_ball

theorem no_crossing {x y : Vec} {h : ℝ} (hd : ‖y - x‖ ≤ h) (hx : x ∉ crossing h) :
    (‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1) ∨ (1 < ‖x‖ ∧ 1 < ‖y‖) := by
  have h0 := (norm_nonneg _).trans hd
  simp only [crossing, Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_and,
    not_not] at hx
  rcases le_or_gt ‖x‖ (1+h) with h1 | h1
  · have h2 := hx h1
    exact Or.inl ⟨by linarith, by linarith [norm_sub_norm_le y x]⟩
  · have h2 := norm_sub_norm_le x y
    rw [norm_sub_rev x y] at h2
    exact Or.inr ⟨by linarith, by linarith⟩


/-- 球外梯度等于角向三次多项式乘半径的负四次幂。避免直接构造界面测度。 -/
def angular (ξ h u : Vec) : Vec :=
  ((3/2 : ℝ) * ⟪u,h⟫) • ξ +
  (((3/2 : ℝ) * z ξ u) • h +
    ((-(15/2 : ℝ) * ⟪u,h⟫ * z ξ u + (3/2) * ⟪h,ξ⟫) • u))

theorem angular_smooth :
    ContDiff ℝ ∞ (fun p : Vec × Vec × Vec => angular p.1 p.2.1 p.2.2) := by
  have h₁ : ContDiff ℝ ∞ (fun p : Vec × Vec × Vec => ⟪p.2.2, p.2.1⟫) :=
    ContDiff.inner ℝ (by fun_prop) (by fun_prop)
  have h₂ : ContDiff ℝ ∞ (fun p : Vec × Vec × Vec => ⟪p.2.2, p.1⟫) :=
    ContDiff.inner ℝ (by fun_prop) (by fun_prop)
  have h₃ : ContDiff ℝ ∞ (fun p : Vec × Vec × Vec => ⟪p.2.1, p.1⟫) :=
    ContDiff.inner ℝ (by fun_prop) (by fun_prop)
  unfold angular z
  exact ((contDiff_const.mul h₁).smul contDiff_fst).add
    (((contDiff_const.mul h₂).smul (contDiff_fst.comp contDiff_snd)).add
      ((((contDiff_const.mul h₁).mul h₂).add (contDiff_const.mul h₃)).smul
        (contDiff_snd.comp contDiff_snd)))

theorem angular_lip :
    ∃ K : ℝ≥0, ∀ ξ h x y : Vec, ‖ξ‖ = 1 → ‖h‖ = 1 → ‖x‖ = 1 → ‖y‖ = 1 →
      ‖angular ξ h y - angular ξ h x‖ ≤ K * ‖y - x‖ := by
  obtain ⟨K, hK⟩ := angular_smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Vec × Vec × Vec) 1) (isCompact_closedBall _ _)
  refine ⟨K, fun ξ h x y hξ hh hx hy => ?_⟩
  have hm (u : Vec) (hu : ‖u‖ = 1) : (ξ,h,u) ∈ closedBall (0 : Vec × Vec × Vec) 1 := by
    simp [Prod.norm_def, hξ, hh, hu]
  have hl := hK.dist_le_mul (ξ,h,y) (hm y hy) (ξ,h,x) (hm x hx)
  simpa [Prod.dist_eq, dist_eq_norm] using hl

theorem dV_angular (ξ h : Vec) {x : Vec} (hx : 1 < ‖x‖) :
    dV ξ x h = (‖x‖^4)⁻¹ • angular ξ h (‖x‖⁻¹ • x) := by
  have hp : 0 < ‖x‖ := by linarith
  ext i
  simp only [dV, angular, dk, db, b, R_outside hx.le, ite_eq_right (not_le.mpr hx), z,
    real_inner_smul_left, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem dV_inside_diff {x y : Vec} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (ξ h : Vec) :
    dV ξ y h - dV ξ x h = ((-6:ℝ) * ⟪y-x,h⟫) • ξ +
    ((3/2 * z ξ (y-x)) • h + ((3/2 : ℝ) * ⟪h,ξ⟫) • (y-x)) := by
  ext i
  simp only [dV, dk, db, b_inside hx, b_inside hy, ite_eq_left hx, ite_eq_left hy, z, inner_sub_left,
    PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring


end CriticalNS.Hill
