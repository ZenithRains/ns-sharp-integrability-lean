module

public import CriticalNS.Scales.Grid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 用互余角构造紧支撑光滑平方分割。两个窗口足够，省去无穷和的归一化。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


def wing (t : ℝ) : ℝ :=
  Real.cos (Real.pi / 2 * Real.smoothTransition (4 * t - 3/2))

def window (t : ℝ) : ℝ := wing t * wing (-t)

theorem smoothTransition_one_sub (x : ℝ) :
    Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
  have hp := Real.smoothTransition.pos_denom x
  unfold Real.smoothTransition
  rw [sub_sub_cancel, add_comm (expNegInvGlue (1 - x)), eq_sub_iff_add_eq,
    ← add_div, add_comm (expNegInvGlue (1-x)), div_self hp.ne']

theorem wing_smooth : ContDiff ℝ ∞ wing := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => 4 * t - 3/2) :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  exact Real.contDiff_cos.comp (contDiff_const.mul (Real.smoothTransition.contDiff.comp h))

theorem wing_nonneg (t : ℝ) : 0 ≤ wing t := by
  have hπ : 0 ≤ Real.pi / 2 := by positivity
  apply Real.cos_nonneg_of_mem_Icc
  exact ⟨le_trans (by linarith) (mul_nonneg hπ (Real.smoothTransition.nonneg _)),
    mul_le_of_le_one_right hπ (Real.smoothTransition.le_one _)⟩

theorem wing_one {t : ℝ} (ht : t ≤ 3/8) : wing t = 1 := by
  rw [wing, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * t - 3/2 ≤ 0),
    mul_zero, Real.cos_zero]

theorem wing_zero {t : ℝ} (ht : 5/8 ≤ t) : wing t = 0 := by
  rw [wing, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * t - 3/2),
    mul_one, Real.cos_pi_div_two]

theorem window_smooth : ContDiff ℝ ∞ window :=
  wing_smooth.mul (wing_smooth.comp contDiff_id.neg)

theorem window_nonneg (t : ℝ) : 0 ≤ window t :=
  mul_nonneg (wing_nonneg t) (wing_nonneg (-t))

theorem window_le_one (t : ℝ) : window t ≤ 1 :=
  (mul_le_of_le_one_right (wing_nonneg t) (Real.cos_le_one _)).trans (Real.cos_le_one _)

theorem window_one {t : ℝ} (ht : |t| ≤ 3/8) : window t = 1 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  rw [window, wing_one h₂, wing_one (by linarith), mul_one]

theorem window_zero {t : ℝ} (ht : 5/8 ≤ |t|) : window t = 0 := by
  rcases le_abs.mp ht with h | h
  · rw [window, wing_zero h, zero_mul]
  · rw [window, wing_zero h, mul_zero]

theorem window_pair {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    window t ^ 2 + window (t - 1) ^ 2 = 1 := by
  rw [window, window, wing_one (by linarith : -t ≤ 3/8), mul_one,
    wing_one (by linarith : t - 1 ≤ 3/8), one_mul, neg_sub, wing, wing,
    show 4 * (1 - t) - 3/2 = 1 - (4 * t - 3/2) by ring, smoothTransition_one_sub,
    mul_sub, mul_one, Real.cos_pi_div_two_sub]
  exact Real.cos_sq_add_sin_sq _

theorem window_support : tsupport window ⊆ Icc (-(5/8:ℝ)) (5/8) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  exact abs_le.mp (lt_of_not_ge (fun h => ht (window_zero h))).le

theorem window_compact : HasCompactSupport window :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) window_support

theorem window_lipschitz : ∃ C, LipschitzWith C window :=
  ContDiff.lipschitzWith_of_hasCompactSupport window_compact window_smooth (by simp)

theorem window_partition (s : ℝ) : ∑' j : ℤ, window (s-j)^2 = 1 :=
  shift_partition (fun t => window t^2) (fun t h => by simp [window_zero (by linarith : 5/8 ≤ |t|)])
    (fun _ => window_pair) s

/-- 用同一窗口缩放得到主脉冲。支撑半径 5/24 严格小于 1/4。 -/
def primaryWindow (t : ℝ) := window (3 * t)

theorem primaryWindow_smooth : ContDiff ℝ ∞ primaryWindow :=
  window_smooth.comp (contDiff_const.mul contDiff_id)

theorem primaryWindow_support : tsupport primaryWindow ⊆ Icc (-(5/24:ℝ)) (5/24) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  apply abs_le.mp
  refine (lt_of_not_ge (fun h => ht (window_zero ?_))).le
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

theorem primaryWindow_compact : HasCompactSupport primaryWindow :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) primaryWindow_support

theorem primaryWindow_zero {t : ℝ} (ht : 1/4 ≤ |t|) : primaryWindow t = 0 := by
  apply window_zero
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith


theorem window_off {t : ℝ} (ht : 2/3 ≤ |t|) : window t = 0 :=
  window_zero (by linarith)

theorem window_flat {t : ℝ} (ht : |t| ≤ 1/3) : window t = 1 :=
  window_one (by linarith)

theorem window_disjoint {s : ℝ} {i j : ℤ} (hij : i ≠ j) (hi : |s-i| ≤ 2/3) :
    primaryWindow (s-j) = 0 :=
  primaryWindow_zero (le_of_not_gt (fun h => hij (same_cell hi h.le)))

theorem window_on_grid {s S : ℝ} (hs : |s| ≤ S) :
    ∑ j ∈ grid S, window (s-j)^2 = 1 :=
  shift_finite (fun t => window t^2)
    (fun t h => by simp [window_zero (by linarith : 5/8 ≤ |t|)])
    (fun _ => window_pair) (adjacent_grid hs)

theorem primaryWindow_lipschitz : ∃ C, LipschitzWith C primaryWindow :=
  ContDiff.lipschitzWith_of_hasCompactSupport primaryWindow_compact primaryWindow_smooth (by simp)

theorem primaryWindow_sq_lipschitz : ∃ C, LipschitzWith C (fun t => primaryWindow t ^ 2) :=
  ContDiff.lipschitzWith_of_hasCompactSupport
    (by simp only [sq]; exact primaryWindow_compact.mul_right (f' := primaryWindow))
    (primaryWindow_smooth.pow 2) (by simp)


end CriticalNS.Pulse
