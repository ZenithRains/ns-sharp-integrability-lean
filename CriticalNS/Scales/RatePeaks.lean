module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Scales.Interpolation
public import CriticalNS.Foundation.CoreGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 两种频率共用的峰值比较。用相邻峰值比的精确公式同时处理旧场相对小量和核心体积。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Pace

open Scale Filter
open scoped Real Topology

variable (pace : Pace) {N n : ℕ} {d g : ℝ} {C : ℝ} {w : ℕ → Velocity}

open MeasureTheory

def peakLevel (d g : ℝ) (N n : ℕ) : ℝ := pace.B N n ^ 2 / pace.L d g N n
def coreRadius (d g : ℝ) (N n : ℕ) : ℝ := pace.L d g N n / pace.B N n / 4

theorem peakLevel_pos (hd : 0 < d) (g : ℝ) (N n : ℕ) :
    0 < pace.peakLevel d g N n :=
  div_pos (pow_pos (pace.B_pos _ _) 2) (pace.L_pos hd _ _ _)

theorem coreRadius_pos (hd : 0 < d) (g : ℝ) (N n : ℕ) :
    0 < pace.coreRadius d g N n :=
  div_pos (div_pos (pace.L_pos hd _ _ _) (pace.B_pos _ _)) (by norm_num)

theorem coreRadius_zero (hd : 0 < d) (hg : 0 < g) (N : ℕ) :
    Tendsto (pace.coreRadius d g N) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (pace.coreRadius_pos hd _ _ _).le) (fun n => ?_)
    (pace.δ_tendsto hd hg N)
  have hu := pace.B_ge_one N n
  have h₁ := (div_le_self (pace.δ_pos hd g N n).le hu)
  have h₂ := div_le_self (pace.L_pos hd g N n).le hu
  exact (div_le_self (div_pos (pace.L_pos hd g N n) (pace.B_pos N n)).le
    (by norm_num : (1:ℝ) ≤ 4)).trans (h₂.trans h₁)

theorem peakLevel_ratio (hd : 0 < d) (g : ℝ) (N n : ℕ) :
    pace.peakLevel d g N n / pace.peakLevel d g N (n+1) =
      (pace.B N n / pace.B N (n+1)) ^ 3 * η (pace.B N n) g := by
  have h₁ := pace.B_pos N n
  have h₂ := pace.B_pos N (n+1)
  have h₃ := pace.δ_pos hd g N n
  have h₄ := η_pos h₁ g
  rw [peakLevel,peakLevel,L,L,pace.δ_succ,← show η (pace.B N n) g =
      pace.B N n ^ (-g) from rfl]
  field_simp

theorem peakLevel_growth (hd : 0 < d) (hg : 0 ≤ g) (N n : ℕ) :
    2 * pace.peakLevel d g N n ≤ pace.peakLevel d g N (n+1) := by
  rw [peakLevel,peakLevel,← mul_div_assoc]
  refine (div_le_div_of_nonneg_right ?_ (pace.L_pos hd g N n).le).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (pace.L_pos hd _ _ _)
      (pace.L_antitone hd hg N (Nat.le_succ n)))
  have h := pace.B_double N n
  nlinarith [pow_le_pow_left₀ (mul_pos (by norm_num : (0:ℝ) < 2) (pace.B_pos N n)).le h 2]

theorem peakLevel_ratio_zero (hd : 0 < d) (hg : 0 < g) (N : ℕ) :
    Tendsto (fun n => pace.peakLevel d g N n / pace.peakLevel d g N (n+1)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (div_pos (pace.peakLevel_pos hd _ _ _)
    (pace.peakLevel_pos hd _ _ _)).le) (fun n => ?_) (pace.η_tendsto hg N)
  rw [pace.peakLevel_ratio hd]
  exact mul_le_of_le_one_left (η_pos (pace.B_pos _ _) _).le
    (pow_le_one₀ (div_pos (pace.B_pos _ _) (pace.B_pos _ _)).le
      ((div_le_one (pace.B_pos _ _)).mpr (pace.B_monotone _ (Nat.le_succ _))))

theorem prior_velocity_bound (hd : 0 < d) (hg : 0 ≤ g) (hC : 0 ≤ C)
    (hw : ∀ n t x, ‖w n t x‖ ≤ C * pace.peakLevel d g N n) (n : ℕ) (t : ℝ) (x : Torus) :
    ‖approx w n t x‖ ≤ C * pace.peakLevel d g N n := by
  induction n with
  | zero =>
    rw [approx_zero]
    simpa only [Pi.zero_apply, norm_zero] using mul_nonneg hC (pace.peakLevel_pos hd g N 0).le
  | succ n ih =>
    rw [approx_succ, Pi.add_apply, Pi.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add ih (hw n t x)).trans ?_)
    linarith [mul_le_mul_of_nonneg_left (pace.peakLevel_growth hd hg N n) hC]

theorem prior_velocity_small (hd : 0 < d) (hg : 0 < g) (hC : 0 ≤ C)
    (hw : ∀ n t x, ‖w n t x‖ ≤ C * pace.peakLevel d g N n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t x, ‖approx w n t x‖ ≤ ε * pace.peakLevel d g N n := by
  have ht : Tendsto (fun n => 2 * C * (pace.peakLevel d g N n / pace.peakLevel d g N (n + 1)))
      atTop (𝓝 0) := by simpa using (pace.peakLevel_ratio_zero hd hg N).const_mul (2 * C)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (ht.eventually_le_const he)
  filter_upwards [eventually_ge_atTop (K + 1)] with n hn
  cases n with
  | zero => exact (Nat.not_succ_le_zero _ hn).elim
  | succ n =>
    intro t x
    have h := hK n (Nat.le_of_succ_le_succ hn)
    change 2 * C * (_ / _) ≤ ε at h
    rw [← mul_div_assoc, div_le_iff₀ (pace.peakLevel_pos hd g N (n + 1))] at h
    rw [approx_succ, Pi.add_apply, Pi.add_apply]
    refine (norm_add_le _ _).trans
      ((add_le_add (pace.prior_velocity_bound hd hg.le hC hw n t x) (hw n t x)).trans ?_)
    linarith

theorem hasPeaks_of_core (hd : 0 < d) (hg : 0 < g) (hC : 0 ≤ C)
    (hw : ∀ n t x, ‖w n t x‖ ≤ C * pace.peakLevel d g N n) {t a : ℝ} (ha : 0 < a)
    (hp : ∀ᶠ n in atTop, ∃ y : Torus, ∀ x, flatDist x y ≤ pace.coreRadius d g N n →
      a * pace.peakLevel d g N n ≤ ‖w n t x‖) :
    HasPeaks (pace.B N) (pace.L d g N) w t := by
  refine ⟨a / 6, 1 / 64, by positivity, by norm_num, ?_⟩
  filter_upwards [hp, (pace.coreRadius_zero hd hg N).eventually_le_const zero_lt_one,
    pace.prior_velocity_small hd hg hC hw (show 0 < a / 2 by positivity)] with n hn hr hv
  obtain ⟨y, hy⟩ := hn
  refine ⟨{x | flatDist x y ≤ pace.coreRadius d g N n}, ?_, fun x hx => ?_⟩
  · refine le_trans ?_ (flat_ball_lower y (pace.coreRadius_pos hd g N n).le hr)
    unfold coreRadius
    exact le_of_eq (by ring)
  · have h := hy x hx
    have hv' := hv t x
    rw [approx_succ, Pi.add_apply, Pi.add_apply]
    have htr : ‖w n t x‖ ≤ ‖approx w n t x + w n t x‖ + ‖approx w n t x‖ := by
      simpa only [add_sub_cancel_left] using norm_sub_le (approx w n t x + w n t x)
        (approx w n t x)
    unfold peakLevel at hv' h
    rw [mul_div_assoc]
    linarith

end CriticalNS.Pace
