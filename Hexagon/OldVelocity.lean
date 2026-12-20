module

public import Hexagon.Interpolation
public import Hexagon.CoreGeometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 第 4.3 节的旧速度损失与几何峰值。 -/

@[expose] public section
noncomputable section
namespace Hexagon

open MeasureTheory Set Filter
open scoped ENNReal Topology

open Scale

def peakLevel (d g : ℝ) (N n : ℕ) : ℝ := B N n ^ 2 / L d g N n

def coreRadius (d g : ℝ) (N n : ℕ) : ℝ := L d g N n / B N n / 4

variable {d g C : ℝ} {N n : ℕ} {w : ℕ → Velocity}

theorem coreRadius_pos (hd : 0 < d) (g : ℝ) (N n : ℕ) :
    0 < coreRadius d g N n :=
  div_pos (div_pos (L_pos hd _ _ _) (B_pos _ _)) (by norm_num)

theorem coreRadius_zero (hd : 0 < d) (hg : 0 < g) (N : ℕ) :
    Tendsto (coreRadius d g N) atTop (𝓝 0) := by
  have ht := (gain_summable hd hg (-1) (show (0 : ℝ) < 1 by norm_num) N).tendsto_atTop_zero
  change Tendsto (fun n => L d g N n / B N n / 4) atTop (𝓝 0)
  simpa only [gain, Real.rpow_neg_one, Real.rpow_one, div_eq_mul_inv, zero_mul,
    mul_comm, mul_left_comm, mul_assoc] using ht.div_const 4

theorem peakLevel_pos (hd : 0 < d) (g : ℝ) (N n : ℕ) :
    0 < peakLevel d g N n :=
  div_pos (pow_pos (B_pos _ _) 2) (L_pos hd _ _ _)

theorem peakLevel_ratio (hd : 0 < d) (g : ℝ) (N n : ℕ) :
    peakLevel d g N n / peakLevel d g N (n + 1) =
      (B N n / B N (n + 1)) ^ 3 * Real.exp (-(g * m N n ^ 3)) := by
  rw [← δ_ratio hd g N n, peakLevel, peakLevel, L, L]
  have h₁ := B_pos N n
  have h₂ := B_pos N (n + 1)
  have h₃ := δ_pos hd g N n
  have h₄ := δ_pos hd g N (n + 1)
  field_simp

theorem peakLevel_growth (hd : 0 < d) (hg : 0 ≤ g) (N n : ℕ) :
    2 * peakLevel d g N n ≤ peakLevel d g N (n + 1) := by
  have hm := m_nonneg N n
  have hstep : 1 ≤ step (m N n) := by unfold step; nlinarith
  have h1 : B N n / B N (n + 1) ≤ 1 / 2 := by
    rw [← inv_div, B_ratio, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by linarith) (Real.add_one_le_exp (step (m N n))))
  have h2 : Real.exp (-(g * m N n ^ 3)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := pow_nonneg hm 3; exact neg_nonpos.mpr (mul_nonneg hg this))
  have h3 := mul_le_mul (pow_le_pow_left₀ (div_pos (B_pos _ _) (B_pos _ _)).le h1 3)
    h2 (Real.exp_pos _).le (by norm_num)
  rw [← peakLevel_ratio hd] at h3
  have h4 := (div_le_iff₀ (peakLevel_pos hd g N (n + 1))).mp h3
  linarith [peakLevel_pos hd g N n]

theorem peakLevel_ratio_zero (hd : 0 < d) (hg : 0 < g) (N : ℕ) :
    Tendsto (fun n => peakLevel d g N n / peakLevel d g N (n + 1)) atTop (𝓝 0) := by
  have ht := δ_ratio_zero hd hg N
  simp_rw [B_mul_L, δ_ratio hd] at ht
  refine squeeze_zero (fun n => (div_pos (peakLevel_pos hd _ _ _) (peakLevel_pos hd _ _ _)).le)
    (fun n => ?_) ht
  rw [peakLevel_ratio hd, ← inv_div, B_ratio, ← Real.exp_neg]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (step_nonneg (m_nonneg N n)))))

theorem old_velocity_bound (hd : 0 < d) (hg : 0 ≤ g) (hC : 0 ≤ C)
    (hw : ∀ n t x, ‖w n t x‖ ≤ C * peakLevel d g N n) (n : ℕ) (t : ℝ) (x : Torus) :
    ‖approx w n t x‖ ≤ C * peakLevel d g N n := by
  induction n with
  | zero =>
    rw [approx_zero]
    simpa only [Pi.zero_apply, norm_zero] using mul_nonneg hC (peakLevel_pos hd g N 0).le
  | succ n ih =>
    rw [approx_succ, Pi.add_apply, Pi.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add ih (hw n t x)).trans ?_)
    linarith [mul_le_mul_of_nonneg_left (peakLevel_growth hd hg N n) hC]

theorem old_velocity_small (hd : 0 < d) (hg : 0 < g) (hC : 0 ≤ C)
    (hw : ∀ n t x, ‖w n t x‖ ≤ C * peakLevel d g N n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t x, ‖approx w n t x‖ ≤ ε * peakLevel d g N n := by
  have ht : Tendsto (fun n => 2 * C * (peakLevel d g N n / peakLevel d g N (n + 1)))
      atTop (𝓝 0) := by simpa using (peakLevel_ratio_zero hd hg N).const_mul (2 * C)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (ht.eventually_le_const he)
  filter_upwards [eventually_ge_atTop (K + 1)] with n hn
  cases n with
  | zero => exact (Nat.not_succ_le_zero _ hn).elim
  | succ n =>
    intro t x
    have h := hK n (Nat.le_of_succ_le_succ hn)
    change 2 * C * (_ / _) ≤ ε at h
    rw [← mul_div_assoc, div_le_iff₀ (peakLevel_pos hd g N (n + 1))] at h
    rw [approx_succ, Pi.add_apply, Pi.add_apply]
    refine (norm_add_le _ _).trans
      ((add_le_add (old_velocity_bound hd hg.le hC hw n t x) (hw n t x)).trans ?_)
    linarith

/-- 只需在本步增量上建立半径 L/(4B) 的核。旧近似的损失由全局一致上界支付。 -/
theorem hasPeaks_of_core (hd : 0 < d) (hg : 0 < g) (hC : 0 ≤ C)
    (hw : ∀ n t x, ‖w n t x‖ ≤ C * peakLevel d g N n) {t a : ℝ} (ha : 0 < a)
    (hp : ∀ᶠ n in atTop, ∃ y : Torus, ∀ x, flatDist x y ≤ coreRadius d g N n →
      a * peakLevel d g N n ≤ ‖w n t x‖) :
    HasPeaks (B N) (L d g N) w t := by
  refine ⟨a / 6, 1 / 64, by positivity, by norm_num, ?_⟩
  filter_upwards [hp, (coreRadius_zero hd hg N).eventually_le_const zero_lt_one,
    old_velocity_small hd hg hC hw (show 0 < a / 2 by positivity)] with n hn hr hv
  obtain ⟨y, hy⟩ := hn
  refine ⟨{x | flatDist x y ≤ coreRadius d g N n}, ?_, fun x hx => ?_⟩
  · refine le_trans ?_ (flat_ball_lower y (coreRadius_pos hd g N n).le hr)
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

theorem rough_of_core (hd : 0 < d) (hg : 0 < g) (hC : 0 < C)
    (hw : ∀ n, Continuous (Function.uncurry (w n)))
    (ha : ∀ n t, (eLpNorm (w n t) 2 dx).toReal ≤ C * Real.sqrt (δ d g N n))
    (hs : ∀ n t x, ‖w n t x‖ ≤ C * peakLevel d g N n)
    {t a : ℝ} (ha' : 0 < a)
    (hp : ∀ᶠ n in atTop, ∃ y : Torus, ∀ x, flatDist x y ≤ coreRadius d g N n →
      a * peakLevel d g N n ≤ ‖w n t x‖) : ¬ WeakThree (limitField w t) := by
  have h₂ := summable_velocity hd hg hC hw ha hs 2 le_rfl (by norm_num)
  exact h₂.rough (B_tendsto N) (Eventually.of_forall (L_pos hd g N)) (δ_ratio_zero hd hg N)
    hC.le (Eventually.of_forall fun n t => by rw [B_mul_L]; exact ha n t)
    (hasPeaks_of_core hd hg hC.le hs ha' hp)


end Hexagon
