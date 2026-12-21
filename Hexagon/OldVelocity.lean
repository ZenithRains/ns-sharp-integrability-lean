module

public import Hexagon.Interpolation
public import Hexagon.RatePeaks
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
    Tendsto (coreRadius d g N) atTop (𝓝 0) :=
  Pace.cubic.coreRadius_zero hd hg N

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
    2 * peakLevel d g N n ≤ peakLevel d g N (n + 1) :=
  Pace.cubic.peakLevel_growth hd hg N n

theorem peakLevel_ratio_zero (hd : 0 < d) (hg : 0 < g) (N : ℕ) :
    Tendsto (fun n => peakLevel d g N n / peakLevel d g N (n + 1)) atTop (𝓝 0) :=
  Pace.cubic.peakLevel_ratio_zero hd hg N

theorem old_velocity_bound (hd : 0 < d) (hg : 0 ≤ g) (hC : 0 ≤ C)
    (hw : ∀ n t x, ‖w n t x‖ ≤ C * peakLevel d g N n) (n : ℕ) (t : ℝ) (x : Torus) :
    ‖approx w n t x‖ ≤ C * peakLevel d g N n :=
  Pace.cubic.old_velocity_bound (N := N) hd hg hC hw n t x

theorem old_velocity_small (hd : 0 < d) (hg : 0 < g) (hC : 0 ≤ C)
    (hw : ∀ n t x, ‖w n t x‖ ≤ C * peakLevel d g N n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t x, ‖approx w n t x‖ ≤ ε * peakLevel d g N n :=
  Pace.cubic.old_velocity_small (N := N) hd hg hC hw he

theorem hasPeaks_of_core (hd : 0 < d) (hg : 0 < g) (hC : 0 ≤ C)
    (hw : ∀ n t x, ‖w n t x‖ ≤ C * peakLevel d g N n) {t a : ℝ} (ha : 0 < a)
    (hp : ∀ᶠ n in atTop, ∃ y : Torus, ∀ x, flatDist x y ≤ coreRadius d g N n →
      a * peakLevel d g N n ≤ ‖w n t x‖) :
    HasPeaks (B N) (L d g N) w t :=
  Pace.cubic.hasPeaks_of_core (N := N) hd hg hC hw ha hp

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
