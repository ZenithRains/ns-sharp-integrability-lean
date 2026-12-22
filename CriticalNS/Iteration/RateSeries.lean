module

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.SlowSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Unified subcritical `L^q` velocity (`2 ≤ q < 3`) and `W^{1,p}` gradient (`1 ≤ p < 3/2`)
series convergence across scale regimes, driven by strict positivity of `3/q - 1` and `3/p - 2`. -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pace

open Scale Filter
open scoped Real Topology

open CriticalNS.Fourier CriticalNS.Scheme Damped MeasureTheory Set
open scoped ENNReal
variable (pace : Pace) {N n : ℕ} {d g : ℝ} {w : ℕ → Velocity} {C : ℝ}

/-- Stage-scale regime equipped with subcritical `L^q` velocity (`2 ≤ q < 3`) and `W^{1,p}`
gradient (`1 ≤ p < 3/2`) series summability. -/
structure SummableRegime (N : ℕ) extends ScaleRegime N where
  velocity_summable : ∀ {d g : ℝ}, 0 < d → 0 < g → ∀ {q : ℝ}, 2 ≤ q → q < 3 →
    Summable (fun n => B n ^ (2 - 3 / q) * (δ d g n / B n) ^ (3 / q - 1))
  gradient_summable : ∀ {d g : ℝ}, 0 < d → 0 < g → ∀ {k p : ℝ}, 0 ≤ k → 1 ≤ p → p < 3 / 2 →
    Summable (fun n => Scale.m N n ^ k * (B n * (δ d g n / B n) ^ (3 / p - 2)))

def summableRegime (N : ℕ) : SummableRegime N where
  toScaleRegime := pace.regime N
  velocity_summable hd hg _ h2 h3 := by
    by_cases hs : pace.slow N
    · simpa only [regime, dif_pos hs, ScaleRegime.logarithmic, Slow.L, Real.rpow_zero, one_mul]
        using Slow.gain_summable (pace.slow_start hs) hd hg pace.K_pos 0 _ (θ_velocity h2 h3)
    · simpa only [regime, dif_neg hs, ScaleRegime.cubic, Scale.L]
        using Scale.velocity_summable hd hg N h2 h3
  gradient_summable hd hg _ _ hk h1 h3 := by
    by_cases hs : pace.slow N
    · simpa only [regime, dif_pos hs, ScaleRegime.logarithmic, Slow.L, Real.rpow_one]
        using Slow.gain_summable (pace.slow_start hs) hd hg pace.K_pos _ 1 (θ_gradient h1 h3)
    · simpa only [regime, dif_neg hs, ScaleRegime.cubic, Scale.L]
        using Scale.gradient_summable hd hg N hk h1 h3

theorem velocity_summable (hd : 0 < d) (hg : 0 < g) (N : ℕ) {q : ℝ}
    (h2 : 2 ≤ q) (h3 : q < 3) :
    Summable (fun n => pace.B N n ^ (2 - 3 / q) * pace.L d g N n ^ (3 / q - 1)) := by
  have h := (pace.summableRegime N).velocity_summable hd hg h2 h3
  dsimp only [summableRegime] at h
  simpa only [← pace.regime_B, ← pace.regime_L, ScaleRegime.L] using h

theorem gradient_summable (hd : 0 < d) (hg : 0 < g) (N : ℕ) {k p : ℝ}
    (hk : 0 ≤ k) (h1 : 1 ≤ p) (h3 : p < 3 / 2) :
    Summable (fun n => m N n ^ k * (pace.B N n * pace.L d g N n ^ (3 / p - 2))) := by
  have h := (pace.summableRegime N).gradient_summable hd hg hk h1 h3
  dsimp only [summableRegime] at h
  simpa only [← pace.regime_B, ← pace.regime_L, ScaleRegime.L] using h

theorem summable_velocity (hd : 0 < d) (hg : 0 < g) (hc : 0 < C)
    (hw : ∀ n, Continuous (Function.uncurry (w n)))
    (ha : ∀ n t, (eLpNorm (w n t) 2 dx).toReal ≤ C * Real.sqrt (pace.δ d g N n))
    (hs : ∀ n t x, ‖w n t x‖ ≤ C * (pace.B N n ^ 2 / pace.L d g N n)) :
    ∀ q : ℝ, 2 ≤ q → q < 3 → SummableIn q w := by
  intro q hq hq'
  refine ⟨fun n => continuousLp_of_joint (hw n) (by linarith), _,
    (pace.velocity_summable hd hg N hq hq').mul_left C, ?_⟩
  intro n t
  have hf : Continuous (w n t) := (hw n).comp (continuous_const.prodMk continuous_id)
  exact velocity_gain hf hc (pace.B_pos _ _) (pace.L_pos hd _ _ _) hq
    (by rw [pace.B_mul_L]; exact ha n t) (hs n t)

theorem summable_partial (h : ∀ n, IncrementBounds C (pace.B N n) (pace.L d g N n) (m N n) (w n))
    (hd : 0 < d) (hg : 0 < g) (p : ℝ) (hp : 1 ≤ p) (hp' : p < 3/2) (i : Axis) :
    SummableIn p (fun n t => partialSlice i (w n t)) := by
  refine ⟨fun n => continuousLp_of_joint ((h n).continuous_partial i) hp, _,
    (pace.gradient_summable hd hg N (show (0:ℝ) ≤ 14 by norm_num) hp hp').mul_left C, ?_⟩
  intro n t
  simpa only [mul_assoc,Real.rpow_ofNat] using (h n).partial_bound p hp hp'.le i t

theorem rough_of_core (hd : 0 < d) (hg : 0 < g) (hC : 0 < C)
    (hw : ∀ n, Continuous (Function.uncurry (w n)))
    (ha : ∀ n t, (eLpNorm (w n t) 2 dx).toReal ≤ C * Real.sqrt (pace.δ d g N n))
    (hs : ∀ n t x, ‖w n t x‖ ≤ C * pace.peakLevel d g N n)
    {t a : ℝ} (ha' : 0 < a)
    (hp : ∀ᶠ n in atTop, ∃ y : Torus, ∀ x, flatDist x y ≤ pace.coreRadius d g N n →
      a * pace.peakLevel d g N n ≤ ‖w n t x‖) : ¬ WeakThree (limitField w t) := by
  have h₂ := pace.summable_velocity hd hg hC hw ha hs 2 le_rfl (by norm_num)
  exact h₂.rough (pace.B_tendsto N) (Eventually.of_forall (pace.L_pos hd g N)) (pace.δ_ratio_zero hd hg N)
    hC.le (Eventually.of_forall fun n t => by rw [pace.B_mul_L]; exact ha n t)
    (pace.hasPeaks_of_core hd hg hC.le hs ha' hp)

theorem localized (h : ∀ n, IncrementBounds C (pace.B N n) (pace.L d g N n) (m N n) (w n))
    {E : ℝ → ℝ} {x₀ : Torus} {c G : ℝ}
    (hd : 0 < d) (hg : 0 < g) (hC : 0 < C) (hE : LipEnergy E) (hc : 0 < c)
    (hgap : ∀ n t, 0 ≤ E t - energy (approx w n) t ∧
      E t - energy (approx w n) t ≤ G * pace.δ d g N n)
    (hmean : ∀ n, MeanZero (approx w n))
    (hdiv : ∀ n, ∀ ψ : ℝ → Torus → ℝ, Test univ ψ →
      (∫ z, divPair (approx w n) ψ z ∂timeSpace univ) = 0)
    (hres : ∀ φ : Velocity, Test univ φ → SolenoidalTest φ → ∃ D : ℝ,
      ∀ᶠ n in atTop, |∫ z, momentumPair (approx w n) φ z ∂timeSpace univ| ≤ D * pace.δ d g N n)
    (hpeak : ∀ t, 0 < E t → HasPeaks (pace.B N) (pace.L d g N) w t)
    (hs : ∀ t, 0 < E t → ∀ᶠ n in atTop,
      CurlOff {x | flatDist x x₀ ≤ 3 / 4 * (c * √(E t))} (approx w n t)) :
    Profile E (limitField w) ∧
      ∀ t, curlSupport (limitField w t) ⊆ closure {x | flatDist x x₀ < c * √(E t)} := by
  exact localized_of_increments (dw := fun i n t => partialSlice i (w n t))
    hE hc (pace.B_tendsto N) (Eventually.of_forall (pace.L_pos hd g N)) (pace.δ_ratio_zero hd hg N)
    (fun n => (h n).continuous.measurable) (pace.summable_velocity (N := N) hd hg hC
      (fun n => (h n).continuous)
      (fun n t => by rw [← pace.B_mul_L]; exact (h n).two t) (fun n => (h n).top))
    (pace.summable_partial h hd hg) (IncrementBounds.weak_partial fun n => (h n).smooth) hC.le
    (Eventually.of_forall fun n => (h n).two) (G := G) (by simpa only [pace.B_mul_L] using hgap)
    hmean hdiv (by simpa only [pace.B_mul_L] using hres) hpeak hs

end CriticalNS.Pace
