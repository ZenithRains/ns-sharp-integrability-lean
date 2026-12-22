module

public import CriticalNS.Scales.TailGrowth
public import CriticalNS.Scales.SlowSum
public import CriticalNS.Iteration.DampedIncrementBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! 在命题 4.2 的实际慢参数上恢复速度与弱偏导的级数。
条件仅用于固定步常数。求和指数可在构造完成后另行指定。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Slow

open Scale Filter MeasureTheory Set Damped CriticalNS.Fourier CriticalNS.Scheme
open scoped Real Topology ENNReal

variable {N : ℕ} {d g K C θ p q : ℝ} {w : ℕ → Velocity}

theorem gain_summable (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K)
    (k a : ℝ) (hθ : 0 < θ) :
    Summable (fun n => m N n^k * (B K N n^a * L d g K N n^θ)) := by
  refine Tail.growth_summable hN (B_pos hN K) (L_pos hd hN g K)
    ((square_log N).eventually (eventually_gt_atTop 0)) ?_ ?_
    (log_domain_m hN hd g K) (by positivity) k a hθ
  · refine (linear_log N).inv_tendsto_atTop.congr' ?_
    filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 1)] with n hn
    have hm := m_pos hN n
    have hl := Real.log_pos hn
    rw [Pi.inv_apply]
    field_simp
  · refine ((log_B_m hN K).div_atTop (m_tendsto N)).congr' ?_
    filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 1)] with n hn
    have hm := m_pos hN n
    have hl := Real.log_pos hn
    field_simp

theorem summable_velocity (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K)
    (hC : 0 < C)
    (h : ∀ n, IncrementBounds C (B K N n) (L d g K N n) (m N n) (w n))
    (q : ℝ) (hq : 2 ≤ q) (h₃ : q < 3) : SummableIn q w := by
  refine ⟨fun n => continuousLp_of_joint (h n).continuous (by linarith),_,
    (gain_summable hN hd hg hK 0 (2-3/q) (θ_velocity hq h₃)).mul_left C,?_⟩
  intro n t
  simpa only [Real.rpow_zero,one_mul] using
    (h n).velocity hC (B_pos hN _ _) (L_pos hd hN _ _ _) q hq t

theorem summable_partial (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K)
    (h : ∀ n, IncrementBounds C (B K N n) (L d g K N n) (m N n) (w n))
    (p : ℝ) (hp : 1 ≤ p) (h₃ : p < 3/2) (i : Axis) :
    SummableIn p (fun n t => partialSlice i (w n t)) := by
  refine ⟨fun n => continuousLp_of_joint ((h n).continuous_partial i) hp,_,
    (gain_summable hN hd hg hK 14 1 (θ_gradient hp h₃)).mul_left C,?_⟩
  intro n t
  simpa only [Real.rpow_one,Real.rpow_ofNat,mul_assoc] using
    (h n).partial_bound p hp h₃.le i t

theorem localized (hN : 1 ≤ N) (hK : 0 < K)
    (h : ∀ n, IncrementBounds C (B K N n) (L d g K N n) (m N n) (w n))
    {E : ℝ → ℝ} {x₀ : Torus} {c G : ℝ}
    (hd : 0 < d) (hg : 0 < g) (hC : 0 < C) (hE : LipEnergy E) (hc : 0 < c)
    (hgap : ∀ n t, 0 ≤ E t - energy (approx w n) t ∧
      E t - energy (approx w n) t ≤ G * δ d g K N n)
    (hmean : ∀ n, MeanZero (approx w n))
    (hdiv : ∀ n, ∀ ψ : ℝ → Torus → ℝ, Test univ ψ →
      (∫ z, divPair (approx w n) ψ z ∂timeSpace univ) = 0)
    (hres : ∀ φ : Velocity, Test univ φ → SolenoidalTest φ → ∃ D : ℝ,
      ∀ᶠ n in atTop, |∫ z, momentumPair (approx w n) φ z ∂timeSpace univ| ≤ D * δ d g K N n)
    (hpeak : ∀ t, 0 < E t → HasPeaks (B K N) (L d g K N) w t)
    (hs : ∀ t, 0 < E t → ∀ᶠ n in atTop,
      CurlOff {x | flatDist x x₀ ≤ 3 / 4 * (c * √(E t))} (approx w n t)) :
    Profile E (limitField w) ∧
      ∀ t, curlSupport (limitField w t) ⊆ closure {x | flatDist x x₀ < c * √(E t)} := by
  exact localized_of_increments (dw := fun i n t => partialSlice i (w n t))
    hE hc (B_tendsto hN hK) (Eventually.of_forall (L_pos hd hN g K))
    (by simpa only [B_mul_L hN] using δ_ratio_zero hN hd hg hK)
    (fun n => (h n).continuous.measurable) (summable_velocity hN hd hg hK hC h)
    (summable_partial hN hd hg hK h) (IncrementBounds.weak_partial fun n => (h n).smooth) hC.le
    (Eventually.of_forall fun n => (h n).two) (G := G) (by simpa only [B_mul_L hN] using hgap)
    hmean hdiv (by simpa only [B_mul_L hN] using hres) hpeak hs


end CriticalNS.Slow
