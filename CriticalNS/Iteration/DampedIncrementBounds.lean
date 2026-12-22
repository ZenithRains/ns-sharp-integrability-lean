module

public import CriticalNS.Iteration.TraceMeasurable
public import CriticalNS.Scales.Interpolation
import Mathlib.Tactic.Linarith

/-!
# 还原后速度增量的极限接口

对步长的幂次在插值后保持不变。梯度先按完整的 Frobenius 范数估计，
再逐列传给弱偏导。起始参数选择独立于所有可和性指数。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open CriticalNS.Fourier Damped MeasureTheory Scale Filter Set
open scoped Real ENNReal

structure IncrementBounds (C b l M : ℝ) (u : Velocity) : Prop where
  trace : ∃ H, GlobalTrace u H
  two : ∀ t, (eLpNorm (u t) 2 dx).toReal ≤ C * √(b*l)
  top : ∀ t x, ‖u t x‖ ≤ C * (b^2/l)
  gradient : ∀ p : ℝ, 1 ≤ p → p ≤ 3/2 → ∀ t,
    (eLpNorm (spatialGradient 1 (u t)) (ENNReal.ofReal p) dx).toReal ≤
      C * M^14 * (b * l^(3/p-2))

namespace IncrementBounds

variable {C b l M d g : ℝ} {u : Velocity} {w : ℕ → Velocity} {N : ℕ}

theorem continuous (h : IncrementBounds C b l M u) : Continuous (Function.uncurry u) :=
  h.trace.choose_spec.continuous

theorem continuous_partial (h : IncrementBounds C b l M u) (i : Axis) :
    Continuous (Function.uncurry (fun t => partialSlice i (u t))) :=
  h.trace.choose_spec.continuous_partials [i]

theorem smooth (h : IncrementBounds C b l M u) (t : ℝ) : SmoothSlice (u t) :=
  h.trace.choose_spec.smooth t

theorem velocity (h : IncrementBounds C b l M u) (hC : 0 < C) (hb : 0 < b) (hl : 0 < l)
    (q : ℝ) (hq : 2 ≤ q) (t : ℝ) :
    (eLpNorm (u t) (ENNReal.ofReal q) dx).toReal ≤ C * (b^(2-3/q)*l^(3/q-1)) :=
  velocity_gain (h.smooth t).continuous hC hb hl hq (h.two t) (h.top t)

theorem partial_bound (h : IncrementBounds C b l M u) (p : ℝ) (hp : 1 ≤ p) (hp' : p ≤ 3/2)
    (i : Axis) (t : ℝ) :
    (eLpNorm (partialSlice i (u t)) (ENNReal.ofReal p) dx).toReal ≤
      C * M^14 * (b * l^(3/p-2)) := by
  have hs := h.smooth t
  have hm : MemLp (spatialGradient 1 (u t)) (ENNReal.ofReal p) dx :=
    (continuous_spatialGradient 1 hs).memLp_of_hasCompactSupport (.of_compactSpace _)
  refine (ENNReal.toReal_mono hm.eLpNorm_ne_top
    (eLpNorm_mono (smooth_partialSlice hs i).continuous.aestronglyMeasurable ?_)).trans
      (h.gradient p hp hp' t)
  exact fun x => (norm_partialSlice_le_gradient zero_lt_one (u t) x i).trans_eq (one_mul _)

theorem summable_velocity (h : ∀ n, IncrementBounds C (B N n) (L d g N n) (m N n) (w n))
    (hd : 0 < d) (hg : 0 < g) (hC : 0 < C) :
    ∀ q : ℝ, 2 ≤ q → q < 3 → SummableIn q w :=
  CriticalNS.summable_velocity (N := N) hd hg hC (fun n => (h n).continuous)
    (fun n t => by rw [← B_mul_L]; exact (h n).two t) (fun n => (h n).top)

theorem summable_partial (h : ∀ n, IncrementBounds C (B N n) (L d g N n) (m N n) (w n))
    (hd : 0 < d) (hg : 0 < g) (p : ℝ) (hp : 1 ≤ p) (hp' : p < 3/2) (i : Axis) :
    SummableIn p (fun n t => partialSlice i (w n t)) := by
  refine ⟨fun n => continuousLp_of_joint ((h n).continuous_partial i) hp, _,
    (gradient_summable hd hg N (show (0:ℝ) ≤ 14 by norm_num) hp hp').mul_left C, ?_⟩
  intro n t
  simpa only [mul_assoc,Real.rpow_ofNat] using (h n).partial_bound p hp hp'.le i t

theorem weak_partial (h : ∀ n t, SmoothSlice (w n t)) (i : Axis) (n : ℕ) (t : ℝ) :
    WeakPartial i (approx w n t) (approx (fun j s => partialSlice i (w j s)) n t) := by
  suffices hh : SmoothSlice (approx w n t) ∧
      partialSlice i (approx w n t) = approx (fun j s => partialSlice i (w j s)) n t by
    rw [← hh.2]
    exact weakPartial_partialSlice hh.1 i
  induction n with
  | zero =>
    rw [approx_zero,approx_zero,Pi.zero_apply]
    have h₀ : SmoothSlice 0 := fun _ => contDiff_const
    exact ⟨h₀,by simpa only [zero_smul] using partialSlice_smul h₀ 0 i⟩
  | succ n ih =>
    rw [approx_succ,approx_succ,Pi.add_apply,Pi.add_apply]
    exact ⟨ih.1.add (h n t),by rw [partialSlice_add ih.1 (h n t),ih.2]⟩


theorem localized (h : ∀ n, IncrementBounds C (B N n) (L d g N n) (m N n) (w n))
    {E : ℝ → ℝ} {x₀ : Torus} {c G : ℝ}
    (hd : 0 < d) (hg : 0 < g) (hC : 0 < C) (hE : LipEnergy E) (hc : 0 < c)
    (hgap : ∀ n t, 0 ≤ E t - energy (approx w n) t ∧
      E t - energy (approx w n) t ≤ G * δ d g N n)
    (hmean : ∀ n, MeanZero (approx w n))
    (hdiv : ∀ n, ∀ ψ : ℝ → Torus → ℝ, Test univ ψ →
      (∫ z, divPair (approx w n) ψ z ∂timeSpace univ) = 0)
    (hres : ∀ φ : Velocity, Test univ φ → SolenoidalTest φ → ∃ D : ℝ,
      ∀ᶠ n in atTop, |∫ z, momentumPair (approx w n) φ z ∂timeSpace univ| ≤ D * δ d g N n)
    (hpeak : ∀ t, 0 < E t → HasPeaks (B N) (L d g N) w t)
    (hs : ∀ t, 0 < E t → ∀ᶠ n in atTop,
      CurlOff {x | flatDist x x₀ ≤ 3 / 4 * (c * √(E t))} (approx w n t)) :
    Profile E (limitField w) ∧
      ∀ t, curlSupport (limitField w t) ⊆ closure {x | flatDist x x₀ < c * √(E t)} := by
  exact localized_of_increments (dw := fun i n t => partialSlice i (w n t))
    hE hc (B_tendsto N) (Eventually.of_forall (L_pos hd g N)) (δ_ratio_zero hd hg N)
    (fun n => (h n).continuous.measurable) (summable_velocity h hd hg hC)
    (summable_partial h hd hg) (weak_partial fun n => (h n).smooth) hC.le
    (Eventually.of_forall fun n => (h n).two) (G := G) (by simpa only [B_mul_L] using hgap)
    hmean hdiv (by simpa only [B_mul_L] using hres) hpeak hs

end IncrementBounds
end CriticalNS.Scheme
