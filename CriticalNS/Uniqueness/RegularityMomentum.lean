module

public import CriticalNS.Uniqueness.RegularityFlux
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! 仅用弱方程作时空张量积测试。对空间测试积分后的时间函数可积，
无需为逐时刻选取的空间弱梯度附加联合可测性。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Regularity

open MeasureTheory Filter CriticalNS.Fourier Set
open scoped ENNReal Topology Real RealInnerProductSpace ContDiff

variable {u : Velocity} {w : Slice} {p q M U N : ℝ} {ψ : ℝ → ℝ}

def directionalValue (f w : Slice) (j : Axis) (x : Torus) : ℝ :=
  ⟪f x,partialSlice j (partialSlice j w) x⟫ + ⟪flux f j x,partialSlice j w x⟫

theorem momentum_product (u : Velocity) (hψ : average ψ) (hw : SmoothSlice w)
    (t : ℝ) (x : Torus) :
    momentumPair u (fun s y => ψ s • w y) (t,x) =
      deriv ψ t * ⟪u t x,w x⟫ + ψ t * ∑ j, directionalValue (u t) w j x := by
  have hd (i : Axis) : deriv (fun s => ψ s * w x i) t = deriv ψ t * w x i :=
    (((hψ.1.differentiable (by simp)) t).hasDerivAt.mul_const _).deriv
  simp only [momentumPair,PiLp.smul_apply,smul_eq_mul,hd,laplacianX,
    partialX_const_mul (hw _),partialX_const_mul ((hw _).partialX _),
    directionalValue,inner_coords,partialSlice_apply,show ∀ (f : Slice) (j : Axis) (x : Torus), flux f j x = f x j • f x from fun _ _ _ => rfl]
  simp only [← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i => u t x i * partialX j (partialX j (fun y => w y i)) x +
      (u t x j * u t x i) * partialX j (fun y => w y i) x)]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add,add_assoc,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ => by ring)

theorem momentum_integral (hψ : average ψ) (hw : SmoothSlice w)
    (t : ℝ) (hf : Integrable (u t) dx) (hi : ∀ j, Integrable (flux (u t) j) dx) :
    (∫ x, momentumPair u (fun s y => ψ s • w y) (t,x) ∂dx) =
      deriv ψ t * pair (u t) w + ψ t * ∑ j, directionalPair (u t) w j := by
  have h₁ (j : Axis) := integrable_pair hf (smooth_partialSlice (smooth_partialSlice hw j) j)
  have h₂ (j : Axis) := integrable_pair (hi j) (smooth_partialSlice hw j)
  have h₃ (j : Axis) : Integrable (directionalValue (u t) w j) dx := (h₁ j).add (h₂ j)
  simp_rw [momentum_product u hψ hw]
  rw [integral_add ((integrable_pair hf hw).const_mul _)
      ((integrable_finsetSum _ (fun j _ => h₃ j)).const_mul _),
    integral_const_mul,integral_const_mul,integral_finsetSum _ (fun j _ => h₃ j)]
  congr 2
  exact Finset.sum_congr rfl fun j _ => integral_add (h₁ j) (h₂ j)

theorem average.integral_estimate (hψ : average ψ)
    {A F : ℝ → ℝ} (ha : Continuous A) (hf : Integrable F) (he : (∫ t, F t) = 0)
    (hb : ∀ t, |F t - deriv ψ t * A t| ≤ ψ t * M) :
    |∫ t, deriv ψ t * A t| ≤ M := by
  have hi : Integrable (fun t => deriv ψ t * A t) :=
    ((hψ.1.continuous_deriv (by simp)).mul ha).integrable_of_hasCompactSupport
      (hψ.2.1.deriv.mul_right (f' := A))
  have hi' := (hψ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hψ.2.1).mul_const M
  have h := norm_integral_le_of_norm_le (f := fun t => F t - deriv ψ t * A t) hi'
    (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using hb t)
  rwa [integral_sub hf hi,he,zero_sub,norm_neg,Real.norm_eq_abs,integral_mul_const,
    hψ.2.2.2,one_mul] at h

theorem temporal_pair_le (hu : SolvesOn univ u) (hpq : Real.HolderConjugate p q)
    (hc : ContinuousLp (2*p) u)
    (hU : ∀ t, (eLpNorm (u t) (ENNReal.ofReal (2*p)) dx).toReal ≤ U)
    (hM : ∀ t, gradientControl p M (u t)) (hw : SmoothSlice w) (hd : divergenceX w = 0)
    (hN : ∀ j, (eLpNorm (partialSlice j w) (ENNReal.ofReal q) dx).toReal ≤ N)
    (x y : ℝ) : |pair (u y) w - pair (u x) w| ≤ 3*(U^2+M)*N*|y-x| := by
  have hp : 1 ≤ 2*p := by linarith [hpq.lt]
  have hp₁ : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hpq.lt.le
  have hp₂ : 1 ≤ ENNReal.ofReal (2*p) := by simpa using ENNReal.ofReal_le_ofReal hp
  refine tested_lip (continuous_pair hc hp hw) (fun ψ hψ => ?_) x y
  obtain ⟨hi,he⟩ := hu.momentum _ (hψ.test_vector hw) (test_solenoidal _ hw hd)
  rw [timeSpace,Measure.restrict_univ] at hi he
  rw [integral_prod _ hi] at he
  apply hψ.integral_estimate (continuous_pair hc hp hw) hi.integral_prod_left he
  intro t
  rw [momentum_integral hψ hw t ((hc.memLp t).integrable hp₂)
    (fun j => (flux_mem hpq.pos (hc.memLp t) j).integrable hp₁),add_sub_cancel_left,
    abs_mul,abs_of_nonneg (hψ.2.2.1 t)]
  exact mul_le_mul_of_nonneg_left (directions_le hpq (hc.memLp t) (hU t) (hM t) hw hN) (hψ.2.2.1 t)

end CriticalNS.Regularity
