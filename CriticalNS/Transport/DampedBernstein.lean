module

public import CriticalNS.Foundation.KernelYoung
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 有限带宽函数的局部加权 Bernstein 界

在 x 估计导数只使用以 x 为中心的多项式增长上界。允许低通尺度 r
小于包络慢变尺度 h，常数直接使用对应欧氏逆变换的带权矩。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus

theorem weighted_bernstein {r h A : ℝ} {p : ℕ} {f : Torus → ℝ}
    (hr : 0 < r) (hh : r ≤ h) (hf : SmoothScalar f)
    (hcut : scalarMultiplier (lowSymbol r) f = f) (hA : 0 ≤ A) (x : Torus)
    (hb : ∀ y, |f y| ≤ (1 + flatDist x y / h) ^ p * A) (l : List Axis) :
    r ^ l.length * |partials l f x| ≤ kernelMoment (derivsProfile l lowProfile) p * A := by
  let K := partials l (kernel (lowSymbol r))
  have hK : Continuous K := ((finite_lowSymbol hr).smooth_kernel.partials l).continuous
  have heq : partials l f x = ∫ y, K (x-y) * f y ∂dx := by
    conv_lhs => rw [← hcut]
    unfold K
    rw [(finite_lowSymbol hr).partialXs_scalar, (finite_lowSymbol hr).partialXs_kernel,
      ((finite_lowSymbol hr).derivs l).scalar_eq_integral
        (hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have hc : Continuous (fun y => |K (x-y)| * (1 + flatDist (x-y) 0 / r) ^ p) :=
    (hK.comp (continuous_const.sub continuous_id)).abs.mul
      ((continuous_const.add (((continuous_flatDist 0).comp
        (continuous_const.sub continuous_id)).div_const r)).pow p)
  have hi := (hc.integrable_of_hasCompactSupport (μ := dx) (.of_compactSpace _)).mul_const A
  rw [mul_comm, ← le_div_iff₀ (pow_pos hr _), mul_div_right_comm]
  calc
    |partials l f x| ≤ (∫ z, |K z| * (1 + flatDist z 0 / r) ^ p ∂dx) * A := by
      rw [heq, ← Real.norm_eq_abs, ← integral_reflect (fun z => |K z| *
        (1 + flatDist z 0 / r) ^ p) x, ← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hi ?_)
      filter_upwards with y
      have hd : flatDist (x-y) 0 = flatDist x y := by
        simpa only [sub_self] using flatDist_sub x y y
      rw [Real.norm_eq_abs, abs_mul, hd, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hb y).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ _) hA)) (abs_nonneg _)
      · exact add_nonneg zero_le_one (div_nonneg (flatDist_nonneg _ _) (hr.le.trans hh))
      · exact add_le_add_right (div_le_div_of_nonneg_left (flatDist_nonneg _ _) hr hh) _
    _ ≤ _ := mul_le_mul_of_nonneg_right (weighted_partialXs_low hr p l) hA

/-- 频率按 h 归一后半径为 Q 时，低通再生使用长度 h/Q。 -/
theorem reproduced_of_bound {h Q : ℝ} {f : Torus → ℝ}
    (hh : 0 < h) (hQ : 0 < Q) (hf : SmoothScalar f)
    (hband : ∀ k, Q < ‖scaledFrequency h k‖ → mFourierCoeff (fun x => (f x : ℂ)) k = 0) :
    scalarMultiplier (lowSymbol (h / Q)) f = f := by
  refine lowSymbol_reproduces (div_pos hh hQ) hf fun k hk => hband k ?_
  have heq : ‖scaledFrequency (h / Q) k‖ = ‖scaledFrequency h k‖ / Q := by
    rw [norm_scaledFrequency (div_pos hh hQ).le, norm_scaledFrequency hh.le]
    ring
  rw [heq, lt_div_iff₀ hQ, one_mul] at hk
  exact hk

theorem weighted_bernstein_band {h Q A : ℝ} {p : ℕ} {f : Torus → ℝ}
    (hh : 0 < h) (hQ : 1 ≤ Q) (hf : SmoothScalar f)
    (hband : ∀ k, Q < ‖scaledFrequency h k‖ → mFourierCoeff (fun x => (f x : ℂ)) k = 0)
    (hA : 0 ≤ A) (x : Torus) (hb : ∀ y, |f y| ≤ (1 + flatDist x y / h) ^ p * A)
    (l : List Axis) :
    h ^ l.length * |partials l f x| ≤
      Q ^ l.length * kernelMoment (derivsProfile l lowProfile) p * A := by
  have hQ' := zero_lt_one.trans_le hQ
  have h₁ := weighted_bernstein (div_pos hh hQ') (div_le_self hh.le hQ) hf
    (reproduced_of_bound hh hQ' hf hband) hA x hb l
  have h₂ := mul_le_mul_of_nonneg_left h₁ (pow_pos hQ' l.length).le
  rwa [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hQ'.ne', ← mul_assoc] at h₂

end CriticalNS.Fourier
