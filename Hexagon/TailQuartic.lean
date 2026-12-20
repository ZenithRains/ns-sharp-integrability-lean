module

public import Hexagon.TailSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 原参数下增量的统一矩增长。四次多项式在 3a/b 取到上界。
σ>0 将 m^k 与求和损失从主指数里分开。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Tail

open Scale
open scoped Real

variable {a b x d g c ε σ θ : ℝ} {N n : ℕ}

theorem quartic_max (ha : 0 ≤ a) (hb : 0 < b) (hx : 0 ≤ x) :
    a*x^3 - b/4*x^4 ≤ 27*a^4/(4*b^3) := by
  rw [le_div_iff₀ (by positivity),← sub_nonneg]
  convert (show 0 ≤ (b*x-3*a)^2 * ((b*x)^2+2*a*(b*x)+3*a^2) by positivity) using 1
  ring

theorem quartic_at_max (a : ℝ) (hb : 0 < b) :
    a*(3*a/b)^3 - b/4*(3*a/b)^4 = 27*a^4/(4*b^3) := by
  field_simp
  ring

def startCost (d g : ℝ) (N : ℕ) := |Real.log d| + g*P N

def quarticPrice (g c σ : ℝ) := 27*(1+σ)^4/(4*(g*c)^3)

theorem quarticPrice_pos (hg : 0 < g) (hc : 0 < c) (hσ : 0 ≤ σ) :
    0 < quarticPrice g c σ := by unfold quarticPrice; positivity

theorem log_gain_quartic (hd : 0 < d) (hg : 0 ≤ g) (hg' : g ≤ 2)
    (ha : a ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (he : c*ε ≤ θ) (N n : ℕ) :
    Real.log (gain d g a θ N n) ≤
      startCost d g N + m N n^3 - (g*c*ε)/4*m N n^4 := by
  have hx := m_nonneg N n
  have hz : θ * Real.log d ≤ |Real.log d| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hθ).trans
      (mul_le_of_le_one_left (abs_nonneg _) hθ')
  have hu := mul_le_of_le_one_right (show 0 ≤ g*P N from mul_nonneg hg (sq_nonneg _)) hθ'
  have h₁ := mul_le_mul_of_nonneg_right ha (pow_nonneg hx 3)
  have h₂ := mul_le_mul_of_nonneg_right hg' (mul_nonneg hθ (pow_nonneg hx 3))
  have h₃ := mul_le_mul_of_nonneg_left he (mul_nonneg hg (pow_nonneg hx 4))
  have h₄ := mul_nonneg (mul_nonneg hg hθ) (sq_nonneg (m N n))
  rw [gain_log hd,startCost,show P (m N n) =
    m N n^4/4 - m N n^3/2 + m N n^2/4 by unfold P; ring]
  linarith

theorem log_gain_uniform (hd : 0 < d) (hg : 0 < g) (hg' : g ≤ 2) (hc : 0 < c)
    (hε : 0 < ε) (hσ : 0 ≤ σ) (ha : a ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (he : c*ε ≤ θ) (hm : 1 ≤ m N n) :
    Real.log (gain d g a θ N n) ≤
      startCost d g N - σ*m N n + quarticPrice g c σ / ε^3 := by
  refine (log_gain_quartic hd hg.le hg' ha hθ hθ' he N n).trans ?_
  have h := quartic_max (by positivity : 0 ≤ 1+σ)
    (by positivity : 0 < g*c*ε) (m_nonneg N n)
  rw [mul_pow (g*c), ← mul_assoc 4, div_mul_eq_div_div] at h
  have hs := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hm (by decide : 1 ≤ 3)) hσ
  rw [pow_one] at hs
  unfold quarticPrice
  linarith

open MeasureTheory
open scoped ENNReal

theorem quartic_series_bound {w : ℕ → Velocity} {p C k : ℝ}
    (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hg' : g ≤ 2) (hc : 0 < c)
    (hε : 0 < ε) (hσ : 0 < σ) (ha : a ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (he : c*ε ≤ θ) (hC : 0 ≤ C) (hp : 1 ≤ p)
    (hw : ∀ n, ContinuousLp p (w n))
    (hb : ∀ n t, (eLpNorm (w n t) (ENNReal.ofReal p) dx).toReal ≤
      C * m N n^k * gain d g a θ N n) (t : ℝ) :
    MemLp (limitField w t) (ENNReal.ofReal p) dx ∧
    (eLpNorm (limitField w t) (ENNReal.ofReal p) dx).toReal ≤
      seriesCost N k σ (C*Real.exp (startCost d g N)) *
        Real.exp (quarticPrice g c σ / ε^3) := by
  refine series_bound hN hσ hp hw (fun n t => (hb n t).trans ?_) t
  have h := Real.exp_le_exp.mpr (log_gain_uniform hd hg hg' hc hε hσ.le ha hθ hθ' he
    (m_ge_one hN n))
  rw [Real.exp_log (gain_pos hd _ _ _ _ _),Real.exp_add,sub_eq_add_neg,
    Real.exp_add,← neg_mul] at h
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg hC
    (Real.rpow_nonneg (m_nonneg N n) k))).trans_eq ?_
  unfold polyWeight
  ring

end Hexagon.Tail
