module

public import Hexagon.DampedSingleGate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 非负能量平方根的全直线估计与闭区间端点反例。只在全直线使用导数对称控制。 -/

@[expose] public section
noncomputable section
namespace Hexagon

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real ContDiff

variable {E : ℝ → ℝ} {K T : ℝ}

theorem sqrt_increment (he : ∀ t, 0 ≤ E t) (hd : Differentiable ℝ E) (hK : 0 < K)
    (hl : ∀ x y, |deriv E y - deriv E x| ≤ K * |y-x|) (x y : ℝ) :
    √(E y) ≤ √(E x) + √(K/2) * |y-x| := by
  have h := Scale.quadratic_upper hd hl x (y-x)
  rw [add_sub_cancel] at h
  have hk : 0 < K/2 := half_pos hK
  have hg : |deriv E x| ≤ 2*√(E x)*√(K/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (he x),Real.sq_sqrt hk.le]
    exact (Scale.glaeser he hd hK hl x).trans_eq (by ring)
  refine Real.sqrt_le_iff.mpr ⟨by positivity,h.trans ?_⟩
  have hi := (le_abs_self (deriv E x * (y-x))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hg (abs_nonneg _)))
  rw [add_sq,Real.sq_sqrt (he x),mul_pow,Real.sq_sqrt hk.le,sq_abs]
  linarith only [hi]

theorem sqrt_lipschitz (he : ∀ t, 0 ≤ E t) (hd : Differentiable ℝ E) (hK : 0 < K)
    (hl : ∀ x y, |deriv E y - deriv E x| ≤ K * |y-x|) :
    LipschitzWith ⟨√(K/2), Real.sqrt_nonneg _⟩ (fun t => √(E t)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  have hx := sqrt_increment he hd hK hl x y
  have hy := sqrt_increment he hd hK hl y x
  rw [abs_sub_comm y x] at hx
  change -(√(K/2) * |x-y|) ≤ √(E x) - √(E y) ∧ √(E x) - √(E y) ≤ √(K/2) * |x-y|
  exact ⟨by linarith only [hx],by linarith only [hy]⟩

theorem compact_sqrt_lipschitz (he : ∀ t, 0 ≤ E t) (hd : ContDiff ℝ 2 E)
    (hs : HasCompactSupport E) :
    ∃ L : ℝ≥0, LipschitzWith L (fun t => √(E t)) := by
  have h₁ : ContDiff ℝ 1 (deriv E) := ContDiff.deriv' hd
  obtain ⟨C,hC⟩ := h₁.lipschitzWith_of_hasCompactSupport hs.deriv one_ne_zero
  refine ⟨_,sqrt_lipschitz he (hd.differentiable (by norm_num))
    (show 0 < (C:ℝ)+1 by positivity) ?_⟩
  intro x y
  rw [← Real.dist_eq, ← Real.dist_eq]
  exact (hC.dist_le_mul y x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    dist_nonneg)

theorem sqrt_not_lipschitz_at_endpoint (hT : 0 < T) (L : ℝ≥0) :
    ¬ LipschitzOnWith L Real.sqrt (Icc 0 T) := by
  intro h
  let x := min T (1/((L:ℝ)^2+1))
  have hx : 0 < x := lt_min hT (by positivity)
  have hg : x*((L:ℝ)^2+1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right T _)
  have hr := h.dist_le_mul x ⟨hx.le,min_le_left _ _⟩ 0 (left_mem_Icc.mpr hT.le)
  rw [Real.dist_eq,Real.dist_eq,Real.sqrt_zero,sub_zero,sub_zero,abs_of_pos hx,
    abs_of_nonneg (Real.sqrt_nonneg x)] at hr
  have h₂ := pow_le_pow_left₀ (Real.sqrt_nonneg x) hr 2
  rw [Real.sq_sqrt hx.le,mul_pow] at h₂
  nlinarith only [h₂,mul_le_mul_of_nonneg_right hg hx.le, sq_pos_of_pos hx]

end Hexagon
