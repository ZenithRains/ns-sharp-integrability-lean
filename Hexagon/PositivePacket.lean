module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! 第 2 节正带限包络的一维因子。指数加权区间的 Fourier 变换在实轴处处非零。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory

def packet (t : ℝ) : ℂ :=
  ∫ s in (0:ℝ)..1, Complex.exp ((1 + Complex.I*t) * s)

theorem packet_bounds (t : ℝ) :
    (Real.exp 1-1)^2 / (1+t^2) ≤ ‖packet t‖^2 ∧
    ‖packet t‖^2 ≤ (Real.exp 1+1)^2 / (1+t^2) := by
  set c : ℂ := 1 + Complex.I * t
  have hnorm_c : ‖c‖ ^ 2 = 1 + t ^ 2 := by
    rw [Complex.sq_norm]
    simp [c, Complex.normSq_apply]
    ring
  have hc : c ≠ 0 := by
    intro h
    have h0 : ‖c‖ ^ 2 = 0 := by simp [h]
    linarith [sq_nonneg t, hnorm_c]
  have hp : packet t = (Complex.exp c - 1) / c := by
    unfold packet
    change (∫ s in (0 : ℝ)..1, Complex.exp (c * s)) = (Complex.exp c - 1) / c
    rw [integral_exp_mul_complex hc]
    simp
  have hnorm_p : ‖packet t‖ ^ 2 = ‖Complex.exp c - 1‖ ^ 2 / (1 + t ^ 2) := by
    rw [hp, norm_div, div_pow, hnorm_c]
  have hexp : ‖Complex.exp c‖ = Real.exp 1 := by
    rw [Complex.norm_exp]
    simp [c]
  have hlow1 : Real.exp 1 - 1 ≤ ‖Complex.exp c - 1‖ := by
    have h := norm_sub_norm_le (Complex.exp c) (1 : ℂ)
    simpa [hexp] using h
  have hhigh1 : ‖Complex.exp c - 1‖ ≤ Real.exp 1 + 1 := by
    have h := norm_sub_le (Complex.exp c) (1 : ℂ)
    simpa [hexp] using h
  have hexp_ge : 0 ≤ Real.exp 1 - 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hnn : 0 ≤ ‖Complex.exp c - 1‖ := norm_nonneg _
  have hlow2 : (Real.exp 1 - 1) ^ 2 ≤ ‖Complex.exp c - 1‖ ^ 2 := by
    nlinarith
  have hhigh2 : ‖Complex.exp c - 1‖ ^ 2 ≤ (Real.exp 1 + 1) ^ 2 := by
    nlinarith
  rw [hnorm_p]
  have hdenom : 0 ≤ 1 + t ^ 2 := by positivity
  exact ⟨div_le_div_of_nonneg_right hlow2 hdenom, div_le_div_of_nonneg_right hhigh2 hdenom⟩

theorem packet_pow_bounds (t : ℝ) (n : ℕ) :
    (Real.exp 1-1)^(2*n) / (1+t^2)^n ≤ (‖packet t‖^2)^n ∧
    (‖packet t‖^2)^n ≤ (Real.exp 1+1)^(2*n) / (1+t^2)^n := by
  obtain ⟨h₀,h₁⟩ := packet_bounds t
  rw [pow_mul, pow_mul, ← div_pow, ← div_pow]
  exact ⟨pow_le_pow_left₀ (by positivity) h₀ n, pow_le_pow_left₀ (by positivity) h₁ n⟩


end Hexagon.Positive
