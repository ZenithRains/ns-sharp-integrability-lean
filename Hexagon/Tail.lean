module

public import Mathlib.Basic.Real.Basic

public section
namespace Hexagon

/-- Scalar last step of (4.12) at a fixed time.
D is intended to be the superlevel volume. The hypotheses still require
a geometric peak, an L² remainder estimate and a measure argument. -/
theorem noWeakThreeBoundOfPeaks
    (D : ℝ → ℝ) (level volume : ℕ → ℝ)
    (positive : ∀ n, 0 < level n)
    (survival : ∃ N, ∀ n ≥ N, volume n / 2 ≤ D (level n))
    (growth : ∀ M : ℝ, ∀ N : ℕ, ∃ n ≥ N, M < level n ^ 3 * (volume n / 2)) :
    ¬ ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ^ 3 * D r ≤ C := by
  rintro ⟨C, bound⟩
  obtain ⟨N, hN⟩ := survival
  obtain ⟨n, hn, hlarge⟩ := growth C N
  exact (not_lt_of_ge (bound _ (positive n)))
    (lt_of_lt_of_le hlarge
      (mul_le_mul_of_nonneg_left (hN n hn) (pow_nonneg (positive n).le 3)))

end Hexagon
