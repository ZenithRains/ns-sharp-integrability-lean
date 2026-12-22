module

public import CriticalNS.Vortex.Radius
public import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 从 R² 的全局 Lipschitz 常数导出 R 在整个正集上的相对导数控制。
同一个满测集同时适用于所有层、所有空间点，不要求 √E 在零点可导。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open Radial MeasureTheory
variable {b a c s t g : ℝ} {E : ℝ → ℝ} {K : ℝ≥0}

theorem square_relative_rate {R : ℝ → ℝ} (hr : ∀ t, 0 ≤ R t)
    (hl : LipschitzWith K (fun t => R t ^ 2)) :
    ∀ᵐ t, 0 < R t → DifferentiableAt ℝ R t ∧ |deriv R t| / R t ≤ K / (2 * R t ^ 2) := by
  filter_upwards [hl.ae_differentiableAt_real] with t ht
  intro hp
  have h := ht.hasDerivAt.sqrt (sq_pos_of_pos hp).ne'
  simp only [Real.sqrt_sq (hr _)] at h
  refine ⟨h.differentiableAt,?_⟩
  rw [h.deriv,abs_div,abs_of_pos (by positivity : 0 < 2*R t),div_div, mul_assoc, ← sq]
  have hd := norm_deriv_le_of_lipschitz (x₀ := t) hl
  rw [Real.norm_eq_abs] at hd
  exact div_le_div_of_nonneg_right hd (by positivity)

theorem shellRadius_rate (he : ∀ t, 0 ≤ E t) (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) :
    let R := shellRadius E c b a
    ∀ᵐ t, 0 < R t → DifferentiableAt ℝ R t ∧
      |deriv R t| / R t ≤ c^2 * b^(-(1/2:ℝ)) * K / (2 * R t ^ 2) := by
  let H : ℝ≥0 := ⟨c^2 * b^(-(1/2:ℝ)) * K, by positivity⟩
  intro R
  refine square_relative_rate (K := H) (shellRadius_nonneg hc.le hb ha E) ?_
  exact LipschitzWith.of_dist_le_mul fun s t => by
    rw [Real.dist_eq,Real.dist_eq]
    exact shellRadius_sq_lip he hK hb ha c s t

end CriticalNS.Scale
