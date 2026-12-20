module

public import Hexagon.Radius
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
namespace Hexagon.Scale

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


theorem shellCut_rate (he : ∀ t, 0 ≤ E t) (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧
    let R := shellRadius E c b a
    ∀ᵐ t, 0 < R t → ∀ n : ℕ, ∀ i j : ℝ, 0 ≤ i → i < j → ∀ x : Torus,
      let f := fun s => layerCut n (b/a) (R s) i j x
      DifferentiableAt ℝ f t ∧
      |deriv f t| ≤ C * (beta n + j*zeta n) / ((j-i)*zeta n) *
        (c^2 * b^(-(1/2:ℝ)) * K / (2 * R t ^ 2)) := by
  obtain ⟨C,hC,hd⟩ := profile_rate
  refine ⟨C,hC,?_⟩
  intro R
  filter_upwards [shellRadius_rate he hK hc hb ha] with t ht
  intro hp n i j hi hij x
  obtain ⟨hr,hv⟩ := ht hp
  have h := layerCut_time n hi hij (div_pos hb ha).le hC hd hr.hasDerivAt hp x
  have hj : 0 < j := hi.trans_lt hij
  have hβ := (show (0:ℝ) < 1/2 by norm_num).trans_le (beta_mem n).1
  have hz := zeta_pos n
  have hw := sub_pos.mpr hij
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left hv (by positivity))⟩


end Hexagon.Scale
