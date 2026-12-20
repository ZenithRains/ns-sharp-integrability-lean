module

public import Hexagon.MomentInterpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 修正梯度的 L¹ 与 L² 插值。指数等式不需 γ 的取值范围。
与 1/(2p) 比较只需 γ≤1/2，p=1 处余量为零。 -/
@[expose] public section
noncomputable section
namespace Hexagon

open MeasureTheory
open scoped Real

variable {b C K p γ : ℝ}

def correctionExponent (p γ : ℝ) := 1/2 - (2 - 3*γ)*(1-1/p)

theorem correction_interpolation (hb : 0 < b) (hc : 0 ≤ C) (hk : 0 ≤ K) (p γ : ℝ) :
    let a := 2/p - 1
    (C * √b)^a * (K * b^((3*γ-1)/2))^(1-a) =
      C^a * K^(1-a) * b^(correctionExponent p γ) := by
  intro a
  rw [Real.mul_rpow hc (Real.sqrt_nonneg b), Real.sqrt_eq_rpow, ← Real.rpow_mul hb.le,
    Real.mul_rpow hk (Real.rpow_nonneg hb.le _), ← Real.rpow_mul hb.le,
    mul_mul_mul_comm, ← Real.rpow_add hb]
  have he : (1/2)*a + (3*γ-1)/2*(1-a) = correctionExponent p γ := by
    unfold correctionExponent a
    ring
  rw [he]

theorem correction_margin (p γ : ℝ) :
    1/(2*p) - correctionExponent p γ = (3/2-3*γ)*(1-1/p) := by
  unfold correctionExponent
  rw [div_mul_eq_div_div]
  ring

theorem correctionExponent_le (hp : 1 ≤ p) (hg : γ ≤ 1/2) : correctionExponent p γ ≤ 1/(2*p) := by
  rw [← sub_nonneg,correction_margin]
  exact mul_nonneg (by linarith) (sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hp)).mpr hp))

theorem correction_gradient {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hb : 0 < b) (hc : 0 ≤ C) (hk : 0 ≤ K) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hn : ∀ᵐ x ∂μ, 0 ≤ f x) (hf : Integrable f μ) (hg : Integrable (fun x => f x ^ 2) μ)
    (ha : (∫ x, f x ∂μ) ≤ C * √b) (hd : (∫ x, f x ^ 2 ∂μ) ≤ (K * b^((3*γ-1)/2)) ^ 2) :
    let a := 2/p - 1
    (∫ x, f x ^ p ∂μ) ^ (1/p) ≤ C^a * K^(1-a) * b^(correctionExponent p γ) :=
  (moment_interp_one_two hp hp' hn hf hg (by positivity) ha hd).trans_eq
    (correction_interpolation hb hc hk p γ)

end Hexagon
