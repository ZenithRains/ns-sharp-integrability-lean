module

public import CriticalNS.Transport.Hill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 两分量乘积差的积分界。仅被积分的两个因子要求 L¹ 可积。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
theorem product_perturbation {u v f g : X → ℝ} {A B : ℝ}
    (hu : AEStronglyMeasurable u μ) (hg : AEStronglyMeasurable g μ)
    (hv : Integrable v μ) (hf : Integrable f μ)
    (ha : ∀ᵐ x ∂μ, |u x - f x| ≤ A) (hb : ∀ᵐ x ∂μ, |v x - g x| ≤ B) :
    Integrable (fun x => u x * v x - f x * g x) μ ∧
      (∫ x, |u x * v x - f x * g x| ∂μ) ≤
        A * (∫ x, |v x| ∂μ) + B * (∫ x, |f x| ∂μ) := by
  have hdom : Integrable (fun x => A * |v x| + B * |f x|) μ :=
    (hv.abs.const_mul A).add (hf.abs.const_mul B)
  have hmeas : AEStronglyMeasurable (fun x => u x * v x - f x * g x) μ :=
    (hu.mul hv.aestronglyMeasurable).sub (hf.aestronglyMeasurable.mul hg)
  have hbound : ∀ᵐ x ∂μ, |u x * v x - f x * g x| ≤ A * |v x| + B * |f x| := by
    filter_upwards [ha, hb] with x hxa hxb
    calc |u x * v x - f x * g x|
        = |(u x - f x) * v x + (v x - g x) * f x| := by ring_nf
      _ ≤ |(u x - f x) * v x| + |(v x - g x) * f x| := abs_add_le _ _
      _ = |u x - f x| * |v x| + |v x - g x| * |f x| := by rw [abs_mul, abs_mul]
      _ ≤ A * |v x| + B * |f x| :=
          add_le_add (mul_le_mul_of_nonneg_right hxa (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hxb (abs_nonneg _))
  have hint : Integrable (fun x => u x * v x - f x * g x) μ :=
    hdom.mono' hmeas (hbound.mono fun _ hx => by rwa [Real.norm_eq_abs])
  refine ⟨hint, ?_⟩
  calc (∫ x, |u x * v x - f x * g x| ∂μ)
      ≤ ∫ x, (A * |v x| + B * |f x|) ∂μ := integral_mono_ae hint.abs hdom hbound
    _ = (∫ x, A * |v x| ∂μ) + ∫ x, B * |f x| ∂μ :=
        integral_add (hv.abs.const_mul A) (hf.abs.const_mul B)
    _ = A * (∫ x, |v x| ∂μ) + B * (∫ x, |f x| ∂μ) := by
        rw [integral_const_mul, integral_const_mul]

end CriticalNS.Hill
