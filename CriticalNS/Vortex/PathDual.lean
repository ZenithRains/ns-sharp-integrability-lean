module

public import CriticalNS.Vortex.PrimaryPaths
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-! 平移平均的对偶配对。测试函数向前平移，起点密度向后平移。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [Measure.IsAddRightInvariant μ]
theorem path_dual {m f : X → ℝ} (hm : Continuous m) (hf : Continuous f) :
    (∫ z, (∫ y, m (z-y) ∂ν) * f z ∂μ) =
      ∫ x, m x * (∫ y, f (x+y) ∂ν) ∂μ := by
  have h1 : Integrable (Function.uncurry fun z y : X => m (z - y) * f z) (μ.prod ν) :=
    (Continuous.mul (hm.comp (continuous_fst.sub continuous_snd)) (hf.comp continuous_fst)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (Function.uncurry fun x y : X => m x * f (x + y)) (μ.prod ν) :=
    (Continuous.mul (hm.comp continuous_fst) (hf.comp (continuous_fst.add continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap h1, integral_integral_swap h2]
  congr 1
  funext y
  rw [← integral_add_right_eq_self (fun z => m (z - y) * f z) y]
  simp [add_sub_cancel_right]

open Pulse Chart

theorem path_dual_physical {D : ℝ} (hD : 0 < D) (ℓ : ℝ) (e : Dir)
    {m f : Torus → ℝ} (hm : Continuous m) (hf : Continuous f) :
    (∫ z, pathMean (pathLaw D ℓ e) m z * f z ∂boxVolume D⁻¹) =
      ∫ x, m x * (c₂⁻¹ * ∫ s, primarySq s * f (x + shift D ℓ e s)) ∂boxVolume D⁻¹ := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  have hx (x : Torus) : (∫ y, f (x+y) ∂pathLaw D ℓ e) =
      c₂⁻¹ * ∫ s, primarySq s * f (x + shift D ℓ e s) :=
    integral_densityLaw (shift_continuous D ℓ e).measurable primarySq_measurable primarySq_nonneg
      c₂_pos (f := fun y => f (x+y)) (hf.comp (continuous_const.add continuous_id)).stronglyMeasurable
  rw [integral_boxVolume (inv_pos.mpr hD), integral_boxVolume (inv_pos.mpr hD)]
  simp_rw [← hx]
  exact congrArg (fun z => _ * z) (path_dual hm hf)

end CriticalNS.Scheme
