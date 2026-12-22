module

public import CriticalNS.Correction.ProductTail
public import CriticalNS.Vortex.PrimaryPaths
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 正核的欧氏推前等于环面核测度。尾界对任意可测集合成立。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

variable {h D d r : ℝ}

theorem positiveKernel_measurable : Measurable positiveKernel := by
  have hc : Continuous (Function.uncurry (fun x y : Vec => seed y * decayWeight (x-y) 6)) :=
    (seed_continuous.comp continuous_snd).mul
      ((decayWeight_smooth 6).continuous.comp (continuous_fst.sub continuous_snd))
  exact hc.stronglyMeasurable.integral_prod_right.measurable

theorem actual_push (hh : 0 < h) :
    weightedLaw dx (kernel (positiveSymbol h)) =
      (weightedLaw volume positiveKernel).map (scaledWrap h) := by
  have hm : FiniteSymbol (positiveSymbol h) := actual_kernel.finite hh
  have hp : ∀ x, 0 ≤ kernel (positiveSymbol h) x := actual_kernel.kernel_nonneg hh
  have hw : Measurable (scaledWrap h) :=
    (wrap_continuous.comp (continuous_id.const_smul h)).measurable
  let _ : IsFiniteMeasure (weightedLaw dx (kernel (positiveSymbol h))) :=
    ⟨by rw [weightedLaw_univ ((hm.smooth_kernel.memLp 1).integrable le_rfl) hp]
        exact ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure (weightedLaw volume positiveKernel) :=
    ⟨by rw [weightedLaw_univ kernel_integrable (fun z => (kernel_pos z).le)]
        exact ENNReal.ofReal_lt_top⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hw.aemeasurable f.continuous.aestronglyMeasurable,
    integral_weightedLaw hm.smooth_kernel.continuous.measurable hp,
    integral_weightedLaw positiveKernel_measurable (fun z => (kernel_pos z).le)]
  exact hm.real_transfer kernel_integrable (a := h) (fun _ => rfl) f.continuous

theorem positive_set_integral (hh : 0 < h) {s : Set Torus} (hs : MeasurableSet s) :
    (∫ x in s, kernel (positiveSymbol h) x ∂dx) =
      ∫ y in (scaledWrap h) ⁻¹' s, positiveKernel y := by
  have hm : FiniteSymbol (positiveSymbol h) := actual_kernel.finite hh
  have hw : Measurable (scaledWrap h) :=
    (wrap_continuous.comp (continuous_id.const_smul h)).measurable
  have he := congrArg (fun μ : Measure Torus => μ s) (actual_push hh)
  rw [Measure.map_apply hw hs] at he
  have hi {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {A : Set X}
      (hf : Integrable f μ) (hp : ∀ x, 0 ≤ f x) (ha : MeasurableSet A) :
      (weightedLaw μ f A).toReal = ∫ x in A, f x ∂μ := by
    rw [weightedLaw,withDensity_apply _ ha,← ofReal_integral_eq_lintegral_ofReal
      hf.integrableOn (ae_of_all _ hp), ENNReal.toReal_ofReal (integral_nonneg hp)]
  rw [← hi ((hm.smooth_kernel.memLp 1).integrable le_rfl) (show ∀ x, 0 ≤ kernel (positiveSymbol h) x from actual_kernel.kernel_nonneg hh) hs, he,
    hi kernel_integrable (fun z => (kernel_pos z).le) (hw hs)]

theorem positive_tail (hh : 0 < h) (hr : 0 < r) {s : Set Torus} (hs : MeasurableSet s)
    (hsep : ∀ x ∈ s, h*r ≤ flatDist x 0) :
    (∫ x in s, kernel (positiveSymbol h) x ∂dx) ≤ upperMass * tailCost / r^11 := by
  rw [positive_set_integral hh hs]
  apply le_trans _ (positiveKernel_tail hr)
  refine integral_mono_measure (Measure.restrict_mono ?_ le_rfl)
    (ae_of_all _ fun z => (kernel_pos z).le) kernel_integrable.integrableOn
  intro z hz
  have hle := flatDist_scaledWrap_le hh z 0
  rw [show scaledWrap h 0 = 0 by simp [scaledWrap, wrap_zero],dist_zero_right] at hle
  exact le_of_mul_le_mul_left ((hsep _ hz).trans hle) hh

end CriticalNS.Scheme
