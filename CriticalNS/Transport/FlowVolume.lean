/-
Adapted from OpenAI, NavierStokesAndEuler,
Euler/LinearEvolutionDeterminant.lean at f9e8bc5b38b6e212696e8a30e3e91517af887bbd.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for Lean 4.36.0. The coefficient is pointwise, and the evolution
and change of variables lemmas are independent of the flow construction.
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-! 只用变分方程和迹为零证明保体积性。允许任意初始时刻和退化闭区间。 -/

@[expose] public section
namespace CriticalNS.Flow

open Set MeasureTheory
open scoped Matrix.Norms.Elementwise

theorem matrix_det_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ℝ → Matrix ι ι ℝ} {A : Matrix ι ι ℝ} {S : Set ℝ} {t : ℝ}
    (hX : HasDerivWithinAt X (A * X t) S t) :
    HasDerivWithinAt (fun r => (X r).det) (A.trace * (X t).det) S t := by
  let D : ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ :=
    { Matrix.detRowAlternating.toMultilinearMap with cont := continuous_id.matrix_det }
  refine ((D.hasFDerivAt (X t)).comp_hasDerivWithinAt t hX).congr_deriv ?_
  refine (D.linearDeriv_apply (fun i j => X t i j) (fun i j => (A * X t) i j)).trans ?_
  rw [Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((X t).updateRow i ((A * X t) i)).det = A i i * (X t).det
  have hrow : (A * X t) i = ∑ j, A i j • X t j := by
    ext j
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hrow, Matrix.det_updateRow_sum]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem det_deriv {J : ℝ → E →L[ℝ] E} {A : E →L[ℝ] E} {S : Set ℝ} {t : ℝ}
    (hJ : HasDerivWithinAt J (A.comp (J t)) S t) :
    HasDerivWithinAt (fun r => (J r).det)
      (LinearMap.trace ℝ E A.toLinearMap * (J t).det) S t := by
  let b := Module.finBasis ℝ E
  let C : (E →L[ℝ] E) →L[ℝ] Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have hmul : C (A.comp (J t)) = C A * C (J t) :=
    LinearMap.toMatrix_comp b b b A.toLinearMap (J t).toLinearMap
  have hdet (T : E →L[ℝ] E) : (C T).det = T.det := LinearMap.det_toMatrix b T.toLinearMap
  have htr : (C A).trace = LinearMap.trace ℝ E A.toLinearMap :=
    (LinearMap.trace_eq_matrix_trace ℝ b A.toLinearMap).symm
  have h := (C.hasFDerivAt.comp_hasDerivWithinAt t hJ).congr_deriv hmul
  simpa only [Function.comp_apply, hdet, htr] using
    (matrix_det_deriv (X := fun r => C (J r)) (A := C A) h)

theorem det_eq_of_trace_zero {J A : ℝ → E →L[ℝ] E} {S : Set ℝ} (hS : Convex ℝ S)
    (hJ : ∀ r ∈ S, HasDerivWithinAt J ((A r).comp (J r)) S r)
    (htr : ∀ r ∈ S, LinearMap.trace ℝ E (A r).toLinearMap = 0)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) : (J t).det = (J s).det := by
  have hzero (r : ℝ) (hr : r ∈ S) : HasDerivWithinAt (fun u => (J u).det) 0 S r := by
    simpa only [htr r hr, zero_mul] using det_deriv (hJ r hr)
  have h := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hzero
    (fun _ _ => by simp) hs ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h

variable [MeasurableSpace E] [BorelSpace E]

theorem measurePreserving_of_unit_det (μ : Measure E) [μ.IsAddHaarMeasure]
    {F : E → E} {J : E → E →L[ℝ] E} (hbij : Function.Bijective F)
    (hD : ∀ x, HasFDerivAt F (J x) x) (hdet : ∀ x, |(J x).det| = 1) :
    MeasurePreserving F μ μ := by
  have hm : Measurable F := (continuous_iff_continuousAt.mpr fun x =>
    (hD x).continuousAt).measurable
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  have h := lintegral_abs_det_fderiv_eq_addHaar_image μ (hm hs)
    (fun x _ => (hD x).hasFDerivWithinAt) hbij.injective.injOn
  rw [Measure.map_apply hm hs]
  simpa only [hdet, ENNReal.ofReal_one, setLIntegral_one,
    image_preimage_eq s hbij.surjective] using h

/-- 初始时刻 s 与目标时刻 t 的先后顺序不限。 -/
theorem measurePreserving_of_variation (μ : Measure E) [μ.IsAddHaarMeasure]
    {F : E → E} {J A : E → ℝ → E →L[ℝ] E} {S : Set ℝ} {s t : ℝ}
    (hS : Convex ℝ S) (hs : s ∈ S) (ht : t ∈ S) (hbij : Function.Bijective F)
    (hD : ∀ x, HasFDerivAt F (J x t) x)
    (hinit : ∀ x, J x s = ContinuousLinearMap.id ℝ E)
    (hJ : ∀ x r, r ∈ S → HasDerivWithinAt (J x) ((A x r).comp (J x r)) S r)
    (htr : ∀ x r, r ∈ S → LinearMap.trace ℝ E (A x r).toLinearMap = 0) :
    MeasurePreserving F μ μ := by
  refine measurePreserving_of_unit_det μ hbij hD fun x => ?_
  rw [det_eq_of_trace_zero hS (hJ x) (htr x) hs ht, hinit,
    show (ContinuousLinearMap.id ℝ E).det = 1 from LinearMap.det_id, abs_one]

end CriticalNS.Flow
