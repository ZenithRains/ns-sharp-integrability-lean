module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import CriticalNS.Foundation.BandMultipliers
public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Foundation.TorusFourier
public import CriticalNS.Foundation.VectorCalculus
public import CriticalNS.Scales.Exponents
public import CriticalNS.Scales.Regimes
public import CriticalNS.Transport.DampedJets
public import CriticalNS.Transport.HillVortex
public import CriticalNS.Transport.PulseInteraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial Vortex Kernels, Spherical Mass Integrals, and Scaled Convolution Averages

Monograph chapter `CriticalNS.Transport.HillAveraging` consolidating 10 topological layer sections.
-/

public section
noncomputable section

section Shard_RadialKernel

/-! Smoothing estimates use only local properties of the kernel; the construction explicitly selects dilations of a single radial function. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Function Metric

structure Kernel where
  rOut : ℝ
  rOut_pos : 0 < rOut
  raw : Vec → ℝ
  smooth : ContDiff ℝ ∞ raw
  nonneg : ∀ x, 0 ≤ raw x
  support_eq : support raw = ball 0 rOut

@[expose] def ofBump (B : ContDiffBump (0 : Vec)) : Kernel where
  rOut := B.rOut
  rOut_pos := B.rOut_pos
  raw := B
  smooth := B.contDiff
  nonneg := fun _ => B.nonneg
  support_eq := B.support_eq

namespace Kernel

variable (K : Kernel) {μ : Measure Vec}

@[expose] def normed (μ : Measure Vec) (x : Vec) := K.raw x / (∫ y, K.raw y ∂μ)

theorem nonneg_normed (x : Vec) : 0 ≤ K.normed μ x :=
  div_nonneg (K.nonneg x) (integral_nonneg K.nonneg)

theorem contDiff_normed {n : ℕ∞} : ContDiff ℝ n (K.normed μ) :=
  (K.smooth.of_le (by simp)).div_const _

theorem continuous_normed : Continuous (K.normed μ) :=
  K.smooth.continuous.div_const _

theorem compact : HasCompactSupport K.raw := by
  rw [HasCompactSupport, tsupport, K.support_eq, closure_ball _ K.rOut_pos.ne']
  exact isCompact_closedBall _ _

theorem hasCompactSupport_normed : HasCompactSupport (K.normed μ) :=
  K.compact.comp_left (g := fun t => t / (∫ y, K.raw y ∂μ)) (zero_div _)

variable [IsLocallyFiniteMeasure μ]

theorem integrable : Integrable K.raw μ :=
  K.smooth.continuous.integrable_of_hasCompactSupport K.compact

theorem integrable_normed : Integrable (K.normed μ) μ :=
  K.integrable.div_const _

variable [μ.IsOpenPosMeasure]

theorem integral_pos : 0 < ∫ x, K.raw x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg K.nonneg K.integrable, K.support_eq]
  exact measure_ball_pos μ 0 K.rOut_pos

theorem integral_normed : (∫ x, K.normed μ x ∂μ) = 1 := by
  rw [show K.normed μ = fun x => K.raw x / ∫ y, K.raw y ∂μ by rfl,
    integral_div, div_self (K.integral_pos (μ := μ)).ne']

theorem support_normed_eq : support (K.normed μ) = ball 0 K.rOut := by
  ext x
  rw [← K.support_eq, mem_support, mem_support]
  exact ⟨fun h => (div_ne_zero_iff.mp h).1,
    fun h => div_ne_zero h (K.integral_pos (μ := μ)).ne'⟩

end Kernel

private theorem ofBump_normed (B : ContDiffBump (0 : Vec)) (μ : Measure Vec) :
    (ofBump B).normed μ = B.normed μ := rfl

@[expose] def radialShape (x : Vec) : ℝ :=
  (ContDiffBumpBase.ofInnerProductSpace Vec).toFun 2 ((2 : ℝ) • x)

theorem smooth_radialShape : ContDiff ℝ ∞ radialShape := by
  have h := (ContDiffBumpBase.ofInnerProductSpace Vec).smooth
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have hg : ContDiff ℝ ∞ (fun z : Vec => ((2:ℝ), (2:ℝ) • z)) :=
    contDiff_const.prodMk (contDiff_id.const_smul _)
  exact (h.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
    (show ((2:ℝ), (2:ℝ) • x) ∈ Ioi 1 ×ˢ (univ : Set Vec) from
      ⟨by norm_num, mem_univ _⟩))).comp (f := fun z : Vec => ((2:ℝ), (2:ℝ) • z)) x hg.contDiffAt

theorem radialShape_support : support radialShape = ball 0 1 := by
  ext x
  change (2:ℝ) • x ∈ support ((ContDiffBumpBase.ofInnerProductSpace Vec).toFun 2) ↔ _
  rw [(ContDiffBumpBase.ofInnerProductSpace Vec).support 2 (by norm_num),
    mem_ball_zero_iff, mem_ball_zero_iff, norm_smul]
  norm_num

@[expose] def bump {ε : ℝ} (hε : 0 < ε) : Kernel where
  rOut := ε
  rOut_pos := hε
  raw x := radialShape (ε⁻¹ • x)
  smooth := smooth_radialShape.comp (contDiff_id.const_smul ε⁻¹)
  nonneg x := ((ContDiffBumpBase.ofInnerProductSpace Vec).mem_Icc 2 _).1
  support_eq := by
    ext x
    change ε⁻¹ • x ∈ support radialShape ↔ _
    rw [radialShape_support, mem_ball_zero_iff, mem_ball_zero_iff, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hε).le, inv_mul_lt_iff₀ hε, mul_one]

theorem bump_normed_isometry {ε : ℝ} (hε : 0 < ε) (g : Vec ≃ₗᵢ[ℝ] Vec) (x : Vec) :
    (bump hε).normed volume (g x) = (bump hε).normed volume x := by
  unfold Kernel.normed
  congr 1
  change radialShape (ε⁻¹ • g x) = radialShape (ε⁻¹ • x)
  simp [radialShape, ContDiffBumpBase.ofInnerProductSpace, norm_smul]

private theorem integral_bump_raw {ε : ℝ} (hε : 0 < ε) :
    (∫ x, (bump hε).raw x) = ε^3 * ∫ x, radialShape x := by
  simpa [Vec, Axis, bump, smul_eq_mul] using
    Measure.integral_comp_inv_smul_of_nonneg volume radialShape hε.le

@[expose] def unitKernel := bump (ε := 1) zero_lt_one

theorem normed_dilation {ε : ℝ} (hε : 0 < ε) (x : Vec) :
    (bump hε).normed volume x = (ε^3)⁻¹ * unitKernel.normed volume (ε⁻¹ • x) := by
  rw [Kernel.normed, unitKernel, Kernel.normed, integral_bump_raw, integral_bump_raw]
  simp only [bump, one_pow, one_mul, inv_one, one_smul, div_eq_mul_inv, mul_inv]
  ring

private theorem bump_deriv_dilation {ε : ℝ} (hε : 0 < ε) (x h : Vec) :
    fderiv ℝ ((bump hε).normed volume) x h =
      (ε^4)⁻¹ * fderiv ℝ (unitKernel.normed volume) (ε⁻¹ • x) h := by
  have hf : ContDiff ℝ 1 (unitKernel.normed volume) := unitKernel.contDiff_normed (n := 1)
  have hd := ((hf.differentiable one_ne_zero (ε⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul ε⁻¹)).const_smul (ε^3)⁻¹
  rw [show (bump hε).normed volume = (ε^3)⁻¹ • (unitKernel.normed volume ∘
    (fun z : Vec => ε⁻¹ • z)) from funext (normed_dilation hε)]
  rw [hd.fderiv, smul_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul]
  simp only [smul_eq_mul, ← inv_pow]
  ring


end CriticalNS.Hill

end Shard_RadialKernel

section Shard_Tensor

/-! Row divergence of a tensor; directional derivatives and projection commute on all smooth vector fields. -/

namespace CriticalNS

open MeasureTheory Set Filter
open scoped ContDiff

open Fourier

abbrev TensorField := Axis → Axis → Torus → ℝ

@[expose] def SmoothTensor (F : TensorField) : Prop := ∀ i j, SmoothScalar (F i j)

@[expose] def column (F : TensorField) (j : Axis) : Slice := fun x => WithLp.toLp 2 fun i => F i j x

@[expose] def tensorDiv (F : TensorField) : Slice := ∑ j, partialSlice j (column F j)

@[expose] def along (ξ : Vec) (u : Slice) : Slice := ∑ j, ξ j • partialSlice j u

@[expose] def directionalTensor (u : Slice) (ξ : Vec) : TensorField := fun i j x => ξ j * u x i

@[expose] def isotropic (p : Torus → ℝ) : TensorField := fun i j x => Hill.axis i j * p x

variable {u : Slice} {F G : TensorField} {p : Torus → ℝ}

theorem SmoothTensor.sub (hf : SmoothTensor F) (hg : SmoothTensor G) :
    SmoothTensor (F-G) := fun i j => (hf i j).sub (hg i j)

theorem SmoothTensor.column (hf : SmoothTensor F) (j : Axis) : SmoothSlice (column F j) :=
  fun i => hf i j

theorem SmoothTensor.div (hf : SmoothTensor F) : SmoothSlice (tensorDiv F) :=
  smoothSlice_sum _ (fun j _ => smooth_partialSlice (hf.column j) j)

theorem smooth_along (hu : SmoothSlice u) (ξ : Vec) : SmoothSlice (along ξ u) :=
  smoothSlice_sum _ (fun j _ => (smooth_partialSlice hu j).smul (ξ j))

private theorem smooth_directionalTensor (hu : SmoothSlice u) (ξ : Vec) :
    SmoothTensor (directionalTensor u ξ) := fun i _ => contDiff_const.mul (hu i)

private theorem smooth_isotropic (hp : SmoothScalar p) : SmoothTensor (isotropic p) :=
  fun _ _ => contDiff_const.mul hp

theorem tensorDiv_apply (F : TensorField) (x : Torus) (i : Axis) :
    tensorDiv F x i = ∑ j, partialX j (F i j) x := by
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (tensorDiv F x) = _
  rw [tensorDiv, Finset.sum_apply, map_sum]
  rfl

theorem along_apply (ξ : Vec) (u : Slice) (x : Torus) (i : Axis) :
    along ξ u x i = ∑ j, ξ j * partialX j (fun y => u y i) x := by
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (along ξ u x) = _
  rw [along, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, map_smul]; rfl

theorem tensorDiv_sub (hf : SmoothTensor F) (hg : SmoothTensor G) :
    tensorDiv (F-G) = tensorDiv F - tensorDiv G := by
  ext x i
  change tensorDiv (F-G) x i = tensorDiv F x i - tensorDiv G x i
  rw [tensorDiv_apply, tensorDiv_apply, tensorDiv_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrFun (partialX_sub (hf i j) (hg i j) j) x

theorem tensorDiv_directionalTensor (hu : SmoothSlice u) (ξ : Vec) :
    tensorDiv (directionalTensor u ξ) = along ξ u := by
  ext x i
  rw [tensorDiv_apply, along_apply]
  exact Finset.sum_congr rfl fun j _ => congrFun (partialX_const_mul (hu i) (ξ j) j) x

theorem tensorDiv_isotropic (hp : SmoothScalar p) : tensorDiv (isotropic p) = gradientX p := by
  ext x i
  rw [tensorDiv_apply]
  change (∑ j, partialX j (fun y => Hill.axis i j * p y) x) = partialX i p x
  simp_rw [partialX_const_mul hp]
  simp [Hill.axis_apply]

theorem leray_along (hu : SmoothSlice u) (ξ : Vec) :
    leray (along ξ u) = along ξ (leray u) := by
  unfold along
  rw [leray_sum _ (w := fun j => ξ j • partialSlice j u)
    (fun j _ => (smooth_partialSlice hu j).smul _)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [leray_smul (smooth_partialSlice hu j), leray_partialSlice hu]

theorem project_travel (hF : SmoothTensor F) (hu : SmoothSlice u) (hp : SmoothScalar p)
    (ξ : Vec) (hd : tensorDiv (F - directionalTensor u ξ - isotropic p) = 0) :
    leray (tensorDiv F) = along ξ (leray u) := by
  rw [tensorDiv_sub (hF.sub (smooth_directionalTensor hu ξ)) (smooth_isotropic hp),
    tensorDiv_sub hF (smooth_directionalTensor hu ξ), tensorDiv_directionalTensor hu,
    tensorDiv_isotropic hp, sub_eq_zero] at hd
  rw [← leray_along hu, ← sub_eq_zero, ← leray_sub hF.div (smooth_along hu ξ), hd, leray_gradientX hp]


end CriticalNS

end Shard_Tensor

section Shard_KernelCompare

/-! Pointwise comparison of finite-spectrum kernels at two scales by testing against continuous nonnegative functions. -/

namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus Rotations Chart Set Filter
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate

private theorem le_of_continuous_tests {u v : Torus → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ w : Torus → ℝ, Continuous w → (∀ x, 0 ≤ w x) →
      (∫ x, u x * w x ∂dx) ≤ ∫ x, v x * w x ∂dx) (x : Torus) : u x ≤ v x := by
  let _ : Measure.IsAddHaarMeasure dx := by unfold dx; infer_instance
  let w (y) := max (u y - v y) 0
  have hw : Continuous w := (hu.sub hv).max continuous_const
  have hw0 : ∀ y, 0 ≤ w y := fun _ => le_max_right _ _
  by_contra! hx
  have hp : 0 < ∫ y, (u y - v y) * w y ∂dx := by
    refine ((hu.sub hv).mul hw).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (.of_compactSpace _) (fun y => ?_) (x := x) ?_
    · change 0 ≤ (u y - v y) * max (u y - v y) 0
      rcases le_total (u y - v y) 0 with hy | hy
      · rw [max_eq_right hy, mul_zero]
      · exact mul_nonneg hy (hw0 y)
    · exact (mul_pos (sub_pos.mpr hx) ((sub_pos.mpr hx).trans_le (le_max_left _ _))).ne'
  simp_rw [sub_mul] at hp
  rw [integral_sub (f := fun x => u x * w x) (g := fun x => v x * w x) ((hu.mul hw).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hv.mul hw).integrable_of_hasCompactSupport (.of_compactSpace _))] at hp
  exact (not_lt.mpr (h w hw hw0)) (sub_pos.mp hp)

variable {m σ : (Axis → ℤ) → ℂ} {K : Vec → ℂ} {W : Vec → ℝ} {a b : ℝ}

theorem FiniteSymbol.real_transfer (hm : FiniteSymbol m) (hW : Integrable W)
    (hs : ∀ k, 𝓕 (fun y => (W y : ℂ)) (a • frequency k) = m k)
    {w : Torus → ℝ} (hw : Continuous w) :
    (∫ x, kernel m x * w x ∂dx) = ∫ y, W y * w (wrap (a • y)) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  simp_rw [Complex.ofReal_mul]
  exact hm.integral_test_eq (Complex.ofRealCLM.integrable_comp hW)
    (p := fun y => wrap (a • y)) (wrap_continuous.comp (continuous_id.const_smul a)).measurable
    (fun k => (fourier_scaled_wrap _ a k).trans (hs k))
    ⟨_,Complex.continuous_ofReal.comp hw⟩

private theorem integrable_wrapped_test (hW : Integrable W) (a : ℝ) {w : Torus → ℝ}
    (hw : Continuous w) : Integrable (fun y => W y * w (wrap (a • y))) := by
  let f : C(Torus, ℝ) := ⟨w,hw⟩
  exact hW.mul_bdd (hw.comp (wrap_continuous.comp (continuous_id.const_smul a))).aestronglyMeasurable
    (ae_of_all _ fun y => f.norm_coe_le_norm _)

theorem FiniteSymbol.compare_scaled (hm : FiniteSymbol m) (hσ : FiniteSymbol σ)
    (hK : Integrable K) (hW : Integrable W) (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ k, 𝓕 K (a • frequency k) = m k)
    (ht : ∀ k, 𝓕 (fun y => (W y : ℂ)) (b • frequency k) = σ k)
    {C : ℝ} (hbound : ∀ z, ‖K z‖ ≤ C * ((a/b)^3 * W ((a/b) • z)))
    (x : Torus) : |kernel m x| ≤ C * kernel σ x := by
  refine le_of_continuous_tests hm.smooth_kernel.continuous.abs
    (continuous_const.mul hσ.smooth_kernel.continuous) ?_ x
  intro w hw hw0
  let G (z : Vec) := W z * w (wrap (b • z))
  have hG : Integrable G := integrable_wrapped_test hW b hw
  have hq := div_pos ha hb
  have hi := (hG.comp_smul hq.ne').const_mul (C * (a/b)^3)
  change (∫ x, |kernel m x| * w x ∂dx) ≤ ∫ x, C * kernel σ x * w x ∂dx
  simp_rw [mul_assoc C (kernel σ _)]
  rw [integral_const_mul, hσ.real_transfer hW ht hw]
  refine (hm.weighted_transfer hK hs hw hw0 hi ?_).trans_eq ?_
  · intro z
    have he : b • ((a/b) • z) = a • z := by rw [smul_smul, mul_div_cancel₀ _ hb.ne']
    change _ ≤ C * (a/b)^3 * (W _ * w (wrap (b • ((a/b) • z))))
    rw [he]
    exact (mul_le_mul_of_nonneg_right (hbound z) (hw0 _)).trans_eq (by ring)
  · have he := integral_scaled (inv_pos.mpr hq) G
    simp only [scaled, inv_inv] at he
    change (∫ z, C * (a/b)^3 * G ((a/b) • z)) = C * ∫ z, G z
    rw [integral_const_mul, he, inv_pow, smul_eq_mul]
    field_simp

theorem FiniteSymbol.nonneg_transfer (hm : FiniteSymbol m) (hW : Integrable W)
    (hs : ∀ k, 𝓕 (fun y => (W y : ℂ)) (a • frequency k) = m k)
    (hpos : ∀ y, 0 ≤ W y) (x : Torus) : 0 ≤ kernel m x := by
  refine le_of_continuous_tests (u := fun _ => 0) continuous_const hm.smooth_kernel.continuous ?_ x
  intro w hw hw0
  rw [hm.real_transfer hW hs hw]
  simp only [zero_mul, integral_zero]
  exact integral_nonneg fun _ => mul_nonneg (hpos _) (hw0 _)

theorem FiniteSymbol.slow_transfer (hm : FiniteSymbol m) (hW : Integrable W) (ha : 0 < a)
    (hs : ∀ k, 𝓕 (fun y => (W y : ℂ)) (a • frequency k) = m k)
    {p : ℕ} (hslow : ∀ u v, W (u-v) ≤ (1+‖v‖)^p * W u)
    (x y : Torus) : kernel m (x-y) ≤ (1+flatDist y 0/a)^p * kernel m x := by
  let _ : Measure.IsAddHaarMeasure dx := by unfold dx; infer_instance
  let v := a⁻¹ • rep y
  have hrep : wrap (a • v) = y := by
    unfold v
    rw [smul_inv_smul₀ ha.ne', wrap_rep]
  have hnorm : ‖v‖ = flatDist y 0/a := by
    unfold v
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, rep_norm, div_eq_inv_mul]
  have hm' := hm.smooth_kernel.continuous
  refine le_of_continuous_tests (u := fun z => kernel m (z-y))
    (hm'.comp (continuous_id.sub continuous_const))
    (v := fun z => (1+flatDist y 0/a)^p * kernel m z) (continuous_const.mul hm') ?_ x
  intro w hw hw0
  have hsub : (∫ z, kernel m (z-y) * w z ∂dx) = ∫ z, kernel m z * w (z+y) ∂dx := by
    rw [← integral_add_right_eq_self (fun z => kernel m (z-y) * w z) y]
    simp only [add_sub_cancel_right]
  have hw' : Continuous (fun z => w (z+y)) := hw.comp (continuous_id.add continuous_const)
  simp_rw [mul_assoc _ (kernel m _)]
  rw [hsub, hm.real_transfer hW hs hw', integral_const_mul, hm.real_transfer hW hs hw,
    ← integral_sub_right_eq_self (fun z => W z * w (wrap (a • z) + y)) v,
    ← integral_const_mul]
  have he (z : Vec) : wrap (a • (z-v)) + y = wrap (a • z) := by
    rw [smul_sub, wrap_sub, hrep, sub_add_cancel]
  simp_rw [he]
  refine integral_mono (integrable_wrapped_test (hW.comp_sub_right v) a hw)
    ((integrable_wrapped_test hW a hw).const_mul _) (fun z => ?_)
  have hb := hslow z v
  rw [hnorm] at hb
  exact (mul_le_mul_of_nonneg_right hb (hw0 _)).trans_eq (mul_assoc _ _ _)


end CriticalNS.Fourier

end Shard_KernelCompare

section Shard_HillAverage

/-! Unified treatment of compactly supported inputs and velocities on unbounded domains, allowing arbitrary admissible kernels and instantiated with an explicit radial kernel. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open ContinuousLinearMap
open scoped Convolution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {ξ x : Vec} {K : Kernel}

@[expose] def average (K : Kernel) (f : Vec → F) : Vec → F :=
  K.normed volume ⋆[lsmul ℝ ℝ, volume] f

theorem average_integrable (K : Kernel) {f : Vec → F} (hf : LocallyIntegrable f) (x : Vec) :
    Integrable (fun y => K.normed volume y • f (x - y)) :=
  K.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) K.continuous_normed hf x

theorem average_smooth (K : Kernel) {f : Vec → F} (hf : LocallyIntegrable f) :
    ContDiff ℝ ∞ (average K f) :=
  K.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) K.contDiff_normed hf

theorem average_eq (K : Kernel) (f : Vec → F) (x : Vec) :
    average K f x = ∫ y, K.normed volume y • f (x - y) := rfl

private theorem average_swap (K : Kernel) (f : Vec → F) (x : Vec) :
    average K f x = ∫ y, K.normed volume (x - y) • f y :=
  MeasureTheory.convolution_eq_swap (lsmul ℝ ℝ)

theorem smooth_V (K : Kernel) (ξ : Vec) : ContDiff ℝ ∞ (average K (V ξ)) :=
  average_smooth K (V_continuous ξ).locallyIntegrable

theorem smooth_input (K : Kernel) (ξ : Vec) : ContDiff ℝ ∞ (average K (input ξ)) :=
  average_smooth K (input_integrable ξ).locallyIntegrable

private theorem average_core_direction (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1 / 4) (hx : ‖x‖ ≤ 1 / 4) :
    7 / 4 ≤ ⟪average K (V ξ) x, ξ⟫ := by
  let A : Vec →L[ℝ] ℝ := innerSL ℝ ξ
  have hi := average_integrable K (V_continuous ξ).locallyIntegrable x
  rw [real_inner_comm, average_eq]
  change (7 : ℝ) / 4 ≤ A (∫ y, K.normed volume y • V ξ (x - y))
  rw [← A.integral_comp_comm hi]
  calc
    (7 : ℝ) / 4 = ∫ y, K.normed volume y * (7 / 4) := by
      rw [integral_mul_const, K.integral_normed, one_mul]
    _ ≤ _ := by
      refine integral_mono ((K.integrable_normed (μ := volume)).mul_const _)
        (A.integrable_comp hi) (fun y => ?_)
      rw [map_smul, smul_eq_mul]
      by_cases hy : K.normed volume y = 0
      · rw [hy, zero_mul, zero_mul]
      · have h : y ∈ Function.support (K.normed volume) := hy
        rw [K.support_normed_eq, Metric.mem_ball, dist_zero_right] at h
        refine mul_le_mul_of_nonneg_left ?_ (K.nonneg_normed y)
        change (7 : ℝ) / 4 ≤ ⟪ξ, V ξ (x - y)⟫
        rw [real_inner_comm]
        exact core_direction hξ (by linarith [norm_sub_le x y])

/-! Under any additional error of size at most 1/4, the velocity in the core remains at least 3/2. -/
theorem core_stable (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1 / 4) (hx : ‖x‖ ≤ 1 / 4)
    {W : Vec} (he : ‖W - average K (V ξ) x‖ ≤ 1 / 4) : 3 / 2 ≤ ‖W‖ := by
  have h := (average_core_direction hξ hK hx).trans
    ((le_abs_self _).trans (z_bound hξ (average K (V ξ) x)))
  rw [norm_sub_rev] at he
  linarith [norm_sub_norm_le (average K (V ξ) x) W]

theorem average_bound {f : Vec → F} (hf : LocallyIntegrable f)
    {M : ℝ} (hb : ∀ y : Vec, ‖y‖ < K.rOut → ‖f (x - y)‖ ≤ M) :
    ‖average K f x‖ ≤ M := by
  have hi := average_integrable K hf x
  rw [average_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ y, K.normed volume y * M := by
      refine integral_mono hi.norm (K.integrable_normed.mul_const _) (fun y => ?_)
      rw [norm_smul, Real.norm_of_nonneg (K.nonneg_normed y)]
      by_cases hy : K.normed volume y = 0
      · rw [hy, zero_mul, zero_mul]
      · have h : y ∈ Function.support (K.normed volume) := hy
        rw [K.support_normed_eq, Metric.mem_ball, dist_zero_right] at h
        exact mul_le_mul_of_nonneg_left (hb y h) (K.nonneg_normed y)
    _ = M := by rw [integral_mul_const, K.integral_normed, one_mul]

private theorem average_support {f : Vec → F} {r : ℝ} (K : Kernel)
    (hf : ∀ y, r ≤ ‖y‖ → f y = 0) (hx : r + K.rOut ≤ ‖x‖) :
    average K f x = 0 := by
  rw [average_eq]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  change K.normed volume y • f (x - y) = 0
  by_cases hy : K.normed volume y = 0
  · rw [hy, zero_smul]
  have h : y ∈ Function.support (K.normed volume) := hy
  rw [K.support_normed_eq, Metric.mem_ball, dist_zero_right] at h
  rw [hf _ (by linarith [norm_sub_norm_le x y]), smul_zero]

theorem average_input_support (ξ : Vec) (K : Kernel) (hx : 1 + K.rOut ≤ ‖x‖) :
    average K (input ξ) x = 0 :=
  average_support K (fun _ hy => by simp [input, k, cut_outside hy]) hx

theorem average_decay {f : Vec → F} {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hf : LocallyIntegrable f) (hdec : ∀ x, ‖f x‖ ≤ C / R x ^ n)
    (hK : K.rOut ≤ 1) (x : Vec) :
    ‖average K f x‖ ≤ C * 2 ^ n / R x ^ n := by
  apply average_bound hf
  intro y hy
  have hR : R x ≤ 2 * R (x - y) := by
    rw [R]
    exact max_le (by linarith [R_one (x - y)])
      (by linarith [norm_le_R (x - y), R_one (x - y), norm_sub_norm_le x y])
  refine (hdec _).trans ?_
  rw [div_le_div_iff₀ (pow_pos (R_pos _) _) (pow_pos (R_pos _) _), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (R_pos x).le hR n) hC

theorem average_V_decay (hξ : ‖ξ‖ = 1) (hK : K.rOut ≤ 1) (x : Vec) :
    ‖average K (V ξ) x‖ ≤ 48 / R x ^ 3 := by
  simpa only [show (6 : ℝ) * 2 ^ 3 = 48 by norm_num] using average_decay (by norm_num : (0 : ℝ) ≤ 6)
    (V_continuous ξ).locallyIntegrable (V_decay hξ) hK x


end CriticalNS.Hill

end Shard_HillAverage

section Shard_HillSmooth

/-! Smooths the velocity, input, and flux using the same normalized kernel. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open ContinuousLinearMap
open scoped Convolution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integral_average [CompleteSpace F] (K : Kernel) {f : Vec → F} (hf : Integrable f) :
    (∫ x, average K f x) = ∫ x, f x := by
  unfold average
  rw [integral_convolution (lsmul ℝ ℝ) K.integrable_normed hf,
    K.integral_normed, lsmul_apply, one_smul]

theorem average_isIntegrable (K : Kernel) {f : Vec → F} (hf : Integrable f) :
    Integrable (average K f) :=
  (K.integrable_normed.convolution_integrand (lsmul ℝ ℝ) hf).integral_prod_left

private theorem average_derivative (K : Kernel) {f : Vec → F} (hf : LocallyIntegrable f) (x h : Vec) :
    fderiv ℝ (average K f) x h = ∫ y, fderiv ℝ (K.normed volume) (x - y) h • f y := by
  let L : ℝ →L[ℝ] F →L[ℝ] F := lsmul ℝ ℝ
  have hc : ContDiff ℝ 1 (K.normed volume) := K.contDiff_normed (n := 1)
  have hs := K.hasCompactSupport_normed (μ := volume)
  have hd := hs.hasFDerivAt_convolution_left L hc hf x
  have hi := ((hs.fderiv ℝ).convolutionExists_left (L.precompL Vec)
    (hc.continuous_fderiv one_ne_zero) hf x).integrable_swap
  rw [show average K f = K.normed volume ⋆[L, volume] f by rfl,
    hd.fderiv, convolution_eq_swap, ContinuousLinearMap.integral_apply hi]
  rfl

private theorem translated_kernel (K : Kernel) (x : Vec) :
    ContDiff ℝ 1 (fun y => K.normed volume (x - y)) ∧
    HasCompactSupport (fun y => K.normed volume (x - y)) :=
  ⟨(K.contDiff_normed (μ := volume) (n := 1)).comp (contDiff_const.sub contDiff_id),
    (K.hasCompactSupport_normed (μ := volume)).comp_homeomorph (Homeomorph.subLeft x)⟩

private theorem translated_kernel_deriv (K : Kernel) (x y h : Vec) :
    fderiv ℝ (fun t => K.normed volume (x - t)) y h =
      -fderiv ℝ (K.normed volume) (x - y) h := by
  have hc : ContDiff ℝ 1 (K.normed volume) := K.contDiff_normed (n := 1)
  have hd := ((hc.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
  rw [show (fun t => K.normed volume (x - t)) = K.normed volume ∘ (fun t => x - t)
    by rfl, hd.fderiv]
  simp

private theorem average_deriv_test (K : Kernel) {f : Vec → ℝ} (hf : LocallyIntegrable f) (x h : Vec) :
    fderiv ℝ (average K f) x h =
      -(∫ y, f y * fderiv ℝ (fun t => K.normed volume (x - t)) y h) := by
  simp_rw [average_derivative K hf, translated_kernel_deriv, mul_neg, integral_neg, neg_neg]
  exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)

theorem average_weak_partial (K : Kernel) {f g : Vec → ℝ} {j : Axis} (hf : LocallyIntegrable f)
    (hd : ∀ ψ : Vec → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ x, f x * fderiv ℝ ψ x (axis j)) = -(∫ x, g x * ψ x)) (x : Vec) :
    fderiv ℝ (average K f) x (axis j) = average K g x := by
  obtain ⟨hc, hs⟩ := translated_kernel K x
  rw [average_deriv_test K hf, hd _ hc hs, neg_neg, average_swap]
  exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)

private theorem average_div_free (K : Kernel) {F : Axis → Vec → ℝ} (hf : ∀ j, LocallyIntegrable (F j))
    (hd : ∀ ψ : Vec → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∑ j, ∫ x, F j x * fderiv ℝ ψ x (axis j)) = 0) (x : Vec) :
    ∑ j, fderiv ℝ (average K (F j)) x (axis j) = 0 := by
  obtain ⟨hc, hs⟩ := translated_kernel K x
  simp_rw [fun j => average_deriv_test K (hf j)]
  rw [Finset.sum_neg_distrib, hd _ hc hs, neg_zero]

theorem average_flux_div {ξ : Vec} (hξ : ‖ξ‖ = 1) (K : Kernel) (i : Axis) (x : Vec) :
    ∑ j, fderiv ℝ (average K (flux ξ i j)) x (axis j) = 0 :=
  average_div_free K (fun j => (flux_integrable hξ i j).locallyIntegrable)
    (fun _ => traveling hξ i) x

theorem average_coord (K : Kernel) {f : Vec → Vec} (hf : LocallyIntegrable f) (i : Axis) :
    (fun x => average K f x i) = average K (fun x => f x i) := by
  let A : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  funext x
  rw [average_eq, average_eq]
  exact (A.integral_comp_comm (average_integrable K hf x)).symm.trans
    (integral_congr_ae (ae_of_all _ fun y => A.map_smul _ _))

theorem average_V_deriv {ξ : Vec} (hξ : ‖ξ‖ = 1) (K : Kernel) (x : Vec) (j : Axis) :
    fderiv ℝ (average K (V ξ)) x (axis j) = average K (fun y => dV ξ y (axis j)) x := by
  ext i
  let A : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  have hc : LocallyIntegrable (fun y => V ξ y i) :=
    (A.continuous.comp (V_continuous ξ)).locallyIntegrable
  have hf := ((smooth_V K ξ).differentiable (by simp)) x
  have hA := (A.hasFDerivAt (x := average K (V ξ) x)).comp x hf.hasFDerivAt
  have he : A ∘ average K (V ξ) = average K (fun y => V ξ y i) :=
    average_coord K (V_continuous ξ).locallyIntegrable i
  have hD := congrArg (fun l : Vec →L[ℝ] ℝ => l (axis j)) hA.fderiv.symm
  rw [he] at hD
  exact hD.trans ((average_weak_partial K hc (fun _ => V_weak_partial hξ i j) x).trans
    (congrFun (average_coord K (dV_integrable hξ (axis_norm j)).locallyIntegrable i).symm x))

theorem average_V_div {ξ : Vec} (hξ : ‖ξ‖ = 1) (K : Kernel) (x : Vec) :
    ∑ j, fderiv ℝ (average K (V ξ)) x (axis j) j = 0 := by
  have he (j : Axis) : fderiv ℝ (average K (V ξ)) x (axis j) j =
      average K (fun y => dV ξ y (axis j) j) x := by
    rw [average_V_deriv hξ]
    exact congrFun (average_coord K (dV_integrable hξ (axis_norm j)).locallyIntegrable j) x
  have hi (j : Axis) : LocallyIntegrable (fun y => V ξ y j) :=
    ((EuclideanSpace.proj j : Vec →L[ℝ] ℝ).continuous.comp (V_continuous ξ)).locallyIntegrable
  simp_rw [he, fun j => (average_weak_partial K (hi j) (fun _ => V_weak_partial hξ j j) x).symm]
  exact average_div_free K (F := fun j y => V ξ y j) hi (fun _ => V_weak_div hξ) x

private theorem average_dV_decay {ξ : Vec} (hξ : ‖ξ‖ = 1) {K : Kernel} (hK : K.rOut ≤ 1)
    (x : Vec) (j : Axis) :
    ‖fderiv ℝ (average K (V ξ)) x (axis j)‖ ≤ 352 / R x ^ 4 := by
  rw [average_V_deriv hξ]
  simpa only [show (22 : ℝ) * 2 ^ 4 = 352 by norm_num] using
    average_decay (by norm_num : (0 : ℝ) ≤ 22)
      (dV_integrable hξ (axis_norm j)).locallyIntegrable
      (fun y => dV_decay hξ y (axis_norm j)) hK x

private theorem smooth_mass (ξ : Vec) (K : Kernel) :
    (∫ x, average K (input ξ) x) = (2 * Real.pi) • ξ :=
  (integral_average K (input_integrable ξ)).trans (integral_input ξ)

theorem smooth_tensor {ξ : Vec} (hξ : ‖ξ‖ = 1) (K : Kernel) (i j : Axis) :
    (∫ x, average K (fun y => V ξ y i * V ξ y j) x) =
      2 * Real.pi * ξ i * ξ j + (2 * Real.pi / 7) * axis i j :=
  (integral_average K (tensor_integrable hξ i j)).trans (integral_tensor hξ i j)


end CriticalNS.Hill

end Shard_HillSmooth

section Shard_PulseCore

/-! Single pulse kernel at a positive-energy time; separation is used only to control the remaining new pulses. -/

namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


open Scale

section
variable [Scale.Exponents]

@[expose] def separation (b : ℝ) := b ^ (-separationExp)

variable {b : ℝ}

theorem separation_pos (hb : 0 < b) : 0 < separation b := Real.rpow_pos_of_pos hb _

theorem radius_small (hb : 1 ≤ b) : b⁻¹ ≤ separation b := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hb (by unfold separationExp; linarith [Scale.σ_lt_half])

theorem far_exponent (hb : 0 < b) : τ b / separation b ^ 3 = b ^ (-farDecay) := by
  rw [τ_rpow hb, separation, ← Real.rpow_mul_natCast hb.le, ← Real.rpow_sub hb]
  congr 1
  unfold farDecay separationExp
  push_cast
  ring

private theorem far_small (hb : 1 ≤ b) : τ b / separation b ^ 3 ≤ 1 := by
  rw [far_exponent (by linarith : 0 < b)]
  exact η_le_one hb Scale.farDecay_pos.le

end

variable {b a l r d C A : ℝ}

theorem far_of_separated (hl : 0 < l) {x y z : Torus}
    (hsep : l*d ≤ flatDist y z) (hx : flatDist x y ≤ l*d/2) :
    d/2 ≤ flatDist x z / l := by
  have h := flatDist_triangle y x z
  rw [flatDist_comm y x] at h
  rw [le_div_iff₀ hl]
  linarith

private theorem tail_scaled {s : ℝ} {W : Vec} (hr : 0 < r)
    (ht : ‖W‖ ≤ C / (1 + s / r) ^ 3) : ‖W‖ ≤ C * r^3 / (r + s)^3 := by
  refine ht.trans (le_of_eq ?_)
  rw [show 1 + s/r = (r+s)/r by field_simp, div_pow, div_div_eq_mul_div]

private theorem single_far {s : ℝ} {W : Vec} (hr : 0 < r) (hd : 0 < d) (hc : 0 ≤ C)
    (ha : 0 ≤ A) (hA : A*r^3 ≤ C * τ b) (hs : d/2 ≤ s)
    (ht : ‖W‖ ≤ C * r^3 / (r + s)^3) :
    ‖A • W‖ ≤ 8*C^2 * (τ b / d^3) := by
  rw [norm_smul, Real.norm_of_nonneg ha]
  refine (mul_le_mul_of_nonneg_left ht ha).trans ?_
  have hds : (d/2)^3 ≤ (r+s)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    _ = C * (A*r^3) / (r+s)^3 := by ring
    _ ≤ C * (A*r^3) / (d/2)^3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hds
    _ ≤ C * (C*τ b) / (d/2)^3 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA hc) (by positivity)
    _ = _ := by ring

variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {i : ι}
    {amps rad : ι → ℝ} {center : ι → Torus} {W : ι → Slice} {x : Torus}

private theorem sum_other [Scale.Exponents] (hb : 1 ≤ b) (hl : 0 < l) (hc : 0 ≤ C)
    (hcount : I.card ≤ 96) (hamp : ∀ j ∈ I, 0 ≤ amps j ∧ 0 < rad j ∧
      amps j * rad j ^ 3 ≤ C * τ b)
    (hsep : ∀ j ∈ I, j ≠ i → l * separation b ≤ flatDist (center i) (center j))
    (ht : ∀ j ∈ I, ‖W j x‖ ≤ C * rad j ^ 3 / (rad j + flatDist x (center j)/l)^3)
    (hx : flatDist x (center i) ≤ l / b / 4) :
    ‖∑ j ∈ I.erase i, amps j • W j x‖ ≤ 768 * C^2 * (τ b / separation b ^ 3) := by
  have hb' : 0 < b := by linarith
  have hd := separation_pos hb'
  have hx' : flatDist x (center i) ≤ l * separation b / 2 := by
    rw [div_eq_mul_inv l b] at hx
    linarith [mul_le_mul_of_nonneg_left (radius_small hb) hl.le, flatDist_nonneg x (center i)]
  have hj (j : ι) (hj : j ∈ I.erase i) :
      ‖amps j • W j x‖ ≤ 8 * C^2 * (τ b / separation b ^ 3) := by
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hj
    obtain ⟨ha,hr,hA⟩ := hamp j hm
    exact single_far hr hd hc ha hA (far_of_separated hl (hsep _ hm hne) hx') (ht j hm)
  have hn : ((I.erase i).card : ℝ) ≤ 96 := by
    exact_mod_cast (Finset.card_le_card (Finset.erase_subset i I)).trans hcount
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hj).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hτ := τ_pos hb'
  exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans (le_of_eq (by ring))

/-! When the sum of the other pulses and the correction velocity is smaller than half the amplitude of this term, a full amplitude is retained. -/
private theorem dominant {u : ι → Vec} {z : Vec} (hi : i ∈ I)
    (hh : 3/2 * A ≤ ‖u i‖) (ht : ‖∑ j ∈ I.erase i, u j‖ + ‖z‖ ≤ A/2) :
    A ≤ ‖(∑ j ∈ I, u j) + z‖ := by
  rw [← Finset.add_sum_erase I u hi, add_assoc]
  have h := norm_sub_le (u i + ((∑ j ∈ I.erase i, u j) + z)) ((∑ j ∈ I.erase i, u j) + z)
  rw [add_sub_cancel_right] at h
  linarith [norm_add_le (∑ j ∈ I.erase i, u j) z]

@[expose] def loss (C : ℝ) := 768 * C^2 + C

theorem inverse_τ_ge (hb : 1 ≤ b) : b ≤ (τ b)⁻¹ := by
  rw [τ, inv_inv]
  exact le_mul_of_one_le_right (by linarith) (Real.one_le_sqrt.mpr hb)

private theorem absorb_others [Scale.Exponents] (hb : 1 ≤ b) (ha : 0 < a) (hsize : 2*loss C/a ≤ b)
    (hA : a * (τ b)⁻¹ ≤ A) :
    768 * C^2 * (τ b / separation b ^ 3) + C ≤ A/2 := by
  have h := (div_le_iff₀ ha).mp (hsize.trans (inverse_τ_ge hb))
  unfold loss at h
  linarith [mul_le_of_le_one_right (by positivity : 0 ≤ 768*C^2) (far_small hb)]

@[expose] def packet (b l : ℝ) (I : Finset ι) (amps : ι → ℝ) (W : ι → Slice) (z : Slice) : Slice :=
  fun x => U b l • ((∑ j ∈ I, amps j • W j x) + z x)

theorem packet_lower [Scale.Exponents] (hb : 1 ≤ b) (hl : 0 < l) (hc : 0 ≤ C)
    (ha : 0 < a) (hsize : 2*loss C/a ≤ b)
    (hcount : I.card ≤ 96) (hamp : ∀ j ∈ I, 0 ≤ amps j ∧ 0 < rad j ∧
      amps j * rad j ^ 3 ≤ C * τ b)
    (hi : i ∈ I) (hA : a * (τ b)⁻¹ ≤ amps i)
    (hsep : ∀ j ∈ I, j ≠ i → l * separation b ≤ flatDist (center i) (center j))
    (ht : ∀ j ∈ I, ‖W j x‖ ≤ C * rad j ^ 3 / (rad j + flatDist x (center j)/l)^3)
    (hx : flatDist x (center i) ≤ l / b / 4)
    (hcore : 3/2 ≤ ‖W i x‖) {z : Slice} (hz : ‖z x‖ ≤ C) :
    a * (b^2/l) ≤ ‖packet b l I amps W z x‖ := by
  have hb' : 0 < b := by linarith
  have hh : 3/2 * amps i ≤ ‖amps i • W i x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hamp i hi).1, mul_comm (3/2:ℝ)]
    exact mul_le_mul_of_nonneg_left hcore (hamp i hi).1
  have hj := sum_other hb hl hc hcount hamp hsep ht hx
  have h := dominant (u := fun j => amps j • W j x) hi hh
    ((add_le_add hj hz).trans (absorb_others hb ha hsize hA))
  rw [packet, norm_smul, Real.norm_of_nonneg (U_pos hb' hl).le, ← U_peak hb',
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hA.trans h) (U_pos hb' hl).le

omit [DecidableEq ι] in
theorem packet_upper (hb : 1 ≤ b) (hl : 0 < l) (hc : 0 ≤ C)
    (hcount : I.card ≤ 96) (hamp : ∀ j ∈ I, 0 ≤ amps j ∧ amps j ≤ C * (τ b)⁻¹)
    (ht : ∀ j ∈ I, ‖W j x‖ ≤ C) {z : Slice} (hz : ‖z x‖ ≤ C) :
    ‖packet b l I amps W z x‖ ≤ (96*C^2+C) * (b^2/l) := by
  have hb' : 0 < b := by linarith
  have hn : (I.card : ℝ) ≤ 96 := by exact_mod_cast hcount
  have ht' := hb.trans (inverse_τ_ge hb)
  have hp : 0 < (τ b)⁻¹ := by linarith
  have H (j : ι) (hj : j ∈ I) : ‖amps j • W j x‖ ≤ C * (τ b)⁻¹ * C := by
    rw [norm_smul, Real.norm_of_nonneg (hamp j hj).1]
    exact mul_le_mul (hamp j hj).2 (ht j hj) (norm_nonneg _) (by positivity)
  have hs := (norm_sum_le _ _).trans (Finset.sum_le_sum H)
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  rw [packet, norm_smul, Real.norm_of_nonneg (U_pos hb' hl).le, ← U_peak hb', mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    ((add_le_add hs hz).trans ?_)) (U_pos hb' hl).le
  linarith [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ C * (τ b)⁻¹ * C),
    le_mul_of_one_le_right hc ht']


end CriticalNS.Pulse

end Shard_PulseCore

section Shard_ScaledAverage

/-! Rescaling, smoothing, and periodization, preserving exact derivatives of convolutions on arbitrary integrable inputs. -/

namespace CriticalNS.Chart

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff RealInnerProductSpace

open ContinuousLinearMap Hill
open scoped Convolution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec → F} {a : ℝ} {K : Kernel}

@[expose] def kernelAt (a : ℝ) (K : Kernel) (y : Vec) : ℝ :=
  (a^3)⁻¹ * scaled a (K.normed volume) y

private theorem kernelAt_smooth (a : ℝ) (K : Kernel) : ContDiff ℝ ∞ (kernelAt a K) :=
  contDiff_const.mul ((K.contDiff_normed (n := ⊤)).comp (contDiff_id.const_smul a⁻¹))

private theorem kernelAt_compact (ha : 0 < a) (K : Kernel) : HasCompactSupport (kernelAt a K) :=
  ((K.hasCompactSupport_normed (μ := volume)).comp_homeomorph
    (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne'))).comp_left
      (g := fun x : ℝ => (a^3)⁻¹*x) (mul_zero _)

private theorem kernelAt_zero (ha : 0 < a) (K : Kernel) (y : Vec) (hy : a*K.rOut ≤ ‖y‖) :
    kernelAt a K y = 0 := by
  suffices scaled a (K.normed volume) y = 0 by rw [kernelAt, this, mul_zero]
  by_contra h
  change a⁻¹ • y ∈ Function.support (K.normed volume) at h
  rw [K.support_normed_eq, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr ha).le, inv_mul_lt_iff₀ ha] at h
  exact h.not_ge hy

private theorem scaled_average (ha : 0 < a) (K : Kernel) (f : Vec → F) :
    scaled a (average K f) = kernelAt a K ⋆[lsmul ℝ ℝ, volume] (scaled a f) := by
  funext x
  let G (z : Vec) := K.normed volume z • f (a⁻¹ • x - z)
  have h := integral_scaled ha G
  change (∫ z, G z) = ∫ y, kernelAt a K y • scaled a f (x-y)
  calc
    _ = (a^3)⁻¹ • ∫ y, scaled a G y := by rw [h, inv_smul_smul₀ (by positivity)]
    _ = _ := by
      rw [← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [scaled, G, kernelAt, smul_sub, smul_smul]

theorem scaled_deriv (hf : Differentiable ℝ f) (a : ℝ) (x h : Vec) :
    fderiv ℝ (scaled a f) x h = a⁻¹ • fderiv ℝ f (a⁻¹ • x) h := by
  have he := (hf (a⁻¹ • x)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul a⁻¹)
  change fderiv ℝ (f ∘ (fun y : Vec => a⁻¹ • y)) x h = _
  rw [he.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul]

variable [CompleteSpace F]

private theorem smooth_period_average (ha : 0 < a) (hK : a*K.rOut < 1/2) (hf : Integrable f) :
    ContDiff ℝ ∞ (periodSum (scaled a (average K f))) := by
  rw [scaled_average ha]
  exact smooth_period_convolution (hf.comp_smul (inv_ne_zero ha.ne')) (kernelAt_smooth a K)
    (kernelAt_compact ha K) (fun y hy => kernelAt_zero ha K y (hK.le.trans hy))

private theorem summable_period_average (ha : 0 < a) (hK : a*K.rOut < 1/2) (hf : Integrable f)
    (x : Vec) :
    Summable (fun k : Index => scaled a (average K f) (x + lattice k)) := by
  rw [scaled_average ha]
  exact summable_period_convolution (hf.comp_smul (inv_ne_zero ha.ne'))
    (kernelAt_smooth a K).continuous (kernelAt_compact ha K)
    (fun y hy => kernelAt_zero ha K y (hK.le.trans hy)) x

private theorem period_average_deriv (ha : 0 < a) (hK : a*K.rOut < 1/2) (hf : Integrable f) (x h : Vec) :
    fderiv ℝ (periodSum (scaled a (average K f))) x h =
      periodSum (fun y => fderiv ℝ (scaled a (average K f)) y h) x := by
  rw [scaled_average ha]
  exact period_convolution_deriv (hf.comp_smul (inv_ne_zero ha.ne'))
    ((kernelAt_smooth a K).of_le (by simp)) (kernelAt_compact ha K) hK (kernelAt_zero ha K) x h

private theorem summable_period_average_deriv (ha : 0 < a) (hK : a*K.rOut < 1/2) (hf : Integrable f)
    (x h : Vec) :
    Summable (fun k : Index => fderiv ℝ (scaled a (average K f)) (x + lattice k) h) := by
  rw [scaled_average ha]
  exact summable_period_convolution_deriv (hf.comp_smul (inv_ne_zero ha.ne'))
    ((kernelAt_smooth a K).of_le (by simp)) (kernelAt_compact ha K) hK (kernelAt_zero ha K) x h

omit [CompleteSpace F] in
theorem contDiff_of_lift {f : Torus → F} {g : Vec → F}
    (h : ∀ x, f (wrap x) = g x) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun y => f (project y)) := by
  have he : (fun y => f (project y)) = g ∘ WithLp.toLp 2 := funext fun y => h _
  rw [he]
  exact hg.comp PiLp.contDiff_toLp

private theorem wrap_axis (t : ℝ) (j : Axis) : wrap (t • axis j) = project (Pi.single j t) := by
  unfold wrap
  congr 1
  ext i
  change (t • axis j) i = _
  by_cases h : i = j
  · subst i; simp
  · simp [h, Ne.symm h]

theorem partialX_lift {g : Torus → ℝ} {v : Vec → ℝ} (h : ∀ x, g (wrap x) = v x)
    (hv : Differentiable ℝ v) (x : Vec) (j : Axis) :
    partialX j g (wrap x) = fderiv ℝ v x (axis j) := by
  unfold partialX
  have he : (fun t : ℝ => g (wrap x + project (Pi.single j t))) =
      (v ∘ fun t : ℝ => x + t • axis j) := by
    funext t
    rw [← wrap_axis, ← wrap_add, h]
    rfl
  rw [he]
  have hd := (((hasDerivAt_id' (0:ℝ)).smul_const (axis j)).const_add x)
  have he' := ((hv _).hasFDerivAt.comp_hasDerivAt 0 hd).deriv
  simpa only [zero_smul, add_zero, one_smul] using! he'

@[expose] def averaged (a : ℝ) (K : Kernel) (f : Vec → F) : Torus → F :=
  period (scaled a (average K f))

omit [CompleteSpace F] in
theorem averaged_wrap (a : ℝ) (K : Kernel) (f : Vec → F) (x : Vec) :
    averaged a K f (wrap x) = periodSum (scaled a (average K f)) x := period_wrap _ _

theorem smooth_averaged (ha : 0 < a) (hK : a*K.rOut < 1/2) (hf : Integrable f) :
    ContDiff ℝ ∞ (fun y => averaged a K f (project y)) :=
  contDiff_of_lift (averaged_wrap a K f) (smooth_period_average ha hK hf)

theorem partialX_averaged {f : Vec → ℝ} (ha : 0 < a) (hK : a*K.rOut < 1/2) (hf : Integrable f)
    (x : Vec) (j : Axis) :
    partialX j (averaged a K f) (wrap x) =
      ∑' k : Index, fderiv ℝ (scaled a (average K f)) (x + lattice k) (axis j) := by
  rw [partialX_lift (averaged_wrap a K f) ((smooth_period_average ha hK hf).differentiable (by simp))]
  exact period_average_deriv ha hK hf x (axis j)

theorem integral_averaged (ha : 0 < a) (K : Kernel) (hf : Integrable f) :
    (∫ x, averaged a K f x ∂dx) = a^3 • (∫ x, f x) := by
  rw [averaged, integral_period_scaled ha (average_isIntegrable K hf), integral_average K hf]

theorem averaged_sub {g : Vec → F} (ha : 0 < a) (hK : a*K.rOut < 1/2)
    (hf : Integrable f) (hg : Integrable g) :
    averaged a K (fun y => f y - g y) = averaged a K f - averaged a K g := by
  have he (x : Vec) : average K (fun y => f y - g y) x = average K f x - average K g x := by
    rw [Hill.average_eq, Hill.average_eq, Hill.average_eq, ← integral_sub
      (average_integrable K hf.locallyIntegrable x) (average_integrable K hg.locallyIntegrable x)]
    exact integral_congr_ae (ae_of_all _ fun y => smul_sub _ _ _)
  funext x
  exact (tsum_congr (fun k : Index => he (a⁻¹ • (rep x + lattice k)))).trans
    ((summable_period_average ha hK hf _).tsum_sub (summable_period_average ha hK hg _))

theorem averaged_mul_const (a : ℝ) (K : Kernel) (f : Vec → ℝ) (c : ℝ) :
    averaged a K (fun y => f y * c) = fun x => averaged a K f x * c := by
  have he (x : Vec) : average K (fun y => f y * c) x = average K f x * c := by
    rw [Hill.average_eq, Hill.average_eq, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun y => (mul_assoc _ _ _).symm)
  funext x
  unfold averaged period periodSum scaled
  simp_rw [he, tsum_mul_right]

theorem averaged_coord {f : Vec → Vec} (ha : 0 < a) (hK : a*K.rOut < 1/2)
    (hf : Integrable f) (i : Axis) :
    (fun x => averaged a K f x i) = averaged a K (fun y => f y i) := by
  funext x
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  refine (L.map_tsum (summable_period_average ha hK hf (rep x))).trans ?_
  exact tsum_congr fun k => congrFun (average_coord K hf.locallyIntegrable i)
    (a⁻¹ • (rep x + lattice k))

theorem averaged_div {v : Axis → Vec → ℝ} (ha : 0 < a) (hK : a*K.rOut < 1/2)
    (hv : ∀ j, Integrable (v j))
    (hdiv : ∀ y, (∑ j, fderiv ℝ (average K (v j)) y (axis j)) = 0) (x : Torus) :
    (∑ j, partialX j (averaged a K (v j)) x) = 0 := by
  obtain ⟨y,rfl⟩ : ∃ y, wrap y = x := ⟨rep x, wrap_rep x⟩
  simp_rw [fun j => partialX_averaged ha hK (hv j) y j]
  rw [← Summable.tsum_finsetSum (fun j _ => summable_period_average_deriv ha hK (hv j) y (axis j))]
  refine (tsum_congr (g := fun _ : Index => (0 : ℝ)) (fun k => ?_)).trans tsum_zero
  simp_rw [fun j => scaled_deriv ((average_smooth K (hv j).locallyIntegrable).differentiable
    (by simp)) a (y + lattice k) (axis j), ← Finset.smul_sum, hdiv, smul_zero]


end CriticalNS.Chart

end Shard_ScaledAverage

section Shard_InteractionScale

/-! Interaction between new pulses: the exponents of the three quantities are tracked separately before relaxing them uniformly. -/

namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


open Scale

/-! Here β is the time exponent and h is the exponent of the minimal separation between centers. -/
private theorem pulse_power {b : ℝ} (hb : 0 < b) (β h : ℝ) (k j : ℕ) :
    (b ^ (-β)) ^ k / (b ^ (-h)) ^ j = b ^ (-(k:ℝ)*β + j*h) := by
  rw [← Real.rpow_mul_natCast hb.le, ← Real.rpow_mul_natCast hb.le, ← Real.rpow_sub hb]
  congr 1
  ring

/-- Given β and h, necessary and sufficient conditions for all three exponents to
    achieve the target negative power −σ, where L is the L¹ decay exponent of the current step's gradient. -/
private theorem pair_constraints (β h L σ : ℝ) :
    (-2*β + 3*h ≤ -σ ∧ -2*β + 4*h ≤ -σ ∧ -β + 3*h - L ≤ -σ) ↔
    (3*h + σ ≤ 2*β ∧ 4*h + σ ≤ 2*β ∧ 3*h + σ ≤ β + L) := by
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- The three coefficients may separately incorporate powers of m or logarithmic losses. -/
@[expose] def pairScale (b d X Y Z : ℝ) :=
  X * (τ b^2/d^3) + Y * (τ b^2/d^4) + Z * (τ b/d^3 * b^(-(1/2:ℝ)))

section
variable [Scale.Exponents] {b : ℝ}

private theorem far_gradient_exponent (hb : 0 < b) :
    τ b / separation b ^ 4 = b ^ (-farGradDecay) := by
  rw [τ_rpow hb, separation, ← Real.rpow_mul_natCast hb.le, ← Real.rpow_sub hb]
  congr 1
  dsimp only [farGradDecay, separationExp, timeStepExp]
  push_cast
  ring

theorem pair_value_exponent (hb : 0 < b) :
    τ b ^ 2 / separation b ^ 3 = b ^ (-pairValueDecay) := by
  rw [τ_rpow hb, separation, pulse_power hb]
  congr 1
  dsimp only [pairValueDecay, separationExp, timeStepExp]
  push_cast
  ring

private theorem pair_far_gradient_exponent (hb : 0 < b) :
    τ b ^ 2 / separation b ^ 4 = b ^ (-pairFarGradDecay) := by
  rw [τ_rpow hb, separation, pulse_power hb]
  congr 1
  dsimp only [pairFarGradDecay, separationExp, timeStepExp]
  push_cast
  ring

private theorem pair_integrated_gradient_exponent (hb : 0 < b) :
    τ b / separation b ^ 3 * b ^ (-(1/2:ℝ)) = b ^ (-pairDecay) := by
  rw [far_exponent hb, ← Real.rpow_add hb]
  congr 1
  dsimp only [farDecay, pairDecay]
  ring

private theorem pairScale_exact (hb : 0 < b) (X Y Z : ℝ) :
    pairScale b (separation b) X Y Z =
      X*b^(-pairValueDecay) + Y*b^(-pairFarGradDecay) + Z*b^(-pairDecay) := by
  rw [pairScale, pair_value_exponent hb, pair_far_gradient_exponent hb,
    pair_integrated_gradient_exponent hb]

theorem pairScale_le (hb : 1 ≤ b) {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    pairScale b (separation b) X Y Z ≤ (X + Y + Z) * b^(-pairDecay) := by
  rw [pairScale_exact (by linarith : 0 < b), add_mul, add_mul]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb
      (neg_le_neg Scale.pairDecay_le_pairValueDecay)) hx)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb
      (neg_le_neg Scale.pairDecay_le_pairFarGradDecay)) hy)) le_rfl

private theorem pairScale_gain (hb : 1 ≤ b) {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    pairScale b (separation b) X Y Z ≤
      (X + Y + Z) * b^(-(1/2:ℝ)) * b^(-farDecay) := by
  rw [mul_assoc, ← Real.rpow_add (by linarith : 0 < b),
    show -(1/2:ℝ) + -farDecay = -pairDecay by dsimp only [farDecay, pairDecay]; ring]
  exact pairScale_le hb hx hy

private theorem pair_uniform_loss (hb : 1 ≤ b) {m C k : ℝ} (hm : 0 ≤ m) (hC : 0 ≤ C) :
    C * m^k * (τ b^2/separation b^3 + τ b^2/separation b^4 +
      τ b/separation b^3 * b^(-(1/2:ℝ))) ≤
    3*C * m^k * b^(-pairDecay) := by
  have h := pairScale_le (X := 1) (Y := 1) (Z := 1) hb (by norm_num) (by norm_num)
  simp only [pairScale, one_mul] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C * m^k)).trans (le_of_eq (by ring))

theorem prior_core_near (hb : 0 < b) :
    √b * b^(-(2 * ρ_s)) / separation b^3 = b^smallCoreExp ∧
    √b * b^(-(2 * ρ_s)) / separation b^4 = b^smallCoreGradExp := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb, separation, ← Real.rpow_mul_natCast hb.le,
    ← Real.rpow_mul_natCast hb.le, ← Real.rpow_sub hb, ← Real.rpow_sub hb]
  constructor <;> (congr 1; dsimp only [smallCoreExp, smallCoreGradExp, separationExp]; push_cast; ring)

theorem prior_new_exponents (hb : 0 < b) :
    b^smallCoreExp * τ b = b^(-smallPriorVelDecay) ∧
    b^(-smallMassDecay) * (τ b/separation b^3) = b^(-smallPriorVelDecay) ∧
    b^smallCoreExp * b^(-(1/2:ℝ)) = b^(-smallPriorDecay) ∧
    b^(-smallMassDecay) * (τ b/separation b^4) = b^(-smallPriorGradDecay) ∧
    b^smallCoreGradExp * τ b = b^(-smallPriorGradDecay) ∧
    b^smallSlopeExp * (τ b/separation b^3) = b^(-smallPriorSlopeDecay) := by
  rw [far_exponent hb, far_gradient_exponent hb, τ_rpow hb]
  simp only [← Real.rpow_add hb]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (congr 1; dsimp only [smallCoreExp, smallCoreGradExp, smallMassDecay, smallSlopeExp,
      smallPriorVelDecay, smallPriorDecay, smallPriorGradDecay, smallPriorSlopeDecay,
      farDecay, farGradDecay, timeStepExp]; ring)

end


end CriticalNS.Pulse

end Shard_InteractionScale

section Shard_Interaction

/-! Estimates for products of two separated pulses and their first-order partial derivatives in normalized volume and length units. -/

namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


open MeasureTheory Scale

variable {μ : Measure Torus} [IsFiniteMeasure μ] {f g : Torus → ℝ}
    {i : Axis} {x y : Torus} {a b d l F G M N : ℝ}

/-! Here μ may be taken as the normalized region volume l⁻³ dx; velocity components are not yet multiplied by the physical velocity unit U. -/
@[expose] def mass (μ : Measure Torus) (f : Torus → ℝ) := ∫ x, |f x| ∂μ
@[expose] def spatialD (l : ℝ) (i : Axis) (f : Torus → ℝ) : Torus → ℝ := fun x => l * partialX i f x

theorem integrable_abs (μ : Measure Torus) [IsFiniteMeasure μ] (hf : Continuous f) :
    Integrable (fun x => |f x|) μ :=
  hf.abs.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem spatialD_continuous (hf : SmoothScalar f) (l : ℝ) (i : Axis) :
    Continuous (spatialD l i f) :=
  continuous_const.mul (hf.partialX i).continuous

theorem mass_add_le (hf : Continuous f) (hg : Continuous g) (μ : Measure Torus)
    [IsFiniteMeasure μ] : mass μ (f+g) ≤ mass μ f + mass μ g := by
  rw [mass, mass, mass, ← integral_add (integrable_abs μ hf) (integrable_abs μ hg)]
  exact integral_mono (integrable_abs μ (hf.add hg))
    ((integrable_abs μ hf).add (integrable_abs μ hg)) (fun x => abs_add_le _ _)

theorem spatialD_mul (hf : SmoothScalar f) (hg : SmoothScalar g) (l : ℝ) (i : Axis) :
    spatialD l i (f*g) = spatialD l i f * g + f * spatialD l i g := by
  funext x
  change l * partialX i (fun y => f y * g y) x = l * partialX i f x * g x + f x * (l * partialX i g x)
  rw [Fourier.partialX_mul hf hg]
  ring

/-- Far-field bound in which at least one factor is small at every point; differentiate first and then apply this criterion. -/
theorem mass_mul_le (hf : Continuous f) (hg : Continuous g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ t, |f t| ≤ a ∨ |g t| ≤ b) :
    mass μ (f*g) ≤ a * mass μ g + b * mass μ f := by
  have h₁ := (integrable_abs μ hg).const_mul a
  have h₂ := (integrable_abs μ hf).const_mul b
  rw [mass, mass, mass, ← integral_const_mul, ← integral_const_mul, ← integral_add h₁ h₂]
  apply integral_mono (integrable_abs μ (hf.mul hg)) (h₁.add h₂)
  intro t
  simp only [Pi.mul_apply, abs_mul]
  rcases h t with h | h
  · exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg hb (abs_nonneg _)))
  · rw [mul_comm |f t|]
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg ha (abs_nonneg _)))

@[expose] def FarBound (f : Torus → ℝ) (x : Torus) (l d a : ℝ) : Prop :=
  ∀ t, d/2 ≤ flatDist t x / l → |f t| ≤ a

private theorem separated_mass (hf : Continuous f) (hg : Continuous g) (hl : 0 < l)
    (hxy : l*d ≤ flatDist x y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : FarBound f x l d a) (h₂ : FarBound g y l d b)
    (hM : mass μ f ≤ M) (hN : mass μ g ≤ N) :
    mass μ (f*g) ≤ a*N + b*M := by
  refine (mass_mul_le hf hg ha hb (fun t => ?_)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hN ha) (mul_le_mul_of_nonneg_left hM hb))
  rcases le_total (l*d/2) (flatDist t x) with h | h
  · exact Or.inl (h₁ t ((le_div_iff₀ hl).mpr (by linarith)))
  · exact Or.inr (h₂ t (far_of_separated hl hxy h))

private theorem separated_derivative (hf : SmoothScalar f) (hg : SmoothScalar g) (hl : 0 < l)
    (hxy : l*d ≤ flatDist x y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : FarBound f x l d a) (h₂ : FarBound g y l d a)
    (h₃ : FarBound (spatialD l i f) x l d b) (h₄ : FarBound (spatialD l i g) y l d b)
    (hM : mass μ f ≤ M) (hN : mass μ g ≤ M)
    (hdM : mass μ (spatialD l i f) ≤ N) (hdN : mass μ (spatialD l i g) ≤ N) :
    mass μ (spatialD l i (f*g)) ≤ 2 * (b*M + a*N) := by
  have hdf := spatialD_continuous hf l i
  have hdg := spatialD_continuous hg l i
  have hleft := separated_mass hdf hg.continuous hl hxy hb ha h₃ h₂ hdM hN
  have hright := separated_mass hf.continuous hdg hl hxy ha hb h₁ h₄ hM hdN
  rw [spatialD_mul hf hg]
  exact (mass_add_le (hdf.mul hg.continuous) (hf.continuous.mul hdg) μ).trans
    ((add_le_add hleft hright).trans (le_of_eq (by ring)))

theorem pair_integral (hf : SmoothScalar f) (hg : SmoothScalar g) (hl : 0 < l)
    (hb : 0 < b) (hd : 0 < d) (hF : 0 ≤ F) (hG : 0 ≤ G) (hxy : l*d ≤ flatDist x y)
    (h₁ : FarBound f x l d (F * τ b / d^3)) (h₂ : FarBound g y l d (F * τ b / d^3))
    (h₃ : FarBound (spatialD l i f) x l d (G * τ b / d^4))
    (h₄ : FarBound (spatialD l i g) y l d (G * τ b / d^4))
    (hM : mass μ f ≤ M * τ b) (hM' : mass μ g ≤ M * τ b)
    (hN : mass μ (spatialD l i f) ≤ N * b^(-(1/2:ℝ)))
    (hN' : mass μ (spatialD l i g) ≤ N * b^(-(1/2:ℝ))) :
    mass μ (f*g) + mass μ (spatialD l i (f*g)) ≤
      pairScale b d (2*F*M) (2*G*M) (2*F*N) := by
  have ht := τ_pos hb
  have ha : 0 ≤ F * τ b / d^3 := by positivity
  have h₀ := separated_mass hf.continuous hg.continuous hl hxy ha ha h₁ h₂ hM hM'
  have h₁' := separated_derivative hf hg hl hxy ha (by positivity : 0 ≤ G * τ b / d^4)
    h₁ h₂ h₃ h₄ hM hM' hN hN'
  exact (add_le_add h₀ h₁').trans (le_of_eq (by unfold pairScale; ring))


/-- Setting k = 3 and k = 4 gives the far-field conditions for the velocity and its first derivatives, respectively. -/
theorem farBound_of_decay {r A H : ℝ} {k : ℕ}
    (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ A) (hc : 0 ≤ F)
    (hA : A * r^3 ≤ H)
    (h : ∀ t, |f t| ≤ A * (F * r^3 / (r + flatDist t x / l)^k)) :
    FarBound f x l d ((2:ℝ)^k * F * H / d^k) := by
  intro t ht
  have h₀ : 0 < d/2 := by positivity
  have h₁ := pow_le_pow_left₀ h₀.le (ht.trans
    (le_add_of_nonneg_left hr.le)) k
  refine (h t).trans ?_
  calc
    _ = F * (A*r^3) / (r + flatDist t x/l)^k := by ring
    _ ≤ F * (A*r^3) / (d/2)^k :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h₁
    _ ≤ F * H / (d/2)^k :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA hc) (by positivity)
    _ = _ := by rw [div_pow, div_div_eq_mul_div]; ring

private theorem pair_integral_at_separation [Scale.Exponents] (hf : SmoothScalar f) (hg : SmoothScalar g) (hl : 0 < l)
    (hb : 1 ≤ b) (hF : 0 ≤ F) (hG : 0 ≤ G) (hM₀ : 0 ≤ M)
    (hxy : l * separation b ≤ flatDist x y)
    (h₁ : FarBound f x l (separation b) (F * τ b / separation b^3))
    (h₂ : FarBound g y l (separation b) (F * τ b / separation b^3))
    (h₃ : FarBound (spatialD l i f) x l (separation b) (G * τ b / separation b^4))
    (h₄ : FarBound (spatialD l i g) y l (separation b) (G * τ b / separation b^4))
    (hM : mass μ f ≤ M * τ b) (hM' : mass μ g ≤ M * τ b)
    (hN : mass μ (spatialD l i f) ≤ N * b^(-(1/2:ℝ)))
    (hN' : mass μ (spatialD l i g) ≤ N * b^(-(1/2:ℝ))) :
    mass μ (f*g) + mass μ (spatialD l i (f*g)) ≤
      (2*F*M + 2*G*M + 2*F*N) * b^(-pairDecay) := by
  have hb' : 0 < b := by linarith
  exact (pair_integral hf hg hl hb' (separation_pos hb') hF hG hxy h₁ h₂ h₃ h₄
    hM hM' hN hN').trans (pairScale_le hb (by positivity) (by positivity))

/-- For an unseparated correction field, only pointwise smallness and two integral bounds on the pulse are used. -/
theorem bounded_partner (hf : SmoothScalar f) (hg : SmoothScalar g)
    (hval : ∀ t, |g t| ≤ F) (hder : ∀ t, |spatialD l i g t| ≤ G) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hM : mass μ f ≤ M) (hN : mass μ (spatialD l i f) ≤ N) :
    mass μ (f*g) + mass μ (spatialD l i (f*g)) ≤ F*M + F*N + G*M := by
  have hdf := spatialD_continuous hf l i
  have hdg := spatialD_continuous hg l i
  have aux {u v : Torus → ℝ} {P Q : ℝ} (hu : Continuous u) (hv : Continuous v)
      (hq : 0 ≤ Q) (h : ∀ t, |v t| ≤ Q) (hp : mass μ u ≤ P) :
      mass μ (u*v) ≤ Q*P := by
    have ht := mass_mul_le (μ := μ) hu hv (le_refl (0:ℝ)) hq (fun t => Or.inr (h t))
    rw [zero_mul, zero_add] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left hp hq)
  have hv := aux hf.continuous hg.continuous hF hval hM
  have hd := aux hdf hg.continuous hF hval hN
  have hc := aux hf.continuous hdg hG hder hM
  rw [spatialD_mul hf hg, add_assoc]
  exact add_le_add hv ((mass_add_le (hdf.mul hg.continuous) (hf.continuous.mul hdg) μ).trans
    (add_le_add hd hc))


end CriticalNS.Pulse

end Shard_Interaction

section Shard_TorusTail

/-! Recovers normalized region mass and first-derivative integrals from pointwise envelopes on the physical unit torus. -/

namespace CriticalNS.Chart

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff RealInnerProductSpace

open scoped Real
open Pulse

variable {a r l A F : ℝ} {f : Torus → ℝ} {c : Torus}

/-- Requires only continuity on the half-axis; retains the exact remainder from spherical integration without prematurely absorbing logarithms into powers of m. -/
private theorem torus_radial_le {g : ℝ → ℝ} (hc : ContinuousOn g (Ici 0))
    (hg : ∀ t, 0 ≤ t → 0 ≤ g t) (c : Torus) :
    (∫ x, g (flatDist x c) ∂dx) ≤ ∫ x in Metric.closedBall (0 : Vec) 1, g ‖x‖ := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  have ht (x : Torus) : flatDist x c = flatDist (x+ -c) 0 := by
    rw [← sub_eq_add_neg, ← flatDist_sub x c c, sub_self]
  simp_rw [ht]
  rw [integral_add_right_eq_self (fun x => g (flatDist x 0)),
    integral_wrap (fun x => g (flatDist x 0)),
    setIntegral_congr_fun (g := fun y => g ‖y‖) cube_measurable
      (fun y hy => congrArg g (wrap_flatDist hy))]
  have h : Continuous (fun x : Vec => g ‖x‖) :=
    hc.comp_continuous continuous_norm (fun x => norm_nonneg x)
  refine setIntegral_mono_set (h.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (ae_of_all _ (fun x => hg _ (norm_nonneg x))) (ae_of_all _ fun y hy => ?_)
  exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact cube_norm_le hy)

theorem tail_nonneg (ha : 0 < a) (j : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ tail a j s := by
  unfold tail
  positivity

theorem torus_mass (ha : 0 < a) (c : Torus) :
    (∫ x, tail a 3 (flatDist x c) ∂dx) ≤
      4*π * (a^3 * (Real.log ((a+1)/a) - 1/(a+1) - (1/(a+1))^2/2)) :=
  (torus_radial_le (tail_continuous ha 3) (fun _ h => tail_nonneg ha _ h) c).trans_eq
    (ball_mass ha zero_le_one)

theorem torus_gradient (ha : 0 < a) (c : Torus) :
    (∫ x, tail a 4 (flatDist x c) ∂dx) ≤ 4*π * (a^2/3 * (1/(a+1))^3) :=
  (torus_radial_le (tail_continuous ha 4) (fun _ h => tail_nonneg ha _ h) c).trans_eq
    (ball_gradient ha zero_le_one)

theorem tail_moment (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) :
    t * tail a 4 t ≤ tail a 3 t := by
  have hp := add_pos_of_pos_of_nonneg ha ht
  unfold tail
  field_simp
  linarith


/-- Normalized space of side length 1/l represented on the unit torus. -/
@[expose] def boxVolume (l : ℝ) : Measure Torus := ENNReal.ofReal (l^3)⁻¹ • dx

instance boxVolume_finite (l : ℝ) : IsFiniteMeasure (boxVolume l) := by
  constructor
  rw [boxVolume, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem integral_boxVolume (hl : 0 < l) (f : Torus → ℝ) :
    (∫ x, f x ∂boxVolume l) = (l^3)⁻¹ * ∫ x, f x ∂dx := by
  rw [boxVolume, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem tail_scale (hl : 0 < l) (r t : ℝ) (k : ℕ) :
    tail r k (t/l) = l^k / l^3 * tail (l*r) k t := by
  unfold tail
  rw [show r+t/l = (l*r+t)/l by field_simp, div_pow, mul_pow, div_div_eq_mul_div]
  field_simp

private theorem scaled_tail_mass_le (hl : 0 < l) (hr : 0 < r)
    (hf : Continuous f) (k : ℕ)
    (h : ∀ t, |f t| ≤ A * (F * r^3 / (r + flatDist t c / l)^k)) :
    mass (boxVolume l) f ≤ (l^3)⁻¹ * (A * F * (l^k/l^3)) *
      ∫ x, tail (l*r) k (flatDist x c) ∂dx := by
  have htc : Continuous (fun x => tail (l*r) k (flatDist x c)) :=
    (tail_continuous (mul_pos hl hr) k).comp_continuous (continuous_flatDist c)
      (fun x => flatDist_nonneg x c)
  have hi : Integrable (fun x => tail (l*r) k (flatDist x c)) dx :=
    htc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  rw [mass, integral_boxVolume hl, mul_assoc (l^3)⁻¹,
    ← integral_const_mul (A * F * (l^k/l^3))]
  refine mul_le_mul_of_nonneg_left
    (integral_mono (integrable_abs _ hf) (hi.const_mul (A * F * (l^k/l^3))) fun t => (h t).trans_eq ?_)
    (by positivity)
  rw [mul_assoc (A * F), ← tail_scale hl]
  unfold tail
  ring


theorem scaled_mass (hl : 0 < l) (hr : 0 < r) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hf : Continuous f)
    (h : ∀ t, |f t| ≤ A * (F * r^3 / (r + flatDist t c / l)^3)) :
    mass (boxVolume l) f ≤
      4*π * A * F * r^3 * (Real.log ((l*r+1)/(l*r)) - 1/(l*r+1) - (1/(l*r+1))^2/2) := by
  refine (scaled_tail_mass_le hl hr hf 3 h).trans
    ((mul_le_mul_of_nonneg_left (torus_mass (mul_pos hl hr) c) (by positivity)).trans_eq ?_)
  field_simp

theorem scaled_gradient (hl : 0 < l) (hr : 0 < r) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hf : Continuous f)
    (h : ∀ t, |f t| ≤ A * (F * r^3 / (r + flatDist t c / l)^4)) :
    mass (boxVolume l) f ≤ 4*π/3 * A * F * r^2 * (1/(l*r+1))^3 := by
  refine (scaled_tail_mass_le hl hr hf 4 h).trans
    ((mul_le_mul_of_nonneg_left (torus_gradient (mul_pos hl hr) c) (by positivity)).trans_eq ?_)
  field_simp


end CriticalNS.Chart

end Shard_TorusTail
