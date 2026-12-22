module

public import CriticalNS.Foundation.VectorCalculus
public import CriticalNS.Transport.AnnularHeat
public import CriticalNS.Vortex.BogovskiiOperator
public import CriticalNS.Vortex.DampedHeat
public import CriticalNS.Vortex.OrbitGeometry
public import CriticalNS.Vortex.PrimaryWindows
public import CriticalNS.Vortex.ResidualRotation
public import CriticalNS.Vortex.UnitLocalization
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adjoint Curl Ray Kernels, Torus Taylor Moments, and Unit Dual Gradient Bounds

Monograph chapter `CriticalNS.Correction.BogovskiiRays` consolidating 15 topological layer sections.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory CriticalNS.Fourier ContinuousLinearMap
open scoped RealInnerProductSpace Real

namespace CriticalNS.Bogovskii

/-!
## Bogovskii Change

Here t may carry any finite or SFinite measure; the pairing change of variables between endpoints and displacement coordinates uses only absolute integrability.
-/

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : ℝ → Vec × Vec → F}

private theorem integral_segment_unit
    (hH : Integrable H.uncurry ((volume.restrict (Ioc 0 1)).prod (volume.prod volume))) :
    (∫ x, ∫ t in (0 : ℝ)..1, ∫ z, H t (x + t • z, x + (t - 1) • z)) =
      ∫ y, ∫ u, ∫ t in (0 : ℝ)..1, H t (u, y) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have hmp : MeasurePreserving (fun q : ℝ × Vec × Vec => (q.1, endPoints q.1 q.2))
      (μ.prod (volume.prod volume)) (μ.prod (volume.prod volume)) :=
    MeasurePreserving.skew_product (MeasurePreserving.id μ)
      (by change Measurable (fun q : ℝ × Vec × Vec => (q.2.1 + q.1 • q.2.2, q.2.1 + (q.1 - 1) • q.2.2)); fun_prop)
      (Eventually.of_forall fun t => (measurePreserving_endPoints t).map_eq)
  have hG' := (measurePreserving_prodAssoc μ volume volume).integrable_comp_of_integrable
    (hmp.integrable_comp_of_integrable hH)
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  calc _ = ∫ t, ∫ x, ∫ z, H t (x + t • z, x + (t - 1) • z) ∂volume ∂volume ∂μ :=
        (integral_integral_swap (f := fun t x => ∫ z, H t (x + t • z, x + (t - 1) • z)) hG'.integral_prod_left).symm
    _ = ∫ t, ∫ p, H t p ∂volume.prod volume ∂μ :=
        integral_congr_ae <| hH.prod_right_ae.mono fun t ht => (integral_ends t (H t) ht).trans (integral_prod _ ht).symm
    _ = ∫ p, ∫ t, H t p ∂μ ∂volume.prod volume := integral_integral_swap hH
    _ = _ := integral_prod_symm _ hH.integral_prod_right

end

/-!
## Bogovskii Curl Kernel

Express the adjoint integrand via the vector cross product, instantiating the shared bilinear
segment homotopy `segFiber` / `segSlab` with `B = crossVec` and weight `w(t) = t`.
-/

section

open scoped ContDiff Matrix

variable {ρ : Vec → ℝ} {f : Vec → Vec} {A B : ℝ}

theorem cross_coord (x y : Vec) (i : Axis) :
    crossVec x y i = x (i + 1) * y (i + 2) - x (i + 2) * y (i + 1) := cross_apply_cyclic _ _ _

theorem crossVec_zero_left (z : Vec) : crossVec 0 z = 0 := by ext i; simp [cross_coord]

private def crossL : Vec →L[ℝ] Vec →L[ℝ] Vec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => LinearMap.toContinuousLinearMap
        { toFun := fun y => crossVec x y
          map_add' := fun y z => by ext i; simp [cross_coord]; ring
          map_smul' := fun c y => by ext i; simp [cross_coord]; ring }
      map_add' := fun x y => by ext z i; change crossVec (x + y) z i = (crossVec x z + crossVec y z) i; simp [cross_coord]; ring
      map_smul' := fun c x => by ext z i; change crossVec (c • x) z i = (c • crossVec x z) i; simp [cross_coord]; ring }

private theorem crossL_apply (x y : Vec) : crossL x y = crossVec x y := rfl
theorem contDiff_cross : ContDiff ℝ ∞ (fun p : Vec × Vec => crossVec p.1 p.2) := crossL.isBoundedBilinearMap.contDiff
@[expose] def curlFiber (ρ : Vec → ℝ) (f : Vec → Vec) (t : ℝ) (x z : Vec) := segFiber ρ f crossVec t x z
@[expose] def curlSlab (ρ : Vec → ℝ) (f : Vec → Vec) (t : ℝ) (x : Vec) := segSlab ρ f crossVec t x

private theorem integrable_curlFiber (hρ : Continuous ρ) (hf : Continuous f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) (t : ℝ) (x : Vec) :
    Integrable (curlFiber ρ f t x) :=
  integrable_segFiber crossVec_zero_left hρ hf contDiff_cross.continuous hsρ hsf t x

theorem curlSlab_apply (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) (t : ℝ) (x : Vec) (i : Axis) :
    curlSlab ρ f t x i =
      slab ρ (fun y => f y (i + 1)) id t x (i + 2) - slab ρ (fun y => f y (i + 2)) id t x (i + 1) := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Axis)
  have hi (j : Axis) := integrable_fiber hρ ((contDiff_piLp 2).mp hf j) hsρ ((tsupport_coord _ j).trans hsf) contDiff_id t x
  change L i (∫ z, curlFiber ρ f t x z) =
    L (i + 2) (∫ z, fiber ρ (fun y => f y (i + 1)) id t x z) - L (i + 1) (∫ z, fiber ρ (fun y => f y (i + 2)) id t x z)
  rw [← (L i).integral_comp_comm (integrable_curlFiber hρ.continuous hf.continuous hsρ hsf t x),
    ← (L _).integral_comp_comm (hi _), ← (L _).integral_comp_comm (hi _),
    ← integral_sub ((L (i + 2)).integrable_comp (hi (i + 1))) ((L (i + 1)).integrable_comp (hi (i + 2)))]
  exact integral_congr_ae (ae_of_all _ fun z => by
    change curlFiber ρ f t x z i = fiber ρ (fun y => f y (i + 1)) id t x z (i + 2) - fiber ρ (fun y => f y (i + 2)) id t x z (i + 1)
    simp only [fiber, curlFiber, segFiber, id_eq, PiLp.smul_apply, smul_eq_mul, cross_coord, mul_sub, mul_assoc])

private theorem continuous_curlSlab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) (x : Vec) :
    Continuous (fun t => curlSlab ρ f t x) :=
  (contDiff_segSlab crossVec_zero_left hρ hf hsρ hsf contDiff_cross).continuous.comp (continuous_const.prodMk continuous_id)

theorem curlAdj_integral (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) (x : Vec) :
    curlAdj ρ f x = ∫ t in (0 : ℝ)..1, t • curlSlab ρ f t x := by
  have hc : Continuous (fun t => t • curlSlab ρ f t x) := continuous_id.smul (continuous_curlSlab hρ hf hsρ hsf x)
  have hi (i : Axis) : Continuous (fun t => t • slab ρ (fun y => f y i) id t x) :=
    continuous_id.smul (continuous_slab_time hρ ((contDiff_piLp 2).mp hf i) hsρ ((tsupport_coord _ i).trans hsf) contDiff_id x)
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Axis)
  ext i; rw [curlAdj_apply]
  change L (i + 2) (∫ t in (0 : ℝ)..1, t • slab ρ (fun y => f y (i + 1)) id t x) -
    L (i + 1) (∫ t in (0 : ℝ)..1, t • slab ρ (fun y => f y (i + 2)) id t x) = L i (∫ t in (0 : ℝ)..1, t • curlSlab ρ f t x)
  rw [← (L _).intervalIntegral_comp_comm ((hi _).intervalIntegrable _ _),
    ← (L _).intervalIntegral_comp_comm ((hi _).intervalIntegrable _ _),
    ← (L _).intervalIntegral_comp_comm (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_sub (((L (i + 2)).continuous.comp' (hi (i + 1))).intervalIntegrable _ _)
      (((L (i + 1)).continuous.comp' (hi (i + 2))).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [map_smul]; change t • _ - t • _ = t • curlSlab ρ f t x i
  rw [← smul_sub, curlSlab_apply hρ hf hsρ hsf]; rfl

end

/-!
## Bogovskii Dual

Exact integral pairing between the averaged curl primitive of a test vector and its adjoint.
-/

section

open scoped ContDiff

variable {ρ : Vec → ℝ} {f φ : Vec → Vec} {A B : ℝ}

@[expose] def ray (φ : Vec → Vec) (y u : Vec) (t : ℝ) : Vec := t • crossVec (φ ((1 - t) • u + t • y)) (y - u)
@[expose] def rayIntegral (φ : Vec → Vec) (y u : Vec) : Vec := ∫ t in (0 : ℝ)..1, ray φ y u t
@[expose] def curlLift (ρ : Vec → ℝ) (φ : Vec → Vec) (y : Vec) : Vec := ∫ u, ρ u • rayIntegral φ y u

private theorem contDiff_ray (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun p : (Vec × Vec) × ℝ => ray φ p.1.1 p.1.2 p.2) :=
  contDiff_snd.smul (contDiff_cross.comp
    (show ContDiff ℝ ∞ (fun p : (Vec × Vec) × ℝ => (φ ((1 - p.2) • p.1.2 + p.2 • p.1.1), p.1.1 - p.1.2)) by fun_prop))

private theorem contDiff_rayIntegral (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (rayIntegral φ).uncurry :=
  (contDiff_ray hφ).parametric_intervalIntegral

private theorem integrable_rayIntegral (hρ : Continuous ρ) (hsρ : HasCompactSupport ρ)
    (hφ : ContDiff ℝ ∞ φ) (y : Vec) : Integrable (fun u => ρ u • rayIntegral φ y u) :=
  (hρ.smul ((contDiff_rayIntegral hφ).continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hsρ.isCompact fun u hu => by
      change ρ u • rayIntegral φ y u = 0; rw [image_eq_zero_of_notMem_tsupport hu, zero_smul])

theorem curlLift_restrict (hsρ : tsupport ρ ⊆ closedBall 0 A) (φ : Vec → Vec) (y : Vec) :
    curlLift ρ φ y = ∫ u in closedBall 0 A, ρ u • rayIntegral φ y u :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hu => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hu (hsρ h), zero_smul]).symm

private theorem contDiff_curlLift (hρ : ContDiff ℝ ∞ ρ) (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (curlLift ρ φ) := by
  have hC := isCompact_closedBall (0 : Vec) A
  rw [show curlLift ρ φ = _ from funext (curlLift_restrict hsρ φ)]
  exact ContDiff.parametric_integral (μ := volume) (f := fun y u => ρ u • rayIntegral φ y u)
    hC Subset.rfl hC.measure_lt_top.ne ((hρ.comp contDiff_snd).smul (contDiff_rayIntegral hφ))

/-! Adjoint identity for the curl primitive; φ need not be compactly supported or divergence-free. -/
private theorem integral_curlAdj (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B) (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, ⟪φ x, curlAdj ρ f x⟫) = ∫ y, ⟪f y, curlLift ρ φ y⟫ := by
  have hρc := hasCompactSupport_of_tsupport_subset_closedBall hsρ
  have hfc := hasCompactSupport_of_tsupport_subset_closedBall hsf
  let D (t : ℝ) (p : Vec × Vec) := ρ p.1 * ⟪f p.2, ray φ p.2 p.1 t⟫
  have hcross (a b y u : Vec) : ⟪a, crossVec b (u - y)⟫ = ⟪b, crossVec a (y - u)⟫ := by
    simp [PiLp.inner_apply, Axis, Fin.sum_univ_three, crossVec, crossProduct]; ring
  have hL (x : Vec) : ⟪φ x, curlAdj ρ f x⟫ = ∫ t in (0 : ℝ)..1, ∫ z, D t (x + t • z, x + (t - 1) • z) := by
    let L : Vec →L[ℝ] ℝ := innerSL ℝ (φ x)
    have hc : Continuous (fun t => t • curlSlab ρ f t x) := continuous_id.smul (continuous_curlSlab hρ hf hsρ hsf x)
    change L (curlAdj ρ f x) = _
    rw [curlAdj_integral hρ hf hsρ hsf, ← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [map_smul, curlSlab, segSlab, ← L.integral_comp_comm
      (integrable_segFiber crossVec_zero_left hρ.continuous hf.continuous contDiff_cross.continuous hsρ hsf t x),
      ← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun z => by
      simp only [D, ray, affine_ends, real_inner_smul_right, segFiber, map_smul, smul_eq_mul, L, innerSL_apply_apply]
      have hp := hcross (φ x) (f (x + (t - 1) • z)) (x + (t - 1) • z) (x + t • z)
      rw [ends_sub] at hp; rw [hp]; ring)
  have hR (y : Vec) : ⟪f y, curlLift ρ φ y⟫ = ∫ u, ∫ t in (0 : ℝ)..1, D t (u, y) := by
    let L : Vec →L[ℝ] ℝ := innerSL ℝ (f y)
    change L (∫ u, ρ u • rayIntegral φ y u) = _
    rw [← L.integral_comp_comm (integrable_rayIntegral hρ.continuous hρc hφ y)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hrt : Continuous (ray φ y u) :=
      (contDiff_ray hφ).continuous.comp (f := fun t : ℝ => ((y, u), t)) (continuous_const.prodMk continuous_id)
    change L (ρ u • rayIntegral φ y u) = _
    rw [map_smul, rayIntegral, ← L.intervalIntegral_comp_comm (hrt.intervalIntegrable _ _),
      smul_eq_mul, ← intervalIntegral.integral_const_mul]; rfl
  simp_rw [hL, hR]
  refine integral_segment_unit (integrable_Ioc_prod_of_compact (μ := volume.prod volume) ?_
    (hρc.isCompact.prod hfc.isCompact) fun _ _ p hp =>
      ⟨subset_tsupport _ fun hz => hp (by simp [D, hz]), subset_tsupport _ fun hz => hp (by simp [D, hz])⟩)
  exact (hρ.continuous.comp (continuous_fst.comp continuous_snd)).mul
    ((hf.continuous.comp (continuous_snd.comp continuous_snd)).inner
      ((contDiff_ray hφ).continuous.comp (f := fun p : ℝ × Vec × Vec => ((p.2.2, p.2.1), p.1)) (by fun_prop)))

/-!
## Bogovskii Curl Ray

Three-dimensional curl and time primitives along segments, retaining the divergence term explicitly for general inputs.
-/

open Hill

def curlL : (Vec →L[ℝ] Vec) →L[ℝ] Vec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun D => WithLp.toLp 2 fun i => D (axis (i + 1)) (i + 2) - D (axis (i + 2)) (i + 1)
      map_add' := fun _ _ => by ext i; simp; ring
      map_smul' := fun _ _ => by ext i; simp; ring }

private theorem curlL_apply (D : Vec →L[ℝ] Vec) (i : Axis) :
    curlL D i = D (axis (i + 1)) (i + 2) - D (axis (i + 2)) (i + 1) := rfl
def curl (f : Vec → Vec) (x : Vec) : Vec := curlL (fderiv ℝ f x)
def div (f : Vec → Vec) (x : Vec) := ∑ i, fderiv ℝ f x (axis i) i

private theorem curlL_cross (a : Vec) : curlL (crossL a) = (2 : ℝ) • a := by
  ext i; fin_cases i <;> simp [curlL_apply, crossL_apply, cross_coord, Axis, Fin.reduceAdd] <;> ring

private theorem curlL_cross_flip (D : Vec →L[ℝ] Vec) (b : Vec) :
    curlL ((crossL.flip b).comp D) = D b - (∑ i, D (axis i) i) • b := by
  have hb : b = b 0 • axis 0 + b 1 • axis 1 + b 2 • axis 2 := by ext i; fin_cases i <;> norm_num [Axis]
  have hD : D b = b 0 • D (axis 0) + b 1 • D (axis 1) + b 2 • D (axis 2) := by
    conv_lhs => rw [hb]; simp only [map_add, map_smul]
  rw [hD]; ext i
  fin_cases i <;> simp [curlL_apply, crossL_apply, cross_coord, Axis, Fin.sum_univ_three, Fin.reduceAdd] <;> ring

variable {φ : Vec → Vec}

private theorem fderiv_ray (hφ : ContDiff ℝ ∞ φ) (y u : Vec) (t : ℝ) :
    fderiv ℝ (fun z => ray φ z u t) y =
      t • (crossL (φ ((1 - t) • u + t • y)) +
        t • (crossL.flip (y - u)).comp (fderiv ℝ φ ((1 - t) • u + t • y))) := by
  have hf : HasFDerivAt (fun z => φ ((1 - t) • u + t • z)) (t • fderiv ℝ φ ((1 - t) • u + t • y)) y :=
    ((hφ.differentiable (by simp) _).hasFDerivAt.comp y
      (((hasFDerivAt_id y).const_smul t).const_add _)).congr_fderiv (by ext1 v; simp)
  exact ((((crossL.hasFDerivAt.comp y hf).clm_apply ((hasFDerivAt_id y).sub_const u)).const_smul t).congr_fderiv
    (by ext1 v; simp)).fderiv

private theorem fderiv_rayIntegral_map {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (hφ : ContDiff ℝ ∞ φ) (L : (Vec →L[ℝ] Vec) →L[ℝ] G) (y u : Vec) :
    L (fderiv ℝ (fun z => rayIntegral φ z u) y) = ∫ t in (0 : ℝ)..1, L (fderiv ℝ (fun z => ray φ z u t) y) :=
  fderiv_unit_interval_map (H := fun p : Vec × ℝ => ray φ p.1 u p.2)
    ((contDiff_ray hφ).comp (f := fun p : Vec × ℝ => ((p.1, u), p.2)) (by fun_prop)) L y

private theorem fderiv_curlLift_map {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (hρ : ContDiff ℝ ∞ ρ) (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hφ : ContDiff ℝ ∞ φ) (L : (Vec →L[ℝ] Vec) →L[ℝ] G) (y : Vec) :
    L (fderiv ℝ (curlLift ρ φ) y) = ∫ u in closedBall (0 : Vec) A, ρ u • L (fderiv ℝ (fun z => rayIntegral φ z u) y) := by
  rw [show curlLift ρ φ = _ from funext (curlLift_restrict hsρ φ),
    fderiv_compact_integral_map (H := fun p : Vec × Vec => ρ p.2 • rayIntegral φ p.1 p.2)
      (isCompact_closedBall _ _) ((hρ.comp contDiff_snd).smul (contDiff_rayIntegral hφ)) L y]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hU : ContDiff ℝ ∞ (fun z => rayIntegral φ z u) := (contDiff_rayIntegral hφ).comp (f := fun z : Vec => (z, u)) (by fun_prop)
  change L (fderiv ℝ (ρ u • (fun z => rayIntegral φ z u)) y) = _
  rw [((hU.differentiable (by simp) y).hasFDerivAt.const_smul (ρ u)).fderiv, map_smul]

private theorem integral_density_ball {R : ℝ} (hR : 0 < R) : (∫ u in closedBall (0 : Vec) (R / 16), density hR u) = 1 := by
  rw [← density_unit hR]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hu => image_eq_zero_of_notMem_tsupport (by rwa [density_tsupport])

private def Solenoidal (φ : Vec → Vec) : Prop := ∀ x, div φ x = 0

private theorem curl_curlLift {R : ℝ} (hR : 0 < R) (hφ : ContDiff ℝ ∞ φ) (hdiv : Solenoidal φ) (y : Vec) :
    curl (curlLift (density hR) φ) y = φ y := by
  have hray (u : Vec) : curl (fun z => rayIntegral φ z u) y = φ y := by
    have hH : ContDiff ℝ ∞ (fun p : Vec × ℝ => ray φ p.1 u p.2) :=
      (contDiff_ray hφ).comp (f := fun p : Vec × ℝ => ((p.1, u), p.2)) (by fun_prop)
    have hprim (t : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2 • φ ((1 - s) • u + s • y)) (curl (fun z => ray φ z u t) y) t := by
      have hp : HasDerivAt (fun s : ℝ => (1 - s) • u + s • y) (y - u) t :=
        ((((hasDerivAt_id' t).const_sub 1).smul_const u).add ((hasDerivAt_id' t).smul_const y)).congr_deriv (by module)
      refine (((hasDerivAt_id' t).pow 2).smul ((hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hp)).congr_deriv ?_
      rw [curl, fderiv_ray hφ, map_smul, map_add, map_smul, curlL_cross, curlL_cross_flip,
        show (∑ i, fderiv ℝ φ ((1 - t) • u + t • y) (axis i) i) = 0 from hdiv _, zero_smul, sub_zero]
      simp only [Function.comp_apply]; norm_num; module
    rw [curl, fderiv_rayIntegral_map hφ curlL]
    change (∫ t in (0 : ℝ)..1, curl (fun z => ray φ z u t) y) = _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprim t)
      ((curlL.continuous.comp (continuous_partial_fderiv hH y)).intervalIntegrable _ _)]; simp
  rw [curl, fderiv_curlLift_map (density_smooth hR) (density_tsupport hR).subset hφ curlL]
  simp_rw [show ∀ u, curlL (fderiv ℝ (fun z => rayIntegral φ z u) y) = φ y from hray,
    integral_smul_const, integral_density_ball hR, one_smul]

end

/-!
## Bogovskii Ray Norm

Displacement and derivative estimates along segments, integrating the two weights separately without invoking t ≤ 1 prematurely.
-/

section

open scoped ContDiff

variable {R b W M N : ℝ} {φ : Vec → Vec} {y u : Vec}

private theorem norm_integral_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : ℝ} {f : ℝ → E} (h : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ t * A + t ^ 2 * B) :
    ‖∫ t in (0 : ℝ)..1, f t‖ ≤ A / 2 + B / 3 := by
  have he : (∫ t in (0 : ℝ)..1, t * A + t ^ 2 * B) = A / 2 + B / 3 := by
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun t : ℝ => t * A).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => t ^ 2 * B).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, integral_id, integral_pow]; norm_num; ring
  rw [← he, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact norm_integral_le_of_norm_le
    ((by fun_prop : Continuous fun t : ℝ => t * A + t ^ 2 * B).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => h t (Ioc_subset_Icc_self ht))

theorem norm_density_average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hR : 0 < R) {f : Vec → E} (h : ∀ u, ‖u‖ ≤ R / 16 → ‖f u‖ ≤ M) :
    ‖∫ u in closedBall (0 : Vec) (R / 16), density hR u • f u‖ ≤ M := by
  have hi := (density_smooth hR).continuous.integrable_of_hasCompactSupport (μ := volume) (density_compact hR)
  refine (norm_integral_le_of_norm_le ((hi.restrict (s := closedBall 0 (R / 16))).mul_const M)
    ((ae_restrict_mem measurableSet_closedBall).mono fun u hu => by
      rw [norm_smul, Real.norm_of_nonneg (density_nonneg hR _)]
      exact mul_le_mul_of_nonneg_left (h u (mem_closedBall_zero_iff.mp hu)) (density_nonneg hR _))).trans_eq ?_
  rw [integral_mul_const, integral_density_ball hR, one_mul]

theorem ray_inside (hy : ‖y‖ ≤ b) (hu : ‖u‖ ≤ b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(1 - t) • u + t • y‖ ≤ b := by
  have ht₀ := sub_nonneg.mpr ht.2
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₀, Real.norm_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu ht₀) (mul_le_mul_of_nonneg_left hy ht.1)).trans_eq (by ring)

private theorem norm_curlLift_le (hR : 0 < R) (hb : R / 16 ≤ b)
    (hM : ∀ z, ‖z‖ ≤ b → ‖φ z‖ ≤ M) (hy : ‖y‖ ≤ b) :
    ‖curlLift (density hR) φ y‖ ≤ M * (‖y‖ + R / 16) / 2 := by
  rw [curlLift_restrict (density_tsupport hR).subset]
  refine norm_density_average hR fun u hu => ?_
  have hM₀ := (norm_nonneg _).trans (hM _ (ray_inside hy (hu.trans hb) (left_mem_Icc.mpr zero_le_one)))
  have hW : ‖y - u‖ ≤ ‖y‖ + R / 16 := (norm_sub_le _ _).trans (add_le_add le_rfl hu)
  simpa only [rayIntegral, zero_div, add_zero] using
    norm_integral_quadratic (f := ray φ y u) (A := M * (‖y‖ + R / 16)) (B := 0) fun t ht => by
      rw [ray, norm_smul, Real.norm_of_nonneg ht.1, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left ((norm_crossVec_le _ _).trans
        (mul_le_mul (hM _ (ray_inside hy (hu.trans hb) ht)) hW (norm_nonneg _) hM₀)) ht.1

private theorem norm_dir_curlLift_le (hR : 0 < R) (hb : R / 16 ≤ b)
    (hφ : ContDiff ℝ ∞ φ) (v : Vec) (hM : ∀ z, ‖z‖ ≤ b → ‖φ z‖ ≤ M)
    (hN : ∀ z, ‖z‖ ≤ b → ‖dir v φ z‖ ≤ N) (hy : ‖y‖ ≤ b) :
    ‖dir v (curlLift (density hR) φ) y‖ ≤ M * ‖v‖ / 2 + N * (‖y‖ + R / 16) / 3 := by
  change ‖(ContinuousLinearMap.apply ℝ Vec v) (fderiv ℝ (curlLift (density hR) φ) y)‖ ≤ _
  rw [fderiv_curlLift_map (density_smooth hR) (density_tsupport hR).subset hφ (ContinuousLinearMap.apply ℝ Vec v)]
  refine norm_density_average hR fun u hu => ?_
  have hW : ‖y - u‖ ≤ ‖y‖ + R / 16 := (norm_sub_le _ _).trans (add_le_add le_rfl hu)
  rw [fderiv_rayIntegral_map hφ (ContinuousLinearMap.apply ℝ Vec v)]
  refine norm_integral_quadratic fun t ht => ?_
  have hin := ray_inside hy (hu.trans hb) ht; have hN₀ := (norm_nonneg _).trans (hN _ hin)
  change ‖dir v (fun z => ray φ z u t) y‖ ≤ _
  rw [dir, fderiv_ray hφ, smul_apply, add_apply, smul_apply, comp_apply, flip_apply, crossL_apply, crossL_apply,
    norm_smul, Real.norm_of_nonneg ht.1,
    show t * (M * ‖v‖) + t ^ 2 * (N * (‖y‖ + R / 16)) = t * (M * ‖v‖ + t * (N * (‖y‖ + R / 16))) by ring]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((norm_crossVec_le _ _).trans (mul_le_mul_of_nonneg_right (hM _ hin) (norm_nonneg _))) ?_)) ht.1
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_left ((norm_crossVec_le _ _).trans (mul_le_mul (hN _ hin) hW (norm_nonneg _) hN₀)) ht.1

end

end CriticalNS.Bogovskii

namespace CriticalNS.Fourier

open Chart Bogovskii Hill Rotations

/-!
## Unit Test

Localization of test fields on the torus: periodize only after multiplying by a compactly supported cutoff, avoiding differentiation across fundamental-domain boundaries.
-/

section

open scoped ContDiff

variable {r b : ℝ} {χ : Torus → ℝ} {φ : Slice} {H : Vec → Vec}

@[expose] def unitTest (hr : 0 < r) (χ : Torus → ℝ) (φ : Slice) (x : Torus) : Vec :=
  χ x • φ x + crossVec (gradientX χ x) (curlLift (density hr) (φ ∘ wrap) (rep x))

private theorem smooth_slice_wrap (hφ : SmoothSlice φ) : ContDiff ℝ ∞ (φ ∘ wrap) :=
  ContDiff.comp (g := fun y => φ (project y)) hφ.contDiff PiLp.contDiff_ofLp

private theorem smooth_curlLift_wrap (hr : 0 < r) (hφ : SmoothSlice φ) :
    ContDiff ℝ ∞ (curlLift (density hr) (φ ∘ wrap)) :=
  contDiff_curlLift (density_smooth hr) (density_tsupport hr).subset (smooth_slice_wrap hφ)

theorem unitTest_smooth (hr : 0 < r) (hb : b < 1 / 2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hφ : SmoothSlice φ) :
    SmoothSlice (unitTest hr χ φ) := by
  let V := fun y => crossVec (compactVectorLift (gradientX χ) y) (curlLift (density hr) (φ ∘ wrap) y)
  have hg : ∀ x, b < flatDist x 0 → gradientX χ x = 0 := fun _ hx => gradientX_outside hc hx
  have hs : tsupport V ⊆ closedBall 0 b := closure_minimal
    (fun y hy => compactVectorLift_support hg (subset_tsupport _ fun h => hy <| by simp [V, h, crossVec_zero_left]))
    isClosed_closedBall
  rw [show unitTest hr χ φ = (fun x => χ x • φ x) + period V from funext fun x => by
    rw [Pi.add_apply, period_eq_rep hb hs]; simp [V, compactVectorLift_rep hb hg, unitTest]]
  exact (show SmoothSlice (fun x => χ x • φ x) from fun i => hχ.mul (hφ i)).add
    (smooth_period_slice hb hs (contDiff_cross.comp ((compactVectorLift_smooth hb (smooth_gradientX hχ) hg).prodMk
      (smooth_curlLift_wrap hr hφ))))

theorem unitTest_outside (hr : 0 < r) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (φ : Slice) (x : Torus) (hx : b < flatDist x 0) : unitTest hr χ φ x = 0 := by
  rw [unitTest, hc x hx, zero_smul, zero_add, gradientX_outside hc hx, crossVec_zero_left]

private theorem gradientX_inside {a : ℝ} (hi : ∀ x, flatDist x 0 < a → χ x = 1)
    {x : Torus} (hx : flatDist x 0 < a) : gradientX χ x = 0 := by
  have hs : tsupport (fun y => χ y - 1) ⊆ {y | a ≤ flatDist y 0} :=
    closure_minimal (fun y hy => le_of_not_gt fun hh => hy (sub_eq_zero.mpr (hi y hh)))
      (isClosed_le continuous_const (continuous_flatDist 0))
  ext i; have h := partialX_of_notMem_tsupport (fun hm => hx.not_ge (hs hm)) i; rwa [partialX_sub_const] at h

def unitTestPotential (hr : 0 < r) (χ : Torus → ℝ) (φ : Slice) : Slice :=
  period (compactLift χ • curlLift (density hr) (φ ∘ wrap))

theorem leray_unitTest (hr : 0 < r) (hb : b < 1 / 2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hφ : SmoothSlice φ) (hd : divergenceX φ = 0) :
    leray (unitTest hr χ φ) = unitTest hr χ φ := by
  have hη := compactLift_smooth hb hχ hc; have hU := smooth_curlLift_wrap hr hφ
  have hsupp : tsupport (compactLift χ • curlLift (density hr) (φ ∘ wrap)) ⊆ closedBall 0 b :=
    closure_minimal (fun y hy => mem_closedBall_zero_iff.mpr <| le_of_not_gt fun h => hy <| by
      change compactLift χ y • curlLift (density hr) (φ ∘ wrap) y = 0; rw [compactLift_zero hc h, zero_smul])
      isClosed_closedBall
  have hcurl_smul (y : Vec) : Bogovskii.curl (compactLift χ • curlLift (density hr) (φ ∘ wrap)) y =
      compactLift χ y • Bogovskii.curl (curlLift (density hr) (φ ∘ wrap)) y +
      crossVec (WithLp.toLp 2 fun i => dir (axis i) (compactLift χ) y) (curlLift (density hr) (φ ∘ wrap) y) := by
    ext i; rw [Bogovskii.curl, ((hη.differentiable (by simp) y).hasFDerivAt.smul
      (hU.differentiable (by simp) y).hasFDerivAt).fderiv]
    simp only [Bogovskii.curl, curlL_apply, cross_coord, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dir]; ring
  rw [show unitTest hr χ φ = curlX (unitTestPotential hr χ φ) from funext fun x => by
    have hcx : curlX (unitTestPotential hr χ φ) x =
        Bogovskii.curl (compactLift χ • curlLift (density hr) (φ ∘ wrap)) (rep x) := by
      have he (i : Axis) : partialSlice i (unitTestPotential hr χ φ) x =
          dir (axis i) (compactLift χ • curlLift (density hr) (φ ∘ wrap)) (rep x) := by
        rw [unitTestPotential, partialSlice_period hb hsupp (hη.smul hU), period_eq_rep hb ((tsupport_dir _ _).trans hsupp)]
      ext i; rw [curlX_apply, ← partialSlice_apply, ← partialSlice_apply, he, he]; rfl
    have hgrad : (WithLp.toLp 2 fun i => dir (axis i) (compactLift χ) (rep x)) = gradientX χ x := by
      ext i; change dir (axis i) (compactLift χ) (rep x) = partialX i χ x
      rw [dir_compactLift hb hχ hc, compactLift_rep hb (fun _ hx => partialX_outside hc hx i)]
    rw [hcx, hcurl_smul, compactLift_rep hb hc, hgrad,
      curl_curlLift hr (smooth_slice_wrap hφ) (fun y => by rw [Bogovskii.div, ← Damped.trace_coord, Damped.trace_wrap hφ, hd]; rfl),
      Function.comp_apply, wrap_rep]; rfl]
  exact leray_curlX (smooth_period_slice hb hsupp (hη.smul hU))

/-!
## Torus Taylor

Second-order translation remainder on the torus. Integrate along the shortest displacement first, then apply the first-order translation bound to the gradient;
the factor 1/2 in the quadratic remainder comes from integrating over the full segment and is independent of the torus size.
-/

variable {f g : Torus → ℝ}

def torusTaylor (f : Torus → ℝ) (x a : Torus) : ℝ := f (x - a) - f x + ⟪gradientX f x, rep a⟫

private theorem integral_torusTaylor_hessian (hf : SmoothScalar f) (a : Torus) :
    (∫ x, ‖torusTaylor f x a‖ ∂dx) ≤ (flatDist a 0) ^ 2 / 2 * ∫ x, ‖spatialGradient 1 (gradientX f) x‖ ∂dx := by
  have hdual (x v : Vec) : fderiv ℝ (f ∘ wrap) x v = ⟪gradientX f (wrap x), v⟫ := by
    have h := congrArg (fderiv ℝ (f ∘ wrap) x) (axis_decomposition v)
    rw [map_sum] at h; rw [← h, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Real.inner_apply, mul_comm]
    change v j * fderiv ℝ (f ∘ wrap) x (Hill.axis j) = v j * partialX j f (wrap x)
    rw [partialX_lift (v := f ∘ wrap) (fun _ => rfl) ((Damped.smooth_wrap hf).differentiable (by simp))]
  let G : C(Torus, Vec) := ⟨gradientX f, (smooth_gradientX hf).continuous⟩
  let q (x : Torus) (t : ℝ) := ‖gradientX f x - gradientX f (x - wrap (t • rep a))‖
  have hq : Continuous (fun z : Torus × ℝ => q z.1 z.2) :=
    ((G.continuous.comp continuous_fst).sub (G.continuous.comp
      (continuous_fst.sub (wrap_continuous.comp (continuous_snd.smul continuous_const))))).norm
  have hpt (x : Torus) : ‖torusTaylor f x a‖ ≤ (∫ t in Ioc (0 : ℝ) 1, q x t) * flatDist a 0 := by
    have heq : torusTaylor f x a = ∫ t in Ioc (0 : ℝ) 1, ⟪gradientX f x - gradientX f (x - wrap (t • rep a)), rep a⟫ := by
      let p (t : ℝ) := rep x - t • rep a
      have hd (t : ℝ) : HasDerivAt p (-rep a) t :=
        ((hasDerivAt_const t (rep x)).sub ((hasDerivAt_id' t).smul_const (rep a))).congr_deriv (by simp)
      have hderiv (t : ℝ) : HasDerivAt (fun s => f (wrap (p s)) + s * ⟪gradientX f x, rep a⟫)
          ⟪gradientX f x - gradientX f (x - wrap (t • rep a)), rep a⟫ t := by
        refine ((((Damped.smooth_wrap hf).differentiable (by simp) (p t)).hasFDerivAt.comp_hasDerivAt t (hd t)).add
          ((hasDerivAt_id' t).mul_const _)).congr_deriv ?_
        simp only [hdual, inner_neg_right, one_mul, inner_sub_left, p, wrap_sub, wrap_rep]; ring
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
          (((continuous_const.sub (G.continuous.comp (continuous_const.sub
            (wrap_continuous.comp (continuous_id.smul continuous_const))))).inner continuous_const).intervalIntegrable _ _)]
      simp only [torusTaylor, p, one_smul, zero_smul, sub_zero, wrap_sub, wrap_rep, one_mul, zero_mul, add_zero]; ring
    rw [heq, ← rep_norm a, ← integral_mul_const]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (((hq.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_const _)
      (ae_of_all _ fun _ => norm_inner_le_norm _ _))
  have hi : Integrable (fun z : Torus × ℝ => q z.1 z.2) (dx.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    (integrable_const (‖G‖ + ‖G‖)).mono' hq.aestronglyMeasurable (ae_of_all _ fun z => by
      change ‖‖G z.1 - G (z.1 - wrap (z.2 • rep a))‖‖ ≤ _; rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (G.norm_coe_le_norm _) (G.norm_coe_le_norm _)))
  have ha : 0 ≤ flatDist a 0 := by rw [← rep_norm]; exact norm_nonneg _
  have hG : 0 ≤ ∫ x, ‖spatialGradient 1 (gradientX f) x‖ ∂dx := integral_nonneg fun _ => norm_nonneg _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hi.integral_prod_left.mul_const (flatDist a 0)) (ae_of_all _ hpt)).trans ?_
  rw [integral_mul_const, integral_integral_swap hi]
  have hc : Continuous (fun t : ℝ => t * flatDist a 0 * ∫ x, ‖spatialGradient 1 (gradientX f) x‖ ∂dx) :=
    (continuous_id.mul continuous_const).mul continuous_const
  refine (mul_le_mul_of_nonneg_right (integral_mono_ae hi.integral_prod_right
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
      have hw := Rotations.flatDist_wrap_le (t • rep a) 0
      rw [wrap_zero, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le, rep_norm] at hw
      simp_rw [show ∀ x, q x t = ‖gradientX f (x - wrap (t • rep a)) - gradientX f x‖ from fun _ => norm_sub_rev _ _]
      exact (integral_torus_shift_le ((smooth_slice_wrap (smooth_gradientX hf)).of_le (by simp))
        (continuous_spatialGradient 1 (smooth_gradientX hf)).norm
        (fun x => by simpa only [one_mul] using norm_fderiv_wrap_le zero_lt_one (smooth_gradientX hf) x) _).trans
        (mul_le_mul_of_nonneg_right hw hG))) ha).trans_eq ?_
  rw [integral_mul_const, integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one, integral_id]; ring

/-!
## Unit Test Dual

Adjoint and projection of the localization operator; the pairing identity is first proved for general smooth fields.
-/

variable {r b : ℝ} {χ : Torus → ℝ} {φ u v : Slice}

theorem integral_local_rep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Vec → E} (hb : b < 1 / 2) (hg : ∀ y, b < ‖y‖ → g y = 0) : (∫ x, g (rep x) ∂dx) = ∫ y, g y := by
  rw [integral_rep]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
    hg y (lt_of_lt_of_le hb (le_of_not_gt fun h => hy (cube_of_norm_lt h)))

theorem integral_local_rep_tsupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Vec → E} (hb : b < 1 / 2) (hs : tsupport g ⊆ closedBall 0 b) :
    (∫ x, g (rep x) ∂dx) = ∫ y, g y :=
  integral_local_rep hb fun _ hy => image_eq_zero_of_notMem_tsupport fun hm =>
    hy.not_ge (mem_closedBall_zero_iff.mp (hs hm))

theorem cross_inner_cyclic (u v w : Vec) : ⟪crossVec u v, w⟫ = ⟪u, crossVec v w⟫ := by
  simp [PiLp.inner_apply, Axis, Fin.sum_univ_three, crossVec, crossProduct]; ring

theorem integral_unitLocal (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hu : SmoothSlice u) (hφ : SmoothSlice φ) :
    (∫ x, ⟪unitLocal hr χ u x, φ x⟫ ∂dx) = ∫ x, ⟪u x, unitTest hr χ φ x⟫ ∂dx := by
  have hχu : SmoothSlice (fun x => χ x • u x) := fun i => hχ.mul (hu i)
  have hχφ : SmoothSlice (fun x => χ x • φ x) := fun i => hχ.mul (hφ i)
  have hA := cutoffCross_smooth hχ hu; have hB := cutoffCross_outside hc u
  have hD : SmoothSlice (fun x => crossVec (gradientX χ x) (curlLift (density hr) (φ ∘ wrap) (rep x))) := by
    simpa only [show unitTest hr χ φ - (fun x => χ x • φ x) = _ from funext fun x => by
      rw [Pi.sub_apply, unitTest, add_sub_cancel_left]] using (unitTest_smooth hr hb hχ hc hφ).sub hχφ
  have hadj : (∫ x, ⟪φ x, unitCurlAdj hr (cutoffCross χ u) x⟫ ∂dx) =
      ∫ x, ⟪cutoffCross χ u x, curlLift (density hr) (φ ∘ wrap) (rep x)⟫ ∂dx := by
    let F := compactVectorLift (cutoffCross χ u); let U := curlAdj (density hr) F
    have hL := integral_local_rep (g := fun y => ⟪φ (wrap y), U y⟫) hb fun y hy => by
      have hz : U y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy.not_ge (mem_closedBall_zero_iff.mp (curlAdj_lift_support hr h₀ hB hm))
      rw [hz, inner_zero_right]
    have hR := integral_local_rep (g := fun y => ⟪F y, curlLift (density hr) (φ ∘ wrap) y⟫) hb fun y hy => by
      have hz : F y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy.not_ge (mem_closedBall_zero_iff.mp (compactVectorLift_support hB hm))
      rw [hz, inner_zero_left]
    simp only [wrap_rep, F, compactVectorLift_rep hb hB] at hL hR
    simp_rw [unitCurlAdj_eq_rep hr h₀ hb hB]
    exact hL.trans ((integral_curlAdj (density_smooth hr) (compactVectorLift_smooth hb hA hB)
      (density_tsupport hr).subset (compactVectorLift_support hB) (smooth_slice_wrap hφ)).trans hR.symm)
  simp only [unitLocal, unitTest, inner_add_left, inner_add_right]
  rw [integral_add (integrable_inner_slice hχu hφ) (integrable_inner_slice (unitCurlAdj_smooth hr h₀ hb hA hB) hφ),
    integral_add (integrable_inner_slice hu hχφ) (integrable_inner_slice hu hD)]
  congr 1
  · simp only [real_inner_smul_left, real_inner_smul_right]
  · simp_rw [real_inner_comm _ (unitCurlAdj _ _ _)]; rw [hadj]; simp only [cutoffCross, cross_inner_cyclic]

theorem unitCurlAdj_zero (hr : 0 < r) : unitCurlAdj hr 0 = 0 := by simpa only [zero_smul] using unitCurlAdj_smul hr 0 0

theorem curlX_outside (hs : ∀ x, b < flatDist x 0 → u x = 0) (x : Torus) (hx : b < flatDist x 0) : curlX u x = 0 := by
  ext i; rw [curlX_apply, partialX_outside (component_outside hs _) hx, partialX_outside (component_outside hs _) hx, sub_zero]; rfl

private theorem eq_on_flat_closedBall {a : ℝ} (ha : 0 < a) {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : Torus → E} (hf : Continuous f) (hg : Continuous g) (hi : ∀ x, flatDist x 0 < a → f x = g x)
    (x : Torus) (hx : flatDist x 0 ≤ a) : f x = g x := by
  have hc := closure_minimal (s := ball (0 : Vec) a) (t := {y | f (wrap y) = g (wrap y)})
    (fun y hy => hi _ (by have := Rotations.flatDist_wrap_le y 0; rw [wrap_zero] at this; exact this.trans_lt (mem_ball.mp hy)))
    (isClosed_eq (hf.comp wrap_continuous) (hg.comp wrap_continuous))
  rw [closure_ball _ ha.ne'] at hc
  simpa only [wrap_rep] using (show f (wrap (rep x)) = g (wrap (rep x)) from hc (by rw [mem_closedBall_zero_iff, rep_norm]; exact hx))

theorem cutoff_closed_inside {a : ℝ} (ha : 0 < a) (hχ : SmoothScalar χ)
    (hi : ∀ x, flatDist x 0 < a → χ x = 1) (x : Torus) (hx : flatDist x 0 ≤ a) :
    χ x = 1 ∧ gradientX χ x = 0 :=
  ⟨eq_on_flat_closedBall ha hχ.continuous continuous_const hi x hx,
   eq_on_flat_closedBall ha (smooth_gradientX hχ).continuous continuous_const (fun _ hy => gradientX_inside hi hy) x hx⟩

theorem unitTest_closed_inside (hr : 0 < r) {a : ℝ} (ha : 0 < a) (hχ : SmoothScalar χ)
    (hi : ∀ x, flatDist x 0 < a → χ x = 1) (φ : Slice) (x : Torus) (hx : flatDist x 0 ≤ a) :
    unitTest hr χ φ x = φ x := by
  obtain ⟨hv, hg⟩ := cutoff_closed_inside ha hχ hi x hx
  rw [unitTest, hv, one_smul, hg, crossVec_zero_left, add_zero]

/-!
## Torus Moments

First moments on the local ball. The coordinate branch rep jumps across the boundary of the fundamental cell
and is differentiated only after multiplication by a compactly supported factor; for the Laplacian of a divergence-free field, killing affine moments requires only vorticity support.
-/

variable {b : ℝ} {f : Torus → ℝ} {u : Slice}

def coordProduct (i : Axis) (f : Torus → ℝ) (x : Torus) : ℝ := rep x i * f x

private theorem coordProduct_lift (i : Axis) : compactLift (coordProduct i f) = fun y => y i * compactLift f y :=
  funext fun y => by
    by_cases hy : ‖y‖ < 1 / 2
    · simp only [compactLift, ite_eq_left hy, coordProduct, rep_wrap (cube_of_norm_lt hy)]
    · simp only [compactLift, ite_eq_right hy, mul_zero]

private theorem coordProduct_outside (hs : ∀ x, b < flatDist x 0 → f x = 0) (i : Axis)
    (x : Torus) (hx : b < flatDist x 0) : coordProduct i f x = 0 := by rw [coordProduct, hs x hx, mul_zero]

private theorem coordProduct_lift_smooth (hb : b < 1 / 2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (i : Axis) : ContDiff ℝ ∞ (compactLift (coordProduct i f)) := by
  rw [coordProduct_lift]; exact (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).contDiff.mul (compactLift_smooth hb hf hs)

private theorem smooth_coordProduct (hb : b < 1 / 2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (i : Axis) : SmoothScalar (coordProduct i f) := by
  rw [← compactLift_period hb (coordProduct_outside hs i)]
  exact contDiff_local_period hb (compactLift_support (coordProduct_outside hs i)) (coordProduct_lift_smooth hb hf hs i)

private theorem smooth_coord_slice (hb : b < 1 / 2) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (i : Axis) : SmoothSlice (fun x => rep x i • u x) :=
  fun j => smooth_coordProduct hb (hu j) (component_outside hs j) i

private theorem laplacianSlice_eq_neg_curl (hu : SmoothSlice u) (hd : divergenceX u = 0) :
    laplacianSlice u = -curlX (curlX u) := by rw [curlX_curlX hu, hd, gradientX_zero, zero_sub, neg_neg]

theorem laplacianSlice_outside (hu : SmoothSlice u) (hd : divergenceX u = 0)
    (hs : ∀ x, b < flatDist x 0 → curlX u x = 0) (x : Torus) (hx : b < flatDist x 0) : laplacianSlice u x = 0 := by
  rw [laplacianSlice_eq_neg_curl hu hd, Pi.neg_apply, curlX_outside hs x hx, neg_zero]

private theorem integral_laplacianSlice (hu : SmoothSlice u) : (∫ x, laplacianSlice u x ∂dx) = 0 := by
  simp_rw [laplacianSlice, Finset.sum_apply]
  rw [integral_finsetSum _ fun j _ => (smooth_partialSlice (smooth_partialSlice hu j) j).integrable]
  exact Finset.sum_eq_zero fun j _ => integral_partialSlice (smooth_partialSlice hu j) j

private theorem integral_coord_laplacianSlice (hb : b < 1 / 2) (hu : SmoothSlice u)
    (hd : divergenceX u = 0) (hs : ∀ x, b < flatDist x 0 → curlX u x = 0) (i : Axis) :
    (∫ x, rep x i • laplacianSlice u x ∂dx) = 0 := by
  have hint_prod (v : Torus → ℝ) (hv : SmoothScalar v) (hsv : ∀ x, b < flatDist x 0 → v x = 0)
      (l : Axis) : (∫ x, coordProduct i (partialX l v) x ∂dx) = -(∫ x, v x ∂dx) * Hill.axis l i := by
    have hpx (x : Torus) : partialX l (coordProduct i v) x = coordProduct i (partialX l v) x + v x * Hill.axis l i := by
      rw [← compactLift_period hb (coordProduct_outside hsv i),
        partialX_local_period hb (compactLift_support (coordProduct_outside hsv i)) (coordProduct_lift_smooth hb hv hsv i),
        coordProduct_lift]
      let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
      change fderiv ℝ ((L : Vec → ℝ) * compactLift v) (rep x) (Hill.axis l) = _
      rw [(L.hasFDerivAt.mul ((compactLift_smooth hb hv hsv).differentiable (by simp) (rep x)).hasFDerivAt).fderiv]
      change rep x i * dir (Hill.axis l) (compactLift v) (rep x) + compactLift v (rep x) * Hill.axis l i = _
      rw [dir_compactLift hb hv hsv, compactLift_rep hb (fun _ hy => partialX_outside hsv hy l),
        compactLift_rep hb hsv, coordProduct]
    have h0 := integral_partialX_zero (smooth_coordProduct hb hv hsv i) l
    simp_rw [hpx] at h0
    rw [integral_add ((smooth_coordProduct hb (hv.partialX l) (fun _ hy => partialX_outside hsv hy l) i).memLp 1 |>.integrable le_rfl)
      (((hv.memLp 1).integrable le_rfl).mul_const _), integral_mul_const] at h0
    rw [neg_mul]; exact eq_neg_of_add_eq_zero_left h0
  let w := curlX u; have hw := smooth_curlX hu
  have hcomp (j : Axis) : (∫ x, w x j ∂dx) = 0 := by
    change (∫ x, (EuclideanSpace.proj j : Vec →L[ℝ] ℝ) (w x) ∂dx) = 0
    rw [(EuclideanSpace.proj j : Vec →L[ℝ] ℝ).integral_comp_comm hw.integrable, integral_curlX hu, map_zero]
  have hcurl : (∫ x, rep x i • curlX w x ∂dx) = 0 := by
    have hi (j l : Axis) := ((smooth_coordProduct hb ((hw j).partialX l)
      (fun _ hx => partialX_outside (component_outside hs j) hx l) i).memLp 1).integrable le_rfl
    ext j; change (EuclideanSpace.proj j : Vec →L[ℝ] ℝ) (∫ x, rep x i • curlX w x ∂dx) = 0
    rw [← (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).integral_comp_comm
      (smooth_coord_slice hb (smooth_curlX hw) (curlX_outside hs) i).integrable]
    change (∫ x, rep x i * curlX w x j ∂dx) = 0; simp_rw [curlX_apply, mul_sub]
    change (∫ x, coordProduct i (partialX (j + 1) (fun y => w y (j + 2))) x -
      coordProduct i (partialX (j + 2) (fun y => w y (j + 1))) x ∂dx) = 0
    rw [integral_sub (hi _ _) (hi _ _), hint_prod _ (hw _) (component_outside hs _),
      hint_prod _ (hw _) (component_outside hs _), hcomp, hcomp, neg_zero, zero_mul, zero_mul, sub_self]
  simp_rw [laplacianSlice_eq_neg_curl hu hd, Pi.neg_apply, smul_neg]
  rw [integral_neg, hcurl, neg_zero]

end

/-!
## Unit Residual

Localization on test spaces, residuals, and measures; the exterior projection is removed solely via the adjoint on the test space.
-/

section

open scoped ContDiff

variable {r b : ℝ} {χ : Torus → ℝ} {φ ψ u : Slice}

theorem unitTest_add (hr : 0 < r) (χ : Torus → ℝ) (hφ : SmoothSlice φ) (hψ : SmoothSlice ψ) :
    unitTest hr χ (φ + ψ) = unitTest hr χ φ + unitTest hr χ ψ := by
  have hray (x y : Vec) : rayIntegral ((φ + ψ) ∘ wrap) x y = rayIntegral (φ ∘ wrap) x y + rayIntegral (ψ ∘ wrap) x y := by
    have hcont (v : Slice) (hv : SmoothSlice v) : Continuous (ray (v ∘ wrap) x y) :=
      (contDiff_ray (smooth_slice_wrap hv)).continuous.comp (f := fun t : ℝ => ((x, y), t)) (continuous_const.prodMk continuous_id)
    rw [rayIntegral, rayIntegral, rayIntegral,
      ← intervalIntegral.integral_add ((hcont φ hφ).intervalIntegrable _ _) ((hcont ψ hψ).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun t _ => by
      simp only [ray, ← crossL_apply, Function.comp_apply, Pi.add_apply, map_add, add_apply, smul_add]
  have he (x : Vec) : curlLift (density hr) ((φ + ψ) ∘ wrap) x =
      curlLift (density hr) (φ ∘ wrap) x + curlLift (density hr) (ψ ∘ wrap) x := by
    simp only [curlLift, hray, smul_add]
    exact integral_add
      (integrable_rayIntegral (density_smooth hr).continuous (density_compact hr) (smooth_slice_wrap hφ) x)
      (integrable_rayIntegral (density_smooth hr).continuous (density_compact hr) (smooth_slice_wrap hψ) x)
  funext x; simp only [unitTest, Pi.add_apply, he, ← crossL_apply, map_add, smul_add]; abel

theorem unitTest_smul (hr : 0 < r) (χ : Torus → ℝ) (a : ℝ) (φ : Slice) :
    unitTest hr χ (a • φ) = a • unitTest hr χ φ := by
  have he (x : Vec) : curlLift (density hr) ((a • φ) ∘ wrap) x = a • curlLift (density hr) (φ ∘ wrap) x := by
    have hray (y : Vec) : rayIntegral ((a • φ) ∘ wrap) x y = a • rayIntegral (φ ∘ wrap) x y := by
      simp only [rayIntegral, ray, ← crossL_apply, Function.comp_apply, Pi.smul_apply,
        map_smul, smul_apply, smul_comm _ a, intervalIntegral.integral_smul]
    simp only [curlLift, hray, smul_comm _ a, integral_smul]
  funext x; simp only [unitTest, Pi.smul_apply, he, ← crossL_apply, map_smul, smul_add, smul_comm _ a]

variable (hr : 0 < r) (hb : b < 1 / 2) (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)

@[expose] def localizeTest : SpatialTest →ₗ[ℝ] SpatialTest where
  toFun φ := ⟨unitTest hr χ φ.val, unitTest_smooth hr hb hχ hc (test_smooth φ),
    leray_unitTest hr hb hχ hc (test_smooth φ) (test_divergence_zero φ)⟩
  map_add' φ ψ := Subtype.ext (unitTest_add hr χ (test_smooth φ) (test_smooth ψ))
  map_smul' a φ := Subtype.ext (unitTest_smul hr χ a φ.val)

@[expose] def localizeResidual : Residual →ₗ[ℝ] Residual where
  toFun G := G.comp (localizeTest hr hb hχ hc)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem localizeTest_apply (φ : SpatialTest) : (localizeTest hr hb hχ hc φ).val = unitTest hr χ φ.val := rfl
theorem localizeResidual_apply (G : Residual) (φ : SpatialTest) :
    localizeResidual hr hb hχ hc G φ = G (localizeTest hr hb hχ hc φ) := rfl

theorem localizeResidual_eq_of_agree {a : ℝ} (ha : 0 < a) (hi : ∀ x, flatDist x 0 < a → χ x = 1) {G : Residual}
    (hG : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ a → φ.val x = ψ.val x) → G φ = G ψ) :
    localizeResidual hr hb hχ hc G = G :=
  LinearMap.ext fun φ => hG _ _ (unitTest_closed_inside hr ha hχ hi φ.val)

theorem localizeResidual_force (h₀ : r / 16 ≤ b) (hu : SmoothSlice u) :
    localizeResidual hr hb hχ hc (forceAction dx u hu.integrable) =
      forceAction dx (unitLocal hr χ u) (unitLocal_smooth hr h₀ hb hχ hc hu).integrable := by
  ext φ; change (∫ x, ⟪unitTest hr χ φ.val x, u x⟫ ∂dx) = ∫ x, ⟪φ.val x, unitLocal hr χ u x⟫ ∂dx
  simp_rw [real_inner_comm _ (unitTest _ _ _ _), real_inner_comm (unitLocal _ _ _ _)]
  exact (integral_unitLocal hr h₀ hb hχ hc hu (test_smooth φ)).symm

theorem EquivariantResidual.localize {G : Residual} (hG : EquivariantResidual G)
    (he : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) : EquivariantResidual (localizeResidual hr hb hχ hc G) := by
  have hray (g : Gamma) (φ : Slice) (y u : Vec) :
      rayIntegral (push g φ ∘ wrap) (rotate g y) (rotate g u) = rotate g (rayIntegral (φ ∘ wrap) y u) := by
    rw [rayIntegral, rayIntegral, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    simp_rw [show ∀ t, ray (push g φ ∘ wrap) (rotate g y) (rotate g u) t = rotate g (ray (φ ∘ wrap) y u t) from fun t => by
      rw [ray, ray, Function.comp_apply, ← map_smul, ← map_smul, ← map_add, wrap_rotate,
        push, act_inv_act, Function.comp_apply, map_smul, rotate_crossVec, map_sub]]
    exact (rotate g).toLinearIsometry.integral_comp_comm _
  have hlift (g : Gamma) (φ : Slice) (y : Vec) :
      curlLift (density hr) (push g φ ∘ wrap) (rotate g y) = rotate g (curlLift (density hr) (φ ∘ wrap) y) := by
    let R := (rotate g).toContinuousLinearEquiv
    rw [curlLift, curlLift, ← (rotate g).measurePreserving.integral_comp (rotate g).toMeasurableEquiv.measurableEmbedding]
    change _ = R (∫ u, density hr u • rayIntegral (φ ∘ wrap) y u); rw [← R.integral_comp_comm]
    exact integral_congr_ae (ae_of_all _ fun u => by
      change density hr (rotate g u) • rayIntegral _ _ (rotate g u) = rotate g (density hr u • rayIntegral _ _ u)
      rw [density_radial, hray, map_smul])
  have htest (g : Gamma) (φ : SpatialTest) :
      localizeTest hr hb hχ hc (pushTest g φ) = pushTest g (localizeTest hr hb hχ hc φ) := by
    refine Subtype.ext (push_eq_of_rotate g fun x => ?_).symm
    change unitTest hr χ (push g φ.val) (act g x) = rotate g (unitTest hr χ φ.val x)
    by_cases hx : b < flatDist x 0
    · have hy := flatDist_act g x 0; rw [act_zero] at hy
      rw [unitTest_outside hr hc _ _ (by rw [hy]; exact hx), unitTest_outside hr hc _ x hx, map_zero]
    have hrep : rep (act g x) = rotate g (rep x) := by
      have h : ‖rotate g (rep x)‖ < 1 / 2 := by rw [LinearIsometryEquiv.norm_map, rep_norm]; exact (le_of_not_gt hx).trans_lt hb
      simpa only [wrap_rotate, wrap_rep] using rep_wrap (cube_of_norm_lt h)
    rw [unitTest, unitTest, he g, push, act_inv_act, equivariant_gradient hχ he g, hrep, hlift, map_add, map_smul, rotate_crossVec]
  intro g; ext φ
  change G (localizeTest hr hb hχ hc (pushTest g⁻¹ φ)) = G (localizeTest hr hb hχ hc φ); rw [htest g⁻¹ φ]
  simpa [pushResidual_apply] using congrArg (fun U : Residual => U (localizeTest hr hb hχ hc φ)) (hG g)

end

/-!
## Moment Convolution

Convolution L¹ bound after cancelling constant and linear moments. Retain the actual second moment of the source first,
then substitute the radius for a Laplacian supported in the ball; only continuity of the coordinate-density product is required.
-/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Torus → E} {v : Slice} {b : ℝ} {K : Torus → ℝ}

private theorem torusTaylor_smul (K : Torus → ℝ) (u : Torus → E) (x y : Torus) :
    torusTaylor K x y • u y = K (x - y) • u y - K x • u y + ∑ j, partialX j K x • (rep y j • u y) := by
  simp only [torusTaylor, Hill.inner_sum, add_smul, sub_smul, Finset.sum_smul, mul_smul]; rfl

private theorem integral_norm_convolution_moment [CompleteSpace E] (hK : SmoothScalar K)
    (hu : Continuous u) (hc : ∀ j : Axis, Continuous (fun y => rep y j • u y))
    (hz : (∫ y, u y ∂dx) = 0) (hm : ∀ j : Axis, (∫ y, rep y j • u y ∂dx) = 0) :
    (∫ x, ‖∫ y, K (x - y) • u y ∂dx‖ ∂dx) ≤
      (∫ y, ‖u y‖ * flatDist y 0 ^ 2 ∂dx) * ((∫ x, ‖spatialGradient 1 (gradientX K) x‖ ∂dx) / 2) := by
  have hct : Continuous (fun z : Torus × Torus => torusTaylor K z.1 z.2 • u z.2) := by
    simp_rw [torusTaylor_smul]
    exact (((hK.continuous.comp (continuous_fst.sub continuous_snd)).smul (hu.comp continuous_snd)).sub
      ((hK.continuous.comp continuous_fst).smul (hu.comp continuous_snd))).add
      (continuous_finsetSum _ fun j _ => ((hK.partialX j).continuous.comp continuous_fst).smul ((hc j).comp continuous_snd))
  have hconv (x : Torus) : (∫ y, K (x - y) • u y ∂dx) = ∫ y, torusTaylor K x y • u y ∂dx := by
    have h1 : Integrable (fun y => K (x - y) • u y) dx :=
      ((hK.continuous.comp (continuous_const.sub continuous_id)).smul hu).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h2 : Integrable (fun y => K x • u y) dx := (continuous_const.smul hu).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h3 (j : Axis) : Integrable (fun y => partialX j K x • (rep y j • u y)) dx :=
      (continuous_const.smul (hc j)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h12 : Integrable (fun y => K (x - y) • u y - K x • u y) dx := h1.sub h2
    simp_rw [torusTaylor_smul]
    rw [integral_add h12 (integrable_finsetSum _ fun j _ => h3 j), integral_sub h1 h2,
      integral_smul, hz, smul_zero, sub_zero, integral_finsetSum _ fun j _ => h3 j]
    simp_rw [integral_smul, hm, smul_zero, Finset.sum_const_zero, add_zero]
  have hi := hct.integrable_of_hasCompactSupport (μ := dx.prod dx) (.of_compactSpace _)
  have hj := (hu.norm.mul ((continuous_flatDist 0).pow 2)).integrable_of_hasCompactSupport (μ := dx) (.of_compactSpace _)
  simp_rw [hconv]
  refine (integral_mono hi.integral_prod_left.norm hi.norm.integral_prod_left fun _ => norm_integral_le_integral_norm _).trans ?_
  rw [integral_integral_swap hi.norm, ← integral_mul_const]
  exact integral_mono hi.norm.integral_prod_right (hj.mul_const _) fun y => by
    simp only [norm_smul, integral_mul_const]
    exact (mul_le_mul_of_nonneg_right (integral_torusTaylor_hessian hK y) (norm_nonneg (u y))).trans_eq (by ring)

private theorem FiniteSymbol.vector_laplacian_moment {m : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m)
    (hb : b < 1 / 2) (hv : SmoothSlice v) (hd : divergenceX v = 0) (hs : ∀ x, b < flatDist x 0 → curlX v x = 0) :
    (∫ x, ‖vectorMultiplier m (laplacianSlice v) x‖ ∂dx) ≤
      (b ^ 2 * ∫ y, ‖laplacianSlice v y‖ ∂dx) * ((∫ x, ‖spatialGradient 1 (gradientX (kernel m)) x‖ ∂dx) / 2) := by
  have hu := smooth_laplacianSlice hv; have ht := laplacianSlice_outside hv hd hs
  have hsq : (∫ y, ‖laplacianSlice v y‖ * flatDist y 0 ^ 2 ∂dx) ≤ b ^ 2 * ∫ y, ‖laplacianSlice v y‖ ∂dx := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
      ((hu.continuous.norm.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _) (ae_of_all _ fun y => ?_)
    change ‖laplacianSlice v y‖ * flatDist y 0 ^ 2 ≤ b ^ 2 * ‖laplacianSlice v y‖
    rcases lt_or_ge b (flatDist y 0) with h | h
    · rw [ht y h, norm_zero, zero_mul, mul_zero]
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by rw [← rep_norm]; exact norm_nonneg _) h 2) (norm_nonneg _)
  simp_rw [hm.vector_eq_integral hu.integrable]
  exact (integral_norm_convolution_moment hm.smooth_kernel hu.continuous (fun j => (smooth_coord_slice hb hu ht j).continuous)
    (integral_laplacianSlice hv) (integral_coord_laplacianSlice hb hv hd hs)).trans
    (mul_le_mul_of_nonneg_right hsq (div_nonneg (integral_nonneg fun _ => norm_nonneg _) (by norm_num)))

end

/-!
## Unit Test Derivative

First derivative of torus test localization: differentiate the full formula on the cutoff support, and handle the complement by local vanishing.
-/

section

open scoped ContDiff Topology

variable {r b M N : ℝ} {χ : Torus → ℝ} {φ : Slice}

theorem partialSlice_outside (hs : ∀ x, b < flatDist x 0 → φ x = 0) (j : Axis) (x : Torus)
    (hx : b < flatDist x 0) : partialSlice j φ x = 0 := by ext i; exact partialX_outside (component_outside hs i) hx j

private theorem flatDist_wrap_le_of_norm {y : Vec} (hy : ‖y‖ ≤ b) : flatDist (wrap y) 0 ≤ b := by
  have h := flatDist_wrap_le y 0; rw [wrap_zero, dist_zero_right] at h; exact h.trans hy

private theorem norm_curlLift_rep (hr : 0 < r) (h₀ : r / 16 ≤ b)
    (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M) (x : Torus) (hx : flatDist x 0 ≤ b) :
    ‖curlLift (density hr) (φ ∘ wrap) (rep x)‖ ≤ M * (flatDist x 0 + r / 16) / 2 := by
  rw [← rep_norm]
  exact norm_curlLift_le hr h₀ (fun _ hy => hM _ (flatDist_wrap_le_of_norm hy)) (by rwa [rep_norm])

private theorem norm_partialSlice_unitTest (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hφ : SmoothSlice φ) (j : Axis)
    (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M) (hN : ∀ z, flatDist z 0 ≤ b → ‖partialSlice j φ z‖ ≤ N)
    (x : Torus) (hx : flatDist x 0 ≤ b) :
    ‖partialSlice j (unitTest hr χ φ) x‖ ≤
      (|partialX j χ x| * ‖φ x‖ + |χ x| * ‖partialSlice j φ x‖) +
      (‖partialSlice j (gradientX χ) x‖ * (M * (flatDist x 0 + r / 16) / 2) +
       ‖gradientX χ x‖ * (M / 2 + N * (flatDist x 0 + r / 16) / 3)) := by
  let A := fun y => (χ ∘ wrap) y • (φ ∘ wrap) y
  let B := fun y => crossVec ((gradientX χ ∘ wrap) y) (curlLift (density hr) (φ ∘ wrap) y)
  have he : unitTest hr χ φ ∘ wrap =ᶠ[𝓝 (rep x)] A + B :=
    (continuous_norm.continuousAt.eventually
      (gt_mem_nhds (by rw [rep_norm]; exact hx.trans_lt hb : ‖rep x‖ < 1 / 2))).mono fun y hy => by
      rw [Function.comp_apply, unitTest, rep_wrap (cube_of_norm_lt hy)]; rfl
  have hη := Damped.smooth_wrap hχ; have hU := smooth_curlLift_wrap hr hφ
  have hG := smooth_slice_wrap (smooth_gradientX hχ)
  have hA : ContDiff ℝ ∞ A := hη.smul (smooth_slice_wrap hφ)
  have hB : ContDiff ℝ ∞ B := contDiff_cross.comp (hG.prodMk hU)
  have hdirA : dir (axis j) A (rep x) = partialX j χ x • φ x + χ x • partialSlice j φ x := by
    have hχ' : fderiv ℝ (χ ∘ wrap) (rep x) (axis j) = partialX j χ x := by
      rw [← partialX_lift (g := χ) (v := χ ∘ wrap) (fun _ => rfl) (hη.differentiable (by simp)), wrap_rep]
    change fderiv ℝ ((χ ∘ wrap) • (φ ∘ wrap)) (rep x) (axis j) = _
    rw [((hη.differentiable (by simp) _).hasFDerivAt.smul ((smooth_slice_wrap hφ).differentiable (by simp) _).hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Function.comp_apply,
      fderiv_wrap_axis hφ, wrap_rep, hχ']; abel
  have hdirB : dir (axis j) B (rep x) =
      crossVec (partialSlice j (gradientX χ) x) (curlLift (density hr) (φ ∘ wrap) (rep x)) +
      crossVec (gradientX χ x) (dir (axis j) (curlLift (density hr) (φ ∘ wrap)) (rep x)) := by
    change fderiv ℝ (fun z => (crossL ∘ (gradientX χ ∘ wrap)) z (curlLift (density hr) (φ ∘ wrap) z)) (rep x) (axis j) = _
    rw [((crossL.hasFDerivAt.comp (rep x) (hG.differentiable (by simp) _).hasFDerivAt).clm_apply
      (hU.differentiable (by simp) _).hasFDerivAt).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      Function.comp_apply, crossL_apply, fderiv_wrap_axis (smooth_gradientX hχ), wrap_rep, dir]; abel
  have hpart : partialSlice j (unitTest hr χ φ) x =
      (partialX j χ x • φ x + χ x • partialSlice j φ x) +
      (crossVec (partialSlice j (gradientX χ) x) (curlLift (density hr) (φ ∘ wrap) (rep x)) +
       crossVec (gradientX χ x) (dir (axis j) (curlLift (density hr) (φ ∘ wrap)) (rep x))) := by
    have hf := fderiv_wrap_axis (unitTest_smooth hr hb hχ hc hφ) (rep x) j
    rw [wrap_rep, he.fderiv_eq, fderiv_add (hA.differentiable (by simp) _) (hB.differentiable (by simp) _), add_apply] at hf
    rw [← hf]; exact congrArg₂ (· + ·) hdirA hdirB
  have hdirLift : ‖dir (axis j) (curlLift (density hr) (φ ∘ wrap)) (rep x)‖ ≤ M / 2 + N * (flatDist x 0 + r / 16) / 3 := by
    simpa only [axis_norm, mul_one, rep_norm] using norm_dir_curlLift_le hr h₀ (smooth_slice_wrap hφ) (axis j)
      (fun _ hy => hM _ (flatDist_wrap_le_of_norm hy)) (N := N) (y := rep x)
      (fun _ hy => by rw [dir, fderiv_wrap_axis hφ]; exact hN _ (flatDist_wrap_le_of_norm hy)) (by rwa [rep_norm])
  rw [hpart]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]))
    ((norm_add_le _ _).trans (add_le_add
      ((norm_crossVec_le _ _).trans (mul_le_mul_of_nonneg_left (norm_curlLift_rep hr h₀ hM x hx) (norm_nonneg _)))
      ((norm_crossVec_le _ _).trans (mul_le_mul_of_nonneg_left hdirLift (norm_nonneg _))))))

end

/-!
## Band Moments

Long-wave Green band kernel for the old velocity. After cancelling affine moments, the squared wavelength is replaced by the squared actual support radius,
while higher derivatives are still charged at the true wavelength.
-/

section

open Damped

variable {f : Torus → ℝ} {L r R : ℝ} {v : Slice}

@[expose] def greenTaylorCost (js : List Axis) : ℝ :=
  (∑ j : Axis, ∑ i : Axis, kernelMoment (derivsProfile (j :: i :: js) (greenProfile bandProfile)) 0) / 2

theorem greenTaylorCost_nonneg (js : List Axis) : 0 ≤ greenTaylorCost js :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => kernelMoment_nonneg _ _) (by norm_num)

private theorem green_band_hessian (hr : 0 < r) (js : List Axis) :
    (∫ x, ‖spatialGradient 1 (gradientX (kernel (derivsSymbol js (greenSymbol (bandSymbol r))))) x‖ ∂dx) / 2 ≤
      greenTaylorCost js / r ^ js.length := by
  have hm := (finite_bandSymbol hr).green.derivs js
  have hi (j i : Axis) := integrable_partialMass hm.smooth_kernel [j, i]
  have hj (j : Axis) := integrable_finsetSum Finset.univ fun i _ => hi j i
  have hhess : (∫ x, ‖spatialGradient 1 (gradientX (kernel (derivsSymbol js (greenSymbol (bandSymbol r))))) x‖ ∂dx) ≤
      ∑ j, ∑ i, partialMass [j, i] (kernel (derivsSymbol js (greenSymbol (bandSymbol r)))) := by
    simp only [partialMass, ← integral_finsetSum _ (fun i _ => hi _ i), ← integral_finsetSum _ (fun j _ => hj j)]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (integrable_finsetSum _ fun j _ => hj j) (ae_of_all _ fun x => ?_)
    change ‖spatialGradient 1 (gradientX _) x‖ ≤ ∑ j, ∑ i, ‖partials [j, i] _ x‖
    rw [spatialGradient, inv_one, one_smul]
    exact (norm_three_le_sum _).trans (Finset.sum_le_sum fun j _ => norm_three_le_sum _)
  have h (j i : Axis) : partialMass [j, i] (kernel (derivsSymbol js (greenSymbol (bandSymbol r)))) ≤
      kernelMoment (derivsProfile (j :: i :: js) (greenProfile bandProfile)) 0 / r ^ js.length := by
    rw [partialMass, hm.partialXs_kernel]; simp only [Real.norm_eq_abs]
    exact (green_band_kernel_L1 hr (j :: i :: js)).trans_eq (by rw [List.length_cons, List.length_cons]; field_simp; ring)
  refine (div_le_div_of_nonneg_right (hhess.trans (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => h j i))
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  simp only [greenTaylorCost, ← Finset.sum_div]; ring

theorem coarse_velocity_moment {A : ℝ} (hL : 0 < L) (hb : R / L < 1 / 2)
    (hv : SmoothSlice v) (hd : divergenceX v = 0) (hs : ∀ x, R / L < flatDist x 0 → curlX v x = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ A) (r : ℝ) (js : List Axis) :
    physicalL1 L (physicalPartial L js (coarseVelocity L r v)) ≤
      greenTaylorCost js * A * R ^ 2 * ∑ i ∈ retained L r, ((wavelength L i) ^ js.length)⁻¹ := by
  rw [coarseVelocity, physicalPartial_sum (u := fun i => priorBand L i v) (fun i _ => smooth_oldBand hL i v), Finset.mul_sum]
  refine (Damped.physicalL1_sum_le hL fun i _ => physicalPartial_integrable (smooth_oldBand hL i v) L js).trans
    (Finset.sum_le_sum fun i _ => ?_)
  have hi := wavelength_pos hL i; have ht := div_pos hi hL; have hm := finite_bandSymbol ht
  have hmom := ((hm.green.derivs js).vector_laplacian_moment hb hv hd hs).trans
    (mul_le_mul_of_nonneg_left (green_band_hessian ht js) (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => norm_nonneg _)))
  have hprior : physicalL1 L (physicalPartial L js (priorBand L i v)) ≤
      greenTaylorCost js * (L * ∫ x, ‖laplacianSlice v x‖ ∂dx) * R ^ 2 / (wavelength L i) ^ js.length := by
    simp only [priorBand, physicalL1, physicalPartial, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (L ^ js.length)⁻¹),
      hm.norm_partials_laplacian (bandSymbol_zero _) hv, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmom (by positivity)) (by positivity)).trans_eq
      (by rw [div_pow, div_pow]; field_simp)
  refine hprior.trans ?_; rw [div_eq_mul_inv]; have hgc := greenTaylorCost_nonneg js; gcongr

theorem retained_card_log (hr : 0 < r) (hrL : r ≤ L) :
    ((retained L r).card : ℝ) ≤ 1 + Real.log (L / r) / Real.log 2 := by
  have hs : (retained L r).Nonempty := ⟨0, (mem_retained hr).mpr (by simpa only [wavelength, pow_zero, div_one] using hrL)⟩
  let k := (retained L r).max' hs
  have hu : (retained L r).card ≤ k + 1 :=
    (Finset.card_le_card (t := Finset.range (k + 1)) fun _ hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ _ hi))).trans_eq (Finset.card_range _)
  have he := Real.log_le_log (by positivity) ((le_div_iff₀ hr).mpr
    ((mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp ((mem_retained hr).mp (Finset.max'_mem _ hs)))))
  rw [Real.log_pow] at he; rw [add_comm]
  exact (show ((retained L r).card : ℝ) ≤ k + 1 by exact_mod_cast hu).trans
    (add_le_add_left ((le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr he) _)

end

/-!
## Unit Test Gradient

First-order test bound in physical coordinates: take column norms before applying the triangle inequality, preserving the coefficient of the original field gradient.
-/

section

def rowSizes {E : Type*} [NormedAddCommGroup E] (A : PiLp 2 (fun _ : Axis => E)) : Vec := WithLp.toLp 2 fun j => ‖A j‖

private theorem norm_rowSizes {E : Type*} [NormedAddCommGroup E] (A : PiLp 2 (fun _ : Axis => E)) : ‖rowSizes A‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp [rowSizes])

theorem norm_stress_le_rows_const {A : StressSpace} {C : ℝ} (hC : 0 ≤ C) (h : ∀ j, ‖A j‖ ≤ C) :
    ‖A‖ ≤ Real.sqrt 3 * C := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  exact (Finset.sum_le_sum (s := Finset.univ) fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2).trans_eq (by simp [Axis])

private theorem norm_rows_le {A B H : StressSpace} {P : Vec} {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ j, ‖A j‖ ≤ (a * ‖P j‖ + b * ‖B j‖) + (c * ‖H j‖ + d)) :
    ‖A‖ ≤ (a * ‖P‖ + b * ‖B‖) + (c * ‖H‖ + Real.sqrt 3 * d) := by
  let O : Vec := WithLp.toLp 2 fun _ => (1 : ℝ)
  have hO : ‖O‖ = Real.sqrt 3 := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    (by rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; simp [O, Axis])
  let w := a • rowSizes P + b • rowSizes B + (c • rowSizes H + d • O)
  have he : ‖A‖ ≤ ‖w‖ := le_of_sq_le_sq (by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _)
      (by rw [Real.norm_eq_abs]; exact (show ‖A j‖ ≤ w j by simpa [w, rowSizes, O] using h j).trans (le_abs_self _)) _)
    (norm_nonneg _)
  refine he.trans ((norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans_eq ?_))
  simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, Real.norm_of_nonneg hc,
    Real.norm_of_nonneg hd, norm_rowSizes, hO, mul_comm d]

variable {D r b M N A G H : ℝ} {χ : Torus → ℝ} {φ : Slice}

theorem unitTest_physical (hD : 0 < D) (hr : 0 < r) (h₀ : r / 16 ≤ b)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hA : ∀ x, |χ x| ≤ A)
    (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G) (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M) (x : Torus) :
    ‖unitTest hr χ φ x‖ ≤ A * M + G * (M * (D * (b + r / 16)) / 2) := by
  have hb := (show 0 < r / 16 by positivity).trans_le h₀
  have hM₀ := (norm_nonneg _).trans (hM 0 (by simpa [flatDist] using hb.le))
  have hA₀ := (abs_nonneg _).trans (hA 0); have hG₀ := (norm_nonneg _).trans (hG 0)
  rcases le_or_gt (flatDist x 0) b with hx | hx
  · have hx₀ : 0 ≤ flatDist x 0 := by rw [← rep_norm]; exact norm_nonneg _
    have hraw : ‖unitTest hr χ φ x‖ ≤ |χ x| * ‖φ x‖ +
        ‖D⁻¹ • gradientX χ x‖ * (M * (D * (flatDist x 0 + r / 16)) / 2) := by
      refine (show ‖unitTest hr χ φ x‖ ≤ |χ x| * ‖φ x‖ + ‖gradientX χ x‖ * (M * (flatDist x 0 + r / 16) / 2) from by
        rw [unitTest]; exact (norm_add_le _ _).trans (add_le_add ((norm_smul _ _).trans_le (by rw [Real.norm_eq_abs]))
          ((norm_crossVec_le _ _).trans (mul_le_mul_of_nonneg_left (norm_curlLift_rep hr h₀ hM x hx) (norm_nonneg _))))).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hD).le]; field_simp
    refine hraw.trans ?_; have := hA x; have := hG x; have := hM x hx; gcongr
  · rw [unitTest_outside hr hc _ _ hx, norm_zero]; positivity

theorem spatialGradient_unitTest (hD : 0 < D) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hφ : SmoothSlice φ)
    (hA : ∀ x, |χ x| ≤ A) (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G)
    (hH : ∀ x, ‖D⁻¹ • spatialGradient D (gradientX χ) x‖ ≤ H)
    (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M) (hN : ∀ z, flatDist z 0 ≤ b → ‖spatialGradient D φ z‖ ≤ N) (x : Torus) :
    ‖spatialGradient D (unitTest hr χ φ) x‖ ≤
      (M * G + A * N) + (M * (D * (b + r / 16)) / 2 * H + Real.sqrt 3 * (G * (M / 2 + N * (D * (b + r / 16)) / 3))) := by
  have hb₀ := (show 0 < r / 16 by positivity).trans_le h₀
  have h₁ : flatDist 0 0 ≤ b := by simpa [flatDist] using hb₀.le
  have hM₀ := (norm_nonneg _).trans (hM 0 h₁); have hN₀ := (norm_nonneg _).trans (hN 0 h₁)
  have hA₀ := (abs_nonneg _).trans (hA 0); have hG₀ := (norm_nonneg _).trans (hG 0); have hH₀ := (norm_nonneg _).trans (hH 0)
  rcases le_or_gt (flatDist x 0) b with hx | hx
  · have hx₀ : 0 ≤ flatDist x 0 := by rw [← rep_norm]; exact norm_nonneg _
    have hraw : ‖spatialGradient D (unitTest hr χ φ) x‖ ≤
        (‖φ x‖ * ‖D⁻¹ • gradientX χ x‖ + |χ x| * ‖spatialGradient D φ x‖) +
        (M * (D * (flatDist x 0 + r / 16)) / 2 * ‖D⁻¹ • spatialGradient D (gradientX χ) x‖ +
         Real.sqrt 3 * (‖D⁻¹ • gradientX χ x‖ * (M / 2 + N * (D * (flatDist x 0 + r / 16)) / 3))) := by
      refine norm_rows_le (norm_nonneg _) (abs_nonneg _) (by positivity) (by positivity) fun j => ?_
      have h := norm_partialSlice_unitTest hr h₀ hb hχ hc hφ j hM (N := D * N)
        (fun z hz => (norm_partialSlice_le_gradient hD φ z j).trans (mul_le_mul_of_nonneg_left (hN z hz) hD.le)) x hx
      simp only [spatialGradient_apply, PiLp.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hD).le]
      exact (mul_le_mul_of_nonneg_left h (inv_pos.mpr hD).le).trans_eq
        (by rw [show ‖gradientX χ x j‖ = |partialX j χ x| from Real.norm_eq_abs _]; field_simp)
    refine hraw.trans ?_; have := hA x; have := hG x; have := hH x; have := hM x hx; have := hN x hx; gcongr
  · have hz : spatialGradient D (unitTest hr χ φ) x = 0 := by
      ext j; rw [spatialGradient_apply, partialSlice_outside (unitTest_outside hr hc _) j x hx, smul_zero]; rfl
    rw [hz, norm_zero]; positivity

/-!
## Unit Dual Bounds

Dual estimates. The force norm requires no rotation hypothesis; the stress norm uses group averaging only when evaluating the test field at the center.
-/

open scoped ENNReal

variable {D r b G H : ℝ} {χ : Torus → ℝ} {F : Residual}

@[expose] def averageTest : SpatialTest →ₗ[ℝ] SpatialTest := (24 : ℝ)⁻¹ • ∑ g : Gamma, pushTest g

private theorem averageTest_push (g : Gamma) (φ : SpatialTest) : pushTest g (averageTest φ) = averageTest φ := by
  rw [averageTest, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]; simp_rw [← pushTest_mul]
  exact congrArg ((24 : ℝ)⁻¹ • ·) (Rotations.sum_mul_left g fun h => pushTest h φ)

theorem EquivariantResidual.average_test (hF : EquivariantResidual F) (φ : SpatialTest) : F (averageTest φ) = F φ := by
  have h (g : Gamma) : F (pushTest g φ) = F φ := by
    simpa only [pushResidual_apply, inv_inv] using congrArg (fun U : Residual => U φ) (hF g⁻¹)
  simp only [averageTest, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, h]
  simp [← Nat.cast_smul_eq_nsmul ℝ]

theorem averageTest_contracts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : SpatialTest →ₗ[ℝ] E} (hJ : ∀ g φ, ‖J φ‖ ≤ 1 → ‖J (pushTest g φ)‖ ≤ 1)
    {φ : SpatialTest} (hφ : ‖J φ‖ ≤ 1) : ‖J (averageTest φ)‖ ≤ 1 := by
  rw [averageTest, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (24 : ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => hJ g φ hφ))
    (by norm_num : 0 ≤ (24 : ℝ)⁻¹)).trans_eq (by norm_num)

theorem averageTest_bound (hD : 0 < D) {φ : SpatialTest} (hφ : ‖stressTest D φ‖ ≤ 1) (z : Torus) :
    ‖(averageTest φ).val z‖ ≤ D * flatDist z 0 := by
  have heq : Equivariant (averageTest φ).val := by rw [equivariant_iff_push]; exact fun g => congrArg Subtype.val (averageTest_push g φ)
  have h0 : (averageTest φ).val 0 = 0 := eq_zero_of_fixed fun g => by rw [← heq g, act_zero]
  have hL := gradient_lipschitz hD (test_smooth (averageTest φ))
    ((stressTest_norm_le_iff D _).mp (averageTest_contracts (stressTest_push_le D) hφ)) 0 z
  rwa [h0, sub_zero, mul_one, flatDist_comm] at hL

@[expose] def localForceCost (W G : ℝ) := 1 + G * (W / 2)
@[expose] def localStressCost (B W G H : ℝ) := (B * G + 1) + (B * W / 2 * H + Real.sqrt 3 * (G * (B / 2 + W / 3)))
theorem localForceCost_pos {W : ℝ} (hW : 0 ≤ W) (hG : 0 ≤ G) : 0 < localForceCost W G := by unfold localForceCost; positivity
theorem localStressCost_pos {B W : ℝ} (hB : 0 ≤ B) (hW : 0 ≤ W) (hG : 0 ≤ G) (hH : 0 ≤ H) :
    0 < localStressCost B W G H := by unfold localStressCost; positivity

theorem forceNorm_localize (hD : 0 < D) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hA : ∀ x, |χ x| ≤ 1) (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G) (F : Residual) :
    forceNorm (localizeResidual hr hb hχ hc F) ≤ ENNReal.ofReal (localForceCost (D * (b + r / 16)) G) * forceNorm F := by
  have hb₀ := (show 0 < r / 16 by positivity).trans_le h₀
  refine dualSize_transfer (J := forceTest) (K := forceTest) (localizeTest hr hb hχ hc)
    (localForceCost_pos (by positivity) ((norm_nonneg _).trans (hG 0))) (fun φ hφ => ?_) F
  rw [forceTest_norm_le_iff, localizeTest_apply]
  exact fun x => by simpa only [localForceCost, one_mul, mul_one] using
    unitTest_physical hD hr h₀ hc hA hG (fun z _ => (forceTest_norm_le_iff φ).mp hφ z) x

theorem stressNorm_localize (hD : 0 < D) (hr : 0 < r) (h₀ : r / 16 ≤ b) (hb : b < 1 / 2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hA : ∀ x, |χ x| ≤ 1) (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G)
    (hH : ∀ x, ‖D⁻¹ • spatialGradient D (gradientX χ) x‖ ≤ H)
    (hact : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (hF : EquivariantResidual F) :
    stressNorm D (localizeResidual hr hb hχ hc F) ≤
      ENNReal.ofReal (localStressCost (D * b) (D * (b + r / 16)) G H) * stressNorm D F := by
  have hb₀ := (show 0 < r / 16 by positivity).trans_le h₀
  rw [show localizeResidual hr hb hχ hc F = F.comp ((localizeTest hr hb hχ hc).comp averageTest) from
    LinearMap.ext fun φ => ((EquivariantResidual.localize hr hb hχ hc hF hact).average_test φ).symm]
  refine dualSize_transfer (J := stressTest D) (K := stressTest D) _
    (localStressCost_pos (by positivity) (by positivity) ((norm_nonneg _).trans (hG 0)) ((norm_nonneg _).trans (hH 0)))
    (fun φ hφ => ?_) F
  rw [stressTest_norm_le_iff, LinearMap.comp_apply, localizeTest_apply]
  have hN := (stressTest_norm_le_iff D _).mp (averageTest_contracts (stressTest_push_le D) hφ)
  have hM (z : Torus) (hz : flatDist z 0 ≤ b) : ‖(averageTest φ).val z‖ ≤ D * b :=
    (averageTest_bound hD hφ z).trans (mul_le_mul_of_nonneg_left hz hD.le)
  intro x
  simpa only [localStressCost, one_mul, mul_one] using
    spatialGradient_unitTest hD hr h₀ hb hχ hc (test_smooth (averageTest φ)) hA hG hH hM (fun z _ => hN z) x

end

end CriticalNS.Fourier
