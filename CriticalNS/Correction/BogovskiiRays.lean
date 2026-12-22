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

section Shard_BogovskiiChange

/-! Here t may carry any finite or SFinite measure; the pairing change of variables between endpoints and displacement coordinates uses only absolute integrability. -/
namespace CriticalNS.Bogovskii

open Set Filter Metric MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : ℝ → Vec × Vec → F}

private theorem measurePreserving_time_endPoints (μ : Measure ℝ) [SFinite μ] :
    MeasurePreserving (fun q : ℝ × Vec × Vec => (q.1,endPoints q.1 q.2))
      (μ.prod (volume.prod volume)) (μ.prod (volume.prod volume)) := by
  refine MeasurePreserving.skew_product (g := fun t z => endPoints t z)
    (MeasurePreserving.id μ) ?_ (Eventually.of_forall fun t => (measurePreserving_endPoints t).map_eq)
  change Measurable (fun q : ℝ × Vec × Vec =>
    (q.2.1 + q.1 • q.2.2,q.2.1+(q.1-1) • q.2.2))
  fun_prop

private theorem integral_segment_change {μ : Measure ℝ} [SFinite μ]
    (hH : Integrable H.uncurry (μ.prod (volume.prod volume))) :
    (∫ x, ∫ t, ∫ z, H t (x+t • z,x+(t-1) • z) ∂volume ∂μ ∂volume) =
      ∫ y, ∫ u, ∫ t, H t (u,y) ∂μ ∂volume ∂volume := by
  have hG := (measurePreserving_time_endPoints μ).integrable_comp_of_integrable hH
  have hG' := (measurePreserving_prodAssoc μ volume volume).integrable_comp_of_integrable hG
  calc
    _ = ∫ t, ∫ x, ∫ z, H t (x+t • z,x+(t-1) • z) ∂volume ∂volume ∂μ := by
      exact (integral_integral_swap (f := fun t x => ∫ z, H t (x+t • z,x+(t-1) • z))
        hG'.integral_prod_left).symm
    _ = ∫ t, ∫ p, H t p ∂volume.prod volume ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hH.prod_right_ae] with t ht
      exact (integral_ends t (H t) ht).trans (integral_prod _ ht).symm
    _ = ∫ p, ∫ t, H t p ∂μ ∂volume.prod volume := integral_integral_swap hH
    _ = _ := integral_prod_symm _ hH.integral_prod_right

private theorem integral_segment_unit
    (hH : Integrable H.uncurry ((volume.restrict (Ioc 0 1)).prod (volume.prod volume))) :
    (∫ x, ∫ t in (0:ℝ)..1, ∫ z, H t (x+t • z,x+(t-1) • z)) =
      ∫ y, ∫ u, ∫ t in (0:ℝ)..1, H t (u,y) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact integral_segment_change hH

omit [NormedSpace ℝ F] in
private theorem integrable_time_compact {C : Set (Vec × Vec)} (hC : IsCompact C)
    (hH : Continuous H.uncurry) (hs : ∀ t ∈ Ioc (0:ℝ) 1, Function.support (H t) ⊆ C) :
    Integrable H.uncurry ((volume.restrict (Ioc 0 1)).prod (volume.prod volume)) := by
  rw [← Measure.restrict_univ (μ := (volume.prod volume : Measure (Vec × Vec))),
    Measure.prod_restrict]
  refine IntegrableOn.of_inter_support (measurableSet_Ioc.prod .univ) ?_
  have hI : IsCompact (Icc (0:ℝ) 1) := isCompact_Icc
  refine (hH.continuousOn.integrableOn_compact (hI.prod hC)).mono_set ?_
  exact fun q hq => ⟨Ioc_subset_Icc_self hq.1.1,hs _ hq.1.1 hq.2⟩

end CriticalNS.Bogovskii

end Shard_BogovskiiChange

section Shard_BogovskiiCurlKernel

/-! Express the adjoint integrand via the vector cross product, sharing the same orientation convention between component bounds and the adjoint identity. -/
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory Fourier
open scoped ContDiff RealInnerProductSpace Matrix

variable {ρ : Vec → ℝ} {f : Vec → Vec} {A B : ℝ}

theorem cross_coord (x y : Vec) (i : Axis) :
    crossVec x y i = x (i+1) * y (i+2) - x (i+2) * y (i+1) :=
  cross_apply_cyclic _ _ _

private theorem contDiff_cross : ContDiff ℝ ∞ (fun p : Vec × Vec => crossVec p.1 p.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  have h₁ (j : Axis) : ContDiff ℝ ∞ (fun p : Vec × Vec => p.1 j) :=
    (contDiff_piLp 2).mp contDiff_fst j
  have h₂ (j : Axis) : ContDiff ℝ ∞ (fun p : Vec × Vec => p.2 j) :=
    (contDiff_piLp 2).mp contDiff_snd j
  simp_rw [cross_coord]
  exact ((h₁ _).mul (h₂ _)).sub ((h₁ _).mul (h₂ _))

private theorem cross_pairing (a b y u : Vec) :
    ⟪a, crossVec b (u-y)⟫ = ⟪b, crossVec a (y-u)⟫ := by
  simp [PiLp.inner_apply, Axis, Fin.sum_univ_three, crossVec, crossProduct]
  ring

@[expose] def curlFiber (ρ : Vec → ℝ) (f : Vec → Vec) (t : ℝ) (x z : Vec) :=
  ρ (x+t • z) • crossVec (f (x+(t-1) • z)) z

@[expose] def curlSlab (ρ : Vec → ℝ) (f : Vec → Vec) (t : ℝ) (x : Vec) :=
  ∫ z, curlFiber ρ f t x z

private theorem integrable_curlFiber (hρ : Continuous ρ) (hf : Continuous f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (t : ℝ) (x : Vec) : Integrable (curlFiber ρ f t x) := by
  have hc : Continuous (curlFiber ρ f t x) :=
    (hρ.comp (continuous_const.add (continuous_id.const_smul t))).smul
      (contDiff_cross.continuous.comp
        ((hf.comp (continuous_const.add (continuous_id.const_smul (t-1)))).prodMk continuous_id))
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 (A+B)) ?_)
  intro z hz
  ext i
  have h := fun j => fiber_eq_zero hsρ ((tsupport_coord f j).trans hsf)
    (id : Vec → Vec) t x z hz
  have h₁ := congrArg (fun q : Vec => q (i+2)) (h (i+1))
  have h₂ := congrArg (fun q : Vec => q (i+1)) (h (i+2))
  simp only [fiber,id_eq,PiLp.smul_apply,smul_eq_mul,PiLp.zero_apply] at h₁ h₂
  simp only [curlFiber,PiLp.smul_apply,smul_eq_mul,cross_coord,PiLp.zero_apply,
    mul_sub,← mul_assoc,h₁,h₂,sub_zero]

theorem curlSlab_apply (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (t : ℝ) (x : Vec) (i : Axis) :
    curlSlab ρ f t x i =
      slab ρ (fun y => f y (i+1)) id t x (i+2) -
      slab ρ (fun y => f y (i+2)) id t x (i+1) := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Axis)
  have hi (j : Axis) := integrable_fiber hρ ((contDiff_piLp 2).mp hf j) hsρ
    ((tsupport_coord _ j).trans hsf) contDiff_id t x
  have hc := integrable_curlFiber hρ.continuous hf.continuous hsρ hsf t x
  change L i (∫ z, curlFiber ρ f t x z) =
    L (i+2) (∫ z, fiber ρ (fun y => f y (i+1)) id t x z) -
    L (i+1) (∫ z, fiber ρ (fun y => f y (i+2)) id t x z)
  rw [← (L i).integral_comp_comm hc,← (L _).integral_comp_comm (hi _),
    ← (L _).integral_comp_comm (hi _),
    ← integral_sub ((L (i+2)).integrable_comp (hi (i+1))) ((L (i+1)).integrable_comp (hi (i+2)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change curlFiber ρ f t x z i =
    fiber ρ (fun y => f y (i+1)) id t x z (i+2) - fiber ρ (fun y => f y (i+2)) id t x z (i+1)
  simp only [fiber,curlFiber,id_eq,PiLp.smul_apply,smul_eq_mul,cross_coord,mul_sub,mul_assoc]

private theorem continuous_curlSlab (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (x : Vec) : Continuous (fun t => curlSlab ρ f t x) := by
  have hi (i j : Axis) : Continuous (fun t => slab ρ (fun y => f y i) id t x j) :=
    (EuclideanSpace.proj j).continuous.comp
      (continuous_slab_time hρ ((contDiff_piLp 2).mp hf i) hsρ
        ((tsupport_coord _ i).trans hsf) contDiff_id x)
  have he : Continuous (fun t => (curlSlab ρ f t x).ofLp) := by
    apply continuous_pi
    intro i
    simp_rw [curlSlab_apply hρ hf hsρ hsf]
    exact (hi _ _).sub (hi _ _)
  exact (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).comp he

theorem curlAdj_integral (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (x : Vec) : curlAdj ρ f x = ∫ t in (0:ℝ)..1, t • curlSlab ρ f t x := by
  have hc : Continuous (fun t => t • curlSlab ρ f t x) :=
    continuous_id.smul (continuous_curlSlab hρ hf hsρ hsf x)
  have hi (i : Axis) : Continuous (fun t => t • slab ρ (fun y => f y i) id t x) :=
    continuous_id.smul (continuous_slab_time hρ ((contDiff_piLp 2).mp hf i) hsρ
      ((tsupport_coord _ i).trans hsf) contDiff_id x)
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Axis)
  ext i
  rw [curlAdj_apply]
  change L (i+2) (∫ t in (0:ℝ)..1, t • slab ρ (fun y => f y (i+1)) id t x) -
    L (i+1) (∫ t in (0:ℝ)..1, t • slab ρ (fun y => f y (i+2)) id t x) =
    L i (∫ t in (0:ℝ)..1, t • curlSlab ρ f t x)
  rw [← (L _).intervalIntegral_comp_comm ((hi _).intervalIntegrable _ _),
    ← (L _).intervalIntegral_comp_comm ((hi _).intervalIntegrable _ _),
    ← (L _).intervalIntegral_comp_comm (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_sub
      (((L (i+2)).continuous.comp' (hi (i+1))).intervalIntegrable _ _)
      (((L (i+1)).continuous.comp' (hi (i+2))).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [map_smul]
  change t • _ - t • _ = t • curlSlab ρ f t x i
  rw [← smul_sub,curlSlab_apply hρ hf hsρ hsf]
  rfl

end CriticalNS.Bogovskii

end Shard_BogovskiiCurlKernel

section Shard_BogovskiiDual

/-! Exact integral pairing between the averaged curl primitive of a test vector and its adjoint. -/
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory Fourier
open scoped ContDiff RealInnerProductSpace

variable {ρ : Vec → ℝ} {f φ : Vec → Vec} {A B : ℝ}

@[expose] def ray (φ : Vec → Vec) (y u : Vec) (t : ℝ) : Vec :=
  t • crossVec (φ ((1-t) • u + t • y)) (y-u)

@[expose] def rayIntegral (φ : Vec → Vec) (y u : Vec) : Vec :=
  ∫ t in (0:ℝ)..1, ray φ y u t

@[expose] def curlLift (ρ : Vec → ℝ) (φ : Vec → Vec) (y : Vec) : Vec :=
  ∫ u, ρ u • rayIntegral φ y u

private theorem contDiff_ray (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun p : (Vec × Vec) × ℝ => ray φ p.1.1 p.1.2 p.2) := by
  have he : ContDiff ℝ ∞ (fun p : (Vec × Vec) × ℝ =>
      (φ ((1-p.2) • p.1.2 + p.2 • p.1.1), p.1.1-p.1.2)) := by fun_prop
  exact contDiff_snd.smul (contDiff_cross.comp he)

private theorem contDiff_rayIntegral (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (rayIntegral φ).uncurry :=
  (contDiff_ray hφ).parametric_intervalIntegral

private theorem continuous_ray_time (hφ : ContDiff ℝ ∞ φ) (y u : Vec) :
    Continuous (ray φ y u) :=
  (contDiff_ray hφ).continuous.comp (f := fun t : ℝ => ((y,u),t))
    (continuous_const.prodMk continuous_id)

private theorem integrable_rayIntegral (hρ : Continuous ρ) (hsρ : HasCompactSupport ρ)
    (hφ : ContDiff ℝ ∞ φ) (y : Vec) :
    Integrable (fun u => ρ u • rayIntegral φ y u) := by
  have hc : Continuous (rayIntegral φ y) :=
    (contDiff_rayIntegral hφ).continuous.comp (f := fun u : Vec => (y,u))
      (continuous_const.prodMk continuous_id)
  refine (hρ.smul hc).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro hsρ.isCompact fun u hu => ?_
  have hz : ρ u = 0 := by
    by_contra hn
    exact hu (subset_tsupport _ hn)
  change ρ u • rayIntegral φ y u = 0
  rw [hz,zero_smul]

theorem curlLift_restrict (hsρ : tsupport ρ ⊆ closedBall 0 A) (φ : Vec → Vec) (y : Vec) :
    curlLift ρ φ y = ∫ u in closedBall 0 A, ρ u • rayIntegral φ y u := by
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
  have hz : ρ u = 0 := by
    by_contra hn
    exact hu (hsρ (subset_tsupport _ hn))
  rw [hz, zero_smul]

private theorem contDiff_curlLift (hρ : ContDiff ℝ ∞ ρ) (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (curlLift ρ φ) := by
  have hC := isCompact_closedBall (0 : Vec) A
  rw [show curlLift ρ φ = _ from funext (curlLift_restrict hsρ φ)]
  exact ContDiff.parametric_integral (μ := volume) (f := fun y u => ρ u • rayIntegral φ y u)
    hC Subset.rfl hC.measure_lt_top.ne ((hρ.comp contDiff_snd).smul (contDiff_rayIntegral hφ))

private def dualIntegrand (ρ : Vec → ℝ) (f φ : Vec → Vec) (t : ℝ) (p : Vec × Vec) :=
  ρ p.1 * ⟪f p.2, ray φ p.2 p.1 t⟫

private theorem integrable_dualIntegrand (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ φ) (hsρ : HasCompactSupport ρ) (hsf : HasCompactSupport f) :
    Integrable (dualIntegrand ρ f φ).uncurry
      ((volume.restrict (Ioc 0 1)).prod (volume.prod volume)) := by
  have hc : Continuous (fun p : ℝ × Vec × Vec => ray φ p.2.2 p.2.1 p.1) :=
    (contDiff_ray hφ).continuous.comp (f := fun p : ℝ × Vec × Vec => ((p.2.2,p.2.1),p.1))
      (by fun_prop)
  refine integrable_time_compact (hsρ.isCompact.prod hsf.isCompact) ?_ ?_
  · exact (hρ.continuous.comp (continuous_fst.comp continuous_snd)).mul
      ((hf.continuous.comp (continuous_snd.comp continuous_snd)).inner hc)
  · intro t _ p hp
    refine ⟨subset_tsupport _ ?_,subset_tsupport _ ?_⟩
    · intro hz
      exact hp (by simp [dualIntegrand,hz])
    · intro hz
      exact hp (by simp [dualIntegrand,hz])

private theorem pairing_curlLift (hρ : Continuous ρ) (hφ : ContDiff ℝ ∞ φ)
    (hsρ : HasCompactSupport ρ) (f : Vec → Vec) (y : Vec) :
    ⟪f y, curlLift ρ φ y⟫ =
      ∫ u, ∫ t in (0:ℝ)..1, dualIntegrand ρ f φ t (u,y) := by
  let L : Vec →L[ℝ] ℝ := innerSL ℝ (f y)
  change L (∫ u, ρ u • rayIntegral φ y u) = _
  rw [← L.integral_comp_comm (integrable_rayIntegral hρ hsρ hφ y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change L (ρ u • rayIntegral φ y u) = _
  rw [map_smul,rayIntegral,
    ← L.intervalIntegral_comp_comm ((continuous_ray_time hφ y u).intervalIntegrable _ _),
    smul_eq_mul,← intervalIntegral.integral_const_mul]
  rfl

private theorem pairing_curlAdj (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (φ : Vec → Vec) (x : Vec) :
    ⟪φ x, curlAdj ρ f x⟫ =
      ∫ t in (0:ℝ)..1, ∫ z, dualIntegrand ρ f φ t (x+t • z,x+(t-1) • z) := by
  let L : Vec →L[ℝ] ℝ := innerSL ℝ (φ x)
  have hc : Continuous (fun t => t • curlSlab ρ f t x) :=
    continuous_id.smul (continuous_curlSlab hρ hf hsρ hsf x)
  change L (curlAdj ρ f x) = _
  rw [curlAdj_integral hρ hf hsρ hsf,← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [map_smul,curlSlab,← L.integral_comp_comm
    (integrable_curlFiber hρ.continuous hf.continuous hsρ hsf t x),← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [dualIntegrand,ray,affine_ends,real_inner_smul_right,curlFiber,map_smul,
    smul_eq_mul,L,innerSL_apply_apply]
  have hp := cross_pairing (φ x) (f (x+(t-1) • z)) (x+(t-1) • z) (x+t • z)
  rw [ends_sub] at hp
  rw [hp]
  ring

/-! Adjoint identity for the curl primitive; φ need not be compactly supported or divergence-free. -/
private theorem integral_curlAdj (hρ : ContDiff ℝ ∞ ρ) (hf : ContDiff ℝ ∞ f)
    (hsρ : tsupport ρ ⊆ closedBall 0 A) (hsf : tsupport f ⊆ closedBall 0 B)
    (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, ⟪φ x, curlAdj ρ f x⟫) = ∫ y, ⟪f y, curlLift ρ φ y⟫ := by
  have hρc : HasCompactSupport ρ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsρ)
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hsf)
  simp_rw [pairing_curlAdj hρ hf hsρ hsf,pairing_curlLift hρ.continuous hφ hρc]
  exact integral_segment_unit (integrable_dualIntegrand hρ hf hφ hρc hfc)

end CriticalNS.Bogovskii

end Shard_BogovskiiDual

section Shard_BogovskiiCurlRay

/-! Three-dimensional curl and time primitives along segments, retaining the divergence term explicitly for general inputs. -/
namespace CriticalNS.Bogovskii
open Set Metric MeasureTheory Fourier Hill ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

@[expose] def crossL : Vec →L[ℝ] Vec →L[ℝ] Vec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => LinearMap.toContinuousLinearMap
        { toFun := fun y => crossVec x y
          map_add' := by
            intro y z
            ext i
            simp only [cross_coord,PiLp.add_apply]
            ring
          map_smul' := by
            intro c y
            ext i
            simp only [cross_coord,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
            ring }
      map_add' := by
        intro x y
        ext z i
        change crossVec (x+y) z i = (crossVec x z + crossVec y z) i
        simp only [cross_coord,PiLp.add_apply]
        ring
      map_smul' := by
        intro c x
        ext z i
        change crossVec (c • x) z i = (c • crossVec x z) i
        simp only [cross_coord,PiLp.smul_apply,smul_eq_mul]
        ring }

private theorem crossL_apply (x y : Vec) : crossL x y = crossVec x y := rfl

@[expose] def curlL : (Vec →L[ℝ] Vec) →L[ℝ] Vec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun D => WithLp.toLp 2 fun i =>
        D (axis (i+1)) (i+2) - D (axis (i+2)) (i+1)
      map_add' := by
        intro D E
        ext i
        simp only [add_apply,PiLp.add_apply]
        ring
      map_smul' := by
        intro c D
        ext i
        simp only [smul_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
        ring }

private theorem curlL_apply (D : Vec →L[ℝ] Vec) (i : Axis) :
    curlL D i = D (axis (i+1)) (i+2) - D (axis (i+2)) (i+1) := rfl

@[expose] def curl (f : Vec → Vec) (x : Vec) : Vec := curlL (fderiv ℝ f x)

@[expose] def div (f : Vec → Vec) (x : Vec) := ∑ i, fderiv ℝ f x (axis i) i

private theorem curlL_cross (a : Vec) : curlL (crossL a) = (2:ℝ) • a := by
  ext i
  fin_cases i <;> norm_num [curlL_apply,crossL_apply,cross_coord,PiLp.smul_apply,Axis] <;>
    simp only [show (0 : Fin 3)+1=1 by rfl,show (0 : Fin 3)+2=2 by rfl,
      show (1 : Fin 3)+1=2 by rfl,show (1 : Fin 3)+2=0 by rfl,
      show (2 : Fin 3)+1=0 by rfl,show (2 : Fin 3)+2=1 by rfl] <;> ring

private theorem curlL_cross_flip (D : Vec →L[ℝ] Vec) (b : Vec) :
    curlL ((crossL.flip b).comp D) =
      D b - (∑ i, D (axis i) i) • b := by
  have he : b = b 0 • axis 0 + b 1 • axis 1 + b 2 • axis 2 := by
    ext i
    fin_cases i <;> norm_num [Axis,PiLp.smul_apply,PiLp.add_apply]
  have hD : D b = b 0 • D (axis 0) + b 1 • D (axis 1) + b 2 • D (axis 2) := by
    conv_lhs => rw [he]
    simp only [map_add,map_smul]
  rw [hD]
  ext i
  fin_cases i <;>
    norm_num [curlL_apply,comp_apply,flip_apply,crossL_apply,cross_coord,PiLp.smul_apply,
      PiLp.sub_apply,PiLp.add_apply,Axis,Fin.sum_univ_three] <;>
    simp only [show (0 : Fin 3)+1=1 by rfl,show (0 : Fin 3)+2=2 by rfl,
      show (1 : Fin 3)+1=2 by rfl,show (1 : Fin 3)+2=0 by rfl,
      show (2 : Fin 3)+1=0 by rfl,show (2 : Fin 3)+2=1 by rfl] <;> ring

variable {φ : Vec → Vec}

private theorem fderiv_ray (hφ : ContDiff ℝ ∞ φ) (y u : Vec) (t : ℝ) :
    fderiv ℝ (fun z => ray φ z u t) y =
      t • (crossL (φ ((1-t) • u + t • y)) +
        t • (crossL.flip (y-u)).comp (fderiv ℝ φ ((1-t) • u+t • y))) := by
  let p := (1-t) • u+t • y
  let D := fderiv ℝ φ p
  have hp : HasFDerivAt (fun z => (1-t) • u + t • z) (t • ContinuousLinearMap.id ℝ Vec) y :=
    ((hasFDerivAt_id y).const_smul t).const_add _
  have hf : HasFDerivAt (fun z => φ ((1-t) • u + t • z)) (t • D) y := by
    refine ((hφ.differentiable (by simp) p).hasFDerivAt.comp y hp).congr_fderiv ?_
    ext1 v
    simp only [comp_apply,smul_apply,id_apply,map_smul]
    rfl
  have h := (((crossL.hasFDerivAt.comp y hf).clm_apply
    ((hasFDerivAt_id y).sub_const u)).const_smul t)
  refine (h.congr_fderiv ?_).fderiv
  ext1 v
  simp only [smul_apply,add_apply,comp_apply,Function.comp_apply,flip_apply,id_apply,map_smul]
  rfl

private theorem curl_ray (hφ : ContDiff ℝ ∞ φ) (y u : Vec) (t : ℝ) :
    curl (fun z => ray φ z u t) y =
      (2*t) • φ ((1-t) • u+t • y) +
      t^2 • (fderiv ℝ φ ((1-t) • u+t • y) (y-u) - div φ ((1-t) • u+t • y) • (y-u)) := by
  rw [curl,fderiv_ray hφ,map_smul,map_add,map_smul,curlL_cross,curlL_cross_flip]
  unfold div
  module

@[expose] def Solenoidal (φ : Vec → Vec) : Prop := ∀ x, div φ x = 0

private theorem ray_primitive (hφ : ContDiff ℝ ∞ φ) (hdiv : Solenoidal φ) (y u : Vec) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s^2 • φ ((1-s) • u + s • y)) (curl (fun z => ray φ z u t) y) t := by
  have hp : HasDerivAt (fun s : ℝ => (1-s) • u + s • y) (y-u) t := by
    refine ((((hasDerivAt_id' t).const_sub 1).smul_const u).add
      ((hasDerivAt_id' t).smul_const y)).congr_deriv ?_
    module
  have hf := (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hp
  refine (((hasDerivAt_id' t).pow 2).smul hf).congr_deriv ?_
  rw [curl_ray hφ,hdiv,zero_smul,sub_zero]
  simp only [Function.comp_apply]
  norm_num
  module

private theorem curl_rayIntegral (hφ : ContDiff ℝ ∞ φ) (hdiv : Solenoidal φ) (y u : Vec) :
    curl (fun z => rayIntegral φ z u) y = φ y := by
  have h : ContDiff ℝ ∞ (fun p : Vec × ℝ => ray φ p.1 u p.2) :=
    (contDiff_ray hφ).comp (f := fun p : Vec × ℝ => ((p.1,u),p.2)) (by fun_prop)
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (x₀ := y) (μ := volume)
    (a := 0) (b := 1) (f := fun z => ray φ z u) Filter.univ_mem (h.of_le (by simp)).contDiffOn
  have hc := continuous_partial_fderiv h y
  have ht : Continuous (fun t => curl (fun z => ray φ z u t) y) :=
    curlL.continuous.comp hc
  unfold curl rayIntegral
  rw [hd.fderiv,← curlL.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  change (∫ t in (0:ℝ)..1, curl (fun z => ray φ z u t) y) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => ray_primitive hφ hdiv y u t) (ht.intervalIntegrable _ _)]
  simp

private theorem curl_curlLift_mass {ρ : Vec → ℝ} {A : ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hsρ : tsupport ρ ⊆ closedBall 0 A)
    (hφ : ContDiff ℝ ∞ φ) (hdiv : Solenoidal φ) (y : Vec) :
    curl (curlLift ρ φ) y = (∫ u, ρ u) • φ y := by
  have h : ContDiff ℝ ∞ (fun p : Vec × Vec => ρ p.2 • rayIntegral φ p.1 p.2) :=
    (hρ.comp contDiff_snd).smul (contDiff_rayIntegral hφ)
  have hC := isCompact_closedBall (0 : Vec) A
  have hd := hasFDerivAt_integral_of_contDiffOn (x₀ := y) (μ := volume)
    (f := fun z u => ρ u • rayIntegral φ z u) Filter.univ_mem hC hC.measure_lt_top.ne
    Subset.rfl (h.of_le (by simp)).contDiffOn
  have hc := continuous_partial_fderiv h y
  have hI : (∫ u in closedBall (0:Vec) A, ρ u) = ∫ u, ρ u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      by_contra hn
      exact hu (hsρ (subset_tsupport _ hn))
  rw [curl,show curlLift ρ φ = _ from funext (curlLift_restrict hsρ φ),hd.fderiv,
    ← curlL.integral_comp_comm (hc.continuousOn.integrableOn_compact hC),
    ← hI,← integral_smul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hU : ContDiff ℝ ∞ (fun z => rayIntegral φ z u) :=
    (contDiff_rayIntegral hφ).comp (f := fun z : Vec => (z,u)) (by fun_prop)
  change curlL (fderiv ℝ (ρ u • (fun z => rayIntegral φ z u)) y) = ρ u • φ y
  rw [((hU.differentiable (by simp) y).hasFDerivAt.const_smul (ρ u)).fderiv,map_smul]
  exact congrArg (fun v => ρ u • v) (curl_rayIntegral hφ hdiv y u)

private theorem curl_curlLift {R : ℝ} (hR : 0 < R)
    (hφ : ContDiff ℝ ∞ φ) (hdiv : Solenoidal φ) (y : Vec) :
    curl (curlLift (density hR) φ) y = φ y := by
  rw [curl_curlLift_mass (density_smooth hR) (density_tsupport hR).subset hφ hdiv,
    density_unit,one_smul]

end CriticalNS.Bogovskii

end Shard_BogovskiiCurlRay

section Shard_BogovskiiRayNorm

/-! Displacement and derivative estimates along segments, integrating the two weights separately without invoking t ≤ 1 prematurely. -/
namespace CriticalNS.Bogovskii
open Set MeasureTheory Metric CriticalNS.Fourier ContinuousLinearMap
open scoped ContDiff

variable {R b W M N : ℝ} {φ : Vec → Vec} {y u : Vec}

private theorem norm_integral_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : ℝ} {f : ℝ → E} (h : ∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ t*A + t^2*B) :
    ‖∫ t in (0:ℝ)..1, f t‖ ≤ A/2 + B/3 := by
  have h₁ : Continuous (fun t : ℝ => t*A) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => t^2*B) := by fun_prop
  have he : (∫ t in (0:ℝ)..1, t*A + t^2*B) = A/2 + B/3 := by
    rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,integral_id,integral_pow]
    norm_num
    ring
  rw [← he,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  refine norm_integral_le_of_norm_le
    ((h₁.add h₂).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact h t (Ioc_subset_Icc_self ht)

private theorem norm_rayIntegral_le (hW : ‖y-u‖ ≤ W)
    (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖φ ((1-t) • u + t • y)‖ ≤ M) :
    ‖rayIntegral φ y u‖ ≤ M*W/2 := by
  have hM₀ := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr zero_le_one))
  have h := norm_integral_quadratic (f := ray φ y u) (A := M*W) (B := 0) (by
    intro t ht
    rw [ray,norm_smul,Real.norm_of_nonneg ht.1,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left ((norm_crossVec_le _ _).trans
      (mul_le_mul (hM _ ht) hW (norm_nonneg _) hM₀)) ht.1)
  simpa only [rayIntegral,zero_div,add_zero] using h

private theorem norm_dir_ray_le (hφ : ContDiff ℝ ∞ φ) (v : Vec) (hW : ‖y-u‖ ≤ W)
    {t : ℝ} (ht : 0 ≤ t) (hM : ‖φ ((1-t) • u + t • y)‖ ≤ M)
    (hN : ‖dir v φ ((1-t) • u + t • y)‖ ≤ N) :
    ‖dir v (fun z => ray φ z u t) y‖ ≤ t*(M*‖v‖) + t^2*(N*W) := by
  rw [dir,fderiv_ray hφ,smul_apply,add_apply,smul_apply,comp_apply,flip_apply,
    crossL_apply,crossL_apply,norm_smul,Real.norm_of_nonneg ht]
  have hN₀ := (norm_nonneg _).trans hN
  have h₁ := (norm_crossVec_le (φ ((1-t) • u + t • y)) v).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have h₂ := (norm_crossVec_le (dir v φ ((1-t) • u + t • y)) (y-u)).trans
    (mul_le_mul hN hW (norm_nonneg _) hN₀)
  rw [show t*(M*‖v‖)+t^2*(N*W) = t*(M*‖v‖+t*(N*W)) by ring]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ ?_)) ht
  rw [norm_smul,Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left h₂ ht

private theorem dir_rayIntegral (hφ : ContDiff ℝ ∞ φ) (v y u : Vec) :
    dir v (fun z => rayIntegral φ z u) y =
      ∫ t in (0:ℝ)..1, dir v (fun z => ray φ z u t) y := by
  have h : ContDiff ℝ ∞ (fun p : Vec × ℝ => ray φ p.1 u p.2) :=
    (contDiff_ray hφ).comp (f := fun p : Vec × ℝ => ((p.1,u),p.2)) (by fun_prop)
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (x₀ := y) (μ := volume)
    (a := 0) (b := 1) (f := fun z => ray φ z u) Filter.univ_mem (h.of_le (by simp)).contDiffOn
  have hc := continuous_partial_fderiv h y
  unfold dir rayIntegral
  rw [hd.fderiv]
  exact ((ContinuousLinearMap.apply ℝ Vec v).intervalIntegral_comp_comm
    (hc.intervalIntegrable 0 1)).symm

private theorem norm_dir_rayIntegral_le (hφ : ContDiff ℝ ∞ φ) (v : Vec) (hW : ‖y-u‖ ≤ W)
    (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖φ ((1-t) • u + t • y)‖ ≤ M)
    (hN : ∀ t ∈ Icc (0:ℝ) 1, ‖dir v φ ((1-t) • u + t • y)‖ ≤ N) :
    ‖dir v (fun z => rayIntegral φ z u) y‖ ≤ M*‖v‖/2 + N*W/3 := by
  rw [dir_rayIntegral hφ]
  exact norm_integral_quadratic fun t ht => norm_dir_ray_le hφ v hW ht.1 (hM t ht) (hN t ht)

private theorem dir_curlLift {ρ : Vec → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hsρ : tsupport ρ ⊆ closedBall 0 R) (hφ : ContDiff ℝ ∞ φ) (v y : Vec) :
    dir v (curlLift ρ φ) y = ∫ u in closedBall (0 : Vec) R,
      ρ u • dir v (fun z => rayIntegral φ z u) y := by
  have h : ContDiff ℝ ∞ (fun p : Vec × Vec => ρ p.2 • rayIntegral φ p.1 p.2) :=
    (hρ.comp contDiff_snd).smul (contDiff_rayIntegral hφ)
  have hC := isCompact_closedBall (0 : Vec) R
  have hd := hasFDerivAt_integral_of_contDiffOn (x₀ := y) (μ := volume)
    (f := fun z u => ρ u • rayIntegral φ z u) Filter.univ_mem hC hC.measure_lt_top.ne
    Subset.rfl (h.of_le (by simp)).contDiffOn
  have hc := continuous_partial_fderiv h y
  let L := ContinuousLinearMap.apply ℝ Vec v
  change L (fderiv ℝ (curlLift ρ φ) y) = _
  rw [show curlLift ρ φ = _ from funext (curlLift_restrict hsρ φ),hd.fderiv,
    ← L.integral_comp_comm (hc.continuousOn.integrableOn_compact hC)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hU : ContDiff ℝ ∞ (fun z => rayIntegral φ z u) :=
    (contDiff_rayIntegral hφ).comp (f := fun z : Vec => (z,u)) (by fun_prop)
  change L (fderiv ℝ (ρ u • (fun z => rayIntegral φ z u)) y) = _
  rw [((hU.differentiable (by simp) y).hasFDerivAt.const_smul (ρ u)).fderiv,map_smul]
  rfl

theorem norm_density_average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hR : 0 < R) {f : Vec → E} (h : ∀ u, ‖u‖ ≤ R/16 → ‖f u‖ ≤ M) :
    ‖∫ u in closedBall (0 : Vec) (R/16), density hR u • f u‖ ≤ M := by
  have hi := (density_smooth hR).continuous.integrable_of_hasCompactSupport
    (μ := volume) (density_compact hR)
  have hI : (∫ u in closedBall (0 : Vec) (R/16), density hR u) = 1 := by
    rw [← density_unit hR]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    exact image_eq_zero_of_notMem_tsupport (by rwa [density_tsupport])
  refine (norm_integral_le_of_norm_le ((hi.restrict (s := closedBall 0 (R/16))).mul_const M)
    ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with u hu
    rw [mem_closedBall,dist_zero_right] at hu
    rw [norm_smul,Real.norm_of_nonneg (density_nonneg hR _)]
    exact mul_le_mul_of_nonneg_left (h u hu) (density_nonneg hR _)
  rw [integral_mul_const,hI,one_mul]

theorem ray_inside (hy : ‖y‖ ≤ b) (hu : ‖u‖ ≤ b)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖(1-t) • u + t • y‖ ≤ b := by
  have ht₀ := sub_nonneg.mpr ht.2
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ht₀,Real.norm_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu ht₀)
    (mul_le_mul_of_nonneg_left hy ht.1)).trans_eq (by ring)

private theorem norm_curlLift_le (hR : 0 < R) (hb : R/16 ≤ b)
    (hM : ∀ z, ‖z‖ ≤ b → ‖φ z‖ ≤ M) (hy : ‖y‖ ≤ b) :
    ‖curlLift (density hR) φ y‖ ≤ M * (‖y‖ + R/16) / 2 := by
  rw [curlLift_restrict (density_tsupport hR).subset]
  refine norm_density_average hR (fun u hu => ?_)
  exact norm_rayIntegral_le ((norm_sub_le _ _).trans (add_le_add le_rfl hu))
    (fun _ ht => hM _ (ray_inside hy (hu.trans hb) ht))

private theorem norm_dir_curlLift_le (hR : 0 < R) (hb : R/16 ≤ b)
    (hφ : ContDiff ℝ ∞ φ) (v : Vec) (hM : ∀ z, ‖z‖ ≤ b → ‖φ z‖ ≤ M)
    (hN : ∀ z, ‖z‖ ≤ b → ‖dir v φ z‖ ≤ N) (hy : ‖y‖ ≤ b) :
    ‖dir v (curlLift (density hR) φ) y‖ ≤ M*‖v‖/2 + N*(‖y‖+R/16)/3 := by
  rw [dir_curlLift (density_smooth hR) (density_tsupport hR).subset hφ]
  refine norm_density_average hR (fun u hu => ?_)
  exact norm_dir_rayIntegral_le hφ v ((norm_sub_le _ _).trans (add_le_add le_rfl hu))
    (fun _ ht => hM _ (ray_inside hy (hu.trans hb) ht))
    (fun _ ht => hN _ (ray_inside hy (hu.trans hb) ht))
end CriticalNS.Bogovskii

end Shard_BogovskiiRayNorm

section Shard_UnitTest

/-! Localization of test fields on the torus: periodize only after multiplying by a compactly supported cutoff, avoiding differentiation across fundamental-domain boundaries. -/
namespace CriticalNS.Fourier
open Set MeasureTheory Metric Chart Bogovskii Hill
open scoped ContDiff RealInnerProductSpace

variable {r b : ℝ} {χ : Torus → ℝ} {φ : Slice} {H : Vec → Vec}

@[expose] def unitTest (hr : 0 < r) (χ : Torus → ℝ) (φ : Slice) (x : Torus) : Vec :=
  χ x • φ x + crossVec (gradientX χ x) (curlLift (density hr) (φ ∘ wrap) (rep x))

private theorem smooth_slice_wrap (hφ : SmoothSlice φ) : ContDiff ℝ ∞ (φ ∘ wrap) :=
  ContDiff.comp (g := fun y => φ (project y)) hφ.contDiff PiLp.contDiff_ofLp

private theorem solenoidal_wrap (hφ : SmoothSlice φ) (hd : divergenceX φ = 0) :
    Solenoidal (φ ∘ wrap) := by
  intro y
  rw [Bogovskii.div, ← Damped.trace_coord, Damped.trace_wrap hφ, hd]
  rfl

private theorem curlX_period (hb : b < 1/2) (hs : tsupport H ⊆ closedBall 0 b)
    (hH : ContDiff ℝ ∞ H) (x : Torus) :
    curlX (period H) x = Bogovskii.curl H (rep x) := by
  have he (i : Axis) : partialSlice i (period H) x = dir (axis i) H (rep x) := by
    rw [partialSlice_period hb hs hH,period_eq_rep hb ((tsupport_dir _ _).trans hs)]
  ext i
  rw [curlX_apply, ← partialSlice_apply, ← partialSlice_apply, he, he]
  rfl

private theorem curl_smul_euclidean {η : Vec → ℝ} (hη : ContDiff ℝ ∞ η)
    (hH : ContDiff ℝ ∞ H) (y : Vec) :
    Bogovskii.curl (η • H) y = η y • Bogovskii.curl H y +
      crossVec (WithLp.toLp 2 fun i => dir (axis i) η y) (H y) := by
  ext i
  rw [Bogovskii.curl, ((hη.differentiable (by simp) y).hasFDerivAt.smul
    (hH.differentiable (by simp) y).hasFDerivAt).fderiv]
  simp only [Bogovskii.curl,curlL_apply,cross_coord,add_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,dir]
  ring

private theorem gradient_compactLift (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (x : Torus) :
    (WithLp.toLp 2 fun i => dir (axis i) (compactLift χ) (rep x)) = gradientX χ x := by
  ext i
  change dir (axis i) (compactLift χ) (rep x) = partialX i χ x
  rw [dir_compactLift hb hχ hc,compactLift_rep hb (fun _ hx => partialX_outside hc hx i)]

private theorem smooth_curlLift_wrap (hr : 0 < r) (hφ : SmoothSlice φ) :
    ContDiff ℝ ∞ (curlLift (density hr) (φ ∘ wrap)) :=
  contDiff_curlLift (density_smooth hr) (density_tsupport hr).subset (smooth_slice_wrap hφ)

theorem unitTest_smooth (hr : 0 < r) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hφ : SmoothSlice φ) :
    SmoothSlice (unitTest hr χ φ) := by
  let G := compactVectorLift (gradientX χ)
  let U := curlLift (density hr) (φ ∘ wrap)
  let V := fun y => crossVec (G y) (U y)
  have hg : ∀ x, b < flatDist x 0 → gradientX χ x = 0 :=
    fun _ hx => gradientX_outside hc hx
  have hG : ContDiff ℝ ∞ G := compactVectorLift_smooth hb (smooth_gradientX hχ) hg
  have hV : ContDiff ℝ ∞ V := contDiff_cross.comp (hG.prodMk (smooth_curlLift_wrap hr hφ))
  have hs : tsupport V ⊆ closedBall 0 b := by
    refine closure_minimal (fun y hy => compactVectorLift_support hg (subset_tsupport _ ?_))
      isClosed_closedBall
    intro h
    apply hy
    change crossL (compactVectorLift (gradientX χ) y) (U y) = 0
    rw [h,map_zero]
    rfl
  have he : unitTest hr χ φ = (fun x => χ x • φ x) + period V := by
    funext x
    rw [Pi.add_apply,period_eq_rep hb hs]
    simp only [V,G,compactVectorLift_rep hb hg,unitTest,U]
  rw [he]
  have h : SmoothSlice (fun x => χ x • φ x) := fun i => ContDiff.mul hχ (hφ i)
  exact h.add (smooth_period_slice hb hs hV)

theorem unitTest_outside (hr : 0 < r) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (φ : Slice) (x : Torus) (hx : b < flatDist x 0) : unitTest hr χ φ x = 0 := by
  rw [unitTest,hc x hx,zero_smul,zero_add,gradientX_outside hc hx,← crossL_apply,map_zero]
  rfl

private theorem gradientX_inside {a : ℝ} (hi : ∀ x, flatDist x 0 < a → χ x = 1)
    {x : Torus} (hx : flatDist x 0 < a) : gradientX χ x = 0 := by
  have hs : tsupport (fun y => χ y - 1) ⊆ {y | a ≤ flatDist y 0} :=
    closure_minimal (fun y hy => le_of_not_gt (fun hh => hy (sub_eq_zero.mpr (hi y hh))))
      (isClosed_le continuous_const (continuous_flatDist 0))
  ext i
  have h := partialX_of_notMem_tsupport (fun hm => hx.not_ge (hs hm)) i
  rw [partialX_sub_const] at h
  exact h

private theorem unitTest_inside (hr : 0 < r) {a : ℝ} (hi : ∀ x, flatDist x 0 < a → χ x = 1)
    (φ : Slice) (x : Torus) (hx : flatDist x 0 < a) : unitTest hr χ φ x = φ x := by
  rw [unitTest,hi x hx,one_smul,gradientX_inside hi hx,← crossL_apply,map_zero]
  exact add_zero _

@[expose] def unitTestPotential (hr : 0 < r) (χ : Torus → ℝ) (φ : Slice) : Slice :=
  period (compactLift χ • curlLift (density hr) (φ ∘ wrap))

private theorem compactLift_smul_support (hc : ∀ x, b < flatDist x 0 → χ x = 0) (H : Vec → Vec) :
    tsupport (compactLift χ • H) ⊆ closedBall 0 b := by
  refine closure_minimal (fun y hy => ?_) isClosed_closedBall
  rw [mem_closedBall,dist_zero_right]
  refine le_of_not_gt fun h => hy ?_
  change compactLift χ y • H y = 0
  rw [compactLift_zero hc h,zero_smul]

private theorem unitTestPotential_smooth (hr : 0 < r) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hφ : SmoothSlice φ) :
    SmoothSlice (unitTestPotential hr χ φ) :=
  smooth_period_slice hb (compactLift_smul_support hc _)
    ((compactLift_smooth hb hχ hc).smul (smooth_curlLift_wrap hr hφ))

private theorem unitTest_eq_curlX (hr : 0 < r) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hφ : SmoothSlice φ) (hd : divergenceX φ = 0) :
    unitTest hr χ φ = curlX (unitTestPotential hr χ φ) := by
  funext x
  have hη := compactLift_smooth hb hχ hc
  have hU := smooth_curlLift_wrap hr hφ
  rw [unitTestPotential,curlX_period hb (compactLift_smul_support hc _) (hη.smul hU),
    curl_smul_euclidean hη hU,compactLift_rep hb hc,gradient_compactLift hb hχ hc,
    curl_curlLift hr (smooth_slice_wrap hφ) (solenoidal_wrap hφ hd),Function.comp_apply,wrap_rep]
  rfl

private theorem unitTest_divergence (hr : 0 < r) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hφ : SmoothSlice φ) (hd : divergenceX φ = 0) :
    divergenceX (unitTest hr χ φ) = 0 := by
  rw [unitTest_eq_curlX hr hb hχ hc hφ hd]
  exact divergenceX_curlX (unitTestPotential_smooth hr hb hχ hc hφ)

private theorem unitTest_integral (hr : 0 < r) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hφ : SmoothSlice φ) (hd : divergenceX φ = 0) :
    (∫ x, unitTest hr χ φ x ∂dx) = 0 := by
  rw [unitTest_eq_curlX hr hb hχ hc hφ hd]
  exact integral_curlX (unitTestPotential_smooth hr hb hχ hc hφ)

theorem leray_unitTest (hr : 0 < r) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hφ : SmoothSlice φ) (hd : divergenceX φ = 0) :
    leray (unitTest hr χ φ) = unitTest hr χ φ := by
  rw [unitTest_eq_curlX hr hb hχ hc hφ hd]
  exact leray_curlX (unitTestPotential_smooth hr hb hχ hc hφ)
end CriticalNS.Fourier

end Shard_UnitTest

section Shard_TorusTaylor

/-!
Second-order translation remainder on the torus. Integrate along the shortest displacement first, then apply the first-order translation bound to the gradient;
the factor 1/2 in the quadratic remainder comes from integrating over the full segment and is independent of the torus size.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Set
open scoped Real ContDiff RealInnerProductSpace

variable {f g : Torus → ℝ}

private theorem gradientX_dual (hf : SmoothScalar f) (x v : Vec) :
    fderiv ℝ (f ∘ wrap) x v = ⟪gradientX f (wrap x), v⟫ := by
  have h := congrArg (fderiv ℝ (f ∘ wrap) x) (axis_decomposition v)
  rw [map_sum] at h
  rw [← h, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Real.inner_apply, mul_comm]
  change v j * fderiv ℝ (f ∘ wrap) x (Hill.axis j) = v j * partialX j f (wrap x)
  rw [partialX_lift (v := f ∘ wrap) (fun _ => rfl)
    ((Damped.smooth_wrap hf).differentiable (by simp))]

@[expose] def torusTaylor (f : Torus → ℝ) (x a : Torus) : ℝ :=
  f (x-a) - f x + ⟪gradientX f x, rep a⟫

private theorem torusTaylor_eq (hf : SmoothScalar f) (x a : Torus) :
    torusTaylor f x a = ∫ t in Ioc (0:ℝ) 1,
      ⟪gradientX f x - gradientX f (x - wrap (t • rep a)), rep a⟫ := by
  let p (t : ℝ) := rep x - t • rep a
  let q (t : ℝ) := ⟪gradientX f x - gradientX f (x - wrap (t • rep a)), rep a⟫
  have hd (t : ℝ) : HasDerivAt p (-rep a) t := by
    exact ((hasDerivAt_const t (rep x)).sub
      ((hasDerivAt_id' t).smul_const (rep a))).congr_deriv (by simp)
  have hq : Continuous q := (continuous_const.sub ((smooth_gradientX hf).continuous.comp
    (continuous_const.sub (wrap_continuous.comp (continuous_id.smul continuous_const))))).inner
      continuous_const
  have h (t : ℝ) : HasDerivAt
      (fun s => f (wrap (p s)) + s * ⟪gradientX f x, rep a⟫) (q t) t := by
    have h₁ := (((Damped.smooth_wrap hf).differentiable (by simp) (p t)).hasFDerivAt.comp_hasDerivAt t (hd t))
    refine (h₁.add ((hasDerivAt_id' t).mul_const ⟪gradientX f x, rep a⟫)).congr_deriv ?_
    simp only [gradientX_dual hf, inner_neg_right, one_mul, q, inner_sub_left, p, wrap_sub, wrap_rep]
    ring
  change torusTaylor f x a = ∫ t in Ioc (0:ℝ) 1, q t
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (hq.intervalIntegrable _ _)]
  simp only [torusTaylor, p, one_smul, zero_smul, sub_zero, wrap_sub, wrap_rep, one_mul, zero_mul,
    add_zero]
  ring

private theorem norm_torusTaylor_le (hf : SmoothScalar f) (x a : Torus) :
    ‖torusTaylor f x a‖ ≤
      (∫ t in Ioc (0:ℝ) 1, ‖gradientX f x - gradientX f (x - wrap (t • rep a))‖) * flatDist a 0 := by
  let q (t : ℝ) := gradientX f x - gradientX f (x - wrap (t • rep a))
  have hq : Continuous q := continuous_const.sub ((smooth_gradientX hf).continuous.comp
    (continuous_const.sub (wrap_continuous.comp (continuous_id.smul continuous_const))))
  rw [torusTaylor_eq hf, ← rep_norm a, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) ?_ (ae_of_all _ fun _ => norm_inner_le_norm _ _))
  exact (hq.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mul_const _

private theorem integral_torusTaylor_le (hf : SmoothScalar f) (hg : Continuous g)
    (hb : ∀ x, ‖fderiv ℝ (gradientX f ∘ wrap) x‖ ≤ g (wrap x)) (a : Torus) :
    (∫ x, ‖torusTaylor f x a‖ ∂dx) ≤ (flatDist a 0)^2 / 2 * ∫ x, g x ∂dx := by
  let G : C(Torus, Vec) := ⟨gradientX f,(smooth_gradientX hf).continuous⟩
  let q (x : Torus) (t : ℝ) := ‖gradientX f x - gradientX f (x - wrap (t • rep a))‖
  have hq : Continuous (fun z : Torus × ℝ => q z.1 z.2) :=
    ((G.continuous.comp continuous_fst).sub (G.continuous.comp
      (continuous_fst.sub (wrap_continuous.comp (continuous_snd.smul continuous_const))))).norm
  have hi : Integrable (fun z : Torus × ℝ => q z.1 z.2)
      (dx.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    refine (integrable_const (‖G‖ + ‖G‖)).mono' hq.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    change ‖‖G z.1 - G (z.1 - wrap (z.2 • rep a))‖‖ ≤ _
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (G.norm_coe_le_norm _) (G.norm_coe_le_norm _))
  have ha : 0 ≤ flatDist a 0 := by rw [← rep_norm]; exact norm_nonneg _
  have hG : 0 ≤ ∫ x, g x ∂dx := by
    refine integral_nonneg fun x => ?_
    exact (norm_nonneg _).trans ((hb (rep x)).trans_eq (by rw [wrap_rep]))
  have ht (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      (∫ x, q x t ∂dx) ≤ t * flatDist a 0 * ∫ x, g x ∂dx := by
    have hw := Rotations.flatDist_wrap_le (t • rep a) 0
    rw [wrap_zero, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le, rep_norm] at hw
    have hu (x : Torus) : q x t = ‖gradientX f (x - wrap (t • rep a)) - gradientX f x‖ :=
      norm_sub_rev _ _
    simp_rw [hu]
    exact (integral_torus_shift_le (smooth_slice_wrap (smooth_gradientX hf) |>.of_le (by simp))
      hg hb _).trans (mul_le_mul_of_nonneg_right hw hG)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hi.integral_prod_left.mul_const (flatDist a 0))
    (ae_of_all _ fun x => norm_torusTaylor_le hf x a)).trans ?_
  rw [integral_mul_const, integral_integral_swap hi]
  have hc : Continuous (fun t : ℝ => t * flatDist a 0 * ∫ x, g x ∂dx) :=
    (continuous_id.mul continuous_const).mul continuous_const
  refine (mul_le_mul_of_nonneg_right (integral_mono_ae hi.integral_prod_right
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_mem measurableSet_Ioc).mono ht)) ha).trans_eq ?_
  rw [integral_mul_const, integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one,
    integral_id]
  ring

private theorem integral_torusTaylor_hessian (hf : SmoothScalar f) (a : Torus) :
    (∫ x, ‖torusTaylor f x a‖ ∂dx) ≤
      (flatDist a 0)^2 / 2 * ∫ x, ‖spatialGradient 1 (gradientX f) x‖ ∂dx := by
  refine integral_torusTaylor_le hf (continuous_spatialGradient 1 (smooth_gradientX hf)).norm ?_ a
  intro x
  simpa only [one_mul] using norm_fderiv_wrap_le zero_lt_one (smooth_gradientX hf) x

end CriticalNS.Fourier

end Shard_TorusTaylor

section Shard_UnitTestDual

/-! Adjoint and projection of the localization operator; the pairing identity is first proved for general smooth fields. -/
namespace CriticalNS.Fourier
open Set MeasureTheory Metric Chart Bogovskii
open scoped RealInnerProductSpace

variable {r b : ℝ} {χ : Torus → ℝ} {φ u v : Slice}

theorem integral_local_rep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Vec → E} (hb : b < 1/2) (hg : ∀ y, b < ‖y‖ → g y = 0) :
    (∫ x, g (rep x) ∂dx) = ∫ y, g y := by
  rw [integral_rep]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  exact hg y (lt_of_lt_of_le hb (le_of_not_gt fun h => hy (cube_of_norm_lt h)))

private theorem integral_unitCurlAdj (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (hφ : SmoothSlice φ) :
    (∫ x, ⟪φ x,unitCurlAdj hr u x⟫ ∂dx) =
      ∫ x, ⟪u x,curlLift (density hr) (φ ∘ wrap) (rep x)⟫ ∂dx := by
  let F := compactVectorLift u
  let U := curlAdj (density hr) F
  let V := curlLift (density hr) (φ ∘ wrap)
  have hF : tsupport F ⊆ closedBall 0 b := compactVectorLift_support hs
  have hU : tsupport U ⊆ closedBall 0 b := curlAdj_lift_support hr h₀ hs
  have hL := integral_local_rep (g := fun y => ⟪φ (wrap y), U y⟫) hb (by
    intro y hy
    have h : y ∉ tsupport U := fun hm => hy.not_ge (by
      simpa only [mem_closedBall,dist_zero_right] using hU hm)
    rw [image_eq_zero_of_notMem_tsupport h,inner_zero_right])
  have hR := integral_local_rep (g := fun y => ⟪F y,V y⟫) hb (by
    intro y hy
    have h : y ∉ tsupport F := fun hm => hy.not_ge (by
      simpa only [mem_closedBall,dist_zero_right] using hF hm)
    rw [image_eq_zero_of_notMem_tsupport h,inner_zero_left])
  simp only [wrap_rep] at hL
  have he (x : Torus) : F (rep x) = u x := compactVectorLift_rep hb hs x
  simp only [he] at hR
  simp_rw [unitCurlAdj_eq_rep hr h₀ hb hs]
  exact hL.trans ((integral_curlAdj (density_smooth hr) (compactVectorLift_smooth hb hu hs)
    (density_tsupport hr).subset hF (smooth_slice_wrap hφ)).trans hR.symm)

theorem cross_inner_cyclic (u v w : Vec) :
    ⟪crossVec u v,w⟫ = ⟪u,crossVec v w⟫ := by
  simp [PiLp.inner_apply, Axis, Fin.sum_univ_three, crossVec, crossProduct]
  ring

theorem integral_unitLocal (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (hφ : SmoothSlice φ) :
    (∫ x, ⟪unitLocal hr χ u x, φ x⟫ ∂dx) = ∫ x, ⟪u x, unitTest hr χ φ x⟫ ∂dx := by
  let V := curlLift (density hr) (φ ∘ wrap)
  have hχu : SmoothSlice (fun x => χ x • u x) := fun i => ContDiff.mul hχ (hu i)
  have hχφ : SmoothSlice (fun x => χ x • φ x) := fun i => ContDiff.mul hχ (hφ i)
  have hA := cutoffCross_smooth hχ hu
  have hB := cutoffCross_outside hc u
  have hC := unitCurlAdj_smooth hr h₀ hb hA hB
  have hD : SmoothSlice (fun x => crossVec (gradientX χ x) (V (rep x))) := by
    have h := (unitTest_smooth hr hb hχ hc hφ).sub hχφ
    simpa only [show unitTest hr χ φ - (fun x => χ x • φ x) =
        (fun x => crossVec (gradientX χ x) (V (rep x))) from
      funext fun x => by rw [Pi.sub_apply,unitTest,add_sub_cancel_left]] using h
  simp only [unitLocal,unitTest,inner_add_left,inner_add_right]
  rw [integral_add (integrable_inner_slice hχu hφ) (integrable_inner_slice hC hφ),
    integral_add (integrable_inner_slice hu hχφ) (integrable_inner_slice hu hD)]
  congr 1
  · simp only [real_inner_smul_left,real_inner_smul_right]
  · simp_rw [real_inner_comm _ (unitCurlAdj _ _ _)]
    rw [integral_unitCurlAdj hr h₀ hb hA hB hφ]
    simp only [cutoffCross,cross_inner_cyclic,V]

private theorem eq_of_inner_slice (hu : SmoothSlice u) (hv : SmoothSlice v)
    (h : ∀ φ : Slice, SmoothSlice φ →
      (∫ x, ⟪u x,φ x⟫ ∂dx) = ∫ x, ⟪v x,φ x⟫ ∂dx) : u = v := by
  have hd := hu.sub hv
  have hi : (∫ x, ‖(u - v) x‖ ^ 2 ∂dx) = 0 := by
    simp only [← real_inner_self_eq_norm_sq]
    have he (x : Torus) : ⟪(u-v) x,(u-v) x⟫ =
        ⟪u x,(u-v) x⟫ - ⟪v x,(u-v) x⟫ := inner_sub_left _ _ _
    simp_rw [he]
    rw [integral_sub (integrable_inner_slice hu hd) (integrable_inner_slice hv hd),h _ hd,sub_self]
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (integrable_norm_sq_slice hd)).mp hi
  apply sub_eq_zero.mp
  have hz : u - v =ᵐ[dx] (0 : Slice) := by
    filter_upwards [ha] with x hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  let _ : dx.IsOpenPosMeasure := by unfold dx; infer_instance
  exact Measure.eq_of_ae_eq hz hd.continuous continuous_const

private theorem leray_unitLocal_leray (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) :
    leray (unitLocal hr χ (leray u)) = leray (unitLocal hr χ u) := by
  have hL := unitLocal_smooth hr h₀ hb hχ hc (smooth_leray hu)
  have hR := unitLocal_smooth hr h₀ hb hχ hc hu
  refine eq_of_inner_slice (smooth_leray hL) (smooth_leray hR) (fun φ hφ => ?_)
  have hv := smooth_leray hφ
  have hd := divergenceX_leray hφ
  rw [integral_inner_leray_self_adjoint hL hφ, integral_inner_leray_self_adjoint hR hφ,
    integral_unitLocal hr h₀ hb hχ hc (smooth_leray hu) hv,integral_unitLocal hr h₀ hb hχ hc hu hv,
    integral_inner_leray_eq hu (unitTest_smooth hr hb hχ hc hv)
      (unitTest_integral hr hb hχ hc hv hd) (unitTest_divergence hr hb hχ hc hv hd)]

theorem unitCurlAdj_zero (hr : 0 < r) : unitCurlAdj hr 0 = 0 := by
  simpa only [zero_smul] using unitCurlAdj_smul hr 0 0

private theorem unitLocal_of_support (hr : 0 < r)
    (h : ∀ x, u x ≠ 0 → χ x = 1 ∧ gradientX χ x = 0) : unitLocal hr χ u = u := by
  have he : cutoffCross χ u = 0 := by
    funext x
    rw [cutoffCross,← crossL_apply]
    by_cases hz : u x = 0
    · rw [hz,map_zero]
      rfl
    · rw [(h x hz).2,map_zero]
      rfl
  funext x
  rw [unitLocal,he,unitCurlAdj_zero,Pi.zero_apply,add_zero]
  by_cases hz : u x = 0
  · rw [hz,smul_zero]
  · rw [(h x hz).1,one_smul]

private theorem unitLocal_inside (hr : 0 < r) {a : ℝ}
    (hi : ∀ x, flatDist x 0 < a → χ x = 1)
    (hs : ∀ x, a ≤ flatDist x 0 → u x = 0) : unitLocal hr χ u = u := by
  refine unitLocal_of_support hr (fun x hx => ?_)
  have h := lt_of_not_ge (fun he => hx (hs x he))
  exact ⟨hi x h,gradientX_inside hi h⟩

private theorem leray_unitLocal_inside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    {a : ℝ} (hi : ∀ x, flatDist x 0 < a → χ x = 1)
    (hu : SmoothSlice u) (hs : ∀ x, a ≤ flatDist x 0 → u x = 0) :
    leray (unitLocal hr χ (leray u)) = leray u := by
  rw [leray_unitLocal_leray hr h₀ hb hχ hc hu,unitLocal_inside hr hi hs]

theorem curlX_outside (hs : ∀ x, b < flatDist x 0 → u x = 0) (x : Torus)
    (hx : b < flatDist x 0) : curlX u x = 0 := by
  ext i
  rw [curlX_apply,partialX_outside (component_outside hs _) hx,
    partialX_outside (component_outside hs _) hx,sub_zero]
  rfl

private theorem curlX_leray_unitLocal_outside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (x : Torus) (hx : b < flatDist x 0) :
    curlX (leray (unitLocal hr χ u)) x = 0 := by
  rw [curlX_leray (unitLocal_smooth hr h₀ hb hχ hc hu)]
  exact curlX_outside (unitLocal_outside hr h₀ hb hc u) x hx

private theorem eq_on_flat_closedBall {a : ℝ} (ha : 0 < a)
    {E : Type*} [TopologicalSpace E] [T2Space E] {f g : Torus → E}
    (hf : Continuous f) (hg : Continuous g) (hi : ∀ x, flatDist x 0 < a → f x = g x)
    (x : Torus) (hx : flatDist x 0 ≤ a) : f x = g x := by
  have h : ball (0 : Vec) a ⊆ {y | f (wrap y) = g (wrap y)} := by
    intro y hy
    apply hi
    have he := Rotations.flatDist_wrap_le y 0
    rw [wrap_zero] at he
    exact he.trans_lt (mem_ball.mp hy)
  have hc := closure_minimal h (isClosed_eq (hf.comp wrap_continuous) (hg.comp wrap_continuous))
  rw [closure_ball _ ha.ne'] at hc
  have hy : rep x ∈ closedBall (0 : Vec) a := by
    rw [mem_closedBall,dist_zero_right,rep_norm]
    exact hx
  simpa only [wrap_rep] using (show f (wrap (rep x)) = g (wrap (rep x)) from hc hy)

theorem cutoff_closed_inside {a : ℝ} (ha : 0 < a) (hχ : SmoothScalar χ)
    (hi : ∀ x, flatDist x 0 < a → χ x = 1) (x : Torus) (hx : flatDist x 0 ≤ a) :
    χ x = 1 ∧ gradientX χ x = 0 :=
  ⟨eq_on_flat_closedBall ha hχ.continuous continuous_const hi x hx,
   eq_on_flat_closedBall ha (smooth_gradientX hχ).continuous continuous_const
     (fun _ hy => gradientX_inside hi hy) x hx⟩

theorem unitTest_closed_inside (hr : 0 < r) {a : ℝ} (ha : 0 < a)
    (hχ : SmoothScalar χ) (hi : ∀ x, flatDist x 0 < a → χ x = 1)
    (φ : Slice) (x : Torus) (hx : flatDist x 0 ≤ a) : unitTest hr χ φ x = φ x := by
  obtain ⟨hv,hg⟩ := cutoff_closed_inside ha hχ hi x hx
  rw [unitTest,hv,one_smul,hg,← crossL_apply,map_zero]
  exact add_zero _

private theorem unitLocal_closed_inside (hr : 0 < r) {a : ℝ} (ha : 0 < a)
    (hχ : SmoothScalar χ) (hi : ∀ x, flatDist x 0 < a → χ x = 1)
    (hs : ∀ x, a < flatDist x 0 → u x = 0) : unitLocal hr χ u = u :=
  unitLocal_of_support hr fun x hx =>
    cutoff_closed_inside ha hχ hi x (le_of_not_gt fun he => hx (hs x he))

private theorem leray_unitLocal_closed_inside (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    {a : ℝ} (ha : 0 < a) (hi : ∀ x, flatDist x 0 < a → χ x = 1)
    (hu : SmoothSlice u) (hs : ∀ x, a < flatDist x 0 → u x = 0) :
    leray (unitLocal hr χ (leray u)) = leray u := by
  rw [leray_unitLocal_leray hr h₀ hb hχ hc hu,unitLocal_closed_inside hr ha hχ hi hs]
end CriticalNS.Fourier

end Shard_UnitTestDual

section Shard_TorusMoments

/-!
First moments on the local ball. The coordinate branch rep jumps across the boundary of the fundamental cell
and is differentiated only after multiplication by a compactly supported factor; for the Laplacian of a divergence-free field, killing affine moments requires only vorticity support.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii Set Metric
open scoped Real ContDiff

variable {b : ℝ} {f : Torus → ℝ} {u : Slice}

@[expose] def coordProduct (i : Axis) (f : Torus → ℝ) (x : Torus) : ℝ := rep x i * f x

private theorem coordProduct_lift (i : Axis) :
    compactLift (coordProduct i f) = fun y => y i * compactLift f y := by
  funext y
  by_cases hy : ‖y‖ < 1/2
  · simp only [compactLift, ite_eq_left hy, coordProduct, rep_wrap (cube_of_norm_lt hy)]
  · simp only [compactLift, ite_eq_right hy, mul_zero]

private theorem coordProduct_outside (hs : ∀ x, b < flatDist x 0 → f x = 0) (i : Axis)
    (x : Torus) (hx : b < flatDist x 0) : coordProduct i f x = 0 := by
  rw [coordProduct, hs x hx, mul_zero]

private theorem coordProduct_lift_smooth (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (i : Axis) :
    ContDiff ℝ ∞ (compactLift (coordProduct i f)) := by
  rw [coordProduct_lift]
  exact (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).contDiff.mul (compactLift_smooth hb hf hs)

private theorem smooth_coordProduct (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (i : Axis) :
    SmoothScalar (coordProduct i f) := by
  rw [← compactLift_period hb (coordProduct_outside hs i)]
  exact contDiff_local_period hb (compactLift_support (coordProduct_outside hs i))
    (coordProduct_lift_smooth hb hf hs i)

private theorem partialX_coordProduct (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (i j : Axis) (x : Torus) :
    partialX j (coordProduct i f) x =
      coordProduct i (partialX j f) x + f x * Hill.axis j i := by
  rw [← compactLift_period hb (coordProduct_outside hs i),
    partialX_local_period hb (compactLift_support (coordProduct_outside hs i))
      (coordProduct_lift_smooth hb hf hs i), coordProduct_lift]
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  have h := L.hasFDerivAt.mul
    (((compactLift_smooth hb hf hs).differentiable (by simp) (rep x)).hasFDerivAt)
  change fderiv ℝ ((L : Vec → ℝ) * compactLift f) (rep x) (Hill.axis j) = _
  rw [h.fderiv]
  change rep x i * dir (Hill.axis j) (compactLift f) (rep x) +
    compactLift f (rep x) * Hill.axis j i = _
  rw [dir_compactLift hb hf hs, compactLift_rep hb (fun y hy => partialX_outside hs hy j),
    compactLift_rep hb hs, coordProduct]

private theorem integral_coordProduct_partialX (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (i j : Axis) :
    (∫ x, coordProduct i (partialX j f) x ∂dx) = -(∫ x, f x ∂dx) * Hill.axis j i := by
  have h := integral_partialX_zero (smooth_coordProduct hb hf hs i) j
  have hi := ((smooth_coordProduct hb (hf.partialX j)
    (fun y hy => partialX_outside hs hy j) i).memLp 1).integrable le_rfl
  have hj := ((hf.memLp 1).integrable le_rfl).mul_const (Hill.axis j i)
  simp_rw [partialX_coordProduct hb hf hs] at h
  rw [integral_add hi hj, integral_mul_const] at h
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left h

private theorem smooth_coord_slice (hb : b < 1/2) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (i : Axis) :
    SmoothSlice (fun x => rep x i • u x) :=
  fun j => smooth_coordProduct hb (hu j) (component_outside hs j) i

private theorem integral_component_of_zero (hu : Integrable u dx) (hz : (∫ x, u x ∂dx) = 0) (i : Axis) :
    (∫ x, u x i ∂dx) = 0 := by
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change (∫ x, L (u x) ∂dx) = 0
  rw [L.integral_comp_comm hu, hz, map_zero]

private theorem integral_coord_curlX (hb : b < 1/2) (hu : SmoothSlice u)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (hz : (∫ x, u x ∂dx) = 0) (i : Axis) :
    (∫ x, rep x i • curlX u x ∂dx) = 0 := by
  have h (j l : Axis) := integral_coordProduct_partialX hb (hu j) (component_outside hs j) i l
  have hi (j l : Axis) := ((smooth_coordProduct hb ((hu j).partialX l)
    (fun _ hx => partialX_outside (component_outside hs j) hx l) i).memLp 1).integrable le_rfl
  have he (j l : Axis) :
      (∫ x, coordProduct i (partialX l (fun y => u y j)) x ∂dx) = 0 := by
    rw [h j l, integral_component_of_zero hu.integrable hz j, neg_zero, zero_mul]
  ext j
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj j
  change L (∫ x, rep x i • curlX u x ∂dx) = 0
  rw [← L.integral_comp_comm (smooth_coord_slice hb (smooth_curlX hu) (curlX_outside hs) i).integrable]
  change (∫ x, rep x i * curlX u x j ∂dx) = 0
  simp_rw [curlX_apply, mul_sub]
  change (∫ x, coordProduct i (partialX (j+1) (fun y => u y (j+2))) x -
    coordProduct i (partialX (j+2) (fun y => u y (j+1))) x ∂dx) = 0
  rw [integral_sub (hi _ _) (hi _ _), he, he, sub_zero]

private theorem laplacianSlice_eq_neg_curl (hu : SmoothSlice u) (hd : divergenceX u = 0) :
    laplacianSlice u = -curlX (curlX u) := by
  rw [curlX_curlX hu, hd, gradientX_zero, zero_sub, neg_neg]

theorem laplacianSlice_outside (hu : SmoothSlice u) (hd : divergenceX u = 0)
    (hs : ∀ x, b < flatDist x 0 → curlX u x = 0)
    (x : Torus) (hx : b < flatDist x 0) : laplacianSlice u x = 0 := by
  rw [laplacianSlice_eq_neg_curl hu hd, Pi.neg_apply, curlX_outside hs x hx, neg_zero]

private theorem integral_laplacianSlice (hu : SmoothSlice u) :
    (∫ x, laplacianSlice u x ∂dx) = 0 := by
  simp_rw [laplacianSlice, Finset.sum_apply]
  rw [integral_finsetSum _ (fun j _ =>
    (smooth_partialSlice (smooth_partialSlice hu j) j).integrable)]
  exact Finset.sum_eq_zero fun j _ => integral_partialSlice (smooth_partialSlice hu j) j

private theorem integral_coord_laplacianSlice (hb : b < 1/2) (hu : SmoothSlice u)
    (hd : divergenceX u = 0) (hs : ∀ x, b < flatDist x 0 → curlX u x = 0) (i : Axis) :
    (∫ x, rep x i • laplacianSlice u x ∂dx) = 0 := by
  simp_rw [laplacianSlice_eq_neg_curl hu hd, Pi.neg_apply, smul_neg, integral_neg,
    integral_coord_curlX hb (smooth_curlX hu) hs (integral_curlX hu), neg_zero]

end CriticalNS.Fourier

end Shard_TorusMoments

section Shard_UnitResidual

/-! Localization on test spaces, residuals, and measures; the exterior projection is removed solely via the adjoint on the test space. -/
namespace CriticalNS.Fourier
open Set MeasureTheory Metric Chart Bogovskii Rotations
open scoped RealInnerProductSpace ContDiff

variable {r b : ℝ} {χ : Torus → ℝ} {φ ψ u : Slice}

theorem unitTest_add (hr : 0 < r) (χ : Torus → ℝ) (hφ : SmoothSlice φ) (hψ : SmoothSlice ψ) :
    unitTest hr χ (φ + ψ) = unitTest hr χ φ + unitTest hr χ ψ := by
  have he (x : Vec) : curlLift (density hr) ((φ+ψ) ∘ wrap) x =
      curlLift (density hr) (φ ∘ wrap) x + curlLift (density hr) (ψ ∘ wrap) x := by
    have hray (y : Vec) : rayIntegral ((φ+ψ) ∘ wrap) x y =
        rayIntegral (φ ∘ wrap) x y + rayIntegral (ψ ∘ wrap) x y := by
      have hi := (continuous_ray_time (smooth_slice_wrap hφ) x y).intervalIntegrable (μ := volume) 0 1
      have hj := (continuous_ray_time (smooth_slice_wrap hψ) x y).intervalIntegrable (μ := volume) 0 1
      rw [rayIntegral,rayIntegral,rayIntegral,← intervalIntegral.integral_add hi hj]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [ray,← crossL_apply,Function.comp_apply,Pi.add_apply,map_add,add_apply,smul_add]
    simp only [curlLift,hray,smul_add]
    exact integral_add
      (integrable_rayIntegral (density_smooth hr).continuous (density_compact hr)
        (smooth_slice_wrap hφ) x)
      (integrable_rayIntegral (density_smooth hr).continuous (density_compact hr)
        (smooth_slice_wrap hψ) x)
  funext x
  simp only [unitTest,Pi.add_apply,he,← crossL_apply,map_add,smul_add]
  abel

theorem unitTest_smul (hr : 0 < r) (χ : Torus → ℝ) (a : ℝ) (φ : Slice) :
    unitTest hr χ (a • φ) = a • unitTest hr χ φ := by
  have he (x : Vec) : curlLift (density hr) ((a • φ) ∘ wrap) x =
      a • curlLift (density hr) (φ ∘ wrap) x := by
    have hray (y : Vec) : rayIntegral ((a • φ) ∘ wrap) x y = a • rayIntegral (φ ∘ wrap) x y := by
      simp only [rayIntegral,ray,← crossL_apply,Function.comp_apply,Pi.smul_apply,
        map_smul,smul_apply,smul_comm _ a,intervalIntegral.integral_smul]
    simp only [curlLift,hray,smul_comm _ a,integral_smul]
  funext x
  simp only [unitTest,Pi.smul_apply,he,← crossL_apply,map_smul,smul_add,smul_comm _ a]

variable (hr : 0 < r) (hb : b < 1/2) (hχ : SmoothScalar χ)
  (hc : ∀ x, b < flatDist x 0 → χ x = 0)

@[expose] def localizeTest : SpatialTest →ₗ[ℝ] SpatialTest where
  toFun φ := ⟨unitTest hr χ φ.val,unitTest_smooth hr hb hχ hc (test_smooth φ),
    leray_unitTest hr hb hχ hc (test_smooth φ) (test_divergence_zero φ)⟩
  map_add' φ ψ := Subtype.ext (unitTest_add hr χ (test_smooth φ) (test_smooth ψ))
  map_smul' a φ := Subtype.ext (unitTest_smul hr χ a φ.val)

@[expose] def localizeResidual : Residual →ₗ[ℝ] Residual where
  toFun G := G.comp (localizeTest hr hb hχ hc)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem localizeTest_apply (φ : SpatialTest) :
    (localizeTest hr hb hχ hc φ).val = unitTest hr χ φ.val := rfl

theorem localizeResidual_apply (G : Residual) (φ : SpatialTest) :
    localizeResidual hr hb hχ hc G φ = G (localizeTest hr hb hχ hc φ) := rfl

theorem localizeResidual_eq_of_agree {a : ℝ} (ha : 0 < a)
    (hi : ∀ x, flatDist x 0 < a → χ x = 1) {G : Residual}
    (hG : ∀ φ ψ : SpatialTest, (∀ x, flatDist x 0 ≤ a → φ.val x = ψ.val x) → G φ = G ψ) :
    localizeResidual hr hb hχ hc G = G := by
  ext φ
  exact hG _ _ (unitTest_closed_inside hr ha hχ hi φ.val)

private theorem localizeResidual_force_inside {a : ℝ} (ha : 0 < a)
    (hi : ∀ x, flatDist x 0 < a → χ x = 1)
    {μ : Measure Torus} (hu : Integrable u μ) (hs : ∀ᵐ x ∂μ, a < flatDist x 0 → u x = 0) :
    localizeResidual hr hb hχ hc (forceAction μ u hu) = forceAction μ u hu := by
  refine localizeResidual_eq_of_agree hr hb hχ hc ha hi (fun φ ψ he => ?_)
  change (∫ x, ⟪φ.val x,u x⟫ ∂μ) = ∫ x, ⟪ψ.val x,u x⟫ ∂μ
  refine integral_congr_ae ?_
  filter_upwards [hs] with x hx
  rcases le_or_gt (flatDist x 0) a with h | h
  · rw [he x h]
  · rw [hx h,inner_zero_right,inner_zero_right]

theorem localizeResidual_force (h₀ : r/16 ≤ b) (hu : SmoothSlice u) :
    localizeResidual hr hb hχ hc (forceAction dx u hu.integrable) =
      forceAction dx (unitLocal hr χ u) (unitLocal_smooth hr h₀ hb hχ hc hu).integrable := by
  ext φ
  change (∫ x, ⟪unitTest hr χ φ.val x,u x⟫ ∂dx) = ∫ x, ⟪φ.val x,unitLocal hr χ u x⟫ ∂dx
  simp_rw [real_inner_comm _ (unitTest _ _ _ _),real_inner_comm (unitLocal _ _ _ _)]
  exact (integral_unitLocal hr h₀ hb hχ hc hu (test_smooth φ)).symm

private theorem localizeResidual_project (h₀ : r/16 ≤ b) (hu : SmoothSlice u) :
    localizeResidual hr hb hχ hc (forceAction dx u hu.integrable) =
      forceAction dx (leray (unitLocal hr χ u))
        (smooth_leray (unitLocal_smooth hr h₀ hb hχ hc hu)).integrable := by
  rw [localizeResidual_force hr hb hχ hc h₀ hu]
  ext φ
  change (∫ x, ⟪φ.val x,unitLocal hr χ u x⟫ ∂dx) =
    ∫ x, ⟪φ.val x,leray (unitLocal hr χ u) x⟫ ∂dx
  simp_rw [real_inner_comm _ (φ.val _)]
  exact (integral_inner_leray_eq (unitLocal_smooth hr h₀ hb hχ hc hu)
    (test_smooth φ) (test_mean_zero φ) (test_divergence_zero φ)).symm

private theorem rayIntegral_push (g : Gamma) (φ : Slice) (y u : Vec) :
    rayIntegral (push g φ ∘ wrap) (rotate g y) (rotate g u) =
      rotate g (rayIntegral (φ ∘ wrap) y u) := by
  have he (t : ℝ) : ray (push g φ ∘ wrap) (rotate g y) (rotate g u) t =
      rotate g (ray (φ ∘ wrap) y u t) := by
    rw [ray,ray,Function.comp_apply,← map_smul,← map_smul,← map_add,wrap_rotate,
      push,act_inv_act,Function.comp_apply,map_smul,rotate_crossVec,map_sub]
  rw [rayIntegral,rayIntegral,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  simp_rw [he]
  exact (rotate g).toLinearIsometry.integral_comp_comm _

private theorem curlLift_push (g : Gamma) (φ : Slice) (y : Vec) :
    curlLift (density hr) (push g φ ∘ wrap) (rotate g y) =
      rotate g (curlLift (density hr) (φ ∘ wrap) y) := by
  let R := (rotate g).toContinuousLinearEquiv
  rw [curlLift,curlLift,← (rotate g).measurePreserving.integral_comp
    (rotate g).toMeasurableEquiv.measurableEmbedding
    (fun u => density hr u • rayIntegral (push g φ ∘ wrap) (rotate g y) u)]
  change _ = R (∫ u, density hr u • rayIntegral (φ ∘ wrap) y u)
  rw [← R.integral_comp_comm]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change density hr (rotate g u) • rayIntegral _ _ (rotate g u) =
    rotate g (density hr u • rayIntegral _ _ u)
  rw [density_radial,rayIntegral_push,map_smul]

private theorem rep_act_inside (g : Gamma) {x : Torus} (hx : flatDist x 0 < 1/2) :
    rep (act g x) = rotate g (rep x) := by
  have h : ‖rotate g (rep x)‖ < 1/2 := by rw [LinearIsometryEquiv.norm_map,rep_norm]; exact hx
  simpa only [wrap_rotate,wrap_rep] using rep_wrap (cube_of_norm_lt h)

include hb hχ hc in
private theorem unitTest_push (he : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (g : Gamma) (φ : Slice) :
    unitTest hr χ (push g φ) = push g (unitTest hr χ φ) := by
  symm
  refine push_eq_of_rotate g (fun x => ?_)
  by_cases hx : b < flatDist x 0
  · have hy := flatDist_act g x 0
    rw [act_zero] at hy
    rw [unitTest_outside hr hc _ _ (by rw [hy]; exact hx),unitTest_outside hr hc _ x hx,map_zero]
  rw [unitTest,unitTest,he g,push,act_inv_act,equivariant_gradient hχ he g,
    rep_act_inside g ((le_of_not_gt hx).trans_lt hb),curlLift_push,map_add,map_smul,rotate_crossVec]

private theorem localizeTest_push (he : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (g : Gamma) (φ : SpatialTest) :
    localizeTest hr hb hχ hc (pushTest g φ) = pushTest g (localizeTest hr hb hχ hc φ) :=
  Subtype.ext (unitTest_push hr hb hχ hc he g φ.val)

private theorem localizeResidual_push (he : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    (g : Gamma) (G : Residual) :
    localizeResidual hr hb hχ hc (pushResidual g G) =
      pushResidual g (localizeResidual hr hb hχ hc G) := by
  ext φ
  exact congrArg G (localizeTest_push hr hb hχ hc he g⁻¹ φ).symm

theorem EquivariantResidual.localize {G : Residual} (hG : EquivariantResidual G)
    (he : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) :
    EquivariantResidual (localizeResidual hr hb hχ hc G) := by
  intro g
  rw [← localizeResidual_push hr hb hχ hc he,hG g]
end CriticalNS.Fourier

end Shard_UnitResidual

section Shard_MomentConvolution

/-!
Convolution L¹ bound after cancelling constant and linear moments. Retain the actual second moment of the source first,
then substitute the radius for a Laplacian supported in the ball; only continuity of the coordinate-density product is required.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Torus → E} {v : Slice} {b : ℝ} {K : Torus → ℝ}

private theorem torusTaylor_smul (K : Torus → ℝ) (u : Torus → E) (x y : Torus) :
    torusTaylor K x y • u y =
      K (x-y) • u y - K x • u y + ∑ j, partialX j K x • (rep y j • u y) := by
  simp only [torusTaylor, Hill.inner_sum, add_smul, sub_smul, Finset.sum_smul, mul_smul]
  rfl

private theorem continuous_torusTaylor_smul (hK : SmoothScalar K) (hu : Continuous u)
    (hc : ∀ j : Axis, Continuous (fun y => rep y j • u y)) :
    Continuous (fun z : Torus × Torus => torusTaylor K z.1 z.2 • u z.2) := by
  simp_rw [torusTaylor_smul]
  exact (((hK.continuous.comp (continuous_fst.sub continuous_snd)).smul
    (hu.comp continuous_snd)).sub ((hK.continuous.comp continuous_fst).smul
      (hu.comp continuous_snd))).add (continuous_finsetSum _ fun j _ =>
        ((hK.partialX j).continuous.comp continuous_fst).smul ((hc j).comp continuous_snd))

private theorem convolution_eq_torusTaylor (hK : Continuous K) (hu : Continuous u)
    (hc : ∀ j : Axis, Continuous (fun y => rep y j • u y))
    (hz : (∫ y, u y ∂dx) = 0) (hm : ∀ j : Axis, (∫ y, rep y j • u y ∂dx) = 0) (x : Torus) :
    (∫ y, K (x-y) • u y ∂dx) = ∫ y, torusTaylor K x y • u y ∂dx := by
  have hi : Integrable (fun y => K (x-y) • u y) dx :=
    ((hK.comp (continuous_const.sub continuous_id)).smul hu).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj : Integrable (fun y => K x • u y) dx :=
    (continuous_const.smul hu).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hk (j : Axis) : Integrable (fun y => partialX j K x • (rep y j • u y)) dx :=
    (continuous_const.smul (hc j)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [torusTaylor_smul]
  have hij : Integrable (fun y => K (x-y) • u y - K x • u y) dx := hi.sub hj
  rw [integral_add hij (integrable_finsetSum _ (fun j _ => hk j)),
    integral_sub hi hj, integral_smul, hz, smul_zero, sub_zero,
    integral_finsetSum _ (fun j _ => hk j)]
  simp_rw [integral_smul, hm, smul_zero, Finset.sum_const_zero, add_zero]

private theorem integral_norm_convolution_moment [CompleteSpace E] (hK : SmoothScalar K) (hu : Continuous u)
    (hc : ∀ j : Axis, Continuous (fun y => rep y j • u y))
    (hz : (∫ y, u y ∂dx) = 0) (hm : ∀ j : Axis, (∫ y, rep y j • u y ∂dx) = 0) :
    (∫ x, ‖∫ y, K (x-y) • u y ∂dx‖ ∂dx) ≤
      (∫ y, ‖u y‖ * flatDist y 0 ^ 2 ∂dx) *
        ((∫ x, ‖spatialGradient 1 (gradientX K) x‖ ∂dx) / 2) := by
  have hi := (continuous_torusTaylor_smul hK hu hc).integrable_of_hasCompactSupport
    (μ := dx.prod dx) (.of_compactSpace _)
  have hj := (hu.norm.mul ((continuous_flatDist 0).pow 2)).integrable_of_hasCompactSupport
    (μ := dx) (.of_compactSpace _)
  simp_rw [convolution_eq_torusTaylor hK.continuous hu hc hz hm]
  refine (integral_mono hi.integral_prod_left.norm hi.norm.integral_prod_left
    (fun _ => norm_integral_le_integral_norm _)).trans ?_
  rw [integral_integral_swap hi.norm, ← integral_mul_const]
  refine integral_mono hi.norm.integral_prod_right (hj.mul_const _) (fun y => ?_)
  simp only [norm_smul, integral_mul_const]
  exact (mul_le_mul_of_nonneg_right (integral_torusTaylor_hessian hK y)
    (norm_nonneg (u y))).trans_eq (by ring)

omit [NormedSpace ℝ E] in
private theorem integral_dist_sq_le (hu : Continuous u) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    (∫ y, ‖u y‖ * flatDist y 0 ^ 2 ∂dx) ≤ b^2 * ∫ y, ‖u y‖ ∂dx := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (norm_nonneg _) (sq_nonneg _))
    ((hu.norm.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
    (ae_of_all _ fun y => ?_)
  change ‖u y‖ * flatDist y 0 ^ 2 ≤ b^2 * ‖u y‖
  rcases lt_or_ge b (flatDist y 0) with h | h
  · rw [hs y h, norm_zero, zero_mul, mul_zero]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by rw [← rep_norm]; exact norm_nonneg _) h 2) (norm_nonneg _)

private theorem FiniteSymbol.vector_laplacian_moment {m : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m)
    (hb : b < 1/2) (hv : SmoothSlice v) (hd : divergenceX v = 0)
    (hs : ∀ x, b < flatDist x 0 → curlX v x = 0) :
    (∫ x, ‖vectorMultiplier m (laplacianSlice v) x‖ ∂dx) ≤
      (b^2 * ∫ y, ‖laplacianSlice v y‖ ∂dx) *
        ((∫ x, ‖spatialGradient 1 (gradientX (kernel m)) x‖ ∂dx) / 2) := by
  have hu := smooth_laplacianSlice hv
  have ht := laplacianSlice_outside hv hd hs
  simp_rw [hm.vector_eq_integral hu.integrable]
  refine (integral_norm_convolution_moment hm.smooth_kernel hu.continuous
    (fun j => (smooth_coord_slice hb hu ht j).continuous) (integral_laplacianSlice hv)
    (integral_coord_laplacianSlice hb hv hd hs)).trans ?_
  exact mul_le_mul_of_nonneg_right (integral_dist_sq_le hu.continuous ht)
    (div_nonneg (integral_nonneg fun _ => norm_nonneg _) (by norm_num))

end CriticalNS.Fourier

end Shard_MomentConvolution

section Shard_UnitTestDerivative

/-! First derivative of torus test localization: differentiate the full formula on the cutoff support, and handle the complement by local vanishing. -/
namespace CriticalNS.Fourier
open Set MeasureTheory Metric Chart Bogovskii Rotations Filter Hill
open scoped ContDiff Topology

variable {r b : ℝ} {χ : Torus → ℝ} {φ : Slice}

private theorem partialSlice_rep_local (hφ : SmoothSlice φ) {x : Torus} {V : Vec → Vec}
    (he : φ ∘ wrap =ᶠ[𝓝 (rep x)] V) (j : Axis) :
    partialSlice j φ x = dir (axis j) V (rep x) := by
  rw [dir,← he.fderiv_eq,fderiv_wrap_axis hφ,wrap_rep]

private theorem dir_wrap_axis (hφ : SmoothSlice φ) (x : Torus) (j : Axis) :
    dir (axis j) (φ ∘ wrap) (rep x) = partialSlice j φ x := by
  rw [dir,fderiv_wrap_axis hφ,wrap_rep]

private theorem dir_smul_vec {η : Vec → ℝ} {U : Vec → Vec}
    (hη : ContDiff ℝ ∞ η) (hU : ContDiff ℝ ∞ U) (v y : Vec) :
    dir v (fun z => η z • U z) y = dir v η y • U y + η y • dir v U y := by
  change fderiv ℝ (η • U) y v = _
  rw [((hη.differentiable (by simp) y).hasFDerivAt.smul
    (hU.differentiable (by simp) y).hasFDerivAt).fderiv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,dir]
  abel

private theorem dir_cross_vec {G U : Vec → Vec} (hG : ContDiff ℝ ∞ G)
    (hU : ContDiff ℝ ∞ U) (v y : Vec) :
    dir v (fun z => crossVec (G z) (U z)) y =
      crossVec (dir v G y) (U y) + crossVec (G y) (dir v U y) := by
  have h := (crossL.hasFDerivAt.comp y ((hG.differentiable (by simp) y).hasFDerivAt)).clm_apply
    (hU.differentiable (by simp) y).hasFDerivAt
  change fderiv ℝ (fun z => (crossL ∘ G) z (U z)) y v = _
  rw [h.fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    Function.comp_apply,dir,crossL_apply]
  abel

private theorem partialSlice_unitTest (hr : 0 < r) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hφ : SmoothSlice φ)
    (j : Axis) (x : Torus) (hx : flatDist x 0 < 1/2) :
    partialSlice j (unitTest hr χ φ) x =
      (partialX j χ x • φ x + χ x • partialSlice j φ x) +
      (crossVec (partialSlice j (gradientX χ) x) (curlLift (density hr) (φ ∘ wrap) (rep x)) +
       crossVec (gradientX χ x) (dir (axis j) (curlLift (density hr) (φ ∘ wrap)) (rep x))) := by
  let A := fun y => (χ ∘ wrap) y • (φ ∘ wrap) y
  let B := fun y => crossVec ((gradientX χ ∘ wrap) y) (curlLift (density hr) (φ ∘ wrap) y)
  have he : unitTest hr χ φ ∘ wrap =ᶠ[𝓝 (rep x)] A + B := by
    have h : ‖rep x‖ < 1/2 := by rwa [rep_norm]
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
    rw [Function.comp_apply,unitTest,rep_wrap (cube_of_norm_lt hy)]
    rfl
  have hη := Damped.smooth_wrap hχ
  have hU := smooth_curlLift_wrap hr hφ
  have hG := smooth_slice_wrap (smooth_gradientX hχ)
  have hA : ContDiff ℝ ∞ A := hη.smul (smooth_slice_wrap hφ)
  have hB : ContDiff ℝ ∞ B := contDiff_cross.comp (hG.prodMk hU)
  have hχ' : dir (axis j) (χ ∘ wrap) (rep x) = partialX j χ x := by
    rw [dir,← partialX_lift (g := χ) (v := χ ∘ wrap) (fun _ => rfl) (hη.differentiable (by simp)),wrap_rep]
  rw [partialSlice_rep_local (unitTest_smooth hr hb hχ hc hφ) he,dir,
    fderiv_add (hA.differentiable (by simp) _) (hB.differentiable (by simp) _),add_apply]
  change dir (axis j) A (rep x) + dir (axis j) B (rep x) = _
  rw [dir_smul_vec hη (smooth_slice_wrap hφ),dir_cross_vec hG hU,hχ',dir_wrap_axis hφ,
    dir_wrap_axis (smooth_gradientX hχ)]
  simp only [Function.comp_apply,wrap_rep]

theorem partialSlice_outside (hs : ∀ x, b < flatDist x 0 → φ x = 0)
    (j : Axis) (x : Torus) (hx : b < flatDist x 0) : partialSlice j φ x = 0 := by
  ext i
  exact partialX_outside (component_outside hs i) hx j

variable {M N : ℝ}

private theorem norm_curlLift_rep (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M)
    (x : Torus) (hx : flatDist x 0 ≤ b) :
    ‖curlLift (density hr) (φ ∘ wrap) (rep x)‖ ≤ M*(flatDist x 0+r/16)/2 := by
  rw [← rep_norm]
  apply norm_curlLift_le hr h₀ _ (by rwa [rep_norm])
  intro y hy
  have h := flatDist_wrap_le y 0
  rw [wrap_zero,dist_zero_right] at h
  exact hM _ (h.trans hy)

private theorem norm_dir_curlLift_rep (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hφ : SmoothSlice φ) (j : Axis) (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M)
    (hN : ∀ z, flatDist z 0 ≤ b → ‖partialSlice j φ z‖ ≤ N)
    (x : Torus) (hx : flatDist x 0 ≤ b) :
    ‖dir (axis j) (curlLift (density hr) (φ ∘ wrap)) (rep x)‖ ≤
      M/2 + N*(flatDist x 0+r/16)/3 := by
  have hh (y : Vec) (hy : ‖y‖ ≤ b) : flatDist (wrap y) 0 ≤ b := by
    have h := flatDist_wrap_le y 0
    rw [wrap_zero,dist_zero_right] at h
    exact h.trans hy
  have h := norm_dir_curlLift_le hr h₀ (smooth_slice_wrap hφ) (axis j)
    (fun y hy => hM _ (hh y hy)) (N := N) (y := rep x) (by
      intro y hy
      rw [dir,fderiv_wrap_axis hφ]
      exact hN _ (hh y hy)) (by rwa [rep_norm])
  simpa only [axis_norm,mul_one,rep_norm] using h

private theorem norm_unitTest_remainder (hr : 0 < r) (h₀ : r/16 ≤ b)
    (χ : Torus → ℝ) (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M)
    (x : Torus) (hx : flatDist x 0 ≤ b) :
    ‖unitTest hr χ φ x - χ x • φ x‖ ≤ ‖gradientX χ x‖ * (M*(flatDist x 0+r/16)/2) := by
  rw [unitTest,add_sub_cancel_left]
  exact (norm_crossVec_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_curlLift_rep hr h₀ hM x hx) (norm_nonneg _))

private theorem norm_unitTest_le (hr : 0 < r) (h₀ : r/16 ≤ b)
    (χ : Torus → ℝ) (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M)
    (x : Torus) (hx : flatDist x 0 ≤ b) :
    ‖unitTest hr χ φ x‖ ≤ |χ x| * ‖φ x‖ + ‖gradientX χ x‖ * (M*(flatDist x 0+r/16)/2) := by
  rw [unitTest]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_smul _ _).trans_le (by rw [Real.norm_eq_abs])
  · exact (norm_crossVec_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_curlLift_rep hr h₀ hM x hx) (norm_nonneg _))

private theorem norm_partialSlice_unitTest (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hφ : SmoothSlice φ)
    (j : Axis) (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M)
    (hN : ∀ z, flatDist z 0 ≤ b → ‖partialSlice j φ z‖ ≤ N)
    (x : Torus) (hx : flatDist x 0 ≤ b) :
    ‖partialSlice j (unitTest hr χ φ) x‖ ≤
      (|partialX j χ x| * ‖φ x‖ + |χ x| * ‖partialSlice j φ x‖) +
      (‖partialSlice j (gradientX χ) x‖ * (M*(flatDist x 0+r/16)/2) +
       ‖gradientX χ x‖ * (M/2+N*(flatDist x 0+r/16)/3)) := by
  rw [partialSlice_unitTest hr hb hχ hc hφ j x (hx.trans_lt hb)]
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _ |>.trans_eq ?_)
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
  · rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  · exact (norm_crossVec_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_curlLift_rep hr h₀ hM x hx) (norm_nonneg _))
  · exact (norm_crossVec_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_dir_curlLift_rep hr h₀ hφ j hM hN x hx) (norm_nonneg _))
end CriticalNS.Fourier

end Shard_UnitTestDerivative

section Shard_BandMoments

/-!
Long-wave Green band kernel for the old velocity. After cancelling affine moments, the squared wavelength is replaced by the squared actual support radius,
while higher derivatives are still charged at the true wavelength.
-/

namespace CriticalNS.Fourier
open MeasureTheory Damped
open scoped Real

variable {f : Torus → ℝ} {L r R : ℝ} {v : Slice}

private theorem hessian_integral_le_entries (hf : SmoothScalar f) :
    (∫ x, ‖spatialGradient 1 (gradientX f) x‖ ∂dx) ≤
      ∑ j, ∑ i, partialMass [j,i] f := by
  have hi (j i : Axis) := integrable_partialMass hf [j,i]
  have hj (j : Axis) := integrable_finsetSum Finset.univ (fun i _ => hi j i)
  simp only [partialMass, ← integral_finsetSum _ (fun i _ => hi _ i),
    ← integral_finsetSum _ (fun j _ => hj j)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun j _ => hj j)) (ae_of_all _ fun x => ?_)
  change ‖spatialGradient 1 (gradientX f) x‖ ≤ ∑ j, ∑ i, ‖partials [j,i] f x‖
  rw [spatialGradient, inv_one, one_smul]
  exact (norm_three_le_sum _).trans (Finset.sum_le_sum fun j _ =>
    norm_three_le_sum (partialSlice j (gradientX f) x))

@[expose] def greenTaylorCost (js : List Axis) : ℝ :=
  (∑ j : Axis, ∑ i : Axis, kernelMoment (derivsProfile (j::i::js) (greenProfile bandProfile)) 0) / 2

theorem greenTaylorCost_nonneg (js : List Axis) : 0 ≤ greenTaylorCost js :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => kernelMoment_nonneg _ _)
    (by norm_num)

private theorem green_band_hessian (hr : 0 < r) (js : List Axis) :
    (∫ x, ‖spatialGradient 1
      (gradientX (kernel (derivsSymbol js (greenSymbol (bandSymbol r))))) x‖ ∂dx) / 2 ≤
      greenTaylorCost js / r^js.length := by
  have hm := (finite_bandSymbol hr).green.derivs js
  have h (j i : Axis) : partialMass [j,i] (kernel (derivsSymbol js (greenSymbol (bandSymbol r)))) ≤
      kernelMoment (derivsProfile (j::i::js) (greenProfile bandProfile)) 0 / r^js.length := by
    rw [partialMass, hm.partialXs_kernel]
    simp only [Real.norm_eq_abs]
    refine (green_band_kernel_L1 hr (j::i::js)).trans_eq ?_
    rw [List.length_cons, List.length_cons]
    field_simp
    ring
  refine (div_le_div_of_nonneg_right ((hessian_integral_le_entries hm.smooth_kernel).trans
    (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => h j i)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  simp only [greenTaylorCost, ← Finset.sum_div]
  ring

private theorem priorBand_partials_moment (hr : 0 < r) (hL : 0 < L) (hb : R/L < 1/2)
    (hv : SmoothSlice v) (hd : divergenceX v = 0)
    (hs : ∀ x, R/L < flatDist x 0 → curlX v x = 0) (js : List Axis) :
    physicalL1 L (physicalPartial L js (vectorMultiplier (bandSymbol (r/L)) v)) ≤
      greenTaylorCost js * (L * ∫ x, ‖laplacianSlice v x‖ ∂dx) * R^2 / r^js.length := by
  have ht := div_pos hr hL
  have hm := finite_bandSymbol ht
  have hg := hm.green.derivs js
  have h := (hg.vector_laplacian_moment hb hv hd hs).trans
    (mul_le_mul_of_nonneg_left (green_band_hessian ht js)
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => norm_nonneg _)))
  simp only [physicalL1, physicalPartial, Pi.smul_apply, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (L^js.length)⁻¹),
    hm.norm_partials_laplacian (bandSymbol_zero _) hv, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
    (by positivity)).trans_eq ?_
  rw [div_pow, div_pow]
  field_simp

theorem coarse_velocity_moment {A : ℝ} (hL : 0 < L) (hb : R/L < 1/2)
    (hv : SmoothSlice v) (hd : divergenceX v = 0)
    (hs : ∀ x, R/L < flatDist x 0 → curlX v x = 0)
    (hΔ : L * (∫ x, ‖laplacianSlice v x‖ ∂dx) ≤ A) (r : ℝ) (js : List Axis) :
    physicalL1 L (physicalPartial L js (coarseVelocity L r v)) ≤
      greenTaylorCost js * A * R^2 * ∑ i ∈ retained L r, ((wavelength L i)^js.length)⁻¹ := by
  rw [coarseVelocity, physicalPartial_sum (u := fun i => priorBand L i v)
    (fun i _ => smooth_oldBand hL i v), Finset.mul_sum]
  refine (Damped.physicalL1_sum_le hL (fun i _ =>
    physicalPartial_integrable (smooth_oldBand hL i v) L js)).trans (Finset.sum_le_sum fun i _ => ?_)
  have hi := wavelength_pos hL i
  refine (priorBand_partials_moment hi hL hb hv hd hs js).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hΔ (greenTaylorCost_nonneg js)) (sq_nonneg _))
    (inv_pos.mpr (pow_pos hi _)).le

theorem retained_card_log (hr : 0 < r) (hrL : r ≤ L) :
    ((retained L r).card : ℝ) ≤ 1 + Real.log (L/r) / Real.log 2 := by
  have hs : (retained L r).Nonempty :=
    ⟨0,(mem_retained hr).mpr (by simpa only [wavelength,pow_zero,div_one] using hrL)⟩
  let k := (retained L r).max' hs
  have hk : r ≤ wavelength L k := (mem_retained hr).mp (Finset.max'_mem _ hs)
  have hu : (retained L r).card ≤ k+1 := by
    refine (Finset.card_le_card (t := Finset.range (k+1)) ?_).trans_eq (Finset.card_range _)
    exact fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ _ hi))
  have hv : (2:ℝ)^k ≤ L/r :=
    (le_div_iff₀ hr).mpr ((mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp hk))
  have he := Real.log_le_log (by positivity) hv
  rw [Real.log_pow] at he
  have ht := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr he
  rw [add_comm]
  exact (show ((retained L r).card : ℝ) ≤ k+1 by exact_mod_cast hu).trans
    (add_le_add_left ht _)

end CriticalNS.Fourier

end Shard_BandMoments

section Shard_UnitTestGradient

/-! First-order test bound in physical coordinates: take column norms before applying the triangle inequality, preserving the coefficient of the original field gradient. -/
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Bogovskii Rotations

@[expose] def rowSizes {E : Type*} [NormedAddCommGroup E] (A : PiLp 2 (fun _ : Axis => E)) : Vec :=
  WithLp.toLp 2 (fun j => ‖A j‖)

private theorem norm_rowSizes {E : Type*} [NormedAddCommGroup E] (A : PiLp 2 (fun _ : Axis => E)) :
    ‖rowSizes A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  simp only [rowSizes,norm_norm]

private theorem norm_stress_le_rows {A : StressSpace} {w : Vec} (h : ∀ j, ‖A j‖ ≤ w j) :
    ‖A‖ ≤ ‖w‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [Real.norm_eq_abs]
  exact (h j).trans (le_abs_self _)

theorem norm_stress_le_rows_const {A : StressSpace} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j, ‖A j‖ ≤ C) : ‖A‖ ≤ Real.sqrt 3 * C := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2)).trans_eq ?_
  simp [Axis]

private theorem norm_rows_le {A B H : StressSpace} {P : Vec} {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ j, ‖A j‖ ≤ (a*‖P j‖ + b*‖B j‖) + (c*‖H j‖ + d)) :
    ‖A‖ ≤ (a*‖P‖ + b*‖B‖) + (c*‖H‖ + Real.sqrt 3*d) := by
  let O : Vec := WithLp.toLp 2 (fun _ => (1:ℝ))
  have hO : ‖O‖ = Real.sqrt 3 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    simp [O,Axis]
  let w := a • rowSizes P + b • rowSizes B + (c • rowSizes H + d • O)
  have he : ‖A‖ ≤ ‖w‖ := norm_stress_le_rows fun j => by
    simpa only [w,PiLp.add_apply,PiLp.smul_apply,rowSizes,O,smul_eq_mul,mul_one] using h j
  refine he.trans ((norm_add_le _ _).trans ((add_le_add (norm_add_le _ _)
    (norm_add_le _ _)).trans_eq ?_))
  simp only [norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,Real.norm_of_nonneg hc,
    Real.norm_of_nonneg hd,norm_rowSizes,hO,mul_comm d]

variable {D r b M N : ℝ} {χ : Torus → ℝ} {φ : Slice}

private theorem spatialGradient_unitTest_raw (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hφ : SmoothSlice φ)
    (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M)
    (hN : ∀ z, flatDist z 0 ≤ b → ‖spatialGradient D φ z‖ ≤ N)
    (x : Torus) (hx : flatDist x 0 ≤ b) :
    ‖spatialGradient D (unitTest hr χ φ) x‖ ≤
      (‖φ x‖ * ‖D⁻¹ • gradientX χ x‖ + |χ x| * ‖spatialGradient D φ x‖) +
      (M*(D*(flatDist x 0+r/16))/2 * ‖D⁻¹ • spatialGradient D (gradientX χ) x‖ +
       Real.sqrt 3 * (‖D⁻¹ • gradientX χ x‖ * (M/2 + N*(D*(flatDist x 0+r/16))/3))) := by
  have hM₀ := (norm_nonneg _).trans (hM x hx)
  have hN₀ := (norm_nonneg _).trans (hN x hx)
  have hx₀ : 0 ≤ flatDist x 0 := by rw [← rep_norm]; exact norm_nonneg _
  refine norm_rows_le (norm_nonneg _) (abs_nonneg _) (by positivity) (by positivity) (fun j => ?_)
  have h := norm_partialSlice_unitTest hr h₀ hb hχ hc hφ j hM (N := D*N)
    (fun z hz => (norm_partialSlice_le_gradient hD φ z j).trans
      (mul_le_mul_of_nonneg_left (hN z hz) hD.le)) x hx
  simp only [spatialGradient_apply,PiLp.smul_apply,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hD).le]
  refine (mul_le_mul_of_nonneg_left h (inv_pos.mpr hD).le).trans_eq ?_
  rw [show ‖gradientX χ x j‖ = |partialX j χ x| from Real.norm_eq_abs _]
  field_simp

private theorem unitTest_physical_raw (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b)
    (χ : Torus → ℝ) (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M)
    (x : Torus) (hx : flatDist x 0 ≤ b) :
    ‖unitTest hr χ φ x‖ ≤ |χ x| * ‖φ x‖ +
      ‖D⁻¹ • gradientX χ x‖ * (M*(D*(flatDist x 0 + r/16))/2) := by
  refine (norm_unitTest_le hr h₀ χ hM x hx).trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hD).le]
  field_simp

variable {A G H : ℝ}

theorem unitTest_physical (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hA : ∀ x, |χ x| ≤ A)
    (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G)
    (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M) (x : Torus) :
    ‖unitTest hr χ φ x‖ ≤ A*M + G * (M*(D*(b+r/16))/2) := by
  have hb := (show 0 < r/16 by positivity).trans_le h₀
  have hM₀ := (norm_nonneg _).trans (hM 0 (by simpa [flatDist] using hb.le))
  have hA₀ := (abs_nonneg _).trans (hA 0)
  have hG₀ := (norm_nonneg _).trans (hG 0)
  rcases le_or_gt (flatDist x 0) b with hx | hx
  · refine (unitTest_physical_raw hD hr h₀ χ hM x hx).trans ?_
    have hx₀ : 0 ≤ flatDist x 0 := by rw [← rep_norm]; exact norm_nonneg _
    exact add_le_add (mul_le_mul (hA x) (hM _ hx) (norm_nonneg _) hA₀)
      (mul_le_mul (hG x) (by gcongr) (by positivity) hG₀)
  rw [unitTest_outside hr hc _ _ hx,norm_zero]
  positivity

theorem spatialGradient_unitTest (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b)
    (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hφ : SmoothSlice φ)
    (hA : ∀ x, |χ x| ≤ A) (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G)
    (hH : ∀ x, ‖D⁻¹ • spatialGradient D (gradientX χ) x‖ ≤ H)
    (hM : ∀ z, flatDist z 0 ≤ b → ‖φ z‖ ≤ M)
    (hN : ∀ z, flatDist z 0 ≤ b → ‖spatialGradient D φ z‖ ≤ N) (x : Torus) :
    ‖spatialGradient D (unitTest hr χ φ) x‖ ≤
      (M * G + A * N) + (M*(D*(b+r/16))/2 * H + Real.sqrt 3 * (G * (M/2 + N*(D*(b+r/16))/3))) := by
  have hb₀ := (show 0 < r/16 by positivity).trans_le h₀
  have h₁ : flatDist 0 0 ≤ b := by simpa [flatDist] using hb₀.le
  have hM₀ := (norm_nonneg _).trans (hM 0 h₁)
  have hN₀ := (norm_nonneg _).trans (hN 0 h₁)
  have hA₀ := (abs_nonneg _).trans (hA 0)
  have hG₀ := (norm_nonneg _).trans (hG 0)
  have hH₀ := (norm_nonneg _).trans (hH 0)
  rcases le_or_gt (flatDist x 0) b with hx | hx
  · refine (spatialGradient_unitTest_raw hD hr h₀ hb hχ hc hφ hM hN x hx).trans ?_
    have hx₀ : 0 ≤ flatDist x 0 := by rw [← rep_norm]; exact norm_nonneg _
    have hW : D*(flatDist x 0+r/16) ≤ D*(b+r/16) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hx _) hD.le
    exact add_le_add (add_le_add (mul_le_mul (hM _ hx) (hG x) (norm_nonneg _) hM₀)
      (mul_le_mul (hA x) (hN _ hx) (norm_nonneg _) hA₀))
      (add_le_add (mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hW hM₀) (by norm_num)) (hH x) (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul (hG x)
          (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW hN₀)
            (by norm_num))) (by positivity) hG₀) (Real.sqrt_nonneg _)))
  have hz : spatialGradient D (unitTest hr χ φ) x = 0 := by
    ext j
    rw [spatialGradient_apply,partialSlice_outside (unitTest_outside hr hc _) j x hx,smul_zero]
    rfl
  rw [hz,norm_zero]
  positivity
end CriticalNS.Fourier

end Shard_UnitTestGradient

section Shard_UnitDualBounds

/-! Dual estimates. The force norm requires no rotation hypothesis; the stress norm uses group averaging only when evaluating the test field at the center. -/
namespace CriticalNS.Fourier
open Set MeasureTheory Rotations
open scoped ENNReal

variable {D r b G H : ℝ} {χ : Torus → ℝ} {F : Residual}

@[expose] def averageTest : SpatialTest →ₗ[ℝ] SpatialTest := (24:ℝ)⁻¹ • ∑ g : Gamma, pushTest g

private theorem averageTest_push (g : Gamma) (φ : SpatialTest) :
    pushTest g (averageTest φ) = averageTest φ := by
  rw [averageTest,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
  simp_rw [← pushTest_mul]
  exact congrArg (fun v : SpatialTest => (24:ℝ)⁻¹ • v)
    (Rotations.sum_mul_left g (fun h => pushTest h φ))

private theorem averageTest_equivariant (φ : SpatialTest) : Equivariant (averageTest φ).val := by
  rw [equivariant_iff_push]
  exact fun g => congrArg Subtype.val (averageTest_push g φ)

private theorem averageTest_zero (φ : SpatialTest) : (averageTest φ).val 0 = 0 := by
  apply eq_zero_of_fixed
  intro g
  rw [← averageTest_equivariant φ g,act_zero]

theorem EquivariantResidual.average_test (hF : EquivariantResidual F) (φ : SpatialTest) :
    F (averageTest φ) = F φ := by
  have h (g : Gamma) : F (pushTest g φ) = F φ := by
    simpa only [pushResidual_apply,inv_inv] using
      congrArg (fun U : Residual => U φ) (hF g⁻¹)
  simp only [averageTest,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,h]
  simp [← Nat.cast_smul_eq_nsmul ℝ]

theorem averageTest_contracts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : SpatialTest →ₗ[ℝ] E}
    (hJ : ∀ g φ, ‖J φ‖ ≤ 1 → ‖J (pushTest g φ)‖ ≤ 1)
    {φ : SpatialTest} (hφ : ‖J φ‖ ≤ 1) : ‖J (averageTest φ)‖ ≤ 1 := by
  rw [averageTest,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,
    norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (24:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun g _ => hJ g φ hφ))) (by norm_num : 0 ≤ (24:ℝ)⁻¹)).trans_eq ?_
  norm_num

theorem averageTest_bound (hD : 0 < D) {φ : SpatialTest} (hφ : ‖stressTest D φ‖ ≤ 1)
    (z : Torus) : ‖(averageTest φ).val z‖ ≤ D * flatDist z 0 := by
  have h := (stressTest_norm_le_iff D _).mp (averageTest_contracts (stressTest_push_le D) hφ)
  have hL := gradient_lipschitz hD (test_smooth (averageTest φ)) h 0 z
  rwa [averageTest_zero,sub_zero,mul_one,flatDist_comm] at hL

@[expose] def localForceCost (W G : ℝ) := 1 + G*(W/2)

@[expose] def localStressCost (B W G H : ℝ) :=
  (B*G + 1) + (B*W/2*H + Real.sqrt 3*(G*(B/2 + W/3)))

theorem localForceCost_pos {W : ℝ} (hW : 0 ≤ W) (hG : 0 ≤ G) :
    0 < localForceCost W G := by unfold localForceCost; positivity

theorem localStressCost_pos {B W : ℝ} (hB : 0 ≤ B) (hW : 0 ≤ W) (hG : 0 ≤ G)
    (hH : 0 ≤ H) : 0 < localStressCost B W G H := by unfold localStressCost; positivity

theorem forceNorm_localize (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hA : ∀ x, |χ x| ≤ 1) (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G) (F : Residual) :
    forceNorm (localizeResidual hr hb hχ hc F) ≤
      ENNReal.ofReal (localForceCost (D*(b+r/16)) G) * forceNorm F := by
  have hb₀ := (show 0 < r/16 by positivity).trans_le h₀
  have hG₀ := (norm_nonneg _).trans (hG 0)
  refine dualSize_transfer (J := forceTest) (K := forceTest) (localizeTest hr hb hχ hc)
    (localForceCost_pos (by positivity) hG₀) (fun φ hφ => ?_) F
  rw [forceTest_norm_le_iff,localizeTest_apply]
  intro x
  simpa only [localForceCost,one_mul,mul_one] using unitTest_physical hD hr h₀ hc hA hG
    (fun z _ => (forceTest_norm_le_iff φ).mp hφ z) x

private theorem stressNorm_localize_of_equivariant (hD : 0 < D) (hr : 0 < r)
    (h₀ : r/16 ≤ b) (hb : b < 1/2) (hχ : SmoothScalar χ)
    (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hA : ∀ x, |χ x| ≤ 1) (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G)
    (hH : ∀ x, ‖D⁻¹ • spatialGradient D (gradientX χ) x‖ ≤ H)
    (he : EquivariantResidual (localizeResidual hr hb hχ hc F)) :
    stressNorm D (localizeResidual hr hb hχ hc F) ≤
      ENNReal.ofReal (localStressCost (D*b) (D*(b+r/16)) G H) * stressNorm D F := by
  have hb₀ := (show 0 < r/16 by positivity).trans_le h₀
  have hG₀ := (norm_nonneg _).trans (hG 0)
  have hH₀ := (norm_nonneg _).trans (hH 0)
  have hL : localizeResidual hr hb hχ hc F =
      F.comp ((localizeTest hr hb hχ hc).comp averageTest) := by
    ext φ
    exact (he.average_test φ).symm
  rw [hL]
  refine dualSize_transfer (J := stressTest D) (K := stressTest D) _
    (localStressCost_pos (by positivity) (by positivity) hG₀ hH₀) (fun φ hφ => ?_) F
  rw [stressTest_norm_le_iff,LinearMap.comp_apply,localizeTest_apply]
  have hN := (stressTest_norm_le_iff D _).mp (averageTest_contracts (stressTest_push_le D) hφ)
  intro x
  have hM (z : Torus) (hz : flatDist z 0 ≤ b) : ‖(averageTest φ).val z‖ ≤ D * b :=
    (averageTest_bound hD hφ z).trans (mul_le_mul_of_nonneg_left hz hD.le)
  simpa only [localStressCost,one_mul,mul_one] using spatialGradient_unitTest hD hr h₀ hb hχ hc
    (test_smooth (averageTest φ)) hA hG hH hM (fun z _ => hN z) x

theorem stressNorm_localize (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hA : ∀ x, |χ x| ≤ 1) (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G)
    (hH : ∀ x, ‖D⁻¹ • spatialGradient D (gradientX χ) x‖ ≤ H)
    (hact : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) (hF : EquivariantResidual F) :
    stressNorm D (localizeResidual hr hb hχ hc F) ≤
      ENNReal.ofReal (localStressCost (D*b) (D*(b+r/16)) G H) * stressNorm D F :=
  stressNorm_localize_of_equivariant hD hr h₀ hb hχ hc hA hG hH
    (EquivariantResidual.localize hr hb hχ hc hF hact)
end CriticalNS.Fourier

end Shard_UnitDualBounds
