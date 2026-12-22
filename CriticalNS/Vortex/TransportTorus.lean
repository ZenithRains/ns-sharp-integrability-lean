module

public import CriticalNS.Vortex.TransportCommutator
public import CriticalNS.Transport.DampedTorus
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! 第三节。将 U 的双时刻导数和扩散交换子放回单位环面。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Chart Flow Fourier Set PDE.Analysis PDE.Analysis.ODE
open scoped NNReal ContDiff

variable {a b r s t : ℝ} {K : ℝ≥0}
  {u : ℝ → Vec → Vec} {Du : ℝ → Vec → Vec →L[ℝ] Vec}
  {κ : ℝ → Vec → ℝ} {f : Slice}

/-- 单位环面上的 B(t)。物理周期 L 时，传入的漂移是物理速度除以 L。 -/
def generatorSlice (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (t : ℝ) (f : Slice) : Slice :=
  fun x => WithLp.toLp 2 fun i =>
    (∑ j : Axis, u t (rep x) j * partialX j (fun z => f z i) x) + κ t (rep x) * f x i

theorem generatorSlice_apply (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ)
    (t : ℝ) (f : Slice) (x : Torus) (i : Axis) :
    generatorSlice u κ t f x i =
      (∑ j : Axis, u t (rep x) j * partialX j (fun z => f z i) x) + κ t (rep x) * f x i := rfl

theorem generatorSlice_lift (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) (i : Axis) {G : Vec → ℝ} (h : ∀ x, f (wrap x) i = G x)
    (hG : Differentiable ℝ G) (x : Vec) :
    generatorSlice u κ t f (wrap x) i = generator u κ t G x := by
  rw [generatorSlice_apply, periodic_rep (hp t ht), periodic_rep (hq t ht), h, generator]
  congr 1
  calc
    _ = ∑ j : Axis, fderiv ℝ G x (u t x j • Hill.axis j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [partialX_lift (g := fun z => f z i) h hG, map_smul, smul_eq_mul]
    _ = _ := by rw [← map_sum, axes_sum]

theorem laplacianSlice_lift (i : Axis) {G : Vec → ℝ} (h : ∀ x, f (wrap x) i = G x)
    (hG : ContDiff ℝ ∞ G) (x : Vec) : laplacianSlice f (wrap x) i = laplace G x := by
  rw [laplacianSlice_apply, laplacianX, laplace, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [one_pow, one_mul, partials_cons, partials_nil] using
    (jet_wrap (g := fun z => f z i) h hG 1 [j, j] x).symm

theorem smooth_generator {G : Vec → ℝ} (hu : ContDiff ℝ ∞ (u t))
    (hκ : ContDiff ℝ ∞ (κ t)) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (generator u κ t G) :=
  ((hG.fderiv_right (by simp)).clm_apply hu).add (hκ.mul hG)

theorem smooth_laplace {G : Vec → ℝ} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (laplace G) :=
  smooth_sum fun i _ => smooth_jet hG 1 [i, i]

theorem smooth_generatorSlice (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) (hf : SmoothSlice f) :
    SmoothSlice (generatorSlice u κ t f) := by
  intro i
  have hG : ContDiff ℝ ∞ (fun z => f (wrap z) i) := smooth_wrap (hf i)
  exact contDiff_of_lift (f := fun y => generatorSlice u κ t f y i)
    (generatorSlice_lift hp hq ht i (G := fun z => f (wrap z) i) (fun _ => rfl)
      (hG.differentiable (by simp))) (smooth_generator (hu.slice ht) (hκ.slice ht) hG)

theorem advect_comp (hv : IsLipschitzFieldOn u a b K)
    (hκ : ContinuousOn (Function.uncurry κ) (Icc a b ×ˢ univ))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) (f : Slice) :
    advect u κ a b t r (advect u κ a b r s f) = advect u κ a b t s f := by
  funext x
  ext i
  obtain ⟨y, rfl⟩ : ∃ y, wrap y = x := ⟨rep x, wrap_rep x⟩
  rw [advect_wrap hv hp hq hr ht, advect_wrap hv hp hq hs ht,
    funext (advect_wrap hv hp hq hs hr f i), transport_comp hv hκ ht hr hs]

theorem hasDerivWithinAt_vec {F : ℝ → Vec} {v : Vec} {I : Set ℝ}
    (h : ∀ i, HasDerivWithinAt (fun z => F z i) (v i) I t) : HasDerivWithinAt F v I t := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.toContinuousLinearMap
  have hp : HasDerivWithinAt (fun z => (F z).ofLp) v.ofLp I t := hasDerivWithinAt_pi.mpr h
  exact L.hasFDerivAt.comp_hasDerivWithinAt t hp

theorem advect_initial (hv : IsLipschitzFieldOn u a b K)
    (hκ : ContinuousOn (Function.uncurry κ) (Icc a b ×ˢ univ))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hf : SmoothSlice f) (x : Torus) :
    HasDerivWithinAt (fun r => advect u κ a b t r f x)
      (advect u κ a b t s (generatorSlice u κ s f) x) (Icc a b) s := by
  obtain ⟨y, rfl⟩ : ∃ y, wrap y = x := ⟨rep x, wrap_rep x⟩
  apply hasDerivWithinAt_vec
  intro i
  have hG : ContDiff ℝ ∞ (fun z => f (wrap z) i) := smooth_wrap (hf i)
  have hd := transport_initial hv hκ ht hs (hG.of_le (by simp)) y
  rw [advect_wrap hv hp hq hs ht, funext (generatorSlice_lift (f := f) hp hq hs i
    (fun _ => rfl) (hG.differentiable (by simp)))]
  exact hd.congr_of_mem (fun _ hr => advect_wrap hv hp hq hr ht f i y) hs

theorem advect_final (hv : IsC1FieldOn u Du a b K) (hu : SpatiallySmooth u (Icc a b))
    (hκ : SpatiallySmooth κ (Icc a b)) (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hf : SmoothSlice f) (x : Torus) :
    HasDerivWithinAt (fun r => advect u κ a b r s f x)
      (-(generatorSlice u κ t (advect u κ a b t s f) x)) (Icc a b) t := by
  obtain ⟨y, rfl⟩ : ∃ y, wrap y = x := ⟨rep x, wrap_rep x⟩
  apply hasDerivWithinAt_vec
  intro i
  have hG : ContDiff ℝ ∞ (fun z => f (wrap z) i) := smooth_wrap (hf i)
  have hsmooth := (smooth_transport hv hu hκ hs hG).slice ht
  rw [PiLp.neg_apply, generatorSlice_lift hp hq ht i
    (advect_wrap hv.isLipschitzFieldOn hp hq hs ht f i)
    (hsmooth.differentiable (by simp))]
  exact (transport_final hv hu hκ ht hs hG y).congr_of_mem
    (fun _ hr => advect_wrap hv.isLipschitzFieldOn hp hq hs hr f i y) ht

/-- 采用稿件的次序 [Δ, B]。物理周期 L 时再整体乘 L⁻²。 -/
def diffusionCommutator (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ)
    (t : ℝ) (f : Slice) : Slice :=
  laplacianSlice (generatorSlice u κ t f) - generatorSlice u κ t (laplacianSlice f)

theorem diffusionCommutator_lift (hu : ContDiff ℝ ∞ (u t))
    (hκ : ContDiff ℝ ∞ (κ t)) (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) (i : Axis) {G : Vec → ℝ} (h : ∀ x, f (wrap x) i = G x)
    (hG : ContDiff ℝ ∞ G) (x : Vec) :
    diffusionCommutator u κ t f (wrap x) i =
      laplace (generator u κ t G) x - generator u κ t (laplace G) x := by
  rw [diffusionCommutator, Pi.sub_apply, PiLp.sub_apply,
    laplacianSlice_lift i (generatorSlice_lift hp hq ht i h (hG.differentiable (by simp)))
      (smooth_generator hu hκ hG),
    generatorSlice_lift hp hq ht i (laplacianSlice_lift i h hG)
      ((smooth_laplace hG).differentiable (by simp))]

theorem smooth_diffusionCommutator (hu : SpatiallySmooth u (Icc a b))
    (hκ : SpatiallySmooth κ (Icc a b)) (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) (hf : SmoothSlice f) : SmoothSlice (diffusionCommutator u κ t f) := by
  intro i
  have hG : ContDiff ℝ ∞ (fun z => f (wrap z) i) := smooth_wrap (hf i)
  have h := diffusionCommutator_lift (f := f) (hu.slice ht) (hκ.slice ht) hp hq ht i
    (fun _ => rfl) hG
  exact contDiff_of_lift (f := fun z => diffusionCommutator u κ t f z i) h
    ((smooth_laplace (smooth_generator (hu.slice ht) (hκ.slice ht) hG)).sub
      (smooth_generator (hu.slice ht) (hκ.slice ht) (smooth_laplace hG)))

theorem partialsSlice_lift (i : Axis) {G : Vec → ℝ} (h : ∀ x, f (wrap x) i = G x)
    (hG : ContDiff ℝ ∞ G) (l : List Axis) (x : Vec) :
    partialsSlice l f (wrap x) i = jet 1 l G x := by
  rw [partialsSlice_apply, jet_wrap (g := fun z => f z i) h hG, one_pow, one_mul]

/-- 在单位环面上对任意有序偏导给出 [Δ,U] = −∫U[Δ,B]U。
积分内同时保留两段特征演化。 -/
theorem advect_laplacian_commutator (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hf : SmoothSlice f)
    (l : List Axis) (x : Torus) (i : Axis) :
    partialsSlice l (laplacianSlice (advect u κ a b t s f)) x i -
        partialsSlice l (advect u κ a b t s (laplacianSlice f)) x i =
      -(∫ r in s..t, partialsSlice l (advect u κ a b t r
        (diffusionCommutator u κ r (advect u κ a b r s f))) x i) := by
  obtain ⟨y, rfl⟩ : ∃ y, wrap y = x := ⟨rep x, wrap_rep x⟩
  let g := fun z => f (wrap z) i
  have hg : ContDiff ℝ ∞ g := smooth_wrap (hf i)
  have hX (r : ℝ) (hr : r ∈ Icc a b) :
      ∀ z, advect u κ a b r s f (wrap z) i = transport u κ a b r s g z :=
    advect_wrap hv.isLipschitzFieldOn hp hq hs hr f i
  have hY := smooth_transport hv hu hκ hs hg
  have hA (z : Vec) : advect u κ a b t s (laplacianSlice f) (wrap z) i =
      transport u κ a b t s (laplace g) z := by
    rw [advect_wrap hv.isLipschitzFieldOn hp hq hs ht,
      funext (laplacianSlice_lift (f := f) i (fun _ => rfl) hg)]
  rw [partialsSlice_lift i (laplacianSlice_lift i (hX t ht) (hY.slice ht))
      (smooth_laplace (hY.slice ht)),
    partialsSlice_lift i hA ((smooth_transport hv hu hκ hs (smooth_laplace hg)).slice ht),
    transport_laplace_commutator hv hu hκ ht hs hg, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun r hr => ?_
  have hr' := uIcc_subset_Icc hs ht hr
  let D := generator u κ r (laplace (transport u κ a b r s g)) -
    laplace (generator u κ r (transport u κ a b r s g))
  have hY' := hY.slice hr'
  have hD : ContDiff ℝ ∞ D :=
    (smooth_generator (hu.slice hr') (hκ.slice hr') (smooth_laplace hY')).sub
      (smooth_laplace (smooth_generator (hu.slice hr') (hκ.slice hr') hY'))
  have hT := (smooth_transport hv hu hκ hr' hD).slice ht
  have hF (z : Vec) :
      advect u κ a b t r (diffusionCommutator u κ r (advect u κ a b r s f)) (wrap z) i =
        (-1 : ℝ) * transport u κ a b t r D z := by
    rw [advect_wrap hv.isLipschitzFieldOn hp hq hr' ht,
      funext (diffusionCommutator_lift (hu.slice hr') (hκ.slice hr') hp hq hr' i
        (hX r hr') hY')]
    simp only [transport, D, Pi.sub_apply, neg_one_mul, ← mul_neg, neg_sub]
  rw [partialsSlice_lift i hF (contDiff_const.mul hT), jet_const_mul hT]
  simp only [neg_one_mul, neg_neg, D]

/-- 有序空间偏导后时间差商在整个单位环面上一致收敛。 -/
def UniformSliceDerivativeOn (F G : Velocity) (I : Set ℝ) : Prop :=
  ∀ (i : Axis) (l : List Axis) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ r ∈ I, ∀ t ∈ I, |r - t| < δ → ∀ x : Torus,
      |partialsSlice l (F r) x i - partialsSlice l (F t) x i -
        (r - t) * partialsSlice l (G t) x i| ≤ ε * |r - t|

theorem uniform_partials_lift {F G : Velocity} {Y Z : ℝ → Vec → ℝ} {I : Set ℝ}
    (i : Axis) (hF : ∀ r ∈ I, ∀ x, F r (wrap x) i = Y r x)
    (hG : ∀ r ∈ I, ∀ x, G r (wrap x) i = Z r x)
    (hY : SpatiallySmooth Y I) (hZ : SpatiallySmooth Z I) (hd : UniformTimeDerivativeOn Y Z I)
    (l : List Axis) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ I, ∀ t ∈ I, |r - t| < δ → ∀ x : Torus,
      |partialsSlice l (F r) x i - partialsSlice l (F t) x i -
        (r - t) * partialsSlice l (G t) x i| ≤ ε * |r - t| := by
  obtain ⟨δ, hδ, h⟩ := hd 1 l _ (isCompact_closedBall 0 1) ε hε
  refine ⟨δ, hδ, fun r hr t ht hrt x => ?_⟩
  have hrep : rep x ∈ Metric.closedBall 0 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using cube_norm_le (rep_mem x)
  have hh := h r hr t ht hrt (rep x) hrep
  rwa [← partialsSlice_lift i (hF r hr) (hY.slice hr),
    ← partialsSlice_lift i (hF t ht) (hY.slice ht),
    ← partialsSlice_lift i (hG t ht) (hZ.slice ht), wrap_rep] at hh

theorem advect_initial_uniform (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) {F G : Velocity}
    (hF : ∀ i, SpatiallySmooth (fun r y => F r (wrap y) i) (Icc a b))
    (hG : ∀ i, SpatiallySmooth (fun r y => G r (wrap y) i) (Icc a b))
    (heq : ∀ x, ∀ i, ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => F z x i) (G r x i) (Icc a b) r) :
    UniformSliceDerivativeOn (fun s => advect u κ a b t s (F s))
      (fun s => advect u κ a b t s (generatorSlice u κ s (F s) + G s)) (Icc a b) := by
  intro i
  let Y := fun r y => F r (wrap y) i
  let Z := fun r y => G r (wrap y) i
  have hB : SpatiallySmooth (fun r => generator u κ r (Y r) + Z r) (Icc a b) :=
    fun n => (hu.generator hκ (hF i) n).add (hG i n)
  have he (r : ℝ) (hr : r ∈ Icc a b) (y : Vec) :
      advect u κ a b t r (generatorSlice u κ r (F r) + G r) (wrap y) i =
        transport u κ a b t r (generator u κ r (Y r) + Z r) y := by
    rw [advect_wrap hv.isLipschitzFieldOn hp hq hr ht]
    congr 2
    funext z
    rw [Pi.add_apply, PiLp.add_apply, generatorSlice_lift hp hq hr i
      (G := Y r) (fun _ => rfl) (((hF i).slice hr).differentiable (by simp))]
    rfl
  exact uniform_partials_lift i (fun r hr => advect_wrap hv.isLipschitzFieldOn hp hq hr ht (F r) i)
    he (smooth_transport_initial hv hu hκ ht (hF i)) (smooth_transport_initial hv hu hκ ht hB)
    (transport_initial_uniform hv hu hκ ht (hF i) (hG i) (fun z => heq (wrap z) i))

theorem advect_final_uniform (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (hs : s ∈ Icc a b) (hf : SmoothSlice f) :
    UniformSliceDerivativeOn (fun t => advect u κ a b t s f)
      (fun t => -(generatorSlice u κ t (advect u κ a b t s f))) (Icc a b) := by
  intro i
  have hg : ContDiff ℝ ∞ (fun y => f (wrap y) i) := smooth_wrap (hf i)
  have hY := smooth_transport hv hu hκ hs hg
  have he (r : ℝ) (hr : r ∈ Icc a b) :=
    advect_wrap hv.isLipschitzFieldOn hp hq hs hr f i
  refine uniform_partials_lift i he ?_ hY ?_ (transport_final_uniform hv hu hκ hs hg)
  · intro r hr y
    rw [Pi.neg_apply, PiLp.neg_apply, generatorSlice_lift hp hq hr i (he r hr)
      ((hY.slice hr).differentiable (by simp))]
    rfl
  · intro n
    refine ((hu.generator hκ hY).scaled (-1) n).congr fun _ _ => ?_
    funext y
    simp

end CriticalNS.Damped
