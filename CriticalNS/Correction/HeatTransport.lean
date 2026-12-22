module

public import CriticalNS.Vortex.DampedResidual
public import CriticalNS.Correction.PrefixContinuous
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! 第三节。在变动的热输入上求输运终点导数。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set MeasureTheory Chart PDE.Analysis PDE.Analysis.ODE CriticalNS.Fourier CriticalNS.Scheme
open scoped NNReal ContDiff

variable {a b s t L r₀ d ν R : ℝ} {u : ℝ → Vec → Vec} {κ : ℝ → Vec → ℝ}
  {Du : ℝ → Vec → Vec →L[ℝ] Vec} {K : ℝ≥0} {v Y : Velocity}

theorem smooth_transport_final_varying (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hs : s ∈ Icc a b) {F : ℝ → Vec → ℝ} (hF : SpatiallySmooth F (Icc a b)) :
    SpatiallySmooth (fun r => transport u κ a b r s (F r)) (Icc a b) :=
  fun n => (((smooth_attenuation hv hu hκ hs).mul hF) n).comp (smooth_flow_initial hv (hu n) hs)

/-- 沿正向轨道，空间位置固定回初值点，热输入仅需在该点有时间导数。 -/
theorem transport_final_varying (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b)
    {F : ℝ → Vec → ℝ} {G : Vec → ℝ} (hF : SpatiallySmooth F (Icc a b))
    (hd : ∀ x, HasDerivWithinAt (fun r => F r x) (G x) (Icc a b) t) (x : Vec) :
    HasDerivWithinAt (fun r => transport u κ a b r s (F r) x)
      (transport u κ a b t s G x - generator u κ t (transport u κ a b t s (F t)) x)
      (Icc a b) t := by
  have h := hv.isLipschitzFieldOn
  have hh := fixed_deriv_of_material h hs ht
    (G := fun y => transport u κ a b t s G y - κ t y * transport u κ a b t s (F t) y)
    (smooth_transport_final_varying hv hu hκ hs hF 1) (fun y => by
      have hc : ContinuousOn (fun r => κ r (flowOn u a b r s y)) (Icc a b) :=
        (hκ 0).continuousOn.comp (continuousOn_id.prodMk (h.continuousOn_flowOn_time hs y))
          fun _ hr => ⟨hr, mem_univ _⟩
      have he := (((primitive_deriv hc hs ht).neg).exp).mul (hd y)
      refine (he.congr_of_mem (fun r hr => transport_flow h κ hr hs (F r) y) ht).congr_deriv ?_
      rw [transport_flow h κ ht hs, transport_flow h κ ht hs, attenuation, Pi.neg_apply]
      ring) x
  exact hh.congr_deriv (by unfold generator; ring)

theorem HeatImpulse.spatial (h : HeatImpulse L d ν s R Y) (hd : 0 < d) (hL : 0 < L)
    (i : Axis) (I : Set ℝ) : SpatiallySmooth (fun r y => Y r (wrap y) i) I := by
  obtain ⟨μ, _, f, _, _, _, hf, _, _, _, _, rfl⟩ := h
  let F (r : ℝ) := physicalPotential L d ν μ f (r-s)
  have hm := finite_bandSymbol (div_pos hd hL)
  let c (r : ℝ) (k : Axis → ℤ) := sliceCoeff (F r) k i
  have hc (k : Axis → ℤ) (r : ℝ) :
      c r k = Real.exp (-(frequencySquare k * (ν * (r-s) / L^2))) •
        sliceCoeff (physicalPotential L d ν μ f 0) k i := by
    rw [show c r k = sliceCoeff (physicalPotential L d ν μ f (r-s)) k i from rfl,
      physicalPotential_coeff hd hL ν (r-s) hf]
    rfl
  have hs : SpatiallySmooth (fun r => realSynthesis (c r) ∘ wrap) I := by
    refine smooth_finite_synthesis hm.1.toFinset ?_ ?_
    · intro r _ k hk
      have hz : bandSymbol (d/L) k = 0 := by simpa [Function.mem_support] using hk
      rw [hc, physicalPotential, heatBandSymbol_initial, sliceCoeff_smul,
        sliceCoeff_vectorPotential (hm.smooth_vectorDensity hf), hm.coeff_vectorDensity hf, hz]
      simp
    · intro k _
      simp_rw [hc]
      fun_prop
  intro n
  refine (hs n).congr fun r _ => ?_
  exact congrArg (· ∘ wrap) (realSynthesis_mFourierCoeff
    (smooth_physicalPotential hd hL ν (r-s) hf i))

/-- 热时间微分后的切片仍是联合连续的空间光滑族。 -/
theorem HeatImpulse.spatial_laplacian (h : HeatImpulse L d ν s R Y)
    (hd : 0 < d) (hL : 0 < L) (i : Axis) :
    SpatiallySmooth (fun r y => ((ν / L^2) • laplacianSlice (Y r)) (wrap y) i) (Icc a b) := by
  have hF := h.spatial hd hL i (Icc a b)
  intro n
  refine (hF.laplace.scaled (ν / L^2) n).congr fun r hr => ?_
  funext x
  rw [Pi.smul_apply, PiLp.smul_apply, laplacianSlice_lift i (fun _ => rfl) (hF.slice hr)]
  rfl

/-- 对随终点变化的输入，时间导数为 U G − B U F。任意空间偏导后仍有
相同的导数公式及其关于中间时刻的连续性。 -/
theorem advect_final_varying_jet (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (hs : s ∈ Icc a b) {F G : Velocity}
    (hF : ∀ i, SpatiallySmooth (fun r y => F r (wrap y) i) (Icc a b))
    (hG : ∀ i, SpatiallySmooth (fun r y => G r (wrap y) i) (Icc a b))
    (heq : ∀ x, ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => F z x) (G r x) (Icc a b) r)
    (l : List Axis) (x : Torus) :
    let X := fun r => advect u κ a b r s (F r)
    let H := fun r => advect u κ a b r s (G r) - generatorSlice u κ r (X r)
    ContinuousOn (fun r => partialsSlice l (H r) x) (Icc a b) ∧
      ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => partialsSlice l (X z) x)
        (partialsSlice l (H r) x) (Icc a b) r := by
  obtain ⟨y, rfl⟩ : ∃ y, wrap y = x := ⟨rep x, wrap_rep x⟩
  let X := fun r => advect u κ a b r s (F r)
  let H := fun r => advect u κ a b r s (G r) - generatorSlice u κ r (X r)
  have hcoord (i : Axis) :
      ContinuousOn (fun r => partialsSlice l (H r) (wrap y) i) (Icc a b) ∧
        ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => partialsSlice l (X z) (wrap y) i)
          (partialsSlice l (H r) (wrap y) i) (Icc a b) r := by
    let f := fun r z => F r (wrap z) i
    let g := fun r z => G r (wrap z) i
    let Z := fun r => transport u κ a b r s (f r)
    let D := fun r => transport u κ a b r s (g r) - generator u κ r (Z r)
    have hZ : SpatiallySmooth Z (Icc a b) := smooth_transport_final_varying hv hu hκ hs (hF i)
    have hD : SpatiallySmooth D (Icc a b) :=
      (smooth_transport_final_varying hv hu hκ hs (hG i)).sub_scalar (hu.generator hκ hZ)
    have hX (r : ℝ) (hr : r ∈ Icc a b) : ∀ z, X r (wrap z) i = Z r z :=
      advect_wrap hv.isLipschitzFieldOn hp hq hs hr (F r) i
    have hH (r : ℝ) (hr : r ∈ Icc a b) : ∀ z, H r (wrap z) i = D r z := by
      intro z
      unfold H
      rw [Pi.sub_apply, PiLp.sub_apply, advect_wrap hv.isLipschitzFieldOn hp hq hs hr,
        generatorSlice_lift hp hq hr i (hX r hr) ((hZ.slice hr).differentiable (by simp))]
      rfl
    have hd (z : Vec) (r : ℝ) (hr : r ∈ Icc a b) :
        HasDerivWithinAt (fun q => Z q z) (D r z) (Icc a b) r := by
      refine transport_final_varying hv hu hκ hr hs (hF i) (G := g r) (fun w => ?_) z
      exact (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt r
        (heq (wrap w) r hr)
    have hD' (r : ℝ) (hr : r ∈ Icc a b) :
        partialsSlice l (H r) (wrap y) i = jet 1 l (D r) y :=
      partialsSlice_lift i (hH r hr) (hD.slice hr) l y
    refine ⟨(continuousOn_slice (hD.jet 1 l 0) y).congr hD', fun r hr => ?_⟩
    rw [hD' r hr]
    exact (time_deriv_jet hZ hD hd 1 l y hr).congr_of_mem
      (fun q hq' => partialsSlice_lift i (hX q hq') (hZ.slice hq') l y) hr
  exact ⟨continuousOn_of_coords (fun i => (hcoord i).1),
    fun r hr => hasDerivWithinAt_vec (fun i => (hcoord i).2 r hr)⟩

/-- 漂移已按单位周期坐标除以 L，阻尼沿用固定系数。 -/
def physicalGenerator (L r₀ : ℝ) (v : Velocity) (t : ℝ) (f : Slice) : Slice :=
  generatorSlice (coarseDrift L (retained L r₀) (wavelength L) v)
    (fun r y => fixedDamping * totalEnvelope positiveKernel L (retained L r₀)
      (wavelength L) v r y) t f

def transportDiffusion (ν L r₀ : ℝ) (v : Velocity) (t : ℝ) (f : Slice) : Slice :=
  physicalGenerator L r₀ v t f - (ν / L^2) • laplacianSlice f

/-- 解的终点导数在任意给定热切片上的表达。 -/
def solutionSlope (ν L r₀ : ℝ) (v : Velocity) (a b t s : ℝ) (f : Slice) : Slice :=
  solution L (retained L r₀) (wavelength L) v a b t s ((ν / L^2) • laplacianSlice f) -
    physicalGenerator L r₀ v t (solution L (retained L r₀) (wavelength L) v a b t s f)

theorem solutionSlope_eq (ν L r₀ : ℝ) (v : Velocity) (a b t s : ℝ) (f : Slice) :
    solutionSlope ν L r₀ v a b t s f =
      -(ν • solutionCommutator L r₀ v a b t s f) - transportDiffusion ν L r₀ v t
        (solution L (retained L r₀) (wavelength L) v a b t s f) := by
  rw [solutionSlope, solution_smul, solutionCommutator, transportDiffusion, smul_smul,
    ← div_eq_mul_inv, smul_sub]
  abel

theorem smooth_physicalGenerator {f : Slice} (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hf : SmoothSlice f) : SmoothSlice (physicalGenerator L r₀ v t f) := by
  obtain ⟨hu, hκ, hp, hq, _⟩ := dyadic_coefficients hL h₀ hv
  exact smooth_generatorSlice hu hκ hp hq ht hf

theorem smooth_solutionSlope {f : Slice} (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hf : SmoothSlice f) (ν : ℝ) :
    SmoothSlice (solutionSlope ν L r₀ v a b t s f) :=
  (smooth_dyadic_solution hL h₀ hv ht hs ((smooth_laplacianSlice hf).smul _)).sub
    (smooth_physicalGenerator hL h₀ hv ht (smooth_dyadic_solution hL h₀ hv ht hs hf))

theorem HeatImpulse.solution_deriv (h : HeatImpulse L d ν s R Y)
    (hd : 0 < d) (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (hs : s ∈ Icc a b)
    (l : List Axis) (x : Torus) :
    ContinuousOn (fun r => partialsSlice l (solutionSlope ν L r₀ v a b r s (Y r)) x) (Icc a b) ∧
    ∀ r ∈ Icc a b, HasDerivWithinAt (fun z => partialsSlice l
      (solution L (retained L r₀) (wavelength L) v a b z s (Y z)) x)
      (partialsSlice l (solutionSlope ν L r₀ v a b r s (Y r)) x) (Icc a b) r := by
  obtain ⟨hu, hκ, hp, hq, _, hfield⟩ := dyadic_coefficients hL h₀ hv
  exact advect_final_varying_jet hfield hu hκ hp hq hs (F := Y)
    (G := fun r => (ν / L^2) • laplacianSlice (Y r))
    (fun i => h.spatial hd hL i _) (h.spatial_laplacian hd hL)
    (fun y r _ => (h.hasDerivAt hd hL r y).hasDerivWithinAt) l x

end CriticalNS.Damped
