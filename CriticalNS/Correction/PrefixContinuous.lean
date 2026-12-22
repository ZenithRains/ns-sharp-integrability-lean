module

public import CriticalNS.Correction.PrefixAlgebra
import CriticalNS.Transport.HeatProjection

/-! 第三节。固定终点及初值时刻，在中间时刻和空间位置上联合连续。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set MeasureTheory Chart PDE.Analysis PDE.Analysis.ODE CriticalNS.Fourier CriticalNS.Scheme
open scoped NNReal ContDiff

variable {a b s t L r₀ : ℝ} {u : ℝ → Vec → Vec} {κ : ℝ → Vec → ℝ}
  {Du : ℝ → Vec → Vec →L[ℝ] Vec} {K : ℝ≥0} {f : Slice} {v : Velocity}

/-- 先把时间截到闭区间，再用全局商映射。无需选连续的空间代表。 -/
theorem continuousOn_of_wrap {E : Type*} [TopologicalSpace E] {F : ℝ → Torus → E}
    (hab : a ≤ b)
    (hF : ContinuousOn (fun p : ℝ × Vec => F p.1 (wrap p.2)) (Icc a b ×ˢ univ)) :
    ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ) := by
  let c (r : ℝ) := max a (min r b)
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hm (r : ℝ) : c r ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hh : Continuous (fun p : ℝ × Torus => F (c p.1) p.2) := by
    apply time_project_quotient.continuous_iff.mpr
    have hp : Continuous (fun p : ℝ × (Axis → ℝ) => (c p.1, WithLp.toLp 2 p.2)) :=
      (hc.comp continuous_fst).prodMk
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.continuous.comp continuous_snd)
    exact hF.comp_continuous hp fun p => ⟨hm p.1, mem_univ _⟩
  refine hh.continuousOn.congr fun p hp => ?_
  simp only [Function.uncurry, c, min_eq_left hp.1.2, max_eq_right hp.1.1]

theorem continuousOn_of_coords {E : Type*} [TopologicalSpace E] {S : Set E} {F : E → Vec}
    (h : ∀ i : Axis, ContinuousOn (fun p => F p i) S) : ContinuousOn F S :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.continuous.comp_continuousOn
    (continuousOn_pi.mpr h)

theorem SpatiallySmooth.sub_scalar {F G : ℝ → Vec → ℝ} {S : Set ℝ}
    (hF : SpatiallySmooth F S) (hG : SpatiallySmooth G S) :
    SpatiallySmooth (fun q => F q - G q) S := by
  intro n
  refine ((hF n).add (hG.scaled (-1) n)).congr fun _ _ => ?_
  funext x
  simp [sub_eq_add_neg]

theorem continuousOn_commutator_integrand (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hf : SmoothSlice f) (l : List Axis) :
    ContinuousOn (Function.uncurry fun r => partialsSlice l
      (advect u κ a b t r (diffusionCommutator u κ r (advect u κ a b r s f))))
      (Icc a b ×ˢ univ) := by
  refine continuousOn_of_wrap (ht.1.trans ht.2) (continuousOn_of_coords ?_)
  intro i
  let g := fun z => f (wrap z) i
  have hg : ContDiff ℝ ∞ g := smooth_wrap (hf i)
  let Y := fun r => transport u κ a b r s g
  let D := fun r => laplace (generator u κ r (Y r)) - generator u κ r (laplace (Y r))
  let G := fun r => transport u κ a b t r (D r)
  have hY : SpatiallySmooth Y (Icc a b) := smooth_transport hv hu hκ hs hg
  have hD : SpatiallySmooth D (Icc a b) :=
    (hu.generator hκ hY).laplace.sub_scalar (hu.generator hκ hY.laplace)
  have hG : SpatiallySmooth G (Icc a b) := smooth_transport_initial hv hu hκ ht hD
  refine (hG.jet 1 l 0).continuousOn.congr fun p hp' => ?_
  have hr := hp'.1
  have he (z : Vec) :
      advect u κ a b t p.1 (diffusionCommutator u κ p.1 (advect u κ a b p.1 s f)) (wrap z) i =
      G p.1 z := by
    have hX : ∀ y, advect u κ a b p.1 s f (wrap y) i = Y p.1 y :=
      advect_wrap hv.isLipschitzFieldOn hp hq hs hr f i
    rw [advect_wrap hv.isLipschitzFieldOn hp hq hr ht,
      funext (diffusionCommutator_lift (hu.slice hr) (hκ.slice hr) hp hq hr i hX (hY.slice hr))]
    rfl
  exact partialsSlice_lift i he (hG.slice hr) l p.2

/-- 单个源项的中间时间核。此处不含截断和权重。 -/
def commutatorKernel (L r₀ : ℝ) (v : Velocity) (a b t s : ℝ) (f : Slice) (r : ℝ) : Slice :=
  transportedCommutator L r₀ v a b t r (solution L (retained L r₀) (wavelength L) v a b r s f)

theorem continuousOn_commutatorKernel (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hf : SmoothSlice f) (l : List Axis) :
    ContinuousOn (Function.uncurry fun r => partialsSlice l
      (commutatorKernel L r₀ v a b t s f r)) (Icc a b ×ˢ univ) := by
  obtain ⟨hu, hκ, hp, hq, _, hfield⟩ := dyadic_coefficients hL h₀ hv
  have hc := continuousOn_commutator_integrand hfield hu hκ hp hq ht hs hf l
  refine ((continuousOn_const (c := (L ^ 2)⁻¹)).smul hc).congr ?_
  intro p h
  have hD := smooth_diffusionCommutator hu hκ hp hq h.1
    (smooth_advect hfield hu hκ hp hq hs h.1 hf)
  simp only [Function.uncurry, commutatorKernel, transportedCommutator, physicalCommutator,
    solution_smul]
  erw [partialsSlice_smul (smooth_advect hfield hu hκ hp hq h.1 ht hD)]
  rfl

theorem continuousOn_time_slice {F : ℝ → Slice} {S T : Set ℝ}
    (hF : ContinuousOn (Function.uncurry F) (S ×ˢ univ)) (h : T ⊆ S) (x : Torus) :
    ContinuousOn (fun q => F q x) T :=
  hF.comp (f := fun q : ℝ => (q, x)) (continuousOn_id.prodMk continuousOn_const)
    fun _ hq => ⟨h hq, mem_univ x⟩

/-- 向量值积分公式，含任意有序偏导与两个端点。 -/
theorem advect_commutator_vector (hv : IsC1FieldOn u Du a b K)
    (hu : SpatiallySmooth u (Icc a b)) (hκ : SpatiallySmooth κ (Icc a b))
    (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hst : s ≤ t) (hf : SmoothSlice f)
    (l : List Axis) (x : Torus) :
    partialsSlice l (laplacianSlice (advect u κ a b t s f) -
        advect u κ a b t s (laplacianSlice f)) x =
      -(∫ r in Icc s t, partialsSlice l (advect u κ a b t r
        (diffusionCommutator u κ r (advect u κ a b r s f))) x) := by
  let H := fun r => partialsSlice l (advect u κ a b t r
      (diffusionCommutator u κ r (advect u κ a b r s f))) x
  have hc : ContinuousOn H (Icc s t) :=
    continuousOn_time_slice (continuousOn_commutator_integrand hv hu hκ hp hq ht hs hf l)
      (Icc_subset_Icc hs.1 ht.2) x
  have hi : IntegrableOn H (Icc s t) := hc.integrableOn_Icc
  rw [partialsSlice_sub (smooth_laplacianSlice (smooth_advect hv hu hκ hp hq hs ht hf))
    (smooth_advect hv hu hκ hp hq hs ht (smooth_laplacianSlice hf))]
  ext i
  have he := advect_laplacian_commutator hv hu hκ hp hq ht hs hf l x i
  rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc] at he
  rw [Pi.sub_apply, PiLp.sub_apply, PiLp.neg_apply, he]
  exact congrArg Neg.neg ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integral_comp_comm hi)

/-- 物理扩散与输运的交换项，次序为 [Δ,U]。 -/
def solutionCommutator (L r₀ : ℝ) (v : Velocity) (a b t s : ℝ) (f : Slice) : Slice :=
  (L ^ 2)⁻¹ • (laplacianSlice (solution L (retained L r₀) (wavelength L) v a b t s f) -
    solution L (retained L r₀) (wavelength L) v a b t s (laplacianSlice f))

theorem smooth_solutionCommutator (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hf : SmoothSlice f) :
    SmoothSlice (solutionCommutator L r₀ v a b t s f) :=
  ((smooth_laplacianSlice (smooth_dyadic_solution hL h₀ hv ht hs hf)).sub
    (smooth_dyadic_solution hL h₀ hv ht hs (smooth_laplacianSlice hf))).smul _

theorem solutionCommutator_integral (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hst : s ≤ t) (hf : SmoothSlice f)
    (l : List Axis) (x : Torus) :
    partialsSlice l (solutionCommutator L r₀ v a b t s f) x =
      -(∫ r in Icc s t, partialsSlice l (commutatorKernel L r₀ v a b t s f r) x) := by
  obtain ⟨hu, hκ, hp, hq, _, hfield⟩ := dyadic_coefficients hL h₀ hv
  rw [solutionCommutator, partialsSlice_smul
    ((smooth_laplacianSlice (smooth_dyadic_solution hL h₀ hv ht hs hf)).sub
      (smooth_dyadic_solution hL h₀ hv ht hs (smooth_laplacianSlice hf))), Pi.smul_apply]
  erw [advect_commutator_vector hfield hu hκ hp hq ht hs hst hf, smul_neg, ← integral_smul]
  refine congrArg Neg.neg (setIntegral_congr_fun measurableSet_Icc fun r hr => ?_)
  have hr' : r ∈ Icc a b := ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  have hD := smooth_diffusionCommutator hu hκ hp hq hr'
    (smooth_advect hfield hu hκ hp hq hs hr' hf)
  rw [commutatorKernel, transportedCommutator, physicalCommutator, solution_smul]
  erw [partialsSlice_smul (smooth_advect hfield hu hκ hp hq hr' ht hD)]
  rfl

end CriticalNS.Damped
