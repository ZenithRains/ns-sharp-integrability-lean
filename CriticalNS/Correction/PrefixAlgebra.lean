module

public import CriticalNS.Vortex.PhysicalCommutator
public import CriticalNS.Vortex.DampedPrefix
import CriticalNS.Transport.HeatStress

/-! 第三节。线性微分算子可在光滑数据上逐项处理有限带符号和。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set MeasureTheory Chart PDE.Analysis PDE.Analysis.ODE CriticalNS.Fourier CriticalNS.Scheme
open scoped NNReal

variable {ι : Type} {I : Finset ι} {Y : ι → Slice} {f : Slice}
  {a b r t : ℝ} {u : ℝ → Vec → Vec} {κ : ℝ → Vec → ℝ}

theorem partialsSlice_sum_smul (hY : ∀ j ∈ I, SmoothSlice (Y j))
    (c : ι → ℝ) (l : List Axis) :
    partialsSlice l (∑ j ∈ I, c j • Y j) = ∑ j ∈ I, c j • partialsSlice l (Y j) := by
  rw [← Finset.sum_coe_sort, ← Finset.sum_coe_sort I (fun j => c j • partialsSlice l (Y j)),
    partialsSlice_sum (V := fun j : I => c j • Y j)
      (fun j => (hY j j.property).smul _)]
  exact Finset.sum_congr rfl fun j _ => partialsSlice_smul (hY j j.property) _ _

theorem laplacianSlice_sum_smul (hY : ∀ j ∈ I, SmoothSlice (Y j)) (c : ι → ℝ) :
    laplacianSlice (∑ j ∈ I, c j • Y j) = ∑ j ∈ I, c j • laplacianSlice (Y j) := by
  simp only [laplacianSlice, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => partialsSlice_sum_smul hY c [j, j]

private theorem sum_coord (I : Finset ι) (Y : ι → Slice) (x : Torus) (i : Axis) :
    (∑ j ∈ I, Y j) x i = ∑ j ∈ I, Y j x i := by
  rw [Finset.sum_apply]
  exact map_sum (EuclideanSpace.proj i : Vec →L[ℝ] ℝ) (fun j => Y j x) _

theorem generatorSlice_sum_smul (hY : ∀ j ∈ I, SmoothSlice (Y j)) (c : ι → ℝ)
    (u : ℝ → Vec → Vec) (κ : ℝ → Vec → ℝ) (r : ℝ) :
    generatorSlice u κ r (∑ j ∈ I, c j • Y j) =
      ∑ j ∈ I, c j • generatorSlice u κ r (Y j) := by
  ext x i
  have he (j : Axis) : partialX j (fun z => (∑ k ∈ I, c k • Y k) z i) x =
      ∑ k ∈ I, c k * partialX j (fun z => Y k z i) x := by
    rw [← partialSlice_apply]
    change partialsSlice [j] (∑ k ∈ I, c k • Y k) x i = _
    rw [partialsSlice_sum_smul hY, sum_coord]
    rfl
  rw [generatorSlice_apply]
  simp_rw [he]
  simp only [generatorSlice_apply, sum_coord, Pi.smul_apply, PiLp.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  · exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem diffusionCommutator_sum_smul (hu : SpatiallySmooth u (Icc a b))
    (hκ : SpatiallySmooth κ (Icc a b)) (hp : PeriodicOn u (Icc a b)) (hq : PeriodicOn κ (Icc a b))
    (hr : r ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j)) (c : ι → ℝ) :
    diffusionCommutator u κ r (∑ j ∈ I, c j • Y j) =
      ∑ j ∈ I, c j • diffusionCommutator u κ r (Y j) := by
  rw [diffusionCommutator, generatorSlice_sum_smul hY,
    laplacianSlice_sum_smul (Y := fun j => generatorSlice u κ r (Y j))
      (fun j hj => smooth_generatorSlice hu hκ hp hq hr (hY j hj)),
    laplacianSlice_sum_smul hY,
    generatorSlice_sum_smul (Y := fun j => laplacianSlice (Y j))
      (fun j hj => smooth_laplacianSlice (hY j hj)), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => (smul_sub _ _ _).symm

variable {L r₀ : ℝ} {v : Velocity} {s : ι → ℝ}

/-- 只要求原速度连续。低频化后，漂移与阻尼均满足轨道公式所用的正则性。 -/
theorem dyadic_coefficients (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) :
    let u := coarseDrift L (retained L r₀) (wavelength L) v
    let κ := fun q y => fixedDamping *
      totalEnvelope positiveKernel L (retained L r₀) (wavelength L) v q y
    SpatiallySmooth u (Icc a b) ∧ SpatiallySmooth κ (Icc a b) ∧
      PeriodicOn u (Icc a b) ∧ PeriodicOn κ (Icc a b) ∧
      ∃ K : NNReal, IsC1FieldOn u (fun q => fderiv ℝ (u q)) a b K := by
  let J := retained L r₀
  have hρ (i : ℕ) (hi : i ∈ J) : 0 < wavelength L i := h₀.trans_le ((mem_retained h₀).mp hi)
  have hu : SpatiallySmooth (coarseDrift L J (wavelength L) v) (Icc a b) :=
    smooth_family_sum (F := fun i => drift L (velocityBand L (wavelength L i) v))
      (fun i hi => smooth_drift L
        (smooth_multiplier_of_continuous (finite_bandSymbol (div_pos (hρ i hi) hL)) hv))
  have hp : PeriodicOn (coarseDrift L J (wavelength L) v) (Icc a b) := by
    rw [coarseDrift, bandDrift_eq]
    exact periodic_drift _ _ _
  have hm : SpatiallySmooth (totalEnvelope positiveKernel L J (wavelength L) v) (Icc a b) :=
    smooth_family_sum (F := fun i q => physicalEnvelope positiveKernel L (wavelength L i) v q ∘ wrap)
      (fun i hi => actual_kernel.band_smooth hL (hρ i hi) hv)
  have hq : PeriodicOn (totalEnvelope positiveKernel L J (wavelength L) v) (Icc a b) :=
    periodic_bandEnvelope _ _ _
  exact ⟨hu, hm.scaled fixedDamping, hp, hq.scaled fixedDamping, exists_C1_periodic hu hp⟩

theorem smooth_dyadic_solution (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) (hf : SmoothSlice f) :
    SmoothSlice (solution L (retained L r₀) (wavelength L) v a b t r f) := by
  obtain ⟨hu, hκ, hp, hq, _, hfield⟩ := dyadic_coefficients hL h₀ hv
  exact smooth_advect hfield hu hκ hp hq hr ht hf

theorem physicalCommutator_sum_smul (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (hr : r ∈ Icc a b)
    (hY : ∀ j ∈ I, SmoothSlice (Y j)) (c : ι → ℝ) :
    physicalCommutator L r₀ v r (∑ j ∈ I, c j • Y j) =
      ∑ j ∈ I, c j • physicalCommutator L r₀ v r (Y j) := by
  obtain ⟨hu, hκ, hp, hq, _⟩ := dyadic_coefficients hL h₀ hv
  rw [physicalCommutator, diffusionCommutator_sum_smul hu hκ hp hq hr hY, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- 在终值时间 t 保持固定时，积分中的算子作用于中间时刻 r 的切片。 -/
def transportedCommutator (L r₀ : ℝ) (v : Velocity) (a b t r : ℝ) (f : Slice) : Slice :=
  solution L (retained L r₀) (wavelength L) v a b t r (physicalCommutator L r₀ v r f)

theorem smooth_transportedCommutator (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) (hf : SmoothSlice f) :
    SmoothSlice (transportedCommutator L r₀ v a b t r f) :=
  smooth_dyadic_solution hL h₀ hv ht hr (physicalCommutator_bound hL h₀ le_rfl hf v r 0).1

theorem transportedCommutator_sum_smul (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hr : r ∈ Icc a b)
    (hY : ∀ j ∈ I, SmoothSlice (Y j)) (c : ι → ℝ) (l : List Axis) :
    partialsSlice l (transportedCommutator L r₀ v a b t r (∑ j ∈ I, c j • Y j)) =
      ∑ j ∈ I, c j • partialsSlice l (transportedCommutator L r₀ v a b t r (Y j)) := by
  rw [transportedCommutator, physicalCommutator_sum_smul hL h₀ hv hr hY, solution_sum]
  simp_rw [solution_smul]
  exact partialsSlice_sum_smul (Y := fun j => transportedCommutator L r₀ v a b t r (Y j))
    (fun j hj => smooth_transportedCommutator hL h₀ hv ht hr (hY j hj)) c l

theorem transportedCommutator_prefix (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hr : r ∈ Icc a b)
    {Y : ι → ℝ → Slice} (hs : ∀ j ∈ I, s j ∈ Icc a b) (hY : ∀ j ∈ I, SmoothSlice (Y j t))
    (ω : ι → ℝ → ℝ) (l : List Axis) :
    partialsSlice l (transportedCommutator L r₀ v a b t r (prefixSolution L r₀ v a b I s ω Y r t)) =
      ∑ j ∈ I.filter (fun j => s j ≤ r),
        (-ω j t) • partialsSlice l (transportedCommutator L r₀ v a b t r
          (solution L (retained L r₀) (wavelength L) v a b r (s j) (Y j t))) := by
  simp only [prefixSolution, ← Finset.sum_neg_distrib, ← neg_smul]
  refine transportedCommutator_sum_smul hL h₀ hv ht hr ?_ (fun j => -ω j t) l
  intro j hj
  have hi := (Finset.mem_filter.mp hj).1
  exact smooth_dyadic_solution hL h₀ hv hr (hs j hi) (hY j hi)

end CriticalNS.Damped
