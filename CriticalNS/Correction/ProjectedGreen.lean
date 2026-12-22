module

public import CriticalNS.Correction.DampedWeights
public import CriticalNS.Correction.HarmonicAnnuli
public import CriticalNS.Vortex.BandStress
public import CriticalNS.Vortex.BogovskiiOperator
public import CriticalNS.Vortex.DampedHeat
public import CriticalNS.Vortex.DirectionEnvelope
public import CriticalNS.Vortex.GreenTails
public import CriticalNS.Vortex.OrbitGeometry
public import CriticalNS.Vortex.PrimaryWindows
public import CriticalNS.Vortex.TransportCommutator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CriticalNS.Transport.AnnularHeat

/-!
# Green Hessians, Exterior Green Fields, and Projected Periodic Pulse Energies

Monograph chapter `CriticalNS.Correction.ProjectedGreen` consolidating 10 topological layer sections.
-/

public section
noncomputable section

section Shard_PeriodicEnergy

/-! The absolute kinetic energy error on the unit torus equals the sum of diagonal integrals of the periodic error tensor. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Fourier Pulse Scale
open scoped Real

variable {a : ℝ} {K : Kernel} {ξ : Vec}

private theorem integral_periodTensor_trace (ha : 0 < a) (K : Kernel) (hξ : ‖ξ‖ = 1) :
    (∑ i, ∫ x, periodTensor a K ξ i i x ∂dx) = a^3 * CV := by
  have ht (i : Axis) : (∫ x, periodTensor a K ξ i i x ∂dx) =
      a^3 * (2*π*ξ i^2 + 2*π/7) := by
    rw [integral_periodTensor ha K hξ, axis_apply, ite_eq_left rfl]
    ring
  simp_rw [ht]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq, hξ]
  refine congrArg (fun z : ℝ => a^3 * z) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, CV]
  norm_num
  ring

private theorem integral_squareTensor_trace {u : Slice} (hu : SmoothSlice u) :
    (∑ i, ∫ x, squareTensor u i i x ∂dx) = ∫ x, ‖u x‖^2 ∂dx := by
  have hi (i : Axis) : Integrable (squareTensor u i i) dx :=
    (smooth_squareTensor hu i i).continuous.integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [squareTensor, sq])

private theorem periodEnergy_error_eq (ha : 0 < a) (hK : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖periodVelocity a K ξ x‖^2 ∂dx) - a^3 * CV =
      ∑ i, ∫ x, periodError a K ξ i i x ∂dx := by
  have hu := smooth_periodVelocity ha hK ξ
  rw [← integral_squareTensor_trace hu, ← integral_periodTensor_trace ha K hξ,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs := (smooth_squareTensor hu i i).continuous.integrable_of_hasCompactSupport
    (μ := dx) (isClosed_tsupport _).isCompact
  have hm := (smooth_periodTensor ha hK hξ i i).continuous.integrable_of_hasCompactSupport
    (μ := dx) (isClosed_tsupport _).isCompact
  exact (integral_sub hs hm).symm

private theorem periodEnergy_error_le (ha : 0 < a) (hK : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) :
    |(∫ x, ‖periodVelocity a K ξ x‖^2 ∂dx) - a^3 * CV| ≤
      ∑ i, ∫ x, |periodError a K ξ i i x| ∂dx := by
  rw [periodEnergy_error_eq ha hK hξ]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => abs_integral_le_integral_abs)

/-! Absolute energy difference of a single impulse with center translation and real amplitude, after restoring physical velocity units. -/
theorem translated_energy_eq {u : Slice} (c : Torus) (A : ℝ) :
    (∫ x, ‖A • u (x-c)‖^2 ∂dx) = A^2 * ∫ x, ‖u x‖^2 ∂dx := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sub_eq_add_neg]
  rw [integral_const_mul, integral_add_right_eq_self (fun x => ‖u x‖^2)]

private theorem physical_energy_error {l b r : ℝ} (hl : 0 < l) (hb : 0 < b) (hr : 0 < r)
    (hK : (l*r)*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) (c : Torus) (A : ℝ) :
    |(∫ x, ‖(U b l * A) • periodVelocity (l*r) K ξ (x-c)‖^2 ∂dx) -
      b*l*(CV*r^3*A^2)| ≤
      (U b l * A)^2 * ∑ i, ∫ x, |periodError (l*r) K ξ i i x| ∂dx := by
  have he : b*l*(CV*r^3*A^2) = (U b l*A)^2*((l*r)^3*CV) := by
    rw [← U_energy hb hl]
    ring
  rw [translated_energy_eq, he, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (periodEnergy_error_le (mul_pos hl hr) hK hξ) (sq_nonneg _)


end CriticalNS.Hill

end Shard_PeriodicEnergy

section Shard_PrefixAlgebra

/-! §3. Linear differential operators distribute termwise over finite signed sums on smooth data. -/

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

private theorem diffusionCommutator_sum_smul (hu : SpatiallySmooth u (Icc a b))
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

/-! Only continuity of the original velocity is required; after low-pass filtering, both drift and damping satisfy the regularity needed for the orbit formula. -/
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

private theorem physicalCommutator_sum_smul (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) (hr : r ∈ Icc a b)
    (hY : ∀ j ∈ I, SmoothSlice (Y j)) (c : ι → ℝ) :
    physicalCommutator L r₀ v r (∑ j ∈ I, c j • Y j) =
      ∑ j ∈ I, c j • physicalCommutator L r₀ v r (Y j) := by
  obtain ⟨hu, hκ, hp, hq, _⟩ := dyadic_coefficients hL h₀ hv
  rw [physicalCommutator, diffusionCommutator_sum_smul hu hκ hp hq hr hY, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- With terminal time t held fixed, the operator inside the integral acts on the slice at the intermediate time r. -/
@[expose] def transportedCommutator (L r₀ : ℝ) (v : Velocity) (a b t r : ℝ) (f : Slice) : Slice :=
  solution L (retained L r₀) (wavelength L) v a b t r (physicalCommutator L r₀ v r f)

private theorem smooth_transportedCommutator (hL : 0 < L) (h₀ : 0 < r₀)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) (hf : SmoothSlice f) :
    SmoothSlice (transportedCommutator L r₀ v a b t r f) :=
  smooth_dyadic_solution hL h₀ hv ht hr (physicalCommutator_bound hL h₀ le_rfl hf v r 0).1

private theorem transportedCommutator_sum_smul (hL : 0 < L) (h₀ : 0 < r₀)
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

end Shard_PrefixAlgebra

section Shard_DampedChosen

/-!
# From Selected Signed Dyadic Blocks to Two-Time Prefixes

The only estimate required from selection is the full-block norm at the final cell time; the additional heat-age variable w is arbitrary nonnegative.
First propagate full blocks, then concatenate intervals, and finally apply Abel summation; all three steps preserve internal cancellations.
-/

namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.DyadicIntervals Set
open scoped ENNReal

variable {L d r₀ a b σ t C rate : ℝ} {k n : ℕ} {v : Velocity}
  {I : Finset ℤ} {s : ℤ → ℝ} {Y : ℤ → ℝ → Slice} {o p q : ℤ}

/-! Here s j determines when each atom enters transport, and the heat terminal time t is independent of the transport terminal time σ. -/
@[expose] def transportedAtom (L r₀ : ℝ) (v : Velocity) (a b : ℝ)
    (s : ℤ → ℝ) (Y : ℤ → ℝ → Slice) (σ t : ℝ) (j : ℤ) : Slice :=
  solution L (retained L r₀) (wavelength L) v a b σ (s j) (Y j t)

@[expose] def lastTime (o : ℤ) (z : Index) (s : ℤ → ℝ) : ℝ :=
  s (start o z.1 (z.2+1) - 1)

/-- Single-time interface required for column selection, examining only blocks wholly contained in the true index set. -/
@[expose] def SelectedBlocks (o : ℤ) (n : ℕ) (I : Finset ℤ) (L d r₀ : ℝ) (k : ℕ)
    (v : Velocity) (a b : ℝ) (s : ℤ → ℝ) (Y : ℤ → ℝ → Slice) (C rate : ℝ) : Prop :=
  ∀ z ∈ indices n, block o z ⊆ I → ∀ w : ℝ, 0 ≤ w →
    sliceNorm L d k ∞
      (∑ j ∈ block o z, transportedAtom L r₀ v a b s Y (lastTime o z s)
        (lastTime o z s + w) j) ≤ ENNReal.ofReal (C * Real.exp (-(rate*w)))

theorem SelectedBlocks.restrict (h : SelectedBlocks o n I L d r₀ k v a b s Y C rate)
    {J : Finset ℤ} (hJ : J ⊆ I) : SelectedBlocks o n J L d r₀ k v a b s Y C rate :=
  fun z hz hs => h z hz (hs.trans hJ)

private theorem TransportOn.chosen_block (hv : TransportOn v a b)
    (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (hσ : σ ∈ Icc a b) (ht : σ ≤ t) (hC : 0 ≤ C) (hrate : 0 ≤ rate)
    (hsel : SelectedBlocks o n I L d r₀ k v a b s Y C rate)
    {z : Index} (hz : z ∈ indices n) (hsub : block o z ⊆ I)
    (hs : ∀ j ∈ block o z, s j ∈ Icc a b)
    (hprev : lastTime o z s ≤ σ) (hY : ∀ j ∈ block o z, SmoothSlice (Y j t)) :
    sliceNorm L d k ∞ (∑ j ∈ block o z, transportedAtom L r₀ v a b s Y σ t j) ≤
      ENNReal.ofReal ((normCost k).toReal * C * Real.exp (-(rate * (t-σ)))) := by
  let u := lastTime o z s
  let F := ∑ j ∈ block o z, transportedAtom L r₀ v a b s Y u t j
  obtain ⟨j,hj⟩ := block_nonempty o z
  have hu : u ∈ Icc a b := hs _ (block_last o z j hj).1
  have hr₀ := hd.trans_le hr
  have hρ (i : ℕ) (hi : i ∈ retained L r₀) : 0 < wavelength L i :=
    hr₀.trans_le ((mem_retained hr₀).mp hi)
  have hf : SmoothSlice F := smoothSlice_sum _ fun j hj =>
    smooth_dyadic_solution hL hr₀ hv.continuous hu (hs j hj) (hY j hj)
  have he : (∑ j ∈ block o z, transportedAtom L r₀ v a b s Y σ t j) =
      solution L (retained L r₀) (wavelength L) v a b σ u F := by
    simpa only [one_smul, F, transportedAtom] using block_transfer hL hρ hv.continuous hσ hu _
      hs (fun _ _ => 1) Y t
  have hbound := hsel z hz hsub (t - lastTime o z s) (sub_nonneg.mpr (hprev.trans ht))
  rw [add_sub_cancel] at hbound
  rw [he]
  have hn : 0 ≤ (normCost k).toReal := ENNReal.toReal_nonneg
  refine (sliceNorm_solution hL hd hr hv.continuous hv.smooth hv.div hu hσ hprev hk
    le_top hf).2.trans ((mul_le_mul_right hbound _).trans ?_)
  rw [mul_assoc, ENNReal.ofReal_mul hn, ENNReal.ofReal_toReal (normCost_finite k)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (exp_tail_mono hrate t hprev) hC)) _

/-- Arbitrary true interval: the loss is the actual height budget of the cover, retaining the level savings at each endpoint. -/
private theorem TransportOn.chosen_interval (hv : TransportOn v a b)
    (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (hσ : σ ∈ Icc a b) (ht : σ ≤ t) (hC : 0 ≤ C) (hrate : 0 ≤ rate)
    (hsel : SelectedBlocks o n I L d r₀ k v a b s Y C rate)
    (hp : o ≤ p) (hq : q ≤ o + 2^n) (hsub : Finset.Ico p q ⊆ I)
    (hs : ∀ j ∈ Finset.Ico p q, s j ∈ Icc a b)
    (hprev : ∀ j ∈ Finset.Ico p q, s j ≤ σ)
    (hY : ∀ j ∈ Finset.Ico p q, SmoothSlice (Y j t)) :
    sliceNorm L d k ∞ (∑ j ∈ Finset.Ico p q, transportedAtom L r₀ v a b s Y σ t j) ≤
      ENNReal.ofReal (budget n o (o+2^n) p q *
        ((normCost k).toReal * C * Real.exp (-(rate * (t-σ))))) := by
  obtain ⟨S,hS,hcov,hcard⟩ := cover hp hq
  let Z := transportedAtom L r₀ v a b s Y σ t
  let K := (normCost k).toReal * C * Real.exp (-(rate * (t-σ)))
  have hK : 0 ≤ K := by
    have hn : 0 ≤ (normCost k).toReal := ENNReal.toReal_nonneg
    unfold K; positivity
  have sm (j : ℤ) (hj : j ∈ Finset.Ico p q) : SmoothSlice (Z j) :=
    smooth_dyadic_solution hL (hd.trans_le hr) hv.continuous hσ (hs j hj) (hY j hj)
  have hz (z : Index) (hz : z ∈ S) : SmoothSlice (∑ j ∈ block o z, Z j) :=
    smoothSlice_sum _ fun j hj => sm j (hcov.subset hz hj)
  have hb (z : Index) (hz : z ∈ S) :
      sliceNorm L d k ∞ (∑ j ∈ block o z, Z j) ≤ ENNReal.ofReal K := by
    have hq' := hcov.subset hz
    obtain ⟨j,hj⟩ := block_nonempty o z
    exact hv.chosen_block hL hd hr hk hσ ht hC hrate hsel (hS hz) (hq'.trans hsub)
      (fun j hj => hs _ (hq' hj)) (hprev _ (hq' (block_last o z j hj).1))
      (fun j hj => hY _ (hq' hj))
  rw [hcov.sum_eq]
  refine (sliceNorm_sum_of_bounds L d k le_top (A := fun _ => K)
    hz (fun _ _ => hK) hb).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hK

/-- Weights act on all initial subsegments of the interval, so the right-endpoint saving may disappear while the left-endpoint saving is always preserved. -/
@[expose] def intervalCost (n : ℕ) (o p : ℤ) : ℕ := 1 + (if o < p then n else 0) + n

private theorem budget_le_intervalCost (n : ℕ) (o p q : ℤ) :
    budget n o (o+2^n) p q ≤ intervalCost n o p := by
  unfold budget intervalCost
  split_ifs <;> omega

theorem intervalCost_le (n : ℕ) (o p : ℤ) : intervalCost n o p ≤ 2*n+1 := by
  unfold intervalCost
  split_ifs <;> omega

@[simp] theorem intervalCost_origin (n : ℕ) (o : ℤ) : intervalCost n o o = n+1 := by
  simp [intervalCost, Nat.add_comm]

/-- Arbitrary weights may be specified after column selection, with multiplier given by the absolute value of the final term plus discrete total variation. -/
theorem TransportOn.chosen_weighted (hv : TransportOn v a b)
    (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (hσ : σ ∈ Icc a b) (ht : σ ≤ t) (hC : 0 ≤ C) (hrate : 0 ≤ rate)
    (hsel : SelectedBlocks o n I L d r₀ k v a b s Y C rate)
    (hp : o ≤ p) (hq : q ≤ o + 2^n) (hsub : Finset.Ico p q ⊆ I)
    (hs : ∀ j ∈ Finset.Ico p q, s j ∈ Icc a b)
    (hprev : ∀ j ∈ Finset.Ico p q, s j ≤ σ)
    (hY : ∀ j ∈ Finset.Ico p q, SmoothSlice (Y j t)) (ω : ℤ → ℝ) :
    sliceNorm L d k ∞ (∑ j ∈ Finset.Ico p q, ω j • transportedAtom L r₀ v a b s Y σ t j) ≤
      ENNReal.ofReal (abelMass p q ω * (intervalCost n o p *
        ((normCost k).toReal * C * Real.exp (-(rate * (t-σ)))))) := by
  have hn : 0 ≤ (normCost k).toReal := ENNReal.toReal_nonneg
  refine sliceNorm_abel le_top (by positivity) ω (fun j hj =>
    smooth_dyadic_solution hL (hd.trans_le hr) hv.continuous hσ (hs j hj) (hY j hj)) ?_
  intro i hi
  have hiq : i+1 ≤ q := (Finset.mem_Ico.mp hi).2
  have hsub' : Finset.Ico p (i+1) ⊆ Finset.Ico p q := Finset.Ico_subset_Ico le_rfl hiq
  exact (hv.chosen_interval hL hd hr hk hσ ht hC hrate hsel hp (hiq.trans hq)
    (hsub'.trans hsub) (fun j hj => hs _ (hsub' hj)) (fun j hj => hprev _ (hsub' hj))
    (fun j hj => hY _ (hsub' hj))).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by exact_mod_cast budget_le_intervalCost n o p (i+1))
        (by positivity)))

/-- Both the terminal time and the transport endpoint may lie on lattice points, without omitting atoms at equality. -/
private theorem active_prefix (hpq : p ≤ q) (hmono : MonotoneOn s (↑(Finset.Ico p q) : Set ℤ))
    (σ : ℝ) :
    ∃ r : ℤ, p ≤ r ∧ r ≤ q ∧
      (Finset.Ico p q).filter (fun j => s j ≤ σ) = Finset.Ico p r := by
  let J := (Finset.Ico p q).filter (fun j => s j ≤ σ)
  rcases J.eq_empty_or_nonempty with he | he
  · exact ⟨p, le_rfl, hpq, by rw [Finset.Ico_self]; exact he⟩
  obtain ⟨m,hm,hmax⟩ := J.exists_max_image id he
  obtain ⟨hm',hs⟩ := Finset.mem_filter.mp hm
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hm'
  refine ⟨m+1, by omega, hb, ?_⟩
  ext j
  constructor
  · intro hj
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1,
      Int.lt_add_one_iff.mpr (hmax j hj)⟩
  · intro hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj
    have h₃ : j ∈ Finset.Ico p q := Finset.mem_Ico.mpr ⟨h₁, by omega⟩
    exact Finset.mem_filter.mpr ⟨h₃, (hmono h₃ hm' (by omega)).trans hs⟩


variable {ω : ℤ → ℝ → ℝ} {W : ℝ}

/-- Prefixes start from the left end of the whole dyadic tree, so only n+1 blocks are needed;
time weights and their variations are charged only on atoms that actually enter. -/
private theorem TransportOn.prefix_top (hv : TransportOn v a b)
    (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (hσ : σ ∈ Icc a b) (ht : σ ≤ t) (hC : 0 ≤ C) (hrate : 0 ≤ rate)
    (hsel : SelectedBlocks o n (Finset.Ico o q) L d r₀ k v a b s Y C rate)
    (ho : o ≤ q) (hq : q ≤ o + 2^n) (hmono : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hs : ∀ j ∈ Finset.Ico o q, s j ≤ σ → s j ∈ Icc a b)
    (hY : ∀ j ∈ Finset.Ico o q, s j ≤ σ → SmoothSlice (Y j t))
    (hω : ∀ r : ℤ, o ≤ r → r ≤ q → (∀ j ∈ Finset.Ico o r, s j ≤ σ) →
      abelMass o r (fun j => ω j t) ≤ W) :
    SmoothSlice (prefixSolution L r₀ v a b (Finset.Ico o q) s ω Y σ t) ∧
    sliceNorm L d k ∞ (prefixSolution L r₀ v a b (Finset.Ico o q) s ω Y σ t) ≤
      ENNReal.ofReal (W * ((n+1 : ℝ) *
        ((normCost k).toReal * C * Real.exp (-(rate * (t-σ)))))) := by
  obtain ⟨r,h₁,h₂,he⟩ := active_prefix ho hmono σ
  have hsub : Finset.Ico o r ⊆ Finset.Ico o q := Finset.Ico_subset_Ico le_rfl h₂
  have hprev (j : ℤ) (hj : j ∈ Finset.Ico o r) : s j ≤ σ := by
    rw [← he] at hj
    exact (Finset.mem_filter.mp hj).2
  have hs' (j : ℤ) (hj : j ∈ Finset.Ico o r) := hs j (hsub hj) (hprev j hj)
  have hY' (j : ℤ) (hj : j ∈ Finset.Ico o r) := hY j (hsub hj) (hprev j hj)
  have hsm := smoothSlice_sum (Finset.Ico o r) fun j hj =>
    (smooth_dyadic_solution hL (hd.trans_le hr) hv.continuous hσ (hs' j hj) (hY' j hj)).smul
      (ω j t)
  rw [prefixSolution, he, sliceNorm_neg _ _ _ _ hsm]
  have hb := hv.chosen_weighted hL hd hr hk hσ ht hC hrate hsel le_rfl (h₂.trans hq)
    hsub hs' hprev hY' (fun j => ω j t)
  rw [intervalCost_origin, Nat.cast_add, Nat.cast_one] at hb
  have hn : 0 ≤ (normCost k).toReal := ENNReal.toReal_nonneg
  exact ⟨smooth_negative hsm, hb.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (hω r h₁ h₂ hprev) (by positivity)))⟩

/-- Multiplying the single-block scale by the selection constant K recovers the physical prefix estimate, retaining the long-wave factor σ(d). -/
theorem TransportOn.prefix_Ainf {B K c : ℝ} (hv : TransportOn v a b)
    (hB : 0 < B) (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (hσ : σ ∈ Icc a b) (ht : σ ≤ t) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hsel : SelectedBlocks o n (Finset.Ico o q) L d r₀ k v a b s Y
      (K * Scale.τ B * (d^2)⁻¹ * sigma d) (c / bandTime d (√B)⁻¹))
    (ho : o ≤ q) (hq : q ≤ o + 2^n) (hmono : MonotoneOn s (↑(Finset.Ico o q) : Set ℤ))
    (hs : ∀ j ∈ Finset.Ico o q, s j ≤ σ → s j ∈ Icc a b)
    (hY : ∀ j ∈ Finset.Ico o q, s j ≤ σ → SmoothSlice (Y j t))
    (hω : ∀ r : ℤ, o ≤ r → r ≤ q → (∀ j ∈ Finset.Ico o r, s j ≤ σ) →
      abelMass o r (fun j => ω j t) ≤ W) :
    SmoothSlice (prefixSolution L r₀ v a b (Finset.Ico o q) s ω Y σ t) ∧
    sliceNorm L d k ∞ (prefixSolution L r₀ v a b (Finset.Ico o q) s ω Y σ t) ≤
      ENNReal.ofReal ((W * (n+1 : ℝ) * (normCost k).toReal * K) *
        Scale.τ B * (d^2)⁻¹ * sigma d *
        Real.exp (-(c / bandTime d (√B)⁻¹ * (t-σ)))) := by
  have hτ := Scale.τ_pos hB
  have hsig := sigma_pos hd
  obtain ⟨hsm,hb⟩ := hv.prefix_top hL hd hr hk hσ ht (by positivity)
    (div_nonneg hc (bandTime_pos hd (by positivity)).le) hsel ho hq hmono hs hY hω
  refine ⟨hsm, hb.trans_eq ?_⟩
  congr 1
  ring

end CriticalNS.Damped

end Shard_DampedChosen

section Shard_PrefixContinuous

/-! §3. With terminal and initial times fixed, joint continuity holds in the intermediate time and spatial position. -/

namespace CriticalNS.Damped

open Set MeasureTheory Chart PDE.Analysis PDE.Analysis.ODE CriticalNS.Fourier CriticalNS.Scheme
open scoped NNReal ContDiff

variable {a b s t L r₀ : ℝ} {u : ℝ → Vec → Vec} {κ : ℝ → Vec → ℝ}
  {Du : ℝ → Vec → Vec →L[ℝ] Vec} {K : ℝ≥0} {f : Slice} {v : Velocity}

/-! Restrict time to the closed interval first and then apply the global quotient map, avoiding any continuous choice of spatial representative. -/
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

private theorem continuousOn_commutator_integrand (hv : IsC1FieldOn u Du a b K)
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

/-- Intermediate-time kernel of a single source, without cutoffs or weights. -/
@[expose] def commutatorKernel (L r₀ : ℝ) (v : Velocity) (a b t s : ℝ) (f : Slice) (r : ℝ) : Slice :=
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

/-- Vector-valued integral identity with arbitrary ordered partial derivatives and both endpoints. -/
private theorem advect_commutator_vector (hv : IsC1FieldOn u Du a b K)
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

/-- Commutator between physical diffusion and advection, in the order [Δ, U]. -/
@[expose] def solutionCommutator (L r₀ : ℝ) (v : Velocity) (a b t s : ℝ) (f : Slice) : Slice :=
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

end Shard_PrefixContinuous

section Shard_DampedColumn

/-!
# Actual Columns Prior to Selection

Compress the heat age at the input end first, with the transport endpoint fixed at the final cell time u of the block.
The column normalization factor d²/(τ σ(d)) renders the L∞ endpoint scale-free and gives d³ at the L¹ endpoint.
-/

namespace CriticalNS.Damped

open CriticalNS.Fourier Set MeasureTheory
open scoped ENNReal

variable {L d r₀ ν τ p c a b s u A C x y z : ℝ} {k : ℕ} {v : Velocity}
  {Y : ℝ → Slice} {f : Slice}

@[expose] def columnScale (d τ : ℝ) : ℝ := d^2 / (τ * sigma d)

theorem columnScale_pos (hd : 0 < d) (hτ : 0 < τ) : 0 < columnScale d τ :=
  div_pos (pow_pos hd _) (mul_pos hτ (sigma_pos hd))

@[expose] def ageColumn (L d r₀ ν τ p : ℝ) (v : Velocity) (a b s u : ℝ) (Y : ℝ → Slice)
    (z : ℝ) : Slice :=
  columnScale d τ • solution L (retained L r₀) (wavelength L) v a b u s
    (ageProfile (bandTime d ν) p u Y z)

theorem ageColumn_decode (hd : 0 < d) (hν : 0 < ν) (hp : 0 < p)
    (L r₀ τ : ℝ) (v : Velocity) (a b s u w : ℝ) (Y : ℝ → Slice) :
    ageColumn L d r₀ ν τ p v a b s u Y (Real.exp (-(p / bandTime d ν * w))) =
      (columnScale d τ * Real.exp (p / bandTime d ν * w)) •
        solution L (retained L r₀) (wavelength L) v a b u s (Y (u+w)) := by
  rw [ageColumn, ageProfile_decode (bandTime_pos hd hν) hp, solution_smul, smul_smul]

@[simp] theorem ageColumn_zero (L d r₀ ν τ p : ℝ) (v : Velocity)
    (a b s u : ℝ) (Y : ℝ → Slice) : ageColumn L d r₀ ν τ p v a b s u Y 0 = 0 := by
  rw [ageColumn, ageProfile_zero]
  change columnScale d τ • solutionLinear L (retained L r₀) (wavelength L) v a b u s 0 = 0
  rw [map_zero, smul_zero]

theorem ageColumn_center {ι : Type} [Fintype ι] {F : ι → ℝ → Slice} {w : ι → ℝ}
    (he : ∀ t, (∑ i, w i • F i t) = 0)
    (L d r₀ ν τ p : ℝ) (v : Velocity) (a b s u z : ℝ) :
    (∑ i, w i • ageColumn L d r₀ ν τ p v a b s u (F i) z) = 0 := by
  let U := solutionLinear L (retained L r₀) (wavelength L) v a b u s
  let t := age (bandTime d ν) p u z
  change (∑ i, w i • (columnScale d τ • U (z⁻¹ • F i t))) = 0
  simp_rw [smul_comm (w _) (columnScale d τ), ← U.map_smul, smul_comm (w _) z⁻¹]
  rw [← map_sum, ← Finset.smul_sum, ← Finset.smul_sum, he, smul_zero, smul_zero, map_zero]

theorem SliceSize.neg (hf : SliceSize L d k C f) : SliceSize L d k C (-f) := by
  simpa only [abs_neg, abs_one, one_mul, neg_one_smul] using hf.smul (-1)

@[expose] def columnConstant (k : ℕ) (p A : ℝ) (hc : c < 1/4) : ℝ :=
  (normCost k).toReal * (1+p⁻¹) * ageConstant hc k * A

theorem columnConstant_nonneg (k : ℕ) (hp : 0 < p) (hA : 0 ≤ A) (hc : c < 1/4) :
    0 ≤ columnConstant k p A hc := by
  have hC := ageConstant_pos hc k
  unfold columnConstant
  positivity

private theorem TransportOn.ageColumn_diff (hv : TransportOn v a b)
    (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (hsu : s ≤ u)
    (hν : 0 < ν) (hτ : 0 < τ) (hA : 0 ≤ A) (hY : HeatImpulse L d ν s (A*τ) Y)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    SliceSize L d k ((y-x) * columnConstant k p A hc' *
      Real.exp (-(c / bandTime d ν * (u-s))) * d^3)
      (ageColumn L d r₀ ν τ p v a b s u Y y - ageColumn L d r₀ ν τ p v a b s u Y x) := by
  have hb := ((hY.age_diff hd hL hν (mul_nonneg hA hτ.le)
    hp hc hc' hsu hx hxy hy k).transport hv hL hd hr hk hs hu hsu).smul (columnScale d τ)
  rw [ageColumn, ageColumn, ← smul_sub, sub_eq_add_neg]
  rw [abs_of_pos (columnScale_pos hd hτ), sub_eq_add_neg (ageProfile _ _ _ _ _),
    solution_add, solution_neg] at hb
  refine hb.mono hd.le (le_of_eq ?_)
  have hsig := sigma_pos hd
  unfold columnConstant columnScale
  field_simp
  ring

/-! During selection one may discard the heat decay already accumulated by an atom within its block, yielding a bound independent of block position. -/
private theorem TransportOn.ageColumn_uniform (hv : TransportOn v a b)
    (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀) (hk : k ≤ 6)
    (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (hsu : s ≤ u)
    (hν : 0 < ν) (hτ : 0 < τ) (hA : 0 ≤ A) (hY : HeatImpulse L d ν s (A*τ) Y)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    SliceSize L d k ((y-x) * columnConstant k p A hc' * d^3)
      (ageColumn L d r₀ ν τ p v a b s u Y y - ageColumn L d r₀ ν τ p v a b s u Y x) := by
  refine (hv.ageColumn_diff hL hd hr hk hs hu hsu hν hτ hA hY hp hc hc'
    hx hxy hy).mono hd.le ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (mul_nonneg (sub_nonneg.mpr hxy) (columnConstant_nonneg k hp hA hc'))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (div_nonneg (by linarith) (bandTime_pos hd hν).le) (sub_nonneg.mpr hsu)))))
      (pow_pos hd _).le

/-- Local conditions needed for corner finite differences; here r = d/L and z is the compressed heat age. -/
structure ColumnControl (r C : ℝ) (F : ℝ → Torus → ℝ) : Prop where
  zero : F 0 = 0
  smooth : ∀ z ∈ Icc (0:ℝ) 1, SmoothScalar (F z)
  spatial : ∀ z ∈ Icc (0:ℝ) 1, ∀ i a, |partialX i (F z) a| ≤ C / r
  time : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → ∀ a,
    |F y a - F x a| ≤ (y-x) * C
  mixed : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → ∀ m : List Axis, m.length ≤ 3 →
    (∫ a, |partials m (F y - F x) a| ∂dx) ≤ (y-x) * C * r^3 / r^m.length

@[simp] theorem scaledEntry_zero (r : ℝ) (l : List Axis) (i : Axis) :
    scaledEntry r l i 0 = 0 := by
  have h := scaledEntry_smul (f := 0) (fun _ => contDiff_const) r l i 0
  simpa only [zero_smul] using h

private theorem columnControl_of_sizes {F : ℝ → Slice} (hL : 0 < L) (hd : 0 < d) (hC : 0 ≤ C)
    (hzero : F 0 = 0)
    (hb : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      SliceSize L d k ((y-x) * C * d^3) (F y - F x))
    (l : List Axis) (hl : 3 + l.length ≤ k) (i : Axis) :
    ColumnControl (d/L) C (fun z => scaledEntry (d/L) l i (F z)) := by
  have hs (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : SliceSize L d k (z * C * d^3) (F z) := by
    simpa only [hzero, sub_zero] using hb 0 z le_rfl hz.1 hz.2
  have ht (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
      sliceNorm L d k ∞ (F z) ≤ ENNReal.ofReal C := by
    have h := (hs z hz).top
    rw [mul_div_cancel_right₀ _ (pow_pos hd _).ne'] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hC hz.2))
  refine ⟨by rw [hzero, scaledEntry_zero], fun z hz => smooth_scaledEntry (hs z hz).smooth _ _ _,
    ?_, ?_, ?_⟩
  · intro z hz j a
    simpa only [List.length_singleton, pow_one, partials_cons, partials_nil] using
      scaledEntry_partial_bound (l := l) (m := [j]) hL hd (hs z hz).smooth hC (ht z hz)
        (by simp; omega) i a
  · intro x y hx hxy hy a
    have h := hb x y hx hxy hy
    have htop := h.top
    rw [mul_div_cancel_right₀ _ (pow_pos hd _).ne'] at htop
    have he := scaledEntry_sub (hs y ⟨hx.trans hxy,hy⟩).smooth
      (hs x ⟨hx,hxy.trans hy⟩).smooth (d/L) l i
    rw [← Pi.sub_apply, ← he]
    exact scaledEntry_le_top hL hd.le h.smooth (mul_nonneg (sub_nonneg.mpr hxy) hC)
      htop (by omega) i a
  · intro x y hx hxy hy m hm
    have h := hb x y hx hxy hy
    rw [← scaledEntry_sub (hs y ⟨hx.trans hxy,hy⟩).smooth (hs x ⟨hx,hxy.trans hy⟩).smooth,
      div_pow, ← mul_div_assoc]
    exact scaledEntry_partial_integral hL hd h.smooth
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) hC) (pow_pos hd _).le)
      h.one (by omega) i

theorem TransportOn.control_ageColumn (hv : TransportOn v a b)
    (hL : 0 < L) (hd : 0 < d) (hr : d ≤ r₀)
    (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (hsu : s ≤ u)
    (hν : 0 < ν) (hτ : 0 < τ) (hA : 0 ≤ A) (hY : HeatImpulse L d ν s (A*τ) Y)
    (hp : 0 < p) (hc : 2*p ≤ c) (hc' : c < 1/4)
    (l : List Axis) (hl : l.length ≤ 3) (i : Axis) :
    ColumnControl (d/L) (columnConstant 6 p A hc')
      (fun z => scaledEntry (d/L) l i (ageColumn L d r₀ ν τ p v a b s u Y z)) :=
  columnControl_of_sizes hL hd (columnConstant_nonneg 6 hp hA hc')
    (ageColumn_zero _ _ _ _ _ _ _ _ _ _ _ _)
    (fun _ _ => hv.ageColumn_uniform hL hd hr le_rfl hs hu hsu hν hτ hA hY hp hc hc')
    l (by omega) i

theorem scaledEntry_center {ι : Type} [Fintype ι] {F : ι → Slice} {w : ι → ℝ}
    (hF : ∀ j, SmoothSlice (F j)) (he : (∑ j, w j • F j) = 0) (r : ℝ)
    (l : List Axis) (i : Axis) (x : Torus) :
    (∑ j, w j * scaledEntry r l i (F j) x) = 0 := by
  have hb := scaledEntry_sum (I := Finset.univ) (F := fun j => w j • F j)
    (fun j _ => (hF j).smul _) r l i
  rw [he, scaledEntry_zero] at hb
  simpa only [Finset.sum_apply, scaledEntry_smul (hF _), Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] using congrFun hb.symm x

end CriticalNS.Damped

end Shard_DampedColumn

section Shard_GreenExterior

/-! Away from the new pulse center, control the velocity on a source-free ball via projected test functions; the integrated norm of the source equals the mass exactly, with constants uniform in the smoothing scale. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Chart Bogovskii CriticalNS.Fourier HarmonicMean Metric
open scoped Real

variable {a : ℝ} {K : Kernel} {ξ x : Vec}

private theorem norm_average_input (hξ : ‖ξ‖ = 1) (K : Kernel) (x : Vec) :
    ‖average K (input ξ) x‖ = average K k x := by
  have hp : 0 ≤ average K k x :=
    integral_nonneg fun y => mul_nonneg (K.nonneg_normed y) (k_nonneg _)
  have he : average K (input ξ) x = average K k x • ξ := by
    rw [average_eq,average_eq,← integral_smul_const]
    exact integral_congr_ae <| ae_of_all _ fun y => (smul_assoc _ _ _).symm
  rw [he,norm_smul,hξ,mul_one,Real.norm_of_nonneg hp]

theorem integral_norm_periodInput (ha : 0 < a) (hk : a*(1+K.rOut) < 1/2)
    (hξ : ‖ξ‖ = 1) : (∫ x, ‖periodInput a K ξ x‖ ∂dx) = a^3 * (2*π) := by
  have hs : tsupport (average K (input ξ)) ⊆ closedBall 0 (1+K.rOut) := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_ge (fun h => hy (average_input_support ξ K h))
  rw [periodInput,averaged,integral_norm_period_scaled ha hk hs
    (average_isIntegrable K (input_integrable ξ))]
  simp_rw [norm_average_input hξ,integral_average K k_integrable,integral_k]

private theorem periodVelocity_exterior (ha : 0 < a) (hk : a*(1+K.rOut) < 1/2)
    (hξ : ‖ξ‖ = 1) {z : Torus} {r : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (hz : a*(1+K.rOut)+r ≤ flatDist z 0) :
    ‖periodVelocity a K ξ z‖ ≤ projectedCost weight * (a^3*(2*π)/r^3) := by
  have hu := smooth_periodInput ha (show a*K.rOut < 1/2 by linarith) ξ
  have hv : ∀ y, flatDist y z < r → periodInput a K ξ y = 0 := by
    intro y hy
    apply periodInput_zero ha K ξ
    rw [flatDist_comm] at hy
    linarith [flatDist_triangle z y 0]
  have hh := laplacian_leray_vanish hu hv
  refine (norm_leray_local (x := z) hr hr' hu (M := 0)
    (fun y hy => by rw [hh y hy,norm_zero])).trans_eq ?_
  rw [integral_norm_periodInput ha hk hξ,mul_zero,mul_zero,add_zero]

private theorem center_exterior (ha : 0 < a) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1)
    {s : ℝ} (hs : 0 < s) (hx : s ≤ ‖x‖) :
    ‖average K (V ξ) (a⁻¹ • x)‖ ≤ 48 * a^3 / s^3 := by
  have hb := norm_le_R (a⁻¹ • x)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le,inv_mul_le_iff₀ ha] at hb
  refine (average_V_decay hξ hK _).trans ?_
  rw [div_le_div_iff₀ (pow_pos (R_pos _) _) (by positivity),mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le (hx.trans hb) 3) (by norm_num)

@[expose] def exteriorCost := projectedCost weight * (2*π/(1/100:ℝ)^3) + 48/(1/32:ℝ)^3

private theorem exteriorCost_nonneg : 0 ≤ exteriorCost := by
  have h := projectedCost_nonneg weight_smooth weight_tsupport.subset
  unfold exteriorCost
  positivity

private theorem defect_exterior (ha : 0 < a) (ha' : a ≤ 1/100) (hK : K.rOut ≤ 1)
    (hξ : ‖ξ‖ = 1) (hx : inside x) (hx' : 1/32 ≤ ‖x‖) (i : Axis) :
    ‖defect a K ξ i x‖ ≤ exteriorCost * a^3 := by
  have hk : a*(1+K.rOut) ≤ 1/50 := by nlinarith
  have hz : 1/32 ≤ flatDist (wrap x) 0 := le_of_not_gt fun h =>
    (not_lt_of_ge hx') (near_wrap hx (by norm_num) h)
  have hw := periodVelocity_exterior ha (lt_of_le_of_lt hk (by norm_num)) hξ
    (show (0:ℝ) < 1/100 by norm_num) (by norm_num) (z := wrap x) (by linarith)
  have hv := center_exterior ha hK hξ (by norm_num) hx'
  change ‖periodVelocity a K ξ (wrap x) i - average K (component ξ i) (a⁻¹ • x)‖ ≤ _
  rw [component_average]
  refine (norm_sub_le _ _).trans ((add_le_add ((PiLp.norm_apply_le _ _).trans hw)
    ((PiLp.norm_apply_le _ _).trans hv)).trans_eq ?_)
  unfold exteriorCost
  ring


end CriticalNS.Hill

end Shard_GreenExterior

section Shard_GreenEstimate

/-! Periodic comparison for Lemma 2.4: propagate bounds from the source-free region into the core via Euclidean harmonic means on a fixed annulus, with constants depending only on derivative order. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Chart Bogovskii CriticalNS.Fourier HarmonicMean

variable {a : ℝ} {K : Kernel} {ξ x : Vec}

private theorem defect_uniform (ha : 0 < a) (ha' : a ≤ 1/100) (hK : K.rOut ≤ 1)
    (hξ : ‖ξ‖ = 1) (hx : inside x) (i : Axis) : ‖defect a K ξ i x‖ ≤ exteriorCost * a^3 := by
  rcases le_or_gt (1/32) ‖x‖ with h | h
  · exact defect_exterior ha ha' hK hξ hx h i
  have hh (y : Vec) (hy : ‖y‖ < 1/4) : inside (x+y) :=
    inside_of_small ((norm_add_le x y).trans (by linarith))
  refine euclidean_annulus (t := 1/4) (defect_smooth ha (by nlinarith) ξ i) (by norm_num)
    (by norm_num) (fun y hy => defect_harmonic ha (by nlinarith) hξ (hh y hy) i) ?_
  intro y hy hy'
  refine defect_exterior ha ha' hK hξ (hh y hy') ?_ i
  have hlow := norm_sub_norm_le y (-x)
  rw [norm_neg,sub_neg_eq_add,add_comm] at hlow
  linarith

@[expose] def greenCost (j : ℕ) : ℝ := jetMass j * exteriorCost / (1/8:ℝ)^j

theorem greenCost_nonneg (j : ℕ) : 0 ≤ greenCost j :=
  div_nonneg (mul_nonneg (jetMass_nonneg j) exteriorCost_nonneg) (by positivity)

theorem green_comparison (ha : 0 < a) (ha' : a ≤ 1/100) (hK : K.rOut ≤ 1)
    (hξ : ‖ξ‖ = 1) : GreenComparison a K ξ greenCost := by
  intro js i x hx
  have hk : a*K.rOut < 1/2 := by nlinarith
  have hh := euclidean_jets (defect_smooth ha hk ξ i) (show (0:ℝ) < 1/8 by norm_num)
    (by norm_num) (x := x) (fun y hy =>
      defect_harmonic ha (by nlinarith) hξ (inside_cube_add hx hy.le) i)
    (fun y hy => defect_uniform ha ha' hK hξ (inside_cube_add hx hy) i) js
  rw [defect_dirs ha hk ξ i js x] at hh
  rw [greenCost,div_mul_eq_mul_div,le_div_iff₀' (by positivity),mul_assoc]
  exact hh

private theorem green_physical {r D : ℝ} (hr : 0 < r) (hD : 0 < D) (hr' : r ≤ D/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (js : List Axis) (i : Axis) (hx : x ∈ cube) :
    ‖D⁻¹^js.length * (partials js (fun z => periodVelocity (r/D) K ξ z i) (wrap x) -
      dirs (js.map axis) (scaled (r/D) (average K (component ξ i))) x)‖ ≤
      greenCost js.length * r^3 / D^(3+js.length) := by
  have h := green_comparison (div_pos hr hD) ((div_le_iff₀ hD).mpr (by linarith)) hK hξ js i x hx
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ D⁻¹^js.length)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [pow_add,div_pow,inv_pow]
  field_simp


end CriticalNS.Hill

end Shard_GreenEstimate

section Shard_ProjectedEnergy

/-!
Compute the energy of a Hill periodic velocity with compactly supported input. Self-adjointness of the projection eliminates the long-tail logarithm,
and the convolution commutator yields the quadratic remainder in the smoothing width.
-/

namespace CriticalNS.Hill
open MeasureTheory Chart CriticalNS.Fourier Pulse
open scoped Real RealInnerProductSpace ContDiff

variable {a r D : ℝ} {K : Kernel} {ξ : Vec} {H : ℕ → ℝ}

private theorem cut_sub_le (x y : Vec) : cut x - cut y ≤ 2 * dist x y := by
  have hd := norm_sub_norm_le y x
  rw [← dist_eq_norm, dist_comm] at hd
  by_cases hx : ‖x‖ ≤ 1
  · rw [cut_inside hx]
    by_cases hy : ‖y‖ ≤ 1
    · rw [cut_inside hy]
      have h := mul_le_mul_of_nonneg_right hd (add_nonneg (norm_nonneg y) (norm_nonneg x))
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add hy hx) (dist_nonneg (x := x) (y := y))]
    rw [cut_outside (le_of_not_ge hy)]
    nlinarith [sq_nonneg (1 - ‖x‖)]
  rw [cut_outside (le_of_not_ge hx)]
  linarith [show 0 ≤ cut y from le_max_left _ _, dist_nonneg (x := x) (y := y)]

private theorem k_lipschitz : LipschitzWith (15/2) k := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, k, k, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 15/4)]
  have h : |cut x - cut y| ≤ 2 * dist x y := by
    rw [abs_le]
    have h' := cut_sub_le y x
    rw [dist_comm] at h'
    exact ⟨by linarith, cut_sub_le x y⟩
  norm_num
  linarith

private theorem k_oscillation (x y : Vec) (hy : ‖y‖ < K.rOut) :
    |average K k x - k (x-y)| ≤ 15 * K.rOut := by
  have hk := K.rOut_pos
  rw [← Real.dist_eq]
  refine dist_convolution_le (by positivity) K.support_normed_eq.subset
    K.nonneg_normed K.integral_normed k_continuous.aestronglyMeasurable ?_
  intro z hz
  rw [Metric.mem_ball] at hz
  refine (k_lipschitz.dist_le_mul z (x-y)).trans ?_
  have hd := dist_triangle z x (x-y)
  rw [dist_eq_norm x (x-y), sub_sub_cancel] at hd
  push_cast
  linarith

@[expose] def axialV (ξ x : Vec) := ⟪ξ, V ξ x⟫

private theorem axialV_continuous (ξ : Vec) : Continuous (axialV ξ) :=
  continuous_const.inner (V_continuous ξ)

private theorem axialV_identity (hξ : ‖ξ‖ = 1) (x : Vec) :
    k x * axialV ξ x = k x + 45/8 * cut x^2 - 45/8 * (cut x * s ξ x) := by
  rcases le_total ‖x‖ 1 with hx | hx
  · rw [axialV, real_inner_comm, inner_V_ξ hξ, a_inside hx, b_inside hx, k, cut_inside hx, s]
    ring
  rw [k, cut_outside hx]
  ring

private theorem integral_k_axialV (hξ : ‖ξ‖ = 1) :
    Integrable (fun x => k x * axialV ξ x) ∧ (∫ x, k x * axialV ξ x) = CV := by
  simp_rw [axialV_identity hξ]
  have hi := cut_sq_integrable.const_mul (45/8)
  have hj := (cut_s_integrable ξ).const_mul (45/8)
  refine ⟨(k_integrable.add hi).sub hj, ?_⟩
  have hm : Integrable (fun x => k x + (45/8) * cut x^2) := k_integrable.add hi
  rw [integral_sub hm hj, integral_add k_integrable hi, integral_const_mul,
    integral_const_mul, integral_k, integral_cut_sq, integral_cut_s hξ, CV]
  ring

@[expose] def smoothingEnergyCost := 15 * (22 * decayMass 4)

theorem smoothingEnergyCost_nonneg : 0 ≤ smoothingEnergyCost := by
  have h : 0 ≤ decayMass 4 := integral_nonneg (fun x => by
    have := R_pos x
    positivity)
  unfold smoothingEnergyCost
  positivity

private theorem covariance_energy (hξ : ‖ξ‖ = 1) (K : Kernel) :
    Integrable (covariance K k (axialV ξ)) ∧
      (∫ x, ‖covariance K k (axialV ξ) x‖) ≤ smoothingEnergyCost * K.rOut^2 := by
  have hk := K.rOut_pos
  have hD : 0 ≤ decayMass 4 := integral_nonneg (fun x => by
    have := R_pos x
    positivity)
  have he : smoothingEnergyCost * K.rOut^2 =
      (15 * K.rOut) * (22 * decayMass 4 * K.rOut) := by unfold smoothingEnergyCost; ring
  rw [he]
  refine covariance_integral_increment k_continuous (axialV_continuous ξ).locallyIntegrable
    (axialV_continuous ξ).measurable (by positivity) k_oscillation ?_
  intro y hy
  obtain ⟨hi, hb⟩ := V_translation_L1 hξ y
  have hi' : Integrable (fun x => axialV ξ (x-y) - axialV ξ x) := by
    simp only [axialV, ← inner_sub_right]
    exact (innerSL ℝ ξ : Vec →L[ℝ] ℝ).integrable_comp hi
  refine ⟨hi', (integral_mono hi'.abs hi.norm fun x => ?_).trans
    (hb.trans (mul_le_mul_of_nonneg_left hy.le (by positivity)))⟩
  rw [axialV, axialV, ← inner_sub_right]
  simpa only [hξ, one_mul] using abs_real_inner_le_norm ξ (V ξ (x-y)-V ξ x)

@[expose] def averagedPair (K : Kernel) (ξ x : Vec) : ℝ :=
  ⟪average K (input ξ) x, average K (V ξ) x⟫

private theorem averagedPair_eq (K : Kernel) (ξ x : Vec) :
    averagedPair K ξ x = covariance K k (axialV ξ) x +
      average K (fun y => k y * axialV ξ y) x := by
  have he : average K (input ξ) x = average K k x • ξ := by
    rw [average_eq, average_eq, ← integral_smul_const]
    exact integral_congr_ae <| ae_of_all _ fun y => (smul_assoc _ _ _).symm
  have hi := average_integrable K (V_continuous ξ).locallyIntegrable x
  have hm : ⟪ξ, average K (V ξ) x⟫ = average K (axialV ξ) x := by
    rw [average_eq, ← integral_inner hi]
    exact integral_congr_ae (ae_of_all _ fun y => real_inner_smul_right _ _ _)
  rw [averagedPair, he, real_inner_smul_left, hm, covariance, sub_add_cancel]

private theorem averagedPair_integral (hξ : ‖ξ‖ = 1) (K : Kernel) :
    Integrable (averagedPair K ξ) ∧
      |(∫ x, averagedPair K ξ x) - CV| ≤ smoothingEnergyCost * K.rOut^2 := by
  have hc := covariance_energy hξ K
  have hp := integral_k_axialV hξ
  have hi := average_isIntegrable K hp.1
  have he : averagedPair K ξ = fun x => covariance K k (axialV ξ) x +
      average K (fun y => k y * axialV ξ y) x := funext (averagedPair_eq K ξ)
  rw [he]
  refine ⟨hc.1.add hi, ?_⟩
  rw [integral_add hc.1 hi, integral_average K hp.1, hp.2, add_sub_cancel_right, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans hc.2

private theorem averagedPair_center (ha : 0 < a) (hk : a*(1+K.rOut) ≤ 1/2) (ξ : Vec) :
    (∫ x, ⟪periodInput a K ξ x, average K (V ξ) (a⁻¹ • rep x)⟫ ∂dx) =
      a^3 * (∫ y, averagedPair K ξ y) := by
  rw [integral_wrap]
  refine (setIntegral_congr_fun (g := scaled a (averagedPair K ξ)) cube_measurable
    (fun x hx => ?_)).trans ?_
  · rw [rep_wrap hx, periodInput_on_cube ha hk ξ hx]
    rfl
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).trans
    (integral_scaled ha _)
  have h : 1/2 ≤ ‖x‖ := le_of_not_gt (fun h => hx (cube_of_norm_lt h))
  rw [scaled, averagedPair, average_input_support ξ K, inner_zero_left]
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, le_inv_mul_iff₀ ha]
  exact hk.trans h

private theorem centeredPair_integrable (ha : 0 < a) (hk : a*(1+K.rOut) ≤ 1/2) (hξ : ‖ξ‖ = 1) :
    Integrable (fun x => ⟪periodInput a K ξ x, average K (V ξ) (a⁻¹ • rep x)⟫) dx := by
  have hi : Integrable (scaled a (averagedPair K ξ)) :=
    (averagedPair_integral hξ K).1.comp_smul (inv_ne_zero ha.ne')
  refine (integrable_rep.mpr hi.integrableOn).congr (ae_of_all _ fun x => ?_)
  have he := periodInput_on_cube ha hk ξ (rep_mem x)
  rw [wrap_rep] at he
  dsimp only
  rw [he]
  rfl

private theorem energy_pairing (ha : 0 < a) (hk : a*K.rOut < 1/2) (ξ : Vec) :
    (∫ x, ‖periodVelocity a K ξ x‖^2 ∂dx) =
      ∫ x, ⟪periodInput a K ξ x, periodVelocity a K ξ x⟫ ∂dx := by
  have h := integral_inner_leray_eq (smooth_periodInput ha hk ξ) (smooth_periodVelocity ha hk ξ)
    (integral_periodVelocity ha hk ξ) (periodVelocity_div ha hk ξ)
  unfold periodVelocity at h ⊢
  simpa only [real_inner_self_eq_norm_sq] using h

@[expose] def periodicEnergyCost (H : ℕ → ℝ) := 2 * π * √3 * H 0

private theorem GreenComparison.energy_defect (h : GreenComparison a K ξ H)
    (ha : 0 < a) (hk : a*(1+K.rOut) < 1/2) (hξ : ‖ξ‖ = 1) :
    |(∫ x, ‖periodVelocity a K ξ x‖^2 ∂dx) - a^3 * (∫ y, averagedPair K ξ y)| ≤
      periodicEnergyCost H * a^6 := by
  have hk' : a*K.rOut < 1/2 := by linarith
  have hu := smooth_periodInput ha hk' ξ
  have hi := integrable_inner_slice hu (smooth_periodVelocity ha hk' ξ)
  have hj := centeredPair_integrable ha hk.le hξ
  rw [energy_pairing ha hk' ξ, ← averagedPair_center ha hk.le ξ, ← integral_sub hi hj]
  refine abs_integral_le_integral_abs.trans ?_
  have hf : Integrable (fun x => ⟪periodInput a K ξ x, periodVelocity a K ξ x⟫ -
      ⟪periodInput a K ξ x, average K (V ξ) (a⁻¹ • rep x)⟫) dx := hi.sub hj
  refine (integral_mono hf.abs (hu.integrable.norm.mul_const (√3 * (H 0 * a^3))) ?_).trans_eq ?_
  · intro x
    have h₀ := h.vector [] (rep_mem x)
    simp only [partialsSlice_nil, wrap_rep, List.length_nil, pow_zero, inv_one, one_smul,
      List.map_nil, Bogovskii.dirs_nil] at h₀
    dsimp only
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _))
  rw [integral_mul_const, integral_norm_periodInput ha hk hξ, periodicEnergyCost]
  ring

theorem GreenComparison.energyw_unit (h : GreenComparison a K ξ H)
    (ha : 0 < a) (hk : a*(1+K.rOut) < 1/2) (hξ : ‖ξ‖ = 1) :
    |(∫ x, ‖periodVelocity a K ξ x‖^2 ∂dx) - a^3 * CV| ≤
      a^3 * (smoothingEnergyCost * K.rOut^2 + periodicEnergyCost H * a^3) := by
  have hs : |a^3 * (∫ y, averagedPair K ξ y) - a^3 * CV| ≤
      a^3 * (smoothingEnergyCost * K.rOut^2) := by
    rw [← mul_sub, abs_mul, abs_of_pos (pow_pos ha _)]
    exact mul_le_mul_of_nonneg_left (averagedPair_integral hξ K).2 (by positivity)
  refine (abs_sub_le _ _ _).trans ((add_le_add (h.energy_defect ha hk hξ) hs).trans_eq ?_)
  ring

private theorem GreenComparison.energyw (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hk : (r/D)*(1+K.rOut) < 1/2) (hξ : ‖ξ‖ = 1) :
    |(∫ x, ‖periodVelocity (r/D) K ξ x‖^2 ∂boxVolume D⁻¹) - CV * r^3| ≤
      r^3 * (smoothingEnergyCost * K.rOut^2 + periodicEnergyCost H * (r/D)^3) := by
  have ha := div_pos hr hD
  rw [integral_boxVolume (inv_pos.mpr hD), inv_pow, inv_inv,
    show CV * r^3 = D^3 * ((r/D)^3 * CV) by field_simp, ← mul_sub, abs_mul,
    abs_of_pos (pow_pos hD _)]
  exact (mul_le_mul_of_nonneg_left (h.energyw_unit ha hk hξ) (pow_pos hD _).le).trans_eq
    (by field_simp)

theorem GreenComparison.periodic_energy_nonneg (h : GreenComparison a K ξ H) (ha : 0 < a) :
    0 ≤ periodicEnergyCost H := by
  have h₀ := h.nonneg ha 0
  unfold periodicEnergyCost
  positivity

private theorem GreenComparison.energyw_linear (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    |(∫ x, ‖periodVelocity (r/D) K ξ x‖^2 ∂boxVolume D⁻¹) - CV * r^3| ≤
      r^3 * (smoothingEnergyCost * K.rOut + periodicEnergyCost H * (r/D)^3) := by
  have ha := div_pos hr hD
  have ha' : r/D ≤ 1/100 := (div_le_iff₀ hD).mpr (by linarith)
  have hk : r/D * (1+K.rOut) < 1/2 := by nlinarith
  exact (h.energyw hD hr hk hξ).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (sq_le K.rOut_pos.le hK)
      smoothingEnergyCost_nonneg) le_rfl) (by positivity))

/-! Scale l, amplitude b, and translation center c are all retained; the multiplier A may be any real number. -/
private theorem GreenComparison.energyw_amplitude {l b : ℝ} (h : GreenComparison (l*r) K ξ H)
    (hl : 0 < l) (hb : 0 < b) (hr : 0 < r) (hk : (l*r)*(1+K.rOut) < 1/2) (hξ : ‖ξ‖ = 1)
    (c : Torus) (A : ℝ) :
    |(∫ x, ‖(Scale.U b l * A) • periodVelocity (l*r) K ξ (x-c)‖^2 ∂dx) -
      b*l*(CV*r^3*A^2)| ≤
      b*l*(r^3*A^2) * (smoothingEnergyCost * K.rOut^2 + periodicEnergyCost H * (l*r)^3) := by
  have he : b*l*(CV*r^3*A^2) = (Scale.U b l*A)^2*((l*r)^3*CV) := by
    rw [← Scale.U_energy hb hl]
    ring
  rw [translated_energy_eq, he, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (h.energyw_unit (mul_pos hl hr) hk hξ)
    (sq_nonneg (Scale.U b l*A))).trans_eq ?_
  rw [← Scale.U_energy hb hl]
  ring

end CriticalNS.Hill

end Shard_ProjectedEnergy

section Shard_PeriodicLemma

/-!
Five conclusions of public Lemma 2.4. Spatial variables lie on the unit torus with physical length scaled by D
and volume D³ dx; the mollification term retains quadratic order, and the periodic energy term needs no logarithm.
-/

namespace CriticalNS.Hill
open MeasureTheory Chart CriticalNS.Fourier Pulse
open scoped Real

@[expose] def velocityCost := valueTailCost greenCost + gradientTailCost greenCost

theorem velocityCost_pos : 0 < velocityCost := by
  have h₀ := greenCost_nonneg 0
  have h₁ := greenCost_nonneg 1
  unfold velocityCost valueTailCost gradientTailCost
  positivity

private theorem periodic_lemma {r D : ℝ} {K : Kernel} {ξ : Vec}
    (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    let W := periodVelocity (r/D) K ξ
    let Q := periodError (r/D) K ξ
    let μ := boxVolume D⁻¹
    let s := fun x => D * flatDist x 0
    let L := 1 + Real.log (D/r)
    (∀ x, ‖W x‖ + (r + s x) * ‖spatialGradient D W x‖ ≤
      velocityCost * (1 + s x / r)⁻¹ ^ 3) ∧
    (∫ x, ‖W x‖ ∂μ) + (∫ x, s x * ‖spatialGradient D W x‖ ∂μ) ≤
      4*π * velocityCost * r^3 * L ∧
    (∫ x, ‖spatialGradient D W x‖ ∂μ) + r * (∫ x, ‖velocityHessian D W x‖ ∂μ) ≤
      gradientMassCost greenCost * r^2 ∧
    tensorMass μ Q + r * tensorGradientMass D Q ≤
      r^3 * (smoothingErrorCost * K.rOut^2 + periodicErrorCost greenCost * (r/D)^3 * L) ∧
    |(∫ x, ‖W x‖^2 ∂μ) - CV * r^3| ≤
      r^3 * (smoothingEnergyCost * K.rOut^2 + periodicEnergyCost greenCost * (r/D)^3) := by
  have ha := div_pos hr hD
  have ha' : r/D ≤ 1/100 := (div_le_iff₀ hD).mpr (by linarith)
  have h := green_comparison ha ha' hK hξ
  exact ⟨h.tail_physical hD hr hr' hK hξ, h.massw hD hr hr' hK hξ, h.gradw hD hr hr' hK hξ,
    h.errorw hD hr hr' hK hξ, h.energyw hD hr (by nlinarith) hξ⟩

end CriticalNS.Hill

end Shard_PeriodicLemma

section Shard_PeriodicPulse

/-!
The actual impulse has center y on the unit torus and physical radius r, in length units of l.
The condition that the Green remainder is less than 1/4 is retained directly inside the kernel of the compensatory window.
-/

namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Energy
open scoped Real

variable {l r b A C : ℝ} {K : Hill.Kernel} {ξ : Vec} {x y : Torus}

@[expose] def profile (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (y x : Torus) : Vec :=
  periodVelocity (l*r) K ξ (x-y)

theorem smooth_profile (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (y : Torus) : SmoothSlice (profile l r K ξ y) := by
  intro i
  simpa only [profile, sub_eq_add_neg] using
    smooth_translate (smooth_periodVelocity (mul_pos hl hr) hk ξ i) (-y)

theorem centered_dist (x y : Torus) : flatDist (x-y) 0 = flatDist x y := by
  simpa only [sub_self] using flatDist_sub x y y

theorem profile_core (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1/4) (hξ : ‖ξ‖ = 1) (hfine : √3 * greenCost 0 * (l*r)^3 ≤ 1/4)
    (hx : flatDist x y ≤ l*r/4) : 3/2 ≤ ‖profile l r K ξ y x‖ := by
  have ha := mul_pos hl hr
  have h := green_comparison ha hr' (by linarith : K.rOut ≤ 1) hξ
  have he := h.vector [] (rep_mem (x-y))
  simp only [partialsSlice_nil, wrap_rep, List.length_nil, pow_zero, inv_one, one_smul,
    List.map_nil, Bogovskii.dirs_nil, ← mul_assoc] at he
  refine core_stable hξ hK ?_ (he.trans hfine)
  rw [norm_smul, rep_norm, centered_dist, Real.norm_of_nonneg (inv_pos.mpr ha).le,
    inv_mul_le_iff₀ ha]
  linarith

theorem value_cost_pos : 0 < valueTailCost greenCost := by
  have h := greenCost_nonneg 0
  unfold valueTailCost
  positivity

theorem gradient_cost_pos : 0 < gradientTailCost greenCost := by
  have h := greenCost_nonneg 1
  unfold gradientTailCost
  positivity

theorem profile_tail (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y x : Torus) :
    ‖profile l r K ξ y x‖ ≤ valueTailCost greenCost * r^3 / (r + flatDist x y/l)^3 := by
  have ha := mul_pos hl hr
  have h := (green_comparison ha hr' hK hξ).value_tail ha hr' hK hξ (x-y)
  rw [centered_dist] at h
  refine h.trans_eq ?_
  have he := tail_scale hl r (flatDist x y) 3
  rw [div_self (pow_pos hl _).ne', one_mul] at he
  rw [← he, Chart.tail, ← mul_div_assoc]

theorem profile_top (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y x : Torus) :
    ‖profile l r K ξ y x‖ ≤ valueTailCost greenCost := by
  refine (profile_tail hl hr hr' hK hξ y x).trans ?_
  have hs := div_nonneg (flatDist_nonneg x y) hl.le
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (le_add_of_nonneg_right hs) _)
    value_cost_pos.le

theorem partialSlice_center (u : Slice) (y : Torus) (j : Axis) :
    partialSlice j (fun x => u (x-y)) = fun x => partialSlice j u (x-y) := by
  ext x i
  simp only [partialSlice_apply, sub_eq_add_neg]
  exact congrFun (partialX_translate (fun t => u t i) (-y) j) x

private theorem partialsSlice_center (u : Slice) (y : Torus) (js : List Axis) :
    partialsSlice js (fun x => u (x-y)) = fun x => partialsSlice js u (x-y) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [partialsSlice_cons, ih, partialSlice_center, partialsSlice_cons]

theorem profile_gradient_eq (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (y x : Torus) :
    spatialGradient l⁻¹ (profile l r K ξ y) x =
      l • spatialGradient 1 (periodVelocity (l*r) K ξ) (x-y) := by
  rw [spatialGradient, spatialGradient, inv_inv, inv_one, one_smul]
  congr 1
  ext j : 1
  exact congrFun (partialSlice_center _ _ j) x

theorem profile_gradient_tail (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y x : Torus) :
    ‖spatialGradient l⁻¹ (profile l r K ξ y) x‖ ≤
      gradientTailCost greenCost * r^3 / (r + flatDist x y/l)^4 := by
  have ha := mul_pos hl hr
  have h := (green_comparison ha hr' hK hξ).gradient_tail ha hr' hK hξ (x-y)
  rw [centered_dist] at h
  rw [profile_gradient_eq, norm_smul, Real.norm_of_nonneg hl.le]
  refine (mul_le_mul_of_nonneg_left h hl.le).trans_eq ?_
  have he := tail_scale hl r (flatDist x y) 4
  rw [show l^4 / l^3 = l by field_simp] at he
  rw [mul_left_comm, ← he, Chart.tail, ← mul_div_assoc]

theorem profile_gradient_top (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y x : Torus) :
    ‖spatialGradient l⁻¹ (profile l r K ξ y) x‖ ≤ gradientTailCost greenCost / r := by
  refine (profile_gradient_tail hl hr hr' hK hξ y x).trans ?_
  have hs := div_nonneg (flatDist_nonneg x y) hl.le
  have hc := gradient_cost_pos
  exact (div_le_div_of_nonneg_left (by positivity) (pow_pos hr 4)
    (pow_le_pow_left₀ hr.le (le_add_of_nonneg_right hs) _)).trans_eq (by field_simp)

variable {ι : Type*} {I : Finset ι} {amps rad : ι → ℝ} {center : ι → Torus}
  {dirs : ι → Vec} {z : Slice}

theorem profile_packet_upper (hb : 1 ≤ b) (hl : 0 < l) (hK : K.rOut ≤ 1)
    (hc : valueTailCost greenCost ≤ C) (hcount : I.card ≤ 96)
    (hr : ∀ j ∈ I, 0 < rad j ∧ l * rad j ≤ 1/100)
    (hξ : ∀ j ∈ I, ‖dirs j‖ = 1)
    (hamp : ∀ j ∈ I, 0 ≤ amps j ∧ amps j ≤ C * (τ b)⁻¹)
    (hz : ‖z x‖ ≤ C) :
    ‖packet b l I amps (fun j => profile l (rad j) K (dirs j) (center j)) z x‖ ≤
      (96*C^2+C) * (b^2/l) := by
  refine packet_upper hb hl (value_cost_pos.le.trans hc) hcount hamp ?_ hz
  exact fun j hj => (profile_top hl (hr j hj).1 (hr j hj).2 hK (hξ j hj) (center j) x).trans hc

theorem profile_compensation_core [Scale.Exponents] [DecidableEq ι] {s e d η p : ℝ} {J : Finset ℤ}
    (hb : 1 ≤ b) (hl : 0 < l) (hK : K.rOut ≤ 1/4)
    (hc : valueTailCost greenCost ≤ C) (hsize : 2*loss C/coreFactor ≤ b)
    (hfine : √3 * greenCost 0 * (l/b)^3 ≤ 1/4)
    (hη : 0 < η) (hs : η ≤ 1/16) (he : 1 ≤ e) (hd : min e 1 ≤ d)
    (hp : p ≤ 1/16) (hg : adjacent s ⊆ J) (hcount : I.card ≤ 96)
    (hr : ∀ j ∈ I, l * rad j ≤ 1/100) (hξ : ∀ j ∈ I, ‖dirs j‖ = 1)
    (hamp : ∀ j ∈ I, 0 ≤ amps j ∧ 0 < rad j ∧ amps j * rad j ^ 3 ≤ C * τ b)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → l * separation b ≤ flatDist (center i) (center j))
    (hz : ∀ x, ‖z x‖ ≤ C)
    (hcomp : ∀ j ∈ J, let u := compAmp orbitCount CV (τ b) (fill η e d p) window s j
      0 < u → ∃ i ∈ I, amps i = u ∧ rad i = b⁻¹) :
    ∃ y : Torus, ∀ x, flatDist x y ≤ l/b/4 →
      coreFactor * (b^2/l) ≤
      ‖packet b l I amps (fun j => profile l (rad j) K (dirs j) (center j)) z x‖ := by
  refine compensation_core hb hl (value_cost_pos.le.trans hc) hsize hη hs he hd hp hg hcount
    hamp hsep ?_ hz ?_
  · intro x j hj
    have hrad := (hamp j hj).2.1
    refine (profile_tail hl hrad (hr j hj) (by linarith : K.rOut ≤ 1)
      (hξ j hj) (center j) x).trans ?_
    have hs₀ := div_nonneg (flatDist_nonneg x (center j)) hl.le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
  · intro j hj u hu
    obtain ⟨i, hi, ha, heq⟩ := hcomp j hj hu
    refine ⟨i, hi, ha, fun x hx => profile_core hl (hamp i hi).2.1 (hr i hi)
      hK (hξ i hi) ?_ ?_⟩
    · rwa [heq, ← div_eq_mul_inv]
    · rwa [heq, ← div_eq_mul_inv]

end CriticalNS.Pulse

end Shard_PeriodicPulse
