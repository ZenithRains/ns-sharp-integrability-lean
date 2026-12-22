module

public import CriticalNS.Transport.DampedPhysical
public import CriticalNS.Vortex.TransportTorus

/-!
# 同时使用两个演化时刻的前缀和

中间时刻 σ 决定哪些原子进入求和，并给出输运终点。终值时刻 t
始终保留在权重和热演化输入内。符号和有限求和先于任何范数估计。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Chart CriticalNS.Fourier CriticalNS.Scheme Set PDE.Analysis.ODE

variable {ι δ : Type}

def prefixSolution (L r₀ : ℝ) (v : Velocity) (a b : ℝ) (I : Finset ι)
    (s : ι → ℝ) (ω : ι → ℝ → ℝ) (Y : ι → ℝ → Slice) (σ t : ℝ) : Slice :=
  -(∑ j ∈ I.filter (fun j => s j ≤ σ),
    ω j t • solution L (retained L r₀) (wavelength L) v a b σ (s j) (Y j t))

section Linear

variable (L : ℝ) (J : Finset ι) (ρ : ι → ℝ) (v : Velocity) (a b t s : ℝ)

def solutionLinear : Slice →ₗ[ℝ] Slice where
  toFun := solution L J ρ v a b t s
  map_add' f g := by
    funext x
    unfold solution evolve
    simp only [advect_apply, Pi.add_apply, smul_add]
  map_smul' z f := by
    funext x
    unfold solution evolve
    simp only [advect_apply, Pi.smul_apply, RingHom.id_apply, smul_comm z]

theorem solution_add (f g : Slice) :
    solution L J ρ v a b t s (f + g) =
      solution L J ρ v a b t s f + solution L J ρ v a b t s g :=
  (solutionLinear L J ρ v a b t s).map_add f g

theorem solution_smul (z : ℝ) (f : Slice) :
    solution L J ρ v a b t s (z • f) = z • solution L J ρ v a b t s f :=
  (solutionLinear L J ρ v a b t s).map_smul z f

theorem solution_sum (I : Finset δ) (g : δ → Slice) :
    solution L J ρ v a b t s (∑ j ∈ I, g j) = ∑ j ∈ I, solution L J ρ v a b t s (g j) :=
  map_sum (solutionLinear L J ρ v a b t s) g I

theorem solution_neg (f : Slice) :
    solution L J ρ v a b t s (-f) = -solution L J ρ v a b t s f :=
  map_neg (solutionLinear L J ρ v a b t s) f

end Linear

variable {L r₀ a b σ t s : ℝ} {J : Finset ι} {ρ : ι → ℝ} {v : Velocity}

/-- 两个时间方向均允许端点。演化律本身不需要散度为零。 -/
theorem solution_comp (hL : 0 < L) (hρ : ∀ i ∈ J, 0 < ρ i)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (ht : t ∈ Icc a b) (hσ : σ ∈ Icc a b) (hs : s ∈ Icc a b) (f : Slice) :
    solution L J ρ v a b t σ (solution L J ρ v a b σ s f) = solution L J ρ v a b t s f := by
  have hu : SpatiallySmooth (coarseDrift L J ρ v) (Icc a b) :=
    smooth_family_sum (F := fun i => drift L (velocityBand L (ρ i) v))
      (fun i hi => smooth_drift L
        (smooth_multiplier_of_continuous (finite_bandSymbol (div_pos (hρ i hi) hL)) hv))
  have hpu : PeriodicOn (coarseDrift L J ρ v) (Icc a b) := by
    rw [coarseDrift, bandDrift_eq]
    exact periodic_drift _ _ _
  have hm : SpatiallySmooth (totalEnvelope positiveKernel L J ρ v) (Icc a b) :=
    smooth_family_sum (F := fun i t => physicalEnvelope positiveKernel L (ρ i) v t ∘ wrap)
      (fun i hi => actual_kernel.band_smooth hL (hρ i hi) hv)
  have hpm : PeriodicOn (totalEnvelope positiveKernel L J ρ v) (Icc a b) :=
    periodic_bandEnvelope _ _ _
  obtain ⟨K, hK⟩ := exists_C1_periodic hu hpu
  exact advect_comp (κ := fun r x => fixedDamping * totalEnvelope positiveKernel L J ρ v r x)
    hK.isLipschitzFieldOn (hm.scaled fixedDamping 0).continuousOn hpu
    (hpm.scaled fixedDamping) ht hσ hs f

/-- 同一块先输运到公共时刻 s，再输运到 σ。这里 Y 中的热终值 t 没有变动。 -/
theorem block_transfer (hL : 0 < L) (hρ : ∀ i ∈ J, 0 < ρ i)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hσ : σ ∈ Icc a b) (hs : s ∈ Icc a b) (I : Finset δ)
    {r : δ → ℝ} (hr : ∀ i ∈ I, r i ∈ Icc a b)
    (ω : δ → ℝ → ℝ) (Y : δ → ℝ → Slice) (t : ℝ) :
    (∑ i ∈ I, ω i t • solution L J ρ v a b σ (r i) (Y i t)) =
      solution L J ρ v a b σ s
        (∑ i ∈ I, ω i t • solution L J ρ v a b s (r i) (Y i t)) := by
  rw [solution_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [solution_smul, solution_comp hL hρ hv hσ hs (hr i hi)]

end CriticalNS.Damped
