module

public import CriticalNS.Results.Existence
public import CriticalNS.Results.DampedBumpExample
public import CriticalNS.Results.DampedIntervalProfile
public import CriticalNS.Results.DampedHarmonic
public import CriticalNS.Results.PressureDistribution
public import CriticalNS.Results.RegularityHs

/-!
# Finite-Interval Traces, Exterior Harmonicity, Pressure Recovery, and Fractional Regularity
-/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set
open scoped Real NNReal

variable {E : ℝ → ℝ} {u : Velocity} {T c : ℝ} {K : ℝ≥0}

theorem exists_bump_solution (hT : 0 < T) :
    ∃ u : Velocity, Profile (exampleEnergy T) u ∧ AtRest (u 0) ∧
      energy u (T / 2) = Real.exp (-1) ∧ timeSupport u = Icc (T / 4) (3 * T / 4) ∧
      IsCompact (timeSupport u) ∧ timeSupport u ⊆ Ioo 0 T :=
  bump_example exists_prescribed_energy hT

theorem exists_interval_subtype_solution (hT : 0 ≤ T)
    {e : Icc 0 T → ℝ} (he : ∀ t, 0 ≤ e t) (hK : LipschitzWith K e) (x₀ : Torus) (hc : 0 < c) :
    ∃ (A : ℝ → ℝ) (u : Velocity), LipEnergy A ∧ (∀ t : Icc 0 T, A t = e t) ∧
      Profile A u ∧ SolvesOn (Ioo 0 T) u ∧
      (∀ t : Icc 0 T, energy u t = e t) ∧
      (AtRest (u 0) ↔ e ⟨0, left_mem_Icc.mpr hT⟩ = 0) ∧ IsCompact (timeSupport u) ∧
      (timeSupport u ⊆ Ioo 0 T ↔
        ∃ ε : ℝ, 0 < ε ∧ ∀ t : Icc 0 T, (t : ℝ) < ε ∨ T - ε < t → e t = 0) ∧
      ∀ t : Icc 0 T, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(e t)} :=
  interval_subtype_solution exists_localized_prescribed_energy hT he hK x₀ hc

theorem compact_interval_solution_iff (hT : 0 ≤ T)
    (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hK : LipschitzOnWith K E (Icc 0 T)) :
    (∃ u : Velocity, SolvesOn (Ioo 0 T) u ∧ EqOn (energy u) E (Icc 0 T) ∧
      IsCompact (timeSupport u) ∧ timeSupport u ⊆ Ioo 0 T) ↔ VanishesNearEndpoints T E :=
  compact_interval_iff exists_localized_prescribed_energy hT hE hK

theorem zero_initial_solution_iff (hT : 0 ≤ T)
    (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hK : LipschitzOnWith K E (Icc 0 T)) :
    (∃ u : Velocity, SolvesOn (Ioo 0 T) u ∧ ContinuousLp 2 u ∧
      EqOn (energy u) E (Icc 0 T) ∧ AtRest (u 0)) ↔ E 0 = 0 :=
  zero_initial_iff exists_localized_prescribed_energy hT hE hK

theorem exists_harmonic_localized (hE : LipEnergy E) (x₀ : Torus) {c : ℝ} (hc : 0 < c) :
    ∃ u : Velocity, Profile E u ∧ ∀ t,
      let K := closure {x | flatDist x x₀ < c * √(E t)}
      curlSupport (u t) ⊆ K ∧ ∀ ψ, SmoothScalar ψ → tsupport ψ ⊆ Kᶜ →
        ∀ i, (∫ x, u t x i * laplacianX ψ x ∂dx) = 0 :=
  harmonic_localized exists_localized_prescribed_energy hE x₀ hc

theorem Profile.with_pressure_and_sobolev (h : Profile E u) :
    (∀ φ, Test univ φ → (∫ z, momentumPair u φ z ∂timeSpace univ) +
        pressure univ u (fun t => Fourier.divergenceX (φ t)) = 0) ∧
    ∀ s : ℝ, 0 ≤ s → s < 1 / 2 → Regularity.ContinuousHs s u :=
  ⟨fun _ ht => (h.solves.with_pressure ht).2.2,
    fun _ hs hs' => Regularity.profile_Hs h hs hs'⟩

end CriticalNS
