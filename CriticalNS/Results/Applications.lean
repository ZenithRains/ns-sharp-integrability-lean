module

public import CriticalNS.Results.Existence
public import CriticalNS.Results.DampedBumpExample
public import CriticalNS.Results.DampedIntervalProfile
public import CriticalNS.Results.DampedHarmonic
public import CriticalNS.Results.PressureDistribution
public import CriticalNS.Results.RegularityHs

/-! 第一节例子与推论。闭区间数据保留端点。局域解在旋度支撑外按分布意义调和。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set
open scoped Real NNReal

variable {E : ℝ → ℝ} {u : Velocity} {T c : ℝ} {K : ℝ≥0}

theorem theorem11_bump_example (hT : 0 < T) :
    ∃ u : Velocity, Profile (exampleEnergy T) u ∧ AtRest (u 0) ∧
      energy u (T/2) = Real.exp (-1) ∧ timeSupport u = Icc (T/4) (3*T/4) ∧
      IsCompact (timeSupport u) ∧ timeSupport u ⊆ Ioo 0 T :=
  bump_example theorem11 hT

theorem theorem12_interval_subtype_solution (hT : 0 ≤ T)
    {e : Icc 0 T → ℝ} (he : ∀ t, 0 ≤ e t) (hK : LipschitzWith K e) (x₀ : Torus) (hc : 0 < c) :
    ∃ (A : ℝ → ℝ) (u : Velocity), LipEnergy A ∧ (∀ t : Icc 0 T, A t = e t) ∧
      Profile A u ∧ SolvesOn (Ioo 0 T) u ∧
      (∀ t : Icc 0 T, energy u t = e t) ∧
      (AtRest (u 0) ↔ e ⟨0,left_mem_Icc.mpr hT⟩ = 0) ∧ IsCompact (timeSupport u) ∧
      (timeSupport u ⊆ Ioo 0 T ↔
        ∃ ε : ℝ, 0 < ε ∧ ∀ t : Icc 0 T, (t:ℝ) < ε ∨ T-ε < t → e t = 0) ∧
      ∀ t : Icc 0 T, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(e t)} :=
  interval_subtype_solution theorem12 hT he hK x₀ hc

theorem theorem12_compact_interval_iff (hT : 0 ≤ T)
    (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hK : LipschitzOnWith K E (Icc 0 T)) :
    (∃ u : Velocity, SolvesOn (Ioo 0 T) u ∧ EqOn (energy u) E (Icc 0 T) ∧
      IsCompact (timeSupport u) ∧ timeSupport u ⊆ Ioo 0 T) ↔ VanishesNearEndpoints T E :=
  compact_interval_iff theorem12 hT hE hK

theorem theorem12_zero_initial_iff (hT : 0 ≤ T)
    (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hK : LipschitzOnWith K E (Icc 0 T)) :
    (∃ u : Velocity, SolvesOn (Ioo 0 T) u ∧ ContinuousLp 2 u ∧
      EqOn (energy u) E (Icc 0 T) ∧ AtRest (u 0)) ↔ E 0 = 0 :=
  zero_initial_iff theorem12 hT hE hK

theorem theorem12_harmonic_localized (hE : LipEnergy E) (x₀ : Torus)
    {c : ℝ} (hc : 0 < c) (hsmall : c * √(1+supEnergy E) < 1/40) :
    ∃ u : Velocity, Profile E u ∧ ∀ t,
      let K := closure {x | flatDist x x₀ < c * √(E t)}
      curlSupport (u t) ⊆ K ∧ ∀ ψ, SmoothScalar ψ → tsupport ψ ⊆ Kᶜ →
        ∀ i, (∫ x, u t x i * laplacianX ψ x ∂dx) = 0 :=
  harmonic_localized theorem12 hE x₀ hc hsmall

theorem Profile.with_pressure_and_sobolev (h : Profile E u) :
    (∀ φ, Test univ φ → (∫ z, momentumPair u φ z ∂timeSpace univ) +
        pressure univ u (fun t => Fourier.divergenceX (φ t)) = 0) ∧
    ∀ s : ℝ, 0 ≤ s → s < 1/2 → Regularity.ContinuousHs s u :=
  ⟨fun _ ht => (h.1.with_pressure ht).2.2,
    fun _ hs hs' => Regularity.profile_Hs h hs hs'⟩

end CriticalNS
