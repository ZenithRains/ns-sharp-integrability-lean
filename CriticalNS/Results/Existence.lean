module

public import CriticalNS.Iteration.RateSeries
public import CriticalNS.Iteration.IterateConstruction
public import CriticalNS.Iteration.WeakTimeEquation
public import CriticalNS.Foundation.ProfileTranslate

/-!
# Vorticity-Localized and Smooth Prescribed-Energy Weak Solutions

Instantiates the unified localized convex-integration iteration under standard cubic frequency
growth (`Pace.cubic`), closes the stage-increment series at the origin, and translates spatially
to any center `x₀ ∈ 𝕋³` and any arbitrary positive localization scale `c > 0`.
-/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter
open scoped Real ENNReal Topology ContDiff

namespace Scheme
open Scale
variable [Scale.Exponents] {E : ℝ → ℝ} {c : ℝ} {N : ℕ} {w : ℕ → Velocity}

theorem Iterates.localized {pace : Pace} (h : Iterates pace E c N w)
    (hE : LipEnergy E) (hc : 0 < c) :
    Profile E (limitField w) ∧
      ∀ t, curlSupport (limitField w t) ⊆ closure {x | flatDist x 0 < c * √(E t)} := by
  obtain ⟨C, hC, hi⟩ := h.increment_bounds
  have hd := start_pos hE
  refine pace.localized (G := 10) hi hd γ₁_pos hC hE hc ?_ ?_ ?_ ?_
    (fun _ ht => h.peaks hE ht) ?_
  · intro n t
    obtain ⟨s, hs⟩ := h.stages n
    rw [hs]
    exact s.gap_bound hE t
  · intro n
    obtain ⟨s, hs⟩ := h.stages n
    rw [hs]
    exact s.mean_zero
  · intro n ψ hψ
    obtain ⟨s, hs⟩ := h.stages n
    rw [hs]
    exact s.div hψ
  · intro φ hφ hdiv
    obtain ⟨D, hD, hr⟩ := stage_residual (pace := pace) (c := c) hE hφ hdiv
    refine ⟨D, Eventually.of_forall fun n => ?_⟩
    obtain ⟨s, hs⟩ := h.stages n
    rw [hs]
    exact (hr N n s).trans (mul_le_of_le_one_right
      (mul_nonneg hD (pace.δ_pos hd γ₁ N n).le) (pace.ρ_le_one N n))
  · intro t _
    refine Eventually.of_forall fun n => ?_
    obtain ⟨s, hs⟩ := h.stages n
    rw [hs]
    exact s.localized hc t

theorem centered (E : ℝ → ℝ) (hE : LipEnergy E) (c : ℝ)
    (hc : 0 < c) (hsmall : c * √(1 + supEnergy E) < 1 / 40) :
    ∃ u : Velocity, Profile E u ∧
      ∀ t, curlSupport (u t) ⊆ closure {x | flatDist x 0 < c * √(E t)} := by
  obtain ⟨N, w, hw⟩ := (construct Pace.cubic hE hc hsmall).exists
  exact ⟨limitField w, hw.localized hE hc⟩

end Scheme

/-- **Vorticity-Localized Prescribed-Energy Weak Solutions**:
for every nonnegative compactly supported Lipschitz profile `E`, every center `x₀ ∈ 𝕋³`, and
**every** positive localization scale `c > 0`, there exists a weak Navier–Stokes solution `u`
realizing `Profile E u` whose spatial distributional vorticity support at every time `t ∈ ℝ`
is contained in `closure {x ∈ 𝕋³ | dist(x, x₀) < c √E(t)}`. -/
theorem exists_localized_prescribed_energy (E : ℝ → ℝ) (hE : LipEnergy E)
    (x₀ : Torus) {c : ℝ} (hc : 0 < c) :
    ∃ u : Velocity, Profile E u ∧
      ∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(E t)} := by
  let _ : Scale.Exponents := Scale.Exponents.canonical
  exact localized_of_centered Scheme.centered E hE x₀ hc

/-- **Sharp Subcritical Spatial Integrability for Navier–Stokes Nonuniqueness**:
for every nonnegative smooth compactly supported kinetic-energy profile `E : ℝ → ℝ`, there exists
a mean-zero weak Navier–Stokes solution `u` on `ℝ × 𝕋³` with kinetic energy `‖u(t)‖_{L²}² = E(t)`
belonging to `C(ℝ; L^q(𝕋³)) ∩ C(ℝ; W^{1,p}(𝕋³))` for all `1 ≤ q < 3` and `1 ≤ p < 3/2`, while
failing to belong to weak `L^{3,∞}(𝕋³)` at every positive-energy time `E(t) > 0`. -/
theorem exists_prescribed_energy (E : ℝ → ℝ) (h0 : ∀ t, 0 ≤ E t)
    (hs : ContDiff ℝ ∞ E) (hc : HasCompactSupport E) :
    ∃ u : Velocity, Profile E u := by
  obtain ⟨u, hu, _⟩ := exists_localized_prescribed_energy E (.of_smooth h0 hs hc) 0 zero_lt_one
  exact ⟨u, hu⟩

end CriticalNS
