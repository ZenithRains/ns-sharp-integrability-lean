module

public import CriticalNS.Uniqueness
public import CriticalNS.Results

/-!
# Overview of the Proof: Critical Spatial Integrability for 3D Navier–Stokes

Together with the standalone Mathlib-only specification [`CriticalNS.Statement`](CriticalNS/Statement.lean),
this module presents a top-to-bottom mathematical tour of the complete formalization in two acts:

* **Act I — Critical Endpoint Uniqueness (`CriticalNS.Uniqueness`)**:
  Proves that weak Navier–Stokes solutions on `(0, T) × 𝕋³` starting from rest (`u(0) = 0` a.e.)
  and strongly continuous on `[0, T]` into the scale-critical Lorentz space `L^{3,∞}(𝕋³)`
  (hence in particular into `L³(𝕋³)` or `W^{1,3/2}(𝕋³)`) vanish almost everywhere on `[0, T]`,
  without assuming zero spatial mean or an energy inequality.
  *Physical isolation*: `CriticalNS.Uniqueness` depends solely on `CriticalNS.Statement` and
  `CriticalNS.Foundation`, with zero coupling to the convex-integration layers.

* **Act II — Unified Vorticity-Localized Convex Integration (`CriticalNS.Scales` – `CriticalNS.Results`)**:
  Constructs subcritical weak solutions realizing arbitrary nonnegative compactly supported
  Lipschitz kinetic-energy profiles `‖u(t)‖_{L²(𝕋³)}² = E(t)` simultaneously in
  `⋂_{1 ≤ q < 3} C(ℝ; L^q(𝕋³)) ∩ ⋂_{1 ≤ p < 3/2} C(ℝ; W^{1,p}(𝕋³))`,
  with distributional spatial vorticity confined to `closure B(x₀, c √E(t))` for **arbitrary**
  `c > 0` and `x₀ ∈ 𝕋³`, while blowing up in `L^{3,∞}(𝕋³)` at every positive-energy time.
  Varying `(α, γ₁, γ₂, σ, ρ_s, shellDecay, r, K)` across the open 8-parameter symbolic exponent and
  radial-shell cone under logarithmic scales `Pace.logarithmic r K` realizes every critical
  superlevel rate `a > 3 √91` (`≈ 28.6182`) on the scale `W(R) = √(log R · log log R)`, producing a
  continuum (`|ℝ|`) of vorticity-localized weak solutions sharing the same kinetic energy whose
  spatial velocity fields are mutually non-equimeasurable at every positive-energy time.
-/

public section
noncomputable section

namespace CriticalNS.Overview

open MeasureTheory Set Filter
open scoped CriticalNS Real ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-!
## Act I. Critical Endpoint Uniqueness in `C([0, T]; L^{3,∞}(𝕋³))`

At the scale-critical spatial threshold `L^{3,∞}(𝕋³)`, the convective nonlinearity `div(u ⊗ u)`
becomes borderline controllable in the homogeneous negative-Sobolev space `Ḣ⁻¹(𝕋³)` without
invoking any energy inequality:

1. **Torus Sobolev Embedding (`W^{1,p}(𝕋³) ↪ L^{3p/(3-p)}(𝕋³)`)**: gives `H¹(𝕋³) ↪ L⁶(𝕋³)` and
   `W^{1,3/2}(𝕋³) ↪ L³(𝕋³) ↪ L^{3,∞}(𝕋³)`.
2. **Endpoint Lorentz–Sobolev Flux Pairing**: dyadic level-set decomposition bounds the trilinear
   convective pairing `|∑_j ∫ ⟨u_j u, g_j⟩ dx| ≤ C_prod · ‖u‖_{L^{3,∞}} · ‖u‖_{L²} · ‖g‖_{H¹}`.
3. **Exact `Ḣ⁻¹(𝕋³)` Energy Equality**: testing the weak momentum equation against frequency-cube
   truncations `P_{≤ n}(-Δ)⁻¹ℙu` mollified in time and passing to `n → ∞` yields the exact identity
   `½ ‖u(t)‖_{Ḣ⁻¹}² + ∫_s^t ‖u(r)‖_{L²}² dr = ½ ‖u(s)‖_{Ḣ⁻¹}² + ∫_s^t ⟨u ⊗ u, ∇(-Δ)⁻¹ℙu⟩ dr`.
4. **Right-Continuity Absorption**: near any rest time `s ∈ [0, T)`, right-continuity in `L^{3,∞}`
   renders `‖u(r)‖_{L^{3,∞}} = ‖u(r) - u(s)‖_{L^{3,∞}}` small enough on `[s, s + δ]` to absorb the
   convective integral into half of the viscous dissipation `∫_s^t ‖u(r)‖_{L²}² dr`.
-/

/-- **Step I.1 (Critical Torus Sobolev Embedding)**: every vector slice `u ∈ W^{1,p}(𝕋³)` (`1 ≤ p < 3`)
with weak partial derivatives `∂[j] u = g j` embeds boundedly into `L^{3p/(3-p)}(𝕋³)`. -/
theorem torus_sobolev_embedding {u : Slice} {g : Axis → Slice} {p : ℝ}
    (hp : 1 ≤ p) (ht : p < 3) (hu : MemLp u (ENNReal.ofReal p) dx)
    (hg : ∀ j, MemLp (g j) (ENNReal.ofReal p) dx) (hd : ∀ j, WeakPartial j u (g j)) :
    ‖u‖_{L[ENNReal.ofReal (3 * p / (3 - p))]} ≤
      ‖u‖_{L[ENNReal.ofReal p]} +
        p / (3 - p) * ∑ j, ‖g j‖_{L[ENNReal.ofReal p]} := by
  have hsum : (∑ j, eLpNorm (g j) (ENNReal.ofReal p) dx) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ => (hg j).eLpNorm_ne_top
  have hfin : eLpNorm u (ENNReal.ofReal p) dx +
      ENNReal.ofReal (p / (3 - p)) * ∑ j, eLpNorm (g j) (ENNReal.ofReal p) dx ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum⟩
  have h := ENNReal.toReal_mono hfin (Sobolev.embedding hp ht hu hg hd)
  rwa [ENNReal.toReal_add hu.eLpNorm_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (zero_le_one.trans hp) (sub_nonneg.mpr ht.le)),
    ENNReal.toReal_sum fun j _ => (hg j).eLpNorm_ne_top] at h

/-- **Step I.2 (Endpoint Lorentz–Sobolev Flux Estimate)**: for `u ∈ L²(𝕋³) ∩ L^{3,∞}(𝕋³)` with
`sup_{r > 0} r³ |{|u| > r}| ≤ C` and an `H¹(𝕋³)` test family `g`, the convective pairing obeys
`|∑_j ∫ ⟨u_j u, g_j⟩ dx| ≤ C_prod · C^{1/3} · ‖u‖_{L²} · ‖g‖_{H¹}`. -/
theorem lorentz_sobolev_flux_pairing {u : Slice} {C : ℝ}
    (hu : MemLp u 2 dx) (hc : WeakThreeBound u C)
    {g : Axis → Slice} (hg : ∀ j : Axis, MemLp (g j) 2 dx)
    {dg : Axis → Axis → Slice} (hdg : ∀ l j : Axis, MemLp (dg l j) 2 dx)
    (hw : ∀ l j : Axis, WeakPartial l (g j) (dg l j)) :
    |∑ j : Axis, ∫𝕋 x, ⟪Regularity.flux u j x, g j x⟫| ≤
      Distribution.productConst * C ^ (1 / 3 : ℝ) * ‖u‖_{L[2]} *
        Real.sqrt ((∑ j : Axis, ‖g j‖_{L[2]} ^ 2) +
          ∑ l : Axis, ∑ j : Axis, ‖dg l j‖_{L[2]} ^ 2) :=
  (Distribution.flux_pairing_le hu hc hg hdg hw).2

/-- **Step I.3 (Exact `Ḣ⁻¹(𝕋³)` Negative-Sobolev Energy Balance)**: any weak solution on `(0, T)`
strongly continuous on `[0, T]` into `L^{3,∞}(𝕋³)` with `u(0) = 0` a.e. satisfies exact `Ḣ⁻¹`
evolution across every closed subinterval `[s, t] ⊆ [0, T]`. -/
theorem negative_sobolev_energy_balance {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    (1 / 2 : ℝ) * negativeNormSq (u t) + (∫ r in s..t, ‖u r‖_{L[2]} ^ 2) =
      (1 / 2 : ℝ) * negativeNormSq (u s) +
        ∫ r in s..t, ∑ j : Axis, ∫𝕋 x, ⟪Regularity.flux (u r) j x, invLapGrad j (u r) x⟫ :=
  CriticalNS.negative_energy_balance hT hu hw h0 hs0 hst htT

/-- **Step I.4 (Endpoint Weak-`L³` Uniqueness from Rest)**: every weak Navier–Stokes solution on
`(0, T) × 𝕋³` belonging to `C([0, T]; L^{3,∞}(𝕋³))` with `u(0) = 0` a.e. vanishes on `[0, T]`. -/
theorem unique_of_continuousWeakThree {T : ℝ} (hT : 0 < T) {u : Velocity}
    (hu : SolvesOn (Ioo 0 T) u) (hw : ContinuousWeakThreeOn (Icc 0 T) u)
    (h0 : AtRest (u 0)) : ∀ t ∈ Icc 0 T, AtRest (u t) :=
  CriticalNS.uniqueness_of_continuous_weakL3 hT hu hw h0

/-- **Critical `C(ℝ; L³(𝕋³))` and `C(ℝ; W^{1,3/2}(𝕋³))` Uniqueness Corollaries**: establish sharpness
of both subcritical nonuniqueness thresholds `q < 3` and `p < 3/2`. -/
theorem unique_of_continuousL3_and_W1_threeHalves {T : ℝ} (hT : 0 < T) :
    (∀ u : Velocity, SolvesOn (Ioo 0 T) u → ContinuousLp 3 u → AtRest (u 0) →
      ∀ t ∈ Icc 0 T, AtRest (u t)) ∧
    (∀ u : Velocity, SolvesOn (Ioo 0 T) u → ContinuousW1p (3 / 2) u → AtRest (u 0) →
      ∀ t ∈ Icc 0 T, AtRest (u t)) :=
  ⟨fun _ hu hc h0 => CriticalNS.unique_of_continuousLp_three hT hu hc h0,
   fun _ hu hc h0 => CriticalNS.unique_of_continuousW1p_three_halves hT hu hc h0⟩

/-!
## Act II. Unified Vorticity-Localized Convex Integration & Non-Equimeasurable Continuum

Below the critical endpoints (`1 ≤ q < 3` and `1 ≤ p < 3/2`), a single `Pace`-parameterized
inductive engine constructs smooth solenoidal approximations `u_n = ∑_{k < n} w_k` over any
admissible symbolic step-exponent configuration `[Scale.Exponents]` (`(α, γ₁, γ₂, σ, ρ_s, shellDecay)`
with `1/2 < α ≤ 2/3 + γ₂/3`, `0 < γ₁ < γ₂`, `3 γ₂ < 2 σ`, `γ₁ + 2 γ₂ < 2 α - 1`, `σ < 1/2`,
`γ₂ + 3 σ < 2 ρ_s`, `γ₁ + 2 ρ_s < 1`, `1/4 < ρ_s`, `0 < shellDecay ≤ 1`):

1. **Initial Rest Stage**: `Stage.initial` starts from zero velocity and residual gap `E(t)`.
2. **Inductive Stage Step**: `Scheme.eventual_stage_step` selects a uniform base threshold `N₀`,
   places periodized traveling Hill spherical vortices along 24-element octahedral `SO(3)` orbits
   disjoint from prior characteristic flow tubes, cancels low-frequency cell misfits via 4D dyadic
   grouped rounding and untruncated damped advection-diffusion corrections, and localizes curl
   inside dynamic radial shells `r(t) ∝ c √E(t)` via nonsingular 3D Bogovskii segment operators.
3. **Subcritical Series Closure**: `Scheme.Iterates.localized` passes kinetic energy, weak PDE
   residuals (`Scheme.stage_residual`), vorticity support, and core `L^{3,∞}` blowup peaks to
   `u = ∑_{n ≥ 0} w_n`.
4. **Cubic Regime (`Pace.cubic`)**: proves unconditional `∀ c > 0` vorticity-localized and smooth
   prescribed-energy nonuniqueness and zero-initial-trace energy-inequality failure.
5. **Logarithmic Regime (`Pace.logarithmic r K`)**: sweeping `(α, γ₁, γ₂, σ, ρ_s, shellDecay, r, K)`
   across the open symbolic cone (`γ₁ ↗ 1/7`, `K ↘ 13`) realizes every critical logarithmic
   superlevel rate `a > 3 √91` and yields a continuum (`|ℝ|`) of mutually non-equimeasurable
   vorticity-localized weak solutions.
-/

/-- **Step II.1 (Initial Rest Stage)**: at generation `n = 0`, the inductive stage state carries
identically zero velocity across all space-time. -/
theorem stage_zero_at_rest [Scale.Exponents] (pace : Pace) {E : ℝ → ℝ} (hE : LipEnergy E)
    (c : ℝ) (N : ℕ) :
    (Scheme.Stage.initial pace hE c N).velocity = 0 :=
  Scheme.Stage.initial_velocity pace hE c N

/-- **Step II.2 (Uniform-Threshold Inductive Stage Advance)**: for any `pace : Pace`, compactly
supported Lipschitz energy `E ≥ 0`, and small localization factor `c √(1 + sup E) < 1/40`, there
exists `N₀` (uniform in generation `n`) such that every `N ≥ N₀` constructs an infinite sequence
of stage increments `Scheme.Iterates pace E c N w` with core concentration peaks and scale-sharp
`L²`, `L^∞`, and `W^{1,p}` bounds. -/
theorem construct_stage_iterates [Scale.Exponents] (pace : Pace) {E : ℝ → ℝ} (hE : LipEnergy E)
    {c : ℝ} (hc : 0 < c) (hsmall : c * √(1 + supEnergy E) < 1 / 40) :
    ∀ᶠ N in atTop, ∃ w : ℕ → Velocity, Scheme.Iterates pace E c N w :=
  Scheme.construct pace hE hc hsmall

/-- **Step II.3 (Localized Subcritical Series Closure)**: the series `u = ∑_{n ≥ 0} w_n` of any
inductive realization `Scheme.Iterates pace E c N w` satisfies `Profile E u` (weak Navier–Stokes
solution, `‖u(t)‖_{L²}² = E(t)`, `C_t L^q ∩ C_t W^{1,p}` for `q < 3`, `p < 3/2`, and
`u(t) ∉ L^{3,∞}(𝕋³)` whenever `E(t) > 0`) with vorticity support inside `closure B(0, c √E(t))`. -/
theorem localized_series_closure [Scale.Exponents] {pace : Pace} {E : ℝ → ℝ} {c : ℝ} {N : ℕ}
    {w : ℕ → Velocity} (h : Scheme.Iterates pace E c N w) (hE : LipEnergy E) (hc : 0 < c) :
    Profile E (limitField w) ∧
      ∀ t, curlSupport (limitField w t) ⊆ closure {x | flatDist x 0 < c * √(E t)} :=
  h.localized hE hc

/-- **Step II.4a (Flagship Vorticity-Localized Nonuniqueness for Arbitrary `c > 0`)**:
instantiating `Pace.cubic` and lifting small-`c` localization via spatial torus rescaling/translation
yields vorticity-localized weak solutions in `closure B(x₀, c √E(t))` for **every** `c > 0`. -/
theorem localized_prescribed_energy (E : ℝ → ℝ) (hE : LipEnergy E)
    (x₀ : Torus) {c : ℝ} (hc : 0 < c) :
    ∃ u : Velocity, Profile E u ∧
      ∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(E t)} :=
  CriticalNS.exists_localized_prescribed_energy E hE x₀ hc

/-- **Step II.4b (Smooth Prescribed Kinetic Energy & Zero-Initial-Trace Nonuniqueness)**:
smooth compactly supported energy profiles `E ∈ C_c^∞(ℝ; [0, ∞))` are realized unconditionally,
producing distinct weak solutions on `(0, T) × 𝕋³` starting and ending at rest in
`⋂_{1 ≤ q < 3} C([0, T]; L^q(𝕋³))` that violate the energy inequality from `t = 0`. -/
theorem smooth_prescribed_energy_and_zero_trace :
    (∀ E : ℝ → ℝ, (∀ t, 0 ≤ E t) → ContDiff ℝ ∞ E → HasCompactSupport E →
      ∃ u : Velocity, Profile E u) ∧
    (∀ {T : ℝ}, 0 < T → ∃ u v : Velocity,
      SolvesOn (Ioo 0 T) u ∧ SolvesOn (Ioo 0 T) v ∧
      AtRest (u 0) ∧ AtRest (v 0) ∧ AtRest (u T) ∧ AtRest (v T) ∧
      ∀ t ∈ Ioo (T / 4) (3 * T / 4), ¬ (u t =ᵐ[dx] v t)) :=
  ⟨CriticalNS.exists_prescribed_energy, fun hT => by
    obtain ⟨u, v, hu, hv, h0u, h0v, hTu, hTv, _, hne, _⟩ := CriticalNS.periodic_zero_trace_pair hT
    exact ⟨u, v, hu, hv, h0u, h0v, hTu, hTv, hne⟩⟩

/-- **Step II.5a (Parametric Critical Logarithmic Superlevel Realization for `∀ a > 3 √91`)**:
instantiating `Pace.logarithmic r K` across the open symbolic exponent and radial-shell cone realizes
every critical superlevel rate `a > 3 √91` on `W(R) = √(log R · log log R)` jointly with `∀ c > 0`
localization. -/
theorem parametric_superlevel_realization {E : ℝ → ℝ} (hE : LipEnergy E) (x₀ : Torus)
    {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : 3 * √91 < a) :
    ∃ u : Velocity, Profile E u ∧
      (∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(E t)}) ∧
      SuperlevelRate E u a :=
  CriticalNS.exists_localized_superlevel_rate hE x₀ hc ha

/-- **Step II.5b (Continuum of Mutually Non-Equimeasurable Vorticity-Localized Solutions)**:
distinct superlevel rates `a₁ ≠ a₂` in `(3 √91, ∞)` force distinct spatial velocity distribution
functions `r ↦ |{|u(t)| > r}|` at every positive-energy time `E(t) > 0`, yielding at least
`Cardinal.continuum` (`|ℝ|`) weak solutions modulo all volume-preserving rearrangements of `𝕋³`. -/
theorem continuum_non_equimeasurable_family {E : ℝ → ℝ} (hE : LipEnergy E) (x₀ : Torus)
    {c : ℝ} (hc : 0 < c) :
    (∃ u : {a : ℝ // 3 * √91 < a} → Velocity,
      (∀ a, Profile E (u a) ∧
        (∀ t, curlSupport (u a t) ⊆ closure {x | flatDist x x₀ < c * √(E t)}) ∧
        SuperlevelRate E (u a) a.1) ∧
      ∀ a₁ a₂, a₁ ≠ a₂ → ∀ t, 0 < E t → superlevel (u a₁ t) ≠ superlevel (u a₂ t)) ∧
    ∀ t, 0 < E t → Cardinal.continuum ≤ Cardinal.mk (localizedDistributions E x₀ c t) :=
  CriticalNS.uncountable_non_equimeasurable_solutions hE x₀ hc

end CriticalNS.Overview
