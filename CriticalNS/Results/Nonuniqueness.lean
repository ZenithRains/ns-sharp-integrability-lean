module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.OpenPos
public import CriticalNS.Foundation.BandMultipliers
public import CriticalNS.Foundation.VectorCalculus
public import CriticalNS.Iteration.GlobalTraces
public import CriticalNS.Iteration.StageLimit
public import CriticalNS.Results.WeakSolutions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localized Sharp Nonuniqueness, Superlevel Tail Rates, and Non-Equimeasurable Continuum

Monograph chapter `CriticalNS.Results.Nonuniqueness` consolidating 6 topological layer sections.
-/

public section
noncomputable section

section Shard_Existence

/-!
# Vorticity-Localized and Smooth Prescribed-Energy Weak Solutions

Instantiates the unified localized convex-integration iteration under standard cubic frequency
growth (`Pace.cubic`), closes the stage-increment series at the origin, and translates spatially
to any center `x₀ ∈ 𝕋³` and any arbitrary positive localization scale `c > 0`.
-/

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

/-! **Vorticity-Localized Prescribed-Energy Weak Solutions**:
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

end Shard_Existence

section Shard_Quantitative

/-!
# Parametric Critical Logarithmic Superlevel Rates and Non-Equimeasurable Continuum

Proves that every critical superlevel growth rate `a > 3 √91` (`≈ 28.6182`, improving on `9 √30 ≈ 49.295`)
on the logarithmic scale `W(R) = √(log R · log log R)` is realized by a vorticity-localized weak
Navier–Stokes solution with prescribed kinetic energy `E(t)` and arbitrary positive localization
radius `c √E(t)`. Deduces the existence of continuum-many (`|ℝ|`) vorticity-localized weak solutions
sharing the same kinetic energy whose spatial velocity fields have pairwise distinct distribution
functions at every positive-energy time (hence are mutually non-equimeasurable under any
volume-preserving rearrangement of `𝕋³`).
-/

namespace CriticalNS

open MeasureTheory Set Filter Scale
open scoped Real Topology ContDiff

variable {E : ℝ → ℝ} {u : Velocity} {a : ℝ}

theorem SuperlevelRate.translate (h : SuperlevelRate E u a) (x₀ : Torus) :
    SuperlevelRate E (fun t x => u t (x - x₀)) a := by
  refine ⟨fun H hH => ?_, fun c hc t ht => ?_⟩
  · filter_upwards [h.upper H hH] with R hR t
    simpa only [sub_eq_add_neg, superlevel_translate] using hR t
  · obtain ⟨r, hr, hb⟩ := h.lower c hc t ht
    exact ⟨r, hr, fun j => by simpa only [sub_eq_add_neg, superlevel_translate] using hb j⟩

theorem SuperlevelRate.bounds (h : SuperlevelRate E u a) (ha : 0 < a) :
    ∃ c H : ℝ, 0 < c ∧ c < H ∧
      (∀ᶠ R : ℝ in atTop, (⨆ t : ℝ, R ^ 3 * superlevel (u t) R) ≤
        Real.exp (H * logWeight R)) ∧
      ∀ t, 0 < E t → ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ j : ℕ, 0 < r j ∧
        Real.exp (c * logWeight (r j)) ≤ (r j) ^ 3 * superlevel (u t) (r j) := by
  refine ⟨a / 2, 2 * a, half_pos ha, by linarith, ?_, h.lower _ (half_lt_self ha)⟩
  filter_upwards [h.upper (2 * a) (by linarith)] with R hR
  exact ciSup_le hR

theorem Scheme.Iterates.superlevel_rate [Scale.Exponents] {w : ℕ → Velocity} {c r K : ℝ} {N : ℕ}
    (hr : 8 + 4 * Scale.shellExp < r) (hK : r + Scale.shellExp < K)
    (h : Scheme.Iterates (Pace.logarithmic r K hr hK) E c N w) (hN : K ≤ (N : ℝ))
    (hE : LipEnergy E) :
    SuperlevelRate E (limitField w) (Slow.tailCoefficient γ₁ K) := by
  set pace := Pace.logarithmic r K hr hK
  have h₀ : pace.slow N := ⟨rfl, hN⟩
  have h₁ := pace.slow_start h₀
  obtain ⟨C, hC, hi⟩ := h.increment_bounds
  have hp := fun t ht => h.peaks hE (t := t) ht
  have he : pace.B N = Slow.B K N := by
    funext n
    simp only [Pace.B, ite_eq_left h₀, pace, Pace.K]
  have hL : pace.L (1 + supEnergy E) γ₁ N = Slow.L (1 + supEnergy E) γ₁ K N := by
    simpa only [pace, Pace.K] using pace.L_slow h₀ (1 + supEnergy E) γ₁
  have hi' : ∀ n, IncrementBounds C (Slow.B K N n)
      (Slow.L (1 + supEnergy E) γ₁ K N n) (m N n) (w n) := fun n => by
    simpa only [← congrFun he n, ← congrFun hL n] using hi n
  rw [he, hL] at hp
  have hK₀ : 0 < K := pace.K_pos
  have hh {r₀ H : ℝ} := Slow.tails (c := r₀) (H := H) h₁ (start_pos hE) γ₁_pos hK₀ hC hi' hp
  have ha := Slow.tailCoefficient_pos γ₁_pos hK₀
  exact ⟨fun _ hH => (hh ha hH).1, fun _ hc => (hh hc (lt_add_one _)).2⟩

/-! **Parametric Critical Superlevel Realization Theorem**:
every critical logarithmic superlevel rate `a > 3 √91` (`= inf 3 √(K / γ₁)` over the 6-parameter
Regime III exponent and radial-shell cone `(α, γ₁, γ₂, σ, ρ_s, shellDecay)` with `γ₁ < 1/7` and
`K > 13`, attained along `α = 2/3 + γ₂/3`, `σ = 2/9`, `ρ_s = 53/126`, `shellDecay → 0⁺`) is realized
by a vorticity-localized weak Navier–Stokes solution with prescribed kinetic energy `E` and
localization radius `c √E(t)` around `x₀` for every `c > 0`. -/
theorem exists_localized_superlevel_rate (hE : LipEnergy E) (x₀ : Torus)
    {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : 3 * √91 < a) :
    ∃ u : Velocity, Profile E u ∧
      (∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(E t)}) ∧
      SuperlevelRate E u a := by
  have h91_pos : (0 : ℝ) < √91 := Real.sqrt_pos.mpr (by norm_num)
  have ha_pos : 0 < a := lt_trans (by positivity) ha
  have hsq91 : (3 * √91) ^ 2 = 819 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 91)]
    norm_num
  have ha_sq : 91 < a ^ 2 / 9 := by
    have h₁ : (3 * √91) ^ 2 < a ^ 2 := sq_lt_sq' (by linarith) ha
    linarith [hsq91]
  have h_lo : 13 / (a ^ 2 / 9) < 1 / 7 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  let g₁ : ℝ := (13 / (a ^ 2 / 9) + 1 / 7) / 2
  have hg₁_pos : 0 < g₁ := by
    have : 0 < 13 / (a ^ 2 / 9) := div_pos (by norm_num) (by linarith)
    unfold g₁; linarith
  have hg₁_gt : 13 / (a ^ 2 / 9) < g₁ := by unfold g₁; linarith
  have hg₁_lt : g₁ < 1 / 7 := by unfold g₁; linarith
  let g₂ : ℝ := (g₁ + 1 / 7) / 2
  have hg₂_gt : g₁ < g₂ := by unfold g₂; linarith
  have hg₂_lt : g₂ < 1 / 7 := by unfold g₂; linarith
  let K : ℝ := g₁ * (a ^ 2 / 9)
  have hK13 : 13 < K := by
    unfold K
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < a ^ 2 / 9)).mp hg₁_gt
    linarith
  let q : ℝ := min 1 ((K - 13) / 10)
  have hq_pos : 0 < q := lt_min zero_lt_one (by linarith)
  have hq_le : q ≤ 1 := min_le_left _ _
  have hq_K : 13 + 5 * q < K := by
    have hq' : q ≤ (K - 13) / 10 := min_le_right _ _
    linarith
  let _ : Scale.Exponents := {
    α := 2 / 3 + g₂ / 3
    γ₁ := g₁
    γ₂ := g₂
    σ := 2 / 9
    ρ_s := 53 / 126
    shellDecay := q
    half_lt_α := by linarith
    α_le_commutator := le_rfl
    γ₁_pos := hg₁_pos
    γ₁_lt_γ₂ := hg₂_gt
    three_γ₂_lt_two_σ := by linarith
    cone_lt := by linarith
    σ_lt_half := by norm_num
    γ₂_add_three_σ_lt := by linarith
    γ₁_add_two_ρ_s_lt := by linarith
    quarter_lt_ρ_s := by norm_num
    shellDecay_pos := hq_pos
    shellDecay_le_one := hq_le
  }
  have hse : Scale.shellExp = 1 + q := rfl
  let r : ℝ := ((8 + 4 * Scale.shellExp) + (K - Scale.shellExp)) / 2
  have hr : 8 + 4 * Scale.shellExp < r := by unfold r; rw [hse]; linarith
  have hK : r + Scale.shellExp < K := by unfold r; rw [hse]; linarith
  have hcoeff : Slow.tailCoefficient γ₁ K = a := by
    change 3 * K / √(g₁ * K) = a
    have hprod : g₁ * K = (g₁ * (a / 3)) ^ 2 := by unfold K; ring
    rw [hprod, Real.sqrt_sq (by positivity : 0 ≤ g₁ * (a / 3))]
    unfold K
    field_simp [hg₁_pos.ne', ha_pos.ne']
    ring
  obtain ⟨b, hb, hbc, hs⟩ := small_coefficient (1 + supEnergy E) c hc
  obtain ⟨N, hN, w, hw⟩ :=
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K)).and
      (Scheme.construct (Pace.logarithmic r K hr hK) hE hb hs)).exists
  obtain ⟨hp, hl⟩ := hw.localized hE hb
  obtain ⟨hp', hl'⟩ := hp.at_center hl x₀
  refine ⟨_, hp', fun t => (hl' t).trans (closure_mono ?_), ?_⟩
  · exact fun _ hx => lt_of_lt_of_le hx (mul_le_mul_of_nonneg_right hbc (Real.sqrt_nonneg _))
  · rw [← hcoeff]
    exact (hw.superlevel_rate hr hK hN hE).translate x₀

/-- Distinct critical superlevel rates force distinct spatial velocity distribution functions at
every positive-energy time (hence preclude equimeasurability under any Haar-measure-preserving
rearrangement of `𝕋³`). -/
theorem SuperlevelRate.ne_superlevel {u₁ u₂ : Velocity} {a₁ a₂ t : ℝ}
    (h₁ : SuperlevelRate E u₁ a₁) (h₂ : SuperlevelRate E u₂ a₂)
    (h12 : a₁ < a₂) (ha₂ : 0 ≤ a₁) (ht : 0 < E t) :
    superlevel (u₁ t) ≠ superlevel (u₂ t) := by
  let H : ℝ := (2 * a₁ + a₂) / 3
  let c' : ℝ := (a₁ + 2 * a₂) / 3
  have hH : a₁ < H := by unfold H; linarith
  have hc'_pos : 0 < c' := by unfold c'; linarith
  have hc'_lt : c' < a₂ := by unfold c'; linarith
  have hHc' : H < c' := by unfold H c'; linarith
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (h₁.upper H hH)
  obtain ⟨r, hr, hlow⟩ := h₂.lower c' hc'_lt t ht
  let R_min : ℝ := max R₀ (Real.exp (Real.exp 1) + 1)
  obtain ⟨j, hj⟩ := (hr.eventually (eventually_ge_atTop R_min)).exists
  have hj_R₀ : R₀ ≤ r j := le_trans (le_max_left _ _) hj
  have hj_ee : Real.exp (Real.exp 1) < r j :=
    lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hj)
  have hlog_gt : Real.exp 1 < Real.log (r j) := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_lt_log (Real.exp_pos _) hj_ee
  have hllog_pos : 0 < Real.log (Real.log (r j)) := by
    rw [← Real.log_one]
    exact Real.log_lt_log zero_lt_one (lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hlog_gt)
  have hw_pos : 0 < logWeight (r j) := by
    unfold logWeight
    exact Real.sqrt_pos.mpr (mul_pos (lt_trans (Real.exp_pos _) hlog_gt) hllog_pos)
  have h_up : (r j) ^ 3 * superlevel (u₁ t) (r j) ≤ Real.exp (H * logWeight (r j)) :=
    hR₀ (r j) hj_R₀ t
  have h_lo : Real.exp (c' * logWeight (r j)) ≤ (r j) ^ 3 * superlevel (u₂ t) (r j) :=
    (hlow j).2
  have h_strict : Real.exp (H * logWeight (r j)) < Real.exp (c' * logWeight (r j)) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hHc' hw_pos)
  intro heq
  have : (r j) ^ 3 * superlevel (u₁ t) (r j) < (r j) ^ 3 * superlevel (u₁ t) (r j) := by
    calc (r j) ^ 3 * superlevel (u₁ t) (r j)
        ≤ Real.exp (H * logWeight (r j)) := h_up
      _ < Real.exp (c' * logWeight (r j)) := h_strict
      _ ≤ (r j) ^ 3 * superlevel (u₂ t) (r j) := h_lo
      _ = (r j) ^ 3 * superlevel (u₁ t) (r j) := by rw [heq]
  exact lt_irrefl _ this

/-- Spatial superlevel distribution functions realized at time `t` by vorticity-localized weak
solutions with prescribed energy `E` and localization scale `c` around `x₀`. -/
@[expose] def localizedDistributions (E : ℝ → ℝ) (x₀ : Torus) (c t : ℝ) : Set (ℝ → ℝ) :=
  {f | ∃ u : Velocity, Profile E u ∧
    (∀ s, curlSupport (u s) ⊆ closure {x | flatDist x x₀ < c * √(E s)}) ∧
    f = superlevel (u t)}

/-- **Continuum of Mutually Non-Equimeasurable Vorticity-Localized Solutions**:
for every nonnegative compactly supported Lipschitz kinetic-energy profile `E`, center `x₀ ∈ 𝕋³`,
and localization scale `c > 0`, there exists a continuum-indexed family of vorticity-localized weak
solutions sharing kinetic energy `E` whose spatial distribution functions at every positive-energy
time are pairwise distinct (hence achieve cardinality at least `Cardinal.continuum` even modulo all
volume-preserving rearrangements of `𝕋³`). -/
theorem uncountable_non_equimeasurable_solutions (hE : LipEnergy E) (x₀ : Torus)
    {c : ℝ} (hc : 0 < c) :
    (∃ u : {a : ℝ // 3 * √91 < a} → Velocity,
      (∀ a, Profile E (u a) ∧
        (∀ t, curlSupport (u a t) ⊆ closure {x | flatDist x x₀ < c * √(E t)}) ∧
        SuperlevelRate E (u a) a.1) ∧
      ∀ a₁ a₂, a₁ ≠ a₂ → ∀ t, 0 < E t → superlevel (u a₁ t) ≠ superlevel (u a₂ t)) ∧
    ∀ t, 0 < E t → Cardinal.continuum ≤ Cardinal.mk (localizedDistributions E x₀ c t) := by
  have h91 : (0 : ℝ) < 3 * √91 := by
    have : (0 : ℝ) < √91 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  choose u hu_prof hu_loc hu_rate using
    fun (a : {a : ℝ // 3 * √91 < a}) => exists_localized_superlevel_rate hE x₀ hc a.2
  have hne : ∀ a₁ a₂ : {a : ℝ // 3 * √91 < a}, a₁ ≠ a₂ → ∀ t, 0 < E t →
      superlevel (u a₁ t) ≠ superlevel (u a₂ t) := by
    intro a₁ a₂ h12 t ht
    rcases lt_trichotomy a₁.1 a₂.1 with hlt | heq | hgt
    · exact (hu_rate a₁).ne_superlevel (hu_rate a₂) hlt (le_trans h91.le a₁.2.le) ht
    · exact (h12 (Subtype.ext heq)).elim
    · exact ((hu_rate a₂).ne_superlevel (hu_rate a₁) hgt (le_trans h91.le a₂.2.le) ht).symm
  refine ⟨⟨u, fun a => ⟨hu_prof a, hu_loc a, hu_rate a⟩, hne⟩, fun t ht => ?_⟩
  let lo : ℝ := 4 * √91
  let hi : ℝ := 5 * √91
  have hlo_gt : 3 * √91 < lo := by
    have : (0 : ℝ) < √91 := Real.sqrt_pos.mpr (by norm_num)
    unfold lo; linarith
  have hlo_lt_hi : lo < hi := by
    have : (0 : ℝ) < √91 := Real.sqrt_pos.mpr (by norm_num)
    unfold lo hi; linarith
  let emb : ↥(Icc lo hi) → ↥(localizedDistributions E x₀ c t) := fun x =>
    ⟨superlevel (u ⟨x.1, lt_of_lt_of_le hlo_gt x.2.1⟩ t),
      u ⟨x.1, lt_of_lt_of_le hlo_gt x.2.1⟩,
      hu_prof _, hu_loc _, rfl⟩
  have hinj : Function.Injective emb := by
    intro x y hxy
    by_contra hxy_ne
    have hsub : (⟨x.1, lt_of_lt_of_le hlo_gt x.2.1⟩ : {a : ℝ // 3 * √91 < a}) ≠
        ⟨y.1, lt_of_lt_of_le hlo_gt y.2.1⟩ := fun h =>
      hxy_ne (Subtype.ext (show x.1 = y.1 from congrArg (·.1) h))
    exact hne _ _ hsub t ht (congrArg Subtype.val hxy)
  rw [← Cardinal.mk_Icc_real hlo_lt_hi]
  exact Cardinal.mk_le_of_injective hinj

/-- Concrete localized critical superlevel witness (corollary of `exists_localized_superlevel_rate`). -/
theorem localized_with_superlevel_rate (hE : LipEnergy E) (x₀ : Torus) {c : ℝ} (hc : 0 < c) :
    ∃ u : Velocity, Profile E u ∧
      (∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(E t)}) ∧
      SuperlevelRate E u (4 * √91) := by
  have : (0 : ℝ) < √91 := Real.sqrt_pos.mpr (by norm_num)
  exact exists_localized_superlevel_rate hE x₀ hc (by linarith)

/-- Quantitative near-weak-`L³` two-sided superlevel bounds for smooth prescribed energy. -/
theorem exists_quantitative_superlevel_bounds (E : ℝ → ℝ) (he : ∀ t, 0 ≤ E t)
    (hs : ContDiff ℝ ∞ E) (hc : HasCompactSupport E) :
    ∃ u : Velocity, Profile E u ∧ ∃ c H : ℝ, 0 < c ∧ c < H ∧
      (∀ᶠ R : ℝ in atTop, (⨆ t : ℝ, R ^ 3 * superlevel (u t) R) ≤
        Real.exp (H * logWeight R)) ∧
      ∀ t, 0 < E t → ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ j : ℕ, 0 < r j ∧
        Real.exp (c * logWeight (r j)) ≤ (r j) ^ 3 * superlevel (u t) (r j) := by
  obtain ⟨u, hu, _, hr⟩ := localized_with_superlevel_rate (.of_smooth he hs hc) 0 zero_lt_one
  have h91 : (0 : ℝ) < 4 * √91 := by
    have : (0 : ℝ) < √91 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  exact ⟨u, hu, hr.bounds h91⟩

end CriticalNS

end Shard_Quantitative

section Shard_UncountableProfiles

/-! Translation orbits of nontrivial solutions, comparing `L²(𝕋³)` equivalence classes at a fixed positive-energy time so null-set modifications are not double-counted. -/

namespace CriticalNS

open MeasureTheory Set Filter CriticalNS.Fourier UnitAddTorus
open scoped Topology ENNReal ContDiff

variable {f g : Slice} {E : ℝ → ℝ} {u : Velocity} {t : ℝ} {k : Axis → ℤ}

theorem Fourier.sliceCoeff_ae (h : f =ᵐ[dx] g) (k : Axis → ℤ) :
    sliceCoeff f k = sliceCoeff g k := by
  funext i
  rw [sliceCoeff,sliceCoeff,mFourierCoeff_eq_integral_dx,mFourierCoeff_eq_integral_dx]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

theorem Fourier.nonzero_mode (hf : MemLp f 2 dx) (hm : (∫ x, f x ∂dx) = 0)
    (he : 0 < ∫ x, ‖f x‖^2 ∂dx) :
    ∃ k : Axis → ℤ, k ≠ 0 ∧ ∃ i : Axis, sliceCoeff f k i ≠ 0 := by
  by_contra! h
  have hz (i : Axis) : sliceCoeff f 0 i = 0 := by
    let P : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
    have hi : (∫ x, f x i ∂dx) = 0 := by
      change (∫ x, P (f x) ∂dx) = 0
      rw [P.integral_comp_comm (hf.integrable (by norm_num)),hm,map_zero]
    rw [sliceCoeff,mFourierCoeff_zero_frequency,hi,Complex.ofReal_zero]
  have hs : modeEnergy f = 0 := by
    funext k
    have hk (i : Axis) : sliceCoeff f k i = 0 := by
      by_cases h₀ : k = 0
      · exact h₀ ▸ hz i
      exact h k h₀ i
    simp [modeEnergy,hk]
  have hn := hasSum_modeEnergy hf
  rw [hs] at hn
  exact he.ne' (hn.unique hasSum_zero)

theorem Fourier.exists_phase_ne_one (hk : k ≠ 0) : ∃ a : Torus, mFourier k a ≠ 1 := by
  by_contra! h
  have he : mFourier k = mFourier 0 := by
    rw [mFourier_zero]
    exact ContinuousMap.ext h
  have hi := mFourierCoeff_mFourier k k
  rw [he,mFourierCoeff_mFourier] at hi
  simp [hk] at hi

@[expose] def translatedL2 (f : Slice) (hf : MemLp f 2 dx) (a : Torus) : Lp Vec 2 dx :=
  (hf.comp_measurePreserving (dx_translate a)).toLp (fun x => f (x+a))

theorem translatedL2_ae (hf : MemLp f 2 dx) (a : Torus) :
    ⇑(translatedL2 f hf a) =ᵐ[dx] fun x => f (x+a) :=
  (hf.comp_measurePreserving (dx_translate a)).coeFn_toLp

theorem sliceCoeff_translatedL2 (hf : MemLp f 2 dx) (a : Torus) (k : Axis → ℤ) (i : Axis) :
    sliceCoeff (translatedL2 f hf a) k i = mFourier k a * sliceCoeff f k i := by
  rw [sliceCoeff_ae (translatedL2_ae hf a)]
  exact mFourierCoeff_translate (fun x => (f x i : ℂ)) a k

theorem continuum_le_translation_orbit (hf : MemLp f 2 dx) (hm : (∫ x, f x ∂dx) = 0)
    (he : 0 < ∫ x, ‖f x‖^2 ∂dx) :
    Cardinal.continuum ≤ Cardinal.mk (range (translatedL2 f hf)) := by
  obtain ⟨k,hk,i,hi⟩ := nonzero_mode hf hm he
  obtain ⟨a,ha⟩ := exists_phase_ne_one hk
  let z := sliceCoeff f k i
  let g : Torus → ℝ := fun a => ‖mFourier k a * z - z‖
  have hg : Continuous g := (((mFourier k).continuous.mul continuous_const).sub continuous_const).norm
  have h₀ : g 0 = 0 := by
    have hp : mFourier k 0 = 1 := by simp [mFourier,fourier_apply]
    simp [g,hp]
  have h₁ : g 0 < g a := by
    rw [h₀]
    exact norm_sub_pos_iff.mpr (fun h => ha (mul_right_cancel₀ hi (h.trans (one_mul _).symm)))
  let F : Lp Vec 2 dx → ℝ := fun v => ‖sliceCoeff v k i - z‖
  have hI : Icc (g 0) (g a) ⊆ F '' range (translatedL2 f hf) := by
    refine (intermediate_value_univ 0 a hg).trans ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨_,mem_range_self x,by simp only [F,g,z,sliceCoeff_translatedL2]⟩
  rw [← Cardinal.mk_Icc_real h₁]
  exact (Cardinal.mk_le_mk_of_subset hI).trans Cardinal.mk_image_le

/-! Set of `L²(𝕋³)` spatial-slice equivalence classes attained at time `t` by solutions with energy `E`. -/
@[expose] def profileSlices (E : ℝ → ℝ) (t : ℝ) : Set (Lp Vec 2 dx) :=
  {f | ∃ u : Velocity, Profile E u ∧ ⇑f =ᵐ[dx] u t}

theorem Profile.continuum_slices (h : Profile E u) (ht : 0 < E t) :
    Cardinal.continuum ≤ Cardinal.mk (profileSlices E t) := by
  have he : 0 < energy u t := (h.energy_eq t).symm ▸ ht
  refine (continuum_le_translation_orbit (h.memLp_two t) (h.mean_zero t) he).trans
    (Cardinal.mk_le_mk_of_subset ?_)
  rintro _ ⟨a,rfl⟩
  exact ⟨_,h.translate a,translatedL2_ae (h.memLp_two t) a⟩

theorem Profile.uncountable_slices (h : Profile E u) (ht : 0 < E t) :
    Uncountable ↥(profileSlices E t) := by
  rw [← not_countable_iff,countable_coe_iff,← Cardinal.le_aleph0_iff_set_countable]
  exact (Cardinal.aleph0_lt_continuum.trans_le (h.continuum_slices ht)).not_ge

theorem exists_uncountable_slices (he : ∀ s, 0 ≤ E s)
    (hs : ContDiff ℝ ∞ E) (hc : HasCompactSupport E) (hne : E ≠ 0) :
    ∃ t : ℝ, 0 < E t ∧ Uncountable ↥(profileSlices E t) := by
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hne
  have hp : 0 < E t := (he _).lt_of_ne ht.symm
  obtain ⟨_,hu⟩ := exists_prescribed_energy E he hs hc
  exact ⟨t,hp,hu.uncountable_slices hp⟩

theorem uncountable_slices_of_positive (he : LipEnergy E) (ht : 0 < E t) :
    Uncountable ↥(profileSlices E t) := by
  obtain ⟨_,hu,_⟩ := exists_localized_prescribed_energy E he 0 zero_lt_one
  exact hu.uncountable_slices ht

end CriticalNS

end Shard_UncountableProfiles

section Shard_TranslationOrbit

/-! Translation-and-scaling orbits; allowing simultaneous velocity rescaling and spatial translation makes the single-time slice orbit a compact path-connected set. -/
namespace CriticalNS

open MeasureTheory Set Filter
open scoped Real ENNReal RealInnerProductSpace Topology


variable {T : Type*} [TopologicalSpace T] {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : T → Torus}
    {v : T → Slice} {u : Velocity} {E : ℝ → ℝ} {f : Slice} {t : ℝ}

theorem continuous_translation_family (hp : p ≠ ∞) (hv : ∀ z, MemLp (v z) p dx)
    (hc : Continuous fun z => (hv z).toLp (v z)) (ha : Continuous a) :
    Continuous fun z => ((hv z).comp_measurePreserving (dx_translate (a z))).toLp
      (fun x => v z (x+a z)) := by
  let _ : dx.Regular := by unfold dx; infer_instance
  let g : T → C(Torus, Torus) := fun z => ⟨fun x => x+a z, continuous_id.add continuous_const⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (continuous_snd.add (ha.comp continuous_fst))
  exact hc.compMeasurePreservingLp hg (fun z => dx_translate (a z)) hp

theorem translatedL2_continuous (hf : MemLp f 2 dx) : Continuous (translatedL2 f hf) :=
  continuous_translation_family (v := fun _ => f) (a := id) (by norm_num)
    (fun _ => hf) continuous_const continuous_id

theorem Profile.translatedL2_joint (hu : Profile E u) :
    Continuous fun z : ℝ × Torus => translatedL2 (u z.1) (hu.memLp_two z.1) z.2 := by
  have hc : Continuous fun t => (hu.memLp_two t).toLp (u t) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    apply tendsto_iff_edist_tendsto_0.mpr
    simpa only [Lp.edist_toLp_toLp, ENNReal.ofReal_ofNat] using
      (hu.continuous_lp 2 (by norm_num) (by norm_num)).2 t
  exact continuous_translation_family (v := fun z : ℝ × Torus => u z.1)
    (a := Prod.snd) (by norm_num : (2:ℝ≥0∞) ≠ ∞) (fun z => hu.memLp_two z.1)
    (hc.comp continuous_fst) continuous_snd

theorem Profile.translation_orbit (hu : Profile E u) (ht : 0 < E t) :
    let S := range (translatedL2 (u t) (hu.memLp_two t))
    S ⊆ profileSlices E t ∧ IsCompact S ∧ IsPathConnected S ∧
      Cardinal.continuum ≤ Cardinal.mk S := by
  have hc := translatedL2_continuous (hu.memLp_two t)
  have he : 0 < energy u t := (hu.energy_eq t).symm ▸ ht
  refine ⟨?_,isCompact_range hc,isPathConnected_range hc,
    continuum_le_translation_orbit (hu.memLp_two t) (hu.mean_zero t) he⟩
  rintro _ ⟨a,rfl⟩
  exact ⟨_,hu.translate a,translatedL2_ae (hu.memLp_two t) a⟩

end CriticalNS

end Shard_TranslationOrbit

section Shard_Applications

/-!
# Finite-Interval Traces, Exterior Harmonicity, Pressure Recovery, and Fractional Regularity
-/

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

end Shard_Applications

section Shard_PeriodicApplication

/-! Distinct weak solutions on `[0, T]` with zero initial and terminal traces, sharing membership in `C([0, T]; L^q(𝕋³))` for all `1 ≤ q < 3`. -/

namespace CriticalNS

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real ContDiff

variable {u : Velocity} {q T : ℝ}

theorem ContinuousLp.as_path (hu : ContinuousLp q u) [Fact (1 ≤ ENNReal.ofReal q)]
    (J : Set ℝ) :
    ∃ a : C(J, Lp Vec (ENNReal.ofReal q) dx), ∀ t : J, ⇑(a t) =ᵐ[dx] u t := by
  have h : Continuous (fun t => (hu.memLp t).toLp (u t)) := by
    refine continuous_iff_continuousAt.mpr fun t => tendsto_iff_edist_tendsto_0.mpr ?_
    simpa only [Lp.edist_toLp_toLp] using hu.tendsto t
  exact ⟨⟨_,h.comp continuous_subtype_val⟩,fun t => (hu.memLp t).coeFn_toLp⟩

theorem bump_positive_on (hT : 0 < T) (hu : Profile (exampleEnergy T) u)
    {t : ℝ} (ht : t ∈ Ioo (T/4) (3*T/4)) :
    0 < energy u t ∧ ¬ AtRest (u t) := by
  have h : exampleEnergy T t ≠ 0 := by
    rw [← Function.mem_support,exampleEnergy_support hT]
    exact ht
  rw [hu.energy_eq t,hu.rest_iff]
  exact ⟨lt_of_le_of_ne (exampleEnergy_nonneg T t) (Ne.symm h),h⟩

theorem bump_violates_trace (hT : 0 < T) (hu : Profile (exampleEnergy T) u)
    (h₀ : AtRest (u 0)) {D : ℝ → ℝ}
    (hD : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ D t) :
    ¬ ∀ᵐ t ∂volume.restrict (Ioo 0 T), energy u t + D t ≤ energy u 0 := by
  intro h
  have he := (energy_eq_zero_iff (hu.memLp_two 0)).mpr h₀
  have hsub : Ioo (T/4) (3*T/4) ⊆ Ioo 0 T :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have : NeZero (volume.restrict (Ioo (T/4) (3*T/4))) :=
    ⟨mt Measure.restrict_eq_zero.mp
      (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (by linarith))).ne'⟩
  obtain ⟨t,⟨ht,hd⟩,hm⟩ := ((ae_restrict_of_ae_restrict_of_subset hsub
    (h.and hD)).and (ae_restrict_mem measurableSet_Ioo)).exists
  linarith [(bump_positive_on hT hu hm).1]

/-- Zero-trace nonuniqueness on `[0, T]` and failure of the energy inequality from the initial
trace (applicable both with `D` as cumulative dissipation and with `D = 0`). -/
theorem periodic_zero_trace_pair (hT : 0 < T) :
    ∃ u v : Velocity, SolvesOn (Ioo 0 T) u ∧ SolvesOn (Ioo 0 T) v ∧
      AtRest (u 0) ∧ AtRest (v 0) ∧ AtRest (u T) ∧ AtRest (v T) ∧
      (∀ (q : ℝ) (_hq : 1 ≤ q), q < 3 →
        letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal _hq⟩
        ∃ a b : C(Icc 0 T, Lp Vec (ENNReal.ofReal q) dx),
          (∀ t, ⇑(a t) =ᵐ[dx] u t) ∧ (∀ t, ⇑(b t) =ᵐ[dx] v t) ∧
          ∀ t : Icc 0 T, (t : ℝ) ∈ Ioo (T/4) (3*T/4) → a t ≠ b t) ∧
      (∀ t ∈ Ioo (T/4) (3*T/4), ¬ (u t =ᵐ[dx] v t)) ∧
      (∀ D : ℝ → ℝ, (∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ D t) →
        ¬ ∀ᵐ t ∂volume.restrict (Ioo 0 T), energy u t + D t ≤ energy u 0) := by
  obtain ⟨u,hu,h₀,_⟩ := exists_bump_solution hT
  have hrest : AtRest (u T) := by
    rw [hu.rest_iff,← not_ne_iff,← Function.mem_support,exampleEnergy_support hT]
    exact fun h => by linarith [h.2]
  refine ⟨u,0,hu.solves.restrict _,solvesOn_zero _,h₀,EventuallyEq.rfl,hrest,EventuallyEq.rfl,
    ?_,fun t ht => (bump_positive_on hT hu ht).2,fun _ => bump_violates_trace hT hu h₀⟩
  intro q hq hq'
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq⟩
  obtain ⟨a,ha⟩ := (hu.continuous_lp q hq hq').as_path (Icc 0 T)
  obtain ⟨b,hb⟩ := (continuousLp_zero q).as_path (Icc 0 T)
  refine ⟨a,b,ha,hb,?_⟩
  intro t ht heq
  apply (bump_positive_on hT hu ht).2
  exact (ha t).symm.trans (heq.symm ▸ hb t : ⇑(a t) =ᵐ[dx] (0 : Velocity) t)

end CriticalNS

end Shard_PeriodicApplication
