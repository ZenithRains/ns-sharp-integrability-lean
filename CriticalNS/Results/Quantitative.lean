module

public import CriticalNS.Results.Existence
public import CriticalNS.Iteration.SlowDistribution
public import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Parametric Critical Logarithmic Superlevel Rates and Non-Equimeasurable Continuum

Proves that every critical superlevel growth rate `a > 9 √30` on the logarithmic scale
`W(R) = √(log R · log log R)` is realized by a vorticity-localized weak Navier–Stokes solution
with prescribed kinetic energy `E(t)` and arbitrary positive localization radius `c √E(t)`.
Deduces the existence of continuum-many (`|ℝ|`) vorticity-localized weak solutions sharing the same
kinetic energy whose spatial velocity fields have pairwise distinct distribution functions at every
positive-energy time (hence are mutually non-equimeasurable under any volume-preserving
rearrangement of `𝕋³`).
-/

@[expose] public section
noncomputable section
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
    (hr : 16 < r) (hK : r + 2 < K)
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

/-- **Parametric Critical Superlevel Realization Theorem**:
every critical logarithmic superlevel rate `a > 9 √30` (`= inf 3 √(K / γ₁)` over the admissible
exponent cone `1/2 < α ≤ 2/3`, `0 < γ₁ < γ₂`, `3 γ₂ < 1/5`, `γ₁ + 2 γ₂ < 2 α - 1`, `16 < r`,
`r + 2 < K`) is realized by a vorticity-localized weak Navier–Stokes solution with prescribed
kinetic energy `E` and localization radius `c √E(t)` around `x₀` for every `c > 0`. -/
theorem exists_localized_superlevel_rate (hE : LipEnergy E) (x₀ : Torus)
    {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : 9 * √30 < a) :
    ∃ u : Velocity, Profile E u ∧
      (∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(E t)}) ∧
      SuperlevelRate E u a := by
  have h30_pos : (0 : ℝ) < √30 := Real.sqrt_pos.mpr (by norm_num)
  have ha_pos : 0 < a := lt_trans (by positivity) ha
  have hsq30 : (9 * √30) ^ 2 = 2430 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 30)]
    norm_num
  have ha_sq : 270 < a ^ 2 / 9 := by
    have h₁ : (9 * √30) ^ 2 < a ^ 2 := sq_lt_sq' (by linarith) ha
    linarith [hsq30]
  have h_lo : 18 / (a ^ 2 / 9) < 1 / 15 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  let g₁ : ℝ := (18 / (a ^ 2 / 9) + 1 / 15) / 2
  have hg₁_pos : 0 < g₁ := by
    have : 0 < 18 / (a ^ 2 / 9) := div_pos (by norm_num) (by linarith)
    unfold g₁; linarith
  have hg₁_gt : 18 / (a ^ 2 / 9) < g₁ := by unfold g₁; linarith
  have hg₁_lt : g₁ < 1 / 15 := by unfold g₁; linarith
  let g₂ : ℝ := (g₁ + 1 / 15) / 2
  let _ : Scale.Exponents := {
    α := 2 / 3
    γ₁ := g₁
    γ₂ := g₂
    half_lt_α := by norm_num
    α_le_two_thirds := by norm_num
    γ₁_pos := hg₁_pos
    γ₁_lt_γ₂ := by unfold g₂; linarith
    three_γ₂_lt := by unfold g₂; linarith
    cone_lt := by unfold g₂; linarith
  }
  let K : ℝ := g₁ * (a ^ 2 / 9)
  have hK18 : 18 < K := by
    unfold K
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < a ^ 2 / 9)).mp hg₁_gt
    linarith
  let r : ℝ := (16 + (K - 2)) / 2
  have hr : 16 < r := by unfold r; linarith
  have hK : r + 2 < K := by unfold r; linarith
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
def localizedDistributions (E : ℝ → ℝ) (x₀ : Torus) (c t : ℝ) : Set (ℝ → ℝ) :=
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
    (∃ u : {a : ℝ // 9 * √30 < a} → Velocity,
      (∀ a, Profile E (u a) ∧
        (∀ t, curlSupport (u a t) ⊆ closure {x | flatDist x x₀ < c * √(E t)}) ∧
        SuperlevelRate E (u a) a.1) ∧
      ∀ a₁ a₂, a₁ ≠ a₂ → ∀ t, 0 < E t → superlevel (u a₁ t) ≠ superlevel (u a₂ t)) ∧
    ∀ t, 0 < E t → Cardinal.continuum ≤ Cardinal.mk (localizedDistributions E x₀ c t) := by
  have h30 : (0 : ℝ) < 9 * √30 := by
    have : (0 : ℝ) < √30 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  choose u hu_prof hu_loc hu_rate using
    fun (a : {a : ℝ // 9 * √30 < a}) => exists_localized_superlevel_rate hE x₀ hc a.2
  have hne : ∀ a₁ a₂ : {a : ℝ // 9 * √30 < a}, a₁ ≠ a₂ → ∀ t, 0 < E t →
      superlevel (u a₁ t) ≠ superlevel (u a₂ t) := by
    intro a₁ a₂ h12 t ht
    rcases lt_trichotomy a₁.1 a₂.1 with hlt | heq | hgt
    · exact (hu_rate a₁).ne_superlevel (hu_rate a₂) hlt (le_trans h30.le a₁.2.le) ht
    · exact (h12 (Subtype.ext heq)).elim
    · exact ((hu_rate a₂).ne_superlevel (hu_rate a₁) hgt (le_trans h30.le a₂.2.le) ht).symm
  refine ⟨⟨u, fun a => ⟨hu_prof a, hu_loc a, hu_rate a⟩, hne⟩, fun t ht => ?_⟩
  let lo : ℝ := 10 * √30
  let hi : ℝ := 11 * √30
  have hlo_gt : 9 * √30 < lo := by
    have : (0 : ℝ) < √30 := Real.sqrt_pos.mpr (by norm_num)
    unfold lo; linarith
  have hlo_lt_hi : lo < hi := by
    have : (0 : ℝ) < √30 := Real.sqrt_pos.mpr (by norm_num)
    unfold lo hi; linarith
  let emb : ↥(Icc lo hi) → ↥(localizedDistributions E x₀ c t) := fun x =>
    ⟨superlevel (u ⟨x.1, lt_of_lt_of_le hlo_gt x.2.1⟩ t),
      u ⟨x.1, lt_of_lt_of_le hlo_gt x.2.1⟩,
      hu_prof _, hu_loc _, rfl⟩
  have hinj : Function.Injective emb := by
    intro x y hxy
    by_contra hxy_ne
    have hsub : (⟨x.1, lt_of_lt_of_le hlo_gt x.2.1⟩ : {a : ℝ // 9 * √30 < a}) ≠
        ⟨y.1, lt_of_lt_of_le hlo_gt y.2.1⟩ := fun h =>
      hxy_ne (Subtype.ext (show x.1 = y.1 from congrArg (·.1) h))
    exact hne _ _ hsub t ht (congrArg Subtype.val hxy)
  rw [← Cardinal.mk_Icc_real hlo_lt_hi]
  exact Cardinal.mk_le_of_injective hinj

/-- Concrete localized critical superlevel witness (corollary of `exists_localized_superlevel_rate`). -/
theorem localized_with_superlevel_rate (hE : LipEnergy E) (x₀ : Torus) {c : ℝ} (hc : 0 < c) :
    ∃ u : Velocity, Profile E u ∧
      (∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * √(E t)}) ∧
      SuperlevelRate E u (10 * √30) := by
  have : (0 : ℝ) < √30 := Real.sqrt_pos.mpr (by norm_num)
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
  have h30 : (0 : ℝ) < 10 * √30 := by
    have : (0 : ℝ) < √30 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  exact ⟨u, hu, hr.bounds h30⟩

end CriticalNS
