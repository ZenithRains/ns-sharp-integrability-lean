module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Critical Spatial Integrability for Three-Dimensional Navier–Stokes Equations

Core geometric, functional-analytic, and distributional PDE definitions on the three-dimensional
flat unit torus `𝕋³ = (ℝ / ℤ)³` equipped with normalized Haar measure `dx`.

This specification module imports only `Mathlib` and defines:
* `SolvesOn I u`: weak distributional solutions of the incompressible unit-viscosity Navier–Stokes
  system `∂_t u - Δu + div(u ⊗ u) + ∇p = 0`, `div u = 0` on `I × 𝕋³`;
* `ContinuousLp`, `ContinuousW1p`, `WeakThree`, and `ContinuousWeakThreeOn`: subcritical
  Lebesgue/Sobolev spaces and the scale-critical weak-`L³` (`L^{3,∞}(𝕋³)`) endpoint;
* `Profile E u`: prescribed kinetic-energy weak solutions in
  `C(ℝ; L^q(𝕋³)) ∩ C(ℝ; W^{1,p}(𝕋³))` (`1 ≤ q < 3`, `1 ≤ p < 3/2`) blowing up in `L^{3,∞}(𝕋³)`
  at every positive-energy time;
* `curlSupport`: distributional spatial vorticity support on `𝕋³`;
* `SuperlevelRate E u a`: exact two-sided critical logarithmic superlevel asymptotics on the
  scale `W(R) = √(log R · log log R)`.
-/

public section
noncomputable section
namespace CriticalNS

open MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal NNReal

/-- Spatial coordinate index `j ∈ {0, 1, 2}`. -/
abbrev Axis := Fin 3

/-- The three-dimensional unit flat torus `𝕋³ = (ℝ / ℤ)³`. -/
abbrev Torus := UnitAddTorus Axis

/-- Three-dimensional Euclidean velocity vector space `ℝ³`. -/
abbrev Vec := EuclideanSpace ℝ Axis

/-- Instantaneous spatial velocity field `𝕋³ → ℝ³`. -/
abbrev Slice := Torus → Vec

/-- Time-indexed spatial velocity field `ℝ → 𝕋³ → ℝ³`. -/
abbrev Velocity := ℝ → Slice

/-- Normalized Haar probability measure on `𝕋³`. -/
@[expose] def dx : Measure Torus := Measure.pi fun _ : Axis => AddCircle.haarAddCircle

/-- Flat Riemannian quotient distance on `𝕋³`. -/
@[expose] def flatDist (x y : Torus) : ℝ := Real.sqrt (∑ j, dist (x j) (y j) ^ 2)

/-- Quotient projection `ℝ³ → 𝕋³`. -/
@[expose] def project (y : Axis → ℝ) : Torus := fun j => (y j : UnitAddCircle)

/-- Directional derivative along the `j`-th coordinate circle on `𝕋³`. -/
@[expose] def partialX (j : Axis) (f : Torus → ℝ) (x : Torus) : ℝ :=
  deriv (fun h : ℝ => f (x + project (Pi.single j h))) 0

/-- Spatial Laplacian `Δ = ∑_{j=1}^3 ∂_j²` on `𝕋³`. -/
@[expose] def laplacianX (f : Torus → ℝ) (x : Torus) : ℝ :=
  ∑ j, partialX j (partialX j f) x

section ScopedNotation
set_option quotPrecheck false

/-- Normalized torus Haar integral `∫ x, f ∂dx`. -/
scoped[CriticalNS] notation "∫𝕋 " x ", " f => ∫ x, f ∂CriticalNS.dx

/-- Real-valued spatial `L^p(𝕋³)` norm `(eLpNorm f p dx).toReal`. -/
scoped[CriticalNS] notation "‖" f "‖_{L[" p "]}" =>
  ENNReal.toReal (MeasureTheory.eLpNorm f p CriticalNS.dx)

/-- Spatial directional derivative `partialX j` on `𝕋³`. -/
scoped[CriticalNS] notation "∂[" j "]" => CriticalNS.partialX j

/-- Spatial Laplacian `laplacianX` on `𝕋³`. -/
scoped[CriticalNS] notation "Δₓ" => CriticalNS.laplacianX

end ScopedNotation

open scoped CriticalNS

/-- Spatially smooth (`C^∞`) scalar function on `𝕋³`. -/
@[expose] def SmoothScalar (ψ : Torus → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun y => ψ (project y))

/-- Smooth space-time test field compactly supported in time inside `I ⊆ ℝ`. -/
structure Test {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I : Set ℝ) (φ : ℝ → Torus → F) : Prop where
  smooth : ContDiff ℝ ∞ (fun z : ℝ × (Axis → ℝ) => φ z.1 (project z.2))
  compact_time : ∃ K : Set ℝ, IsCompact K ∧ K ⊆ I ∧ ∀ t ∉ K, ∀ x, φ t x = 0

/-- Pointwise divergence-free space-time test vector field (`div φ = 0`). -/
@[expose] def SolenoidalTest (φ : Velocity) : Prop :=
  ∀ t x, ∑ i, ∂[i] (fun y => φ t y i) x = 0

/-- Product space-time measure `(dt|_I) ⊗ dx` on `ℝ × 𝕋³`. -/
@[expose] def timeSpace (I : Set ℝ) : Measure (ℝ × Torus) :=
  (volume.restrict I).prod dx

/-- Jointly measurable velocity field belonging to `L²(K × 𝕋³)` on every compact `K ⊆ I`. -/
structure LocalL2 (I : Set ℝ) (u : Velocity) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable (Function.uncurry u) (timeSpace I)
  memLp_compact : ∀ K : Set ℝ, IsCompact K → K ⊆ I → MemLp (Function.uncurry u) 2 (timeSpace K)

/-- Distributional divergence pairing integrand `u · ∇ψ`. -/
@[expose] def divPair (u : Velocity) (ψ : ℝ → Torus → ℝ) (z : ℝ × Torus) : ℝ :=
  ∑ i, u z.1 z.2 i * ∂[i] (ψ z.1) z.2

/-- Weak Navier–Stokes momentum pairing integrand `u · (∂_t φ + Δφ) + (u ⊗ u) : ∇φ`. -/
@[expose] def momentumPair (u φ : Velocity) (z : ℝ × Torus) : ℝ :=
  ∑ i, (u z.1 z.2 i * (deriv (fun t => φ t z.2 i) z.1 +
    Δₓ (fun x => φ z.1 x i) z.2) +
    ∑ j, u z.1 z.2 i * u z.1 z.2 j * ∂[j] (fun x => φ z.1 x i) z.2)

/-- Weak distributional solution of the incompressible unit-viscosity Navier–Stokes equations
on `I × 𝕋³`, with explicit Lebesgue integrability of both test pairings. -/
structure SolvesOn (I : Set ℝ) (u : Velocity) : Prop where
  local_l2 : LocalL2 I u
  div_free : ∀ ψ : ℝ → Torus → ℝ, Test I ψ →
    Integrable (divPair u ψ) (timeSpace I) ∧
    (∫ z, divPair u ψ z ∂timeSpace I) = 0
  momentum : ∀ φ : Velocity, Test I φ → SolenoidalTest φ →
    Integrable (momentumPair u φ) (timeSpace I) ∧
    (∫ z, momentumPair u φ z ∂timeSpace I) = 0

/-- Zero spatial mean at every time `t ∈ ℝ`. -/
@[expose] def MeanZero (u : Velocity) : Prop := ∀ t, (∫𝕋 x, u t x) = 0

/-- Spatial kinetic energy `‖u(t)‖_{L²(𝕋³)}² = ∫_{𝕋³} |u(t, x)|² dx` (twice physical kinetic energy). -/
@[expose] def energy (u : Velocity) (t : ℝ) : ℝ := ∫𝕋 x, ‖u t x‖ ^ 2

/-- Spatial slice vanishing almost everywhere with respect to `dx`. -/
@[expose] def AtRest (f : Slice) : Prop := f =ᵐ[dx] 0

/-- Essential temporal support `closure {t ∈ ℝ | ¬(u(t) = 0 a.e.)}`. -/
@[expose] def timeSupport (u : Velocity) : Set ℝ := closure {t | ¬ AtRest (u t)}

/-- Strong continuity of `t ↦ u(t)` into `L^p(𝕋³; ℝ³)`. -/
structure ContinuousLp (p : ℝ) (u : Velocity) : Prop where
  memLp : ∀ t, MemLp (u t) (ENNReal.ofReal p) dx
  tendsto : ∀ t, Tendsto (fun s => eLpNorm (u s - u t) (ENNReal.ofReal p) dx) (𝓝 t) (𝓝 0)

/-- Spatial distributional partial derivative `g = ∂_j f` on `𝕋³`. -/
@[expose] def WeakPartial (j : Axis) (f g : Slice) : Prop :=
  ∀ i : Axis, ∀ ψ : Torus → ℝ, SmoothScalar ψ →
    (∫𝕋 x, g x i * ψ x) = -(∫𝕋 x, f x i * ∂[j] ψ x)

/-- Strong continuity of `t ↦ u(t)` and all first-order spatial weak partials into `L^p(𝕋³; ℝ³)`. -/
structure ContinuousW1p (p : ℝ) (u : Velocity) : Prop where
  continuous_lp : ContinuousLp p u
  weak_partials : ∀ j : Axis, ∃ g : Velocity, ContinuousLp p g ∧ ∀ t, WeakPartial j (u t) (g t)

/-- Spatial distributional vorticity support `supp(curl f) ⊆ 𝕋³`. -/
@[expose] def curlSupport (f : Slice) : Set Torus :=
  {x | ¬ ∃ U : Set Torus, IsOpen U ∧ x ∈ U ∧
    ∀ ψ : Torus → ℝ, SmoothScalar ψ → tsupport ψ ⊆ U → ∀ i j : Axis,
      (∫𝕋 y, f y j * ∂[i] ψ y) = (∫𝕋 y, f y i * ∂[j] ψ y)}

/-- Strict superlevel measure `|{x ∈ 𝕋³ : |f(x)| > r}|`. -/
@[expose] def superlevel (f : Slice) (r : ℝ) : ℝ := dx.real {x | r < ‖f x‖}

/-- Quantitative weak-`L³` (`L^{3,∞}(𝕋³)`) quasi-norm cube bound `sup_{r > 0} r³ |{|f| > r}| ≤ C`. -/
@[expose] def WeakThreeBound (f : Slice) (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ^ 3 * superlevel f r ≤ C

/-- Membership in the scale-critical Lorentz endpoint space `L^{3,∞}(𝕋³; ℝ³)`. -/
structure WeakThree (f : Slice) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable f dx
  exists_bound : ∃ C : ℝ, WeakThreeBound f C

/-- Canonical `ℝ≥0∞`-valued weak-`L^p` (`L^{p,∞}(μ)`) quasi-seminorm
`‖f‖_{L^{p,∞}(μ)} = sup_{t ≥ 0} t · μ({x : t < ‖f x‖ₑ})^{1 / p.toReal}`. -/
@[expose] def eWeakLpNorm {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (f : α → E) (p : ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < ‖f x‖ₑ} ^ (1 / p.toReal)

section WeakLpNotation
set_option quotPrecheck false

/-- Canonical `ℝ≥0∞`-valued weak-`L³` quasi-seminorm `eWeakLpNorm f 3 dx`. -/
scoped[CriticalNS] notation "‖" f "‖_{L[3,∞]}" => CriticalNS.eWeakLpNorm f 3 CriticalNS.dx

end WeakLpNotation

/-- Membership in the Lorentz weak-`L^p` space `L^{p,∞}(μ)`: strong `μ`-measurability together with
finiteness of the canonical weak-`L^p` quasi-seminorm `eWeakLpNorm f p μ < ⊤`. -/
structure MemWeakLp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (f : α → E) (p : ℝ≥0∞) (μ : Measure α) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable f μ
  eWeakLpNorm_lt_top : eWeakLpNorm f p μ < ⊤

/-- Chebyshev–Markov embedding `L^p(μ) ↪ L^{p,∞}(μ)`: the weak-`L^p` quasi-seminorm is bounded by
`eLpNorm` for every `0 < p < ⊤`. -/
theorem eWeakLpNorm_le_eLpNorm {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {f : α → E} {p : ℝ≥0∞} {μ : Measure α} (hp₀ : p ≠ 0) (hp_top : p ≠ ⊤) :
    eWeakLpNorm f p μ ≤ eLpNorm f p μ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  refine iSup_le fun t => ?_
  by_cases ht : t = 0
  · simp [ht]
  have hsub : μ {x | (t : ℝ≥0∞) < ‖f x‖ₑ} ≤ μ {x | (t : ℝ≥0∞) ≤ ‖f x‖ₑ} :=
    measure_mono fun x (hx : (t : ℝ≥0∞) < ‖f x‖ₑ) => show (t : ℝ≥0∞) ≤ ‖f x‖ₑ from le_of_lt hx
  have hmarkov : (t : ℝ≥0∞) ^ p.toReal * μ {x | (t : ℝ≥0∞) < ‖f x‖ₑ} ≤
      eLpNorm f p μ ^ p.toReal :=
    (mul_le_mul_right hsub _).trans (mul_meas_ge_le_pow_eLpNorm' μ hp₀ hp_top (t : ℝ≥0∞))
  have hpow := ENNReal.rpow_le_rpow hmarkov (one_div_nonneg.mpr hp_pos.le)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at hpow

/-- Every `L^p(μ)` field (`0 < p < ⊤`) belongs to weak `L^{p,∞}(μ)`. -/
theorem _root_.MeasureTheory.MemLp.memWeakLp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {f : α → E} {p : ℝ≥0∞} {μ : Measure α}
    (hf : MemLp f p μ) (hp₀ : p ≠ 0) (hp_top : p ≠ ⊤) :
    MemWeakLp f p μ :=
  ⟨hf.aestronglyMeasurable, (eWeakLpNorm_le_eLpNorm hp₀ hp_top).trans_lt hf.eLpNorm_lt_top⟩

instance dx_isProbabilityMeasure : IsProbabilityMeasure dx := by
  unfold dx
  infer_instance

instance dx_isAddHaarMeasure : Measure.IsAddHaarMeasure dx := by
  unfold dx
  infer_instance

/-- Equivalence between `WeakThree` and the canonical `ENNReal` Lorentz space `MemWeakLp f 3 dx`. -/
theorem weakThree_iff_memWeakLp {f : Slice} :
    WeakThree f ↔ MemWeakLp f 3 dx := by
  have hto3 : (3 : ℝ≥0∞).toReal = 3 := by norm_num
  have hset (t : ℝ≥0) : {x : Torus | (t : ℝ≥0∞) < ‖f x‖ₑ} = {x : Torus | (t : ℝ) < ‖f x‖} := by
    ext x
    simp only [mem_ofPred_eq, eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      coe_nnNorm]
  constructor
  · rintro ⟨hm, C, hC⟩
    refine ⟨hm, ?_⟩
    let M : ℝ := max C 0
    have hM : 0 ≤ M := le_max_right C 0
    have hbound : eWeakLpNorm f 3 dx ≤ ENNReal.ofReal M ^ (1 / 3 : ℝ) := by
      unfold eWeakLpNorm
      rw [hto3]
      refine iSup_le fun t => ?_
      by_cases ht : t = 0
      · simp [ht]
      have ht_real : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
      have hcube : (t : ℝ) ^ 3 * superlevel f (t : ℝ) ≤ M :=
        (hC (t : ℝ) ht_real).trans (le_max_left C 0)
      have henn := ENNReal.ofReal_le_ofReal hcube
      rw [ENNReal.ofReal_mul (by positivity), superlevel, Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top dx _), ENNReal.ofReal_pow ht_real.le,
        ENNReal.ofReal_coe_nnreal, ← hset t] at henn
      have hpow := ENNReal.rpow_le_rpow henn (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 3), ← ENNReal.rpow_ofNat,
        ← ENNReal.rpow_mul, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hpow
    exact hbound.trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) ENNReal.ofReal_lt_top.ne)
  · rintro ⟨hm, hlt⟩
    refine ⟨hm, (eWeakLpNorm f 3 dx ^ (3 : ℝ)).toReal, fun r hr => ?_⟩
    let t : ℝ≥0 := ⟨r, hr.le⟩
    have hle : (t : ℝ≥0∞) * dx {x | (t : ℝ≥0∞) < ‖f x‖ₑ} ^ (1 / 3 : ℝ) ≤ eWeakLpNorm f 3 dx := by
      unfold eWeakLpNorm
      rw [hto3]
      exact le_iSup (fun s : ℝ≥0 => (s : ℝ≥0∞) * dx {x | (s : ℝ≥0∞) < ‖f x‖ₑ} ^ (1 / 3 : ℝ)) t
    have hpow := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 3)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3), ← ENNReal.rpow_mul,
      show (1 / 3 : ℝ) * 3 = 1 by norm_num, ENNReal.rpow_one, hset t,
      show (t : ℝ≥0∞) ^ (3 : ℝ) = ENNReal.ofReal (r ^ 3) by
        rw [ENNReal.rpow_ofNat, ENNReal.ofReal_pow hr.le]
        congr 1
        exact (ENNReal.ofReal_eq_coe_nnreal hr.le).symm] at hpow
    have hfin : eWeakLpNorm f 3 dx ^ (3 : ℝ) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) hlt.ne).ne
    have htr := ENNReal.toReal_mono hfin hpow
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Measure.real_def,
      ← superlevel] at htr

/-- Critical Lebesgue-to-Lorentz embedding `L³(𝕋³) ↪ L^{3,∞}(𝕋³)`. -/
theorem _root_.MeasureTheory.MemLp.weakThree {f : Slice} (hf : MemLp f 3 dx) :
    WeakThree f :=
  weakThree_iff_memWeakLp.mpr (hf.memWeakLp (by norm_num) (by simp))

/-- Strong continuity of `t ↦ u(t)` on `J ⊆ ℝ` with respect to the `L^{3,∞}(𝕋³)` quasi-norm. -/
structure ContinuousWeakThreeOn (J : Set ℝ) (u : Velocity) : Prop where
  weakThree : ∀ t ∈ J, WeakThree (u t)
  tendsto : ∀ t ∈ J, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[J] t, WeakThreeBound (u s - u t) ε

/-- Subcritical prescribed-energy regularity profile below the critical `L³ / W^{1,3/2}` threshold:
global mean-zero weak Navier–Stokes solution tracking kinetic energy `E(t)` with full subcritical
`C_t L^q_x ∩ C_t W^{1,p}_x` regularity (`1 ≤ q < 3`, `1 ≤ p < 3/2`) and pointwise `L^{3,∞}(𝕋³)`
blowup at every positive-energy time. -/
structure Profile (E : ℝ → ℝ) (u : Velocity) : Prop where
  solves : SolvesOn univ u
  mean_zero : MeanZero u
  energy_eq : ∀ t, energy u t = E t
  timeSupport_eq : timeSupport u = tsupport E
  continuous_lp : ∀ q : ℝ, 1 ≤ q → q < 3 → ContinuousLp q u
  continuous_w1p : ∀ p : ℝ, 1 ≤ p → p < 3 / 2 → ContinuousW1p p u
  not_weakThree : ∀ t, 0 < E t → ¬ WeakThree (u t)

/-- Nonnegative compactly supported Lipschitz kinetic-energy profile on `ℝ`. -/
structure LipEnergy (E : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ E t
  compact_support : HasCompactSupport E
  lipschitz : ∃ L : ℝ≥0, LipschitzWith L E

/-- Supremum norm `sup_{t ∈ ℝ} |E(t)|` of an energy profile. -/
@[expose] def supEnergy (E : ℝ → ℝ) : ℝ := ⨆ t : ℝ, |E t|

/-- Critical logarithmic superlevel weight `W(R) = √(log R · log log R)`. -/
@[expose] def logWeight (R : ℝ) : ℝ := Real.sqrt (Real.log R * Real.log (Real.log R))

/-- Exact two-sided critical logarithmic superlevel rate `a` on the weight `logWeight`:
an upper bound uniform in time for all sufficiently large thresholds `R` whenever `H > a`,
and at each positive-energy time `t` a lower bound along a sequence `r_j → ∞` whenever `c < a`. -/
structure SuperlevelRate (E : ℝ → ℝ) (u : Velocity) (a : ℝ) : Prop where
  upper : ∀ H : ℝ, a < H → ∀ᶠ R : ℝ in atTop, ∀ t : ℝ,
    R ^ 3 * superlevel (u t) R ≤ Real.exp (H * logWeight R)
  lower : ∀ c : ℝ, c < a → ∀ t, 0 < E t →
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ j : ℕ, 0 < r j ∧
      Real.exp (c * logWeight (r j)) ≤ (r j) ^ 3 * superlevel (u t) (r j)

end CriticalNS
