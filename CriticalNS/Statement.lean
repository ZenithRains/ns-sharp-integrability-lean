module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Prod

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

@[expose] public section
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
def dx : Measure Torus := Measure.pi fun _ : Axis => AddCircle.haarAddCircle

/-- Flat Riemannian quotient distance on `𝕋³`. -/
def flatDist (x y : Torus) : ℝ := Real.sqrt (∑ j, dist (x j) (y j) ^ 2)

/-- Quotient projection `ℝ³ → 𝕋³`. -/
def project (y : Axis → ℝ) : Torus := fun j => (y j : UnitAddCircle)

/-- Directional derivative along the `j`-th coordinate circle on `𝕋³`. -/
def partialX (j : Axis) (f : Torus → ℝ) (x : Torus) : ℝ :=
  deriv (fun h : ℝ => f (x + project (Pi.single j h))) 0

/-- Spatial Laplacian `Δ = ∑_{j=1}^3 ∂_j²` on `𝕋³`. -/
def laplacianX (f : Torus → ℝ) (x : Torus) : ℝ :=
  ∑ j, partialX j (partialX j f) x

/-- Spatially smooth (`C^∞`) scalar function on `𝕋³`. -/
def SmoothScalar (ψ : Torus → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun y => ψ (project y))

/-- Smooth space-time test field compactly supported in time inside `I ⊆ ℝ`. -/
def Test {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I : Set ℝ) (φ : ℝ → Torus → F) : Prop :=
  ContDiff ℝ ∞ (fun z : ℝ × (Axis → ℝ) => φ z.1 (project z.2)) ∧
  ∃ K : Set ℝ, IsCompact K ∧ K ⊆ I ∧ ∀ t ∉ K, ∀ x, φ t x = 0

/-- Pointwise divergence-free space-time test vector field (`div φ = 0`). -/
def SolenoidalTest (φ : Velocity) : Prop :=
  ∀ t x, ∑ i, partialX i (fun y => φ t y i) x = 0

/-- Product space-time measure `(dt|_I) ⊗ dx` on `ℝ × 𝕋³`. -/
def timeSpace (I : Set ℝ) : Measure (ℝ × Torus) :=
  (volume.restrict I).prod dx

/-- Jointly measurable velocity field belonging to `L²(K × 𝕋³)` on every compact `K ⊆ I`. -/
def LocalL2 (I : Set ℝ) (u : Velocity) : Prop :=
  AEStronglyMeasurable (Function.uncurry u) (timeSpace I) ∧
  ∀ K : Set ℝ, IsCompact K → K ⊆ I → MemLp (Function.uncurry u) 2 (timeSpace K)

/-- Distributional divergence pairing integrand `u · ∇ψ`. -/
def divPair (u : Velocity) (ψ : ℝ → Torus → ℝ) (z : ℝ × Torus) : ℝ :=
  ∑ i, u z.1 z.2 i * partialX i (ψ z.1) z.2

/-- Weak Navier–Stokes momentum pairing integrand `u · (∂_t φ + Δφ) + (u ⊗ u) : ∇φ`. -/
def momentumPair (u φ : Velocity) (z : ℝ × Torus) : ℝ :=
  ∑ i, (u z.1 z.2 i * (deriv (fun t => φ t z.2 i) z.1 +
    laplacianX (fun x => φ z.1 x i) z.2) +
    ∑ j, u z.1 z.2 i * u z.1 z.2 j * partialX j (fun x => φ z.1 x i) z.2)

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
def MeanZero (u : Velocity) : Prop := ∀ t, (∫ x, u t x ∂dx) = 0

/-- Spatial kinetic energy `‖u(t)‖_{L²(𝕋³)}² = ∫_{𝕋³} |u(t, x)|² dx` (twice physical kinetic energy). -/
def energy (u : Velocity) (t : ℝ) : ℝ := ∫ x, ‖u t x‖ ^ 2 ∂dx

/-- Spatial slice vanishing almost everywhere with respect to `dx`. -/
def AtRest (f : Slice) : Prop := f =ᵐ[dx] 0

/-- Essential temporal support `closure {t ∈ ℝ | ¬(u(t) = 0 a.e.)}`. -/
def timeSupport (u : Velocity) : Set ℝ := closure {t | ¬ AtRest (u t)}

/-- Strong continuity of `t ↦ u(t)` into `L^p(𝕋³; ℝ³)`. -/
def ContinuousLp (p : ℝ) (u : Velocity) : Prop :=
  (∀ t, MemLp (u t) (ENNReal.ofReal p) dx) ∧
  ∀ t, Tendsto (fun s => eLpNorm (u s - u t) (ENNReal.ofReal p) dx) (𝓝 t) (𝓝 0)

/-- Spatial distributional partial derivative `g = ∂_j f` on `𝕋³`. -/
def WeakPartial (j : Axis) (f g : Slice) : Prop :=
  ∀ i : Axis, ∀ ψ : Torus → ℝ, SmoothScalar ψ →
    (∫ x, g x i * ψ x ∂dx) = -(∫ x, f x i * partialX j ψ x ∂dx)

/-- Strong continuity of `t ↦ u(t)` and all first-order spatial weak partials into `L^p(𝕋³; ℝ³)`. -/
def ContinuousW1p (p : ℝ) (u : Velocity) : Prop :=
  ContinuousLp p u ∧
  ∀ j : Axis, ∃ g : Velocity, ContinuousLp p g ∧ ∀ t, WeakPartial j (u t) (g t)

/-- Spatial distributional vorticity support `supp(curl f) ⊆ 𝕋³`. -/
def curlSupport (f : Slice) : Set Torus :=
  {x | ¬ ∃ U : Set Torus, IsOpen U ∧ x ∈ U ∧
    ∀ ψ : Torus → ℝ, SmoothScalar ψ → tsupport ψ ⊆ U → ∀ i j : Axis,
      (∫ y, f y j * partialX i ψ y ∂dx) = (∫ y, f y i * partialX j ψ y ∂dx)}

/-- Strict superlevel measure `|{x ∈ 𝕋³ : |f(x)| > r}|`. -/
def superlevel (f : Slice) (r : ℝ) : ℝ := dx.real {x | r < ‖f x‖}

/-- Quantitative weak-`L³` (`L^{3,∞}(𝕋³)`) quasi-norm cube bound `sup_{r > 0} r³ |{|f| > r}| ≤ C`. -/
def WeakThreeBound (f : Slice) (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ^ 3 * superlevel f r ≤ C

/-- Membership in the scale-critical Lorentz endpoint space `L^{3,∞}(𝕋³; ℝ³)`. -/
def WeakThree (f : Slice) : Prop :=
  AEStronglyMeasurable f dx ∧ ∃ C : ℝ, WeakThreeBound f C

/-- Strong continuity of `t ↦ u(t)` on `J ⊆ ℝ` with respect to the `L^{3,∞}(𝕋³)` quasi-norm. -/
def ContinuousWeakThreeOn (J : Set ℝ) (u : Velocity) : Prop :=
  (∀ t ∈ J, WeakThree (u t)) ∧
  ∀ t ∈ J, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[J] t, WeakThreeBound (u s - u t) ε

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
def supEnergy (E : ℝ → ℝ) : ℝ := ⨆ t : ℝ, |E t|

/-- Critical logarithmic superlevel weight `W(R) = √(log R · log log R)`. -/
def logWeight (R : ℝ) : ℝ := Real.sqrt (Real.log R * Real.log (Real.log R))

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
