module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sharp Spatial Integrability for Navier-Stokes Nonuniqueness — Advertised Statements

This standalone Challenge module imports **only Mathlib** and states the four main self-contained
results of Ruiyi Zhang and Xiaoxin Zheng, *Sharp Spatial Integrability for Navier-Stokes
Nonuniqueness* ([Hexagon 2612.03896v1](https://hexagonmath.org/2612.03896v1)):

* `Hexagon.theorem11` (**Theorem 1.1**): existence of unforced distributional Navier-Stokes flows
  on $\mathbb{T}^3 = (\mathbb{R}/\mathbb{Z})^3$ with any prescribed smooth compactly supported
  nonnegative energy $E(t)$, belonging simultaneously to $C(\mathbb{R}; L^q(\mathbb{T}^3))$ for all
  $1 \le q < 3$ and $C(\mathbb{R}; W^{1,p}(\mathbb{T}^3))$ for all $1 \le p < 3/2$, while lying
  outside weak $L^3$ at every time with $E(t) > 0$.
* `Hexagon.theorem12` (**Theorem 1.2**): existence of such flows for any compactly supported
  nonnegative Lipschitz energy $E$ with spatial distributional vorticity support confined at every
  time $t$ to $\overline{B(x_0, c\sqrt{E(t)})}$ whenever $c\sqrt{1 + \|E\|_\infty} < 1/40$.
* `Hexagon.proposition13` (**Proposition 1.3**): critical uniqueness from rest on $[0, T]$ for any
  distributional solution on $(0, T) \times \mathbb{T}^3$ that is strongly continuous from $[0, T]$
  into weak $L^3$, without assuming spatial mean zero, pressure regularity, mild formulations, or
  any energy inequality.
* `Hexagon.proposition42` (**Proposition 4.2**): for any nonnegative smooth compactly supported
  energy $E$, existence of a single solution $u$ with `Profile E u` and constants $0 < c < H$
  (chosen prior to time) satisfying a time-uniform upper bound
  $\sup_t R^3 |\{|u(t)| > R\}| \le \exp(H\sqrt{\log R \log \log R})$ for all sufficiently large
  thresholds $R$, and at each positive-energy time $t$ ($E(t) > 0$) a lower bound
  $\exp(c\sqrt{\log r_j \log \log r_j}) \le r_j^3 |\{|u(t)| > r_j\}|$ along a sequence of
  thresholds $r_j \to \infty$ that may depend on $t$.
-/

@[expose] public section
noncomputable section
namespace Hexagon

open MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal NNReal

/-- The three spatial coordinate axes `{0, 1, 2}`. -/
abbrev Axis := Fin 3

/-- The three-dimensional unit flat torus `𝕋³ = (ℝ / ℤ)³`. -/
abbrev Torus := UnitAddTorus Axis

/-- Three-dimensional Euclidean velocity space `ℝ³` equipped with the standard `ℓ²` norm. -/
abbrev Vec := EuclideanSpace ℝ Axis

/-- A spatial velocity slice `𝕋³ → ℝ³` at a fixed time. -/
abbrev Slice := Torus → Vec

/-- A time-dependent velocity field `ℝ → 𝕋³ → ℝ³` represented by spatial slices at each time. -/
abbrev Velocity := ℝ → Slice

/-- Product of normalized Haar measures on the three unit circles (total volume `1`). -/
def dx : Measure Torus := Measure.pi fun _ : Axis => AddCircle.haarAddCircle

/-- Euclidean quotient metric on the flat torus `𝕋³`. -/
def flatDist (x y : Torus) : ℝ := Real.sqrt (∑ j, dist (x j) (y j) ^ 2)

/-- Quotient projection `ℝ³ → 𝕋³` sending each coordinate to `ℝ / ℤ`. -/
def project (y : Axis → ℝ) : Torus := fun j => (y j : UnitAddCircle)

/-- Directional derivative `∂_{x_j} f(x)` along the `j`-th coordinate circle of `𝕋³`. -/
def partialX (j : Axis) (f : Torus → ℝ) (x : Torus) : ℝ :=
  deriv (fun h : ℝ => f (x + project (Pi.single j h))) 0

/-- Spatial Laplacian `Δf = ∑_{j=1}^3 ∂_{x_j}^2 f` on `𝕋³` applied to smooth scalar test fields. -/
def laplacianX (f : Torus → ℝ) (x : Torus) : ℝ :=
  ∑ j, partialX j (partialX j f) x

/-- Smooth periodic scalar test function on `𝕋³` (`C^∞` when lifted to `ℝ³`). -/
def SmoothScalar (ψ : Torus → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun y => ψ (project y))

/-- Smooth periodic test field on `ℝ × 𝕋³` whose temporal support is contained in a compact subset
`K ⊆ I`. -/
def Test {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I : Set ℝ) (φ : ℝ → Torus → F) : Prop :=
  ContDiff ℝ ∞ (fun z : ℝ × (Axis → ℝ) => φ z.1 (project z.2)) ∧
  ∃ K : Set ℝ, IsCompact K ∧ K ⊆ I ∧ ∀ t ∉ K, ∀ x, φ t x = 0

/-- Pointwise divergence-free (`div φ = 0`) condition for smooth vector test fields. -/
def SolenoidalTest (φ : Velocity) : Prop :=
  ∀ t x, ∑ i, partialX i (fun y => φ t y i) x = 0

/-- Product measure `(dt|_I) ⊗ dx` on `I × 𝕋³`. -/
def timeSpace (I : Set ℝ) : Measure (ℝ × Torus) :=
  (volume.restrict I).prod dx

/-- Joint strong measurability on `I × 𝕋³` and `L²(K × 𝕋³)` integrability on every compact `K ⊆ I`. -/
def LocalL2 (I : Set ℝ) (u : Velocity) : Prop :=
  AEStronglyMeasurable (Function.uncurry u) (timeSpace I) ∧
  ∀ K : Set ℝ, IsCompact K → K ⊆ I → MemLp (Function.uncurry u) 2 (timeSpace K)

/-- Distributional divergence integrand `u · ∇ψ` at space-time point `z = (t, x)`. -/
def divPair (u : Velocity) (ψ : ℝ → Torus → ℝ) (z : ℝ × Torus) : ℝ :=
  ∑ i, u z.1 z.2 i * partialX i (ψ z.1) z.2

/-- Weak momentum integrand `u · (∂_t + Δ)φ + (u ⊗ u) : ∇φ` of `(1.2)` with unit viscosity and
`"(∇φ)_{ij} = ∂_j φ_i"`. -/
def momentumPair (u φ : Velocity) (z : ℝ × Torus) : ℝ :=
  ∑ i, (u z.1 z.2 i * (deriv (fun t => φ t z.2 i) z.1 +
    laplacianX (fun x => φ z.1 x i) z.2) +
    ∑ j, u z.1 z.2 i * u z.1 z.2 j * partialX j (fun x => φ z.1 x i) z.2)

/-- Unforced unit-viscosity distributional Navier-Stokes solution on `I × 𝕋³` (`(1.1)`–`(1.2)`).
Pressure is eliminated by testing against solenoidal vector fields `φ`, and both integrals
explicitly require `Integrable` so non-integrable pairings cannot default to `0`. -/
def SolvesOn (I : Set ℝ) (u : Velocity) : Prop :=
  LocalL2 I u ∧
  (∀ ψ : ℝ → Torus → ℝ, Test I ψ →
    Integrable (divPair u ψ) (timeSpace I) ∧
    (∫ z, divPair u ψ z ∂timeSpace I) = 0) ∧
  (∀ φ : Velocity, Test I φ → SolenoidalTest φ →
    Integrable (momentumPair u φ) (timeSpace I) ∧
    (∫ z, momentumPair u φ z ∂timeSpace I) = 0)

/-- Spatial mean zero `∫_{𝕋³} u(t, x) dx = 0` at every time `t`. -/
def MeanZero (u : Velocity) : Prop := ∀ t, (∫ x, u t x ∂dx) = 0

/-- Normalized kinetic energy `E_u(t) = ∫_{𝕋³} |u(t, x)|² dx` (twice physical kinetic energy). -/
def energy (u : Velocity) (t : ℝ) : ℝ := ∫ x, ‖u t x‖ ^ 2 ∂dx

/-- A spatial velocity slice is at rest if it vanishes `dx`-almost everywhere on `𝕋³`. -/
def AtRest (f : Slice) : Prop := f =ᵐ[dx] 0

/-- Temporal support `supp_t u`: closure in `ℝ` of the times at which `u(t)` is not a.e. zero. -/
def timeSupport (u : Velocity) : Set ℝ := closure {t | ¬ AtRest (u t)}

/-- Strong continuity `u ∈ C(ℝ; L^p(𝕋³))` (`(1.4)`): `u(t) ∈ L^p(𝕋³)` at every `t` and
`‖u(s) - u(t)‖_{L^p} → 0` as `s → t`. -/
def ContinuousLp (p : ℝ) (u : Velocity) : Prop :=
  (∀ t, MemLp (u t) (ENNReal.ofReal p) dx) ∧
  ∀ t, Tendsto (fun s => eLpNorm (u s - u t) (ENNReal.ofReal p) dx) (𝓝 t) (𝓝 0)

/-- Spatial distributional partial derivative `g = ∂_{x_j} f` on `𝕋³` tested componentwise against
all smooth periodic scalar functions `ψ`. -/
def WeakPartial (j : Axis) (f g : Slice) : Prop :=
  ∀ i : Axis, ∀ ψ : Torus → ℝ, SmoothScalar ψ →
    (∫ x, g x i * ψ x ∂dx) = -(∫ x, f x i * partialX j ψ x ∂dx)

/-- Strong Sobolev continuity `u ∈ C(ℝ; W^{1,p}(𝕋³))` (`(1.5)`): both `u` and all three spatial
weak partial derivatives `∂_{x_j} u` belong to `C(ℝ; L^p(𝕋³))`. -/
def ContinuousW1p (p : ℝ) (u : Velocity) : Prop :=
  ContinuousLp p u ∧
  ∀ j : Axis, ∃ g : Velocity, ContinuousLp p g ∧ ∀ t, WeakPartial j (u t) (g t)

/-- Spatial distributional vorticity support `supp curl f ⊆ 𝕋³`: the complement of open sets `U`
on which all antisymmetric pairings `∫ (f_j ∂_i ψ - f_i ∂_j ψ) dx` vanish for `ψ ∈ C^∞_c(U)`. -/
def curlSupport (f : Slice) : Set Torus :=
  {x | ¬ ∃ U : Set Torus, IsOpen U ∧ x ∈ U ∧
    ∀ ψ : Torus → ℝ, SmoothScalar ψ → tsupport ψ ⊆ U → ∀ i j : Axis,
      (∫ y, f y j * partialX i ψ y ∂dx) = (∫ y, f y i * partialX j ψ y ∂dx)}

/-- Strict superlevel measure `|{x ∈ 𝕋³ : |f(x)| > r}|` with respect to `dx`. -/
def superlevel (f : Slice) (r : ℝ) : ℝ := dx.real {x | r < ‖f x‖}

/-- Cube of the weak-`L³` Lorentz quasinorm bounded by `C`: `sup_{r > 0} r³ |{|f| > r}| ≤ C`. -/
def WeakThreeBound (f : Slice) (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ^ 3 * superlevel f r ≤ C

/-- Membership in the spatial Lorentz space `L^{3,∞}(𝕋³)`. -/
def WeakThree (f : Slice) : Prop :=
  AEStronglyMeasurable f dx ∧ ∃ C : ℝ, WeakThreeBound f C

/-- Strong continuity from a time set `J` (in its relative topology) into `L^{3,∞}(𝕋³)` under the
weak-`L³` quasinorm. -/
def ContinuousWeakThreeOn (J : Set ℝ) (u : Velocity) : Prop :=
  (∀ t ∈ J, WeakThree (u t)) ∧
  ∀ t ∈ J, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[J] t, WeakThreeBound (u s - u t) ε

/-- Joint solution profile `(1.3)`–`(1.6)` for prescribed energy `E`: a single mean-zero
distributional Navier-Stokes solution `u` on `ℝ × 𝕋³` realizing `E_u(t) = E(t)`,
`supp_t u = supp E`, `C_t L^q_x` (`1 ≤ q < 3`), `C_t W^{1,p}_x` (`1 ≤ p < 3/2`), and
`u(t) ∉ L^{3,∞}(𝕋³)` whenever `E(t) > 0`. -/
def Profile (E : ℝ → ℝ) (u : Velocity) : Prop :=
  SolvesOn univ u ∧ MeanZero u ∧ (∀ t, energy u t = E t) ∧
  timeSupport u = tsupport E ∧
  (∀ q : ℝ, 1 ≤ q → q < 3 → ContinuousLp q u) ∧
  (∀ p : ℝ, 1 ≤ p → p < 3 / 2 → ContinuousW1p p u) ∧
  ∀ t, 0 < E t → ¬ WeakThree (u t)

/-- Nonnegative compactly supported Lipschitz energy profile `E : ℝ → ℝ`. -/
def LipEnergy (E : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ E t) ∧ HasCompactSupport E ∧ ∃ L : ℝ≥0, LipschitzWith L E

/-- Supremum norm `‖E‖_∞ = sup_{t ∈ ℝ} |E(t)|` (well-defined and finite under `LipEnergy E`). -/
def supEnergy (E : ℝ → ℝ) : ℝ := ⨆ t : ℝ, |E t|

/-- Statement of **Theorem 1.1** (Hexagon 2612.03896v1, page 2). -/
def Theorem11 : Prop :=
  ∀ E : ℝ → ℝ, (∀ t, 0 ≤ E t) → ContDiff ℝ ∞ E → HasCompactSupport E →
    ∃ u : Velocity, Profile E u

/-- Statement of **Theorem 1.2** (Hexagon 2612.03896v1, page 3), with literal open-ball closure
`supp curl u(t) ⊆ closure B(x₀, c √E(t))` (which is empty when `E(t) = 0`). -/
def Theorem12 : Prop :=
  ∀ E : ℝ → ℝ, LipEnergy E → ∀ x₀ : Torus, ∀ c : ℝ, 0 < c →
    c * Real.sqrt (1 + supEnergy E) < 1 / 40 →
    ∃ u : Velocity, Profile E u ∧
      ∀ t, curlSupport (u t) ⊆ closure {x | flatDist x x₀ < c * Real.sqrt (E t)}

/-- Statement of **Proposition 1.3** (Hexagon 2612.03896v1, page 3): uniqueness from rest on
`[0, T]` under strong continuity into `L^{3,∞}(𝕋³)`, requiring the PDE only on `(0, T)`. -/
def Proposition13 : Prop :=
  ∀ T : ℝ, 0 < T → ∀ u : Velocity, SolvesOn (Ioo 0 T) u →
    ContinuousWeakThreeOn (Icc 0 T) u → AtRest (u 0) →
      ∀ t ∈ Icc 0 T, AtRest (u t)

/-- **Theorem 1.1**: smooth prescribed kinetic energy and subcritical `C_t L^q_x ∩ C_t W^{1,p}_x`
regularity below `L³`, outside `L^{3,∞}` at every positive-energy time. -/
theorem theorem11 : Theorem11 := by
  sorry

/-- **Theorem 1.2**: Lipschitz prescribed kinetic energy with spatial distributional vorticity
confined to `closure B(x₀, c √E(t))` at every time `t`. -/
theorem theorem12 : Theorem12 := by
  sorry

/-- **Proposition 1.3**: critical endpoint uniqueness from rest on `[0, T]` for distributional
solutions strongly continuous into weak `L³`. -/
theorem proposition13 : Proposition13 := by
  sorry

/-- **Proposition 4.2**: for nonnegative smooth compactly supported `E`, one solution `u` with
`Profile E u` and constants `0 < c < H` (chosen prior to time) satisfies an upper superlevel bound
`sup_t R³ |{|u(t)| > R}| ≤ exp(H √(log R log log R))` uniform in time for all sufficiently large
thresholds `R`, and at each time `t` with `E(t) > 0` a lower bound
`exp(c √(log r_j log log r_j)) ≤ r_j³ |{|u(t)| > r_j}|` along a sequence of thresholds `r_j → ∞`
that may depend on `t`. -/
theorem proposition42 (E : ℝ → ℝ) (he : ∀ t, 0 ≤ E t) (hs : ContDiff ℝ ∞ E)
    (hc : HasCompactSupport E) :
    ∃ u : Velocity, Profile E u ∧ ∃ c H : ℝ, 0 < c ∧ c < H ∧
      (∀ᶠ R : ℝ in atTop, (⨆ t : ℝ, R^3 * superlevel (u t) R) ≤
        Real.exp (H * Real.sqrt (Real.log R * Real.log (Real.log R)))) ∧
      ∀ t, 0 < E t → ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ j : ℕ, 0 < r j ∧
        Real.exp (c * Real.sqrt (Real.log (r j) * Real.log (Real.log (r j)))) ≤
          (r j)^3 * superlevel (u t) (r j) := by
  sorry

end Hexagon
