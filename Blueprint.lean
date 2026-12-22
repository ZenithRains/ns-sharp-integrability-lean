module

public import CriticalNS
public import Architect

/-!
# Interactive Blueprint Milestone Graph for `CriticalNS`

Maps the 31 core mathematical definitions, propositions, lemmas, and theorems of the formalization
onto their kernel-verified Lean 4 declarations across the 8 acyclic monograph layers (69 chapters).
`LeanArchitect` traverses the full Lean kernel environment to infer the exact irreflexive transitive
dependency DAG and sorry-free `\leanok` verification status.
-/

public section

-- ============================================================================
-- Chapter 1 (L1 Foundation): Weak Solutions, Profiles & Torus Fourier Analysis
-- ============================================================================

attribute [blueprint "def:weak-solution"
  (title := "Weak Navier-Stokes Solutions on Time-Torus Domains")
  (latexEnv := "definition")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be a time domain and $\mathbb{T}^3 = (\mathbb{R}/\mathbb{Z})^3$.
  A measurable vector field $u : \mathbb{R} \to \mathbb{T}^3 \to \mathbb{R}^3$ is a weak Navier--Stokes
  solution on $I$ (\texttt{CriticalNS.SolvesOn}) if $u \in L^2_{\mathrm{loc}}(I \times \mathbb{T}^3)$,
  $\int_{I \times \mathbb{T}^3} u \cdot \nabla \psi = 0$ for every smooth compactly supported scalar test
  $\psi$ on $I \times \mathbb{T}^3$, and
  $\int_{I \times \mathbb{T}^3} \bigl(u \cdot (\partial_t \varphi + \Delta \varphi) + (u \otimes u) : \nabla \varphi\bigr) = 0$
  for every smooth compactly supported divergence-free test field $\varphi$ on $I \times \mathbb{T}^3$. -/)]
  CriticalNS.SolvesOn

attribute [blueprint "def:energy-profile"
  (title := "Subcritical Prescribed-Energy Solution Profile")
  (latexEnv := "definition")
  (statement := /-- Given $E : \mathbb{R} \to [0,\infty)$, a velocity field $u$ realizes the subcritical
  profile $\mathrm{Profile}(E, u)$ if $u$ solves the weak Navier--Stokes equations on $\mathbb{R} \times \mathbb{T}^3$,
  has zero spatial mean at every time, satisfies $\int_{\mathbb{T}^3} |u(t,x)|^2\,dx = E(t)$ for all $t \in \mathbb{R}$
  and $\mathrm{supp}_t(u) = \overline{\{t : E(t) \neq 0\}}$, belongs to
  $C(\mathbb{R}; L^q(\mathbb{T}^3)) \cap C(\mathbb{R}; W^{1,p}(\mathbb{T}^3))$ for all $1 \le q < 3$ and $1 \le p < 3/2$,
  and fails to belong to weak $L^{3,\infty}(\mathbb{T}^3)$ at every time $t$ with $E(t) > 0$. -/)]
  CriticalNS.Profile

attribute [blueprint "thm:biot-savart-leray"
  (title := "Periodic Leray Projection and Poisson Regularity on the Torus")
  (latexEnv := "lemma")
  (statement := /-- For every smooth vector field $u$ on $\mathbb{T}^3$, the zero-mean periodic Leray projection
  $\mathbb{P}u = u - \int_{\mathbb{T}^3} u - \nabla(-\Delta)^{-1}(\operatorname{div} u)$ is smooth, divergence-free,
  mean-zero, orthogonal to gradients in $L^2(\mathbb{T}^3)$, and satisfies $\operatorname{curl}(-\Delta)^{-1}\operatorname{curl} u = \mathbb{P}u$. -/)
  (proof := /-- Solves the periodic Poisson equation mode-by-mode on $\mathbb{Z}^3 \setminus \{0\}$ with rapid Fourier decay and differentiates termwise. -/)]
  CriticalNS.Fourier.smooth_leray

attribute [blueprint "thm:lowpass-mollification"
  (title := "Low-Pass Fourier Multiplier Commutation with Weak Partials")
  (latexEnv := "lemma")
  (statement := /-- Let $u, v \in L^1(\mathbb{T}^3; \mathbb{R}^3)$ satisfy $\partial_j u = v$ in the weak distributional sense.
  Every band-limited radial Fourier multiplier $T_m$ with finite symbol $m$ produces smooth fields satisfying
  $\partial_j (T_m u) = T_m v$ classically, with uniform $L^p$ operator bounds via Schwartz Poisson summation. -/)
  (proof := /-- Pairs finite trigonometric syntheses against periodic test functions and exchanges weak differentiation with finite mode summation. -/)]
  CriticalNS.Fourier.FiniteSymbol.vector_weakPartial

-- ============================================================================
-- Chapter 2 (L2 Uniqueness): Critical Endpoint Uniqueness (Proposition 1.3)
-- ============================================================================

attribute [blueprint "thm:critical-sobolev-torus"
  (title := "Sharp Critical Torus Sobolev Embeddings")
  (latexEnv := "lemma")
  (statement := /-- On $\mathbb{T}^3$, every vector field $u \in W^{1,p}(\mathbb{T}^3)$ with $1 \le p < 3$ embeds into
  $L^{3p/(3-p)}(\mathbb{T}^3)$; in particular $W^{1,1}(\mathbb{T}^3) \hookrightarrow L^{3/2}(\mathbb{T}^3)$,
  $W^{1,3/2}(\mathbb{T}^3) \hookrightarrow L^3(\mathbb{T}^3)$, and $H^1(\mathbb{T}^3) \hookrightarrow L^6(\mathbb{T}^3)$. -/)
  (proof := /-- Integrates along one-dimensional coordinate circles centered at the midpoint (\texttt{TorusAxis}), applies the
  Loomis--Whitney product grid inequality on $\mathbb{T}^3$ to obtain $W^{1,1} \hookrightarrow L^{3/2}$, raises smooth
  fields to real powers via norm-power differentiability, and closes on general weak derivatives by low-pass approximation. -/)]
  CriticalNS.Sobolev.embedding

attribute [blueprint "thm:weak-l3-h1-pairing"
  (title := "Weak-$L^3$ by $H^1$ Trilinear Convective Flux Estimate")
  (latexEnv := "proposition")
  (statement := /-- There exists an explicit constant $C_{\mathrm{prod}} > 0$ such that for every $v \in L^2(\mathbb{T}^3) \cap L^{3,\infty}(\mathbb{T}^3)$
  with $\sup_{r > 0} r^3 |\{|v| > r\}| \le C$ and every test field $w \in H^1(\mathbb{T}^3)$,
  \[
    \sum_{j=1}^3 \left|\int_{\mathbb{T}^3} \langle v_j v, w_j \rangle\,dx\right|
    \le C_{\mathrm{prod}}\, C^{1/3}\, \|v\|_{L^2(\mathbb{T}^3)} \Bigl(\|w\|_{L^2}^2 + \|\nabla w\|_{L^2}^2\Bigr)^{1/2}.
  \] -/)
  (proof := /-- Splits $v$ at an optimized threshold via layer-cake integration (\texttt{LayerPower}, \texttt{WeakInterpolation}) and pairs
  low/high pieces against $H^1(\mathbb{T}^3) \hookrightarrow L^6(\mathbb{T}^3)$. -/)]
  CriticalNS.Distribution.flux_pairing_le

attribute [blueprint "thm:h-minus-one-balance"
  (title := "Negative-Sobolev $H^{-1}$ Energy Equality")
  (latexEnv := "proposition")
  (statement := /-- Let $u$ solve the weak Navier--Stokes equations on $(0,T) \times \mathbb{T}^3$ with
  $u \in C([0,T]; L^{3,\infty}(\mathbb{T}^3))$. Then the negative-Sobolev norm square
  $\|u(t)\|_{\dot H^{-1}}^2 = \sum_{k \neq 0} (2\pi|k|)^{-2} |\widehat{\mathbb{P}u}(t,k)|^2$ satisfies for all $0 \le s \le t \le T$:
  \[
    \|u(t)\|_{\dot H^{-1}}^2 - \|u(s)\|_{\dot H^{-1}}^2 + 2 \int_s^t \|\mathbb{P}u(\tau)\|_{L^2}^2\,d\tau
    = 2 \int_s^t \sum_{j=1}^3 \int_{\mathbb{T}^3} \langle u_j u, \partial_j (-\Delta)^{-1}\mathbb{P}u \rangle\,dx\,d\tau.
  \] -/)
  (proof := /-- Tests the weak momentum equation against finite frequency-cube truncations $P_{\le n}(-\Delta)^{-1}\mathbb{P}u$
  smoothed in time (\texttt{IntervalEvolution}) and passes to $n \to \infty$ using uniform $L^{12/5}$ and $H^1 \hookrightarrow L^6$ bounds. -/)]
  CriticalNS.negative_energy_balance

attribute [blueprint "thm:proposition-1-3"
  (title := "Proposition 1.3: Endpoint Weak-$L^3$ Uniqueness from Rest")
  (latexEnv := "proposition")
  (statement := /-- Let $T > 0$ and let $u$ be a weak Navier--Stokes solution on $(0,T) \times \mathbb{T}^3$ belonging to
  $C([0,T]; L^{3,\infty}(\mathbb{T}^3))$ with $u(0) = 0$ almost everywhere. Without assuming zero spatial mean or an energy inequality,
  $u(t) = 0$ almost everywhere for every $t \in [0,T]$. -/)
  (proof := /-- At any rest time $t_0 \in [0,T)$, right-continuity in $L^{3,\infty}$ makes $\|u(\tau)\|_{L^{3,\infty}} = \|u(\tau) - u(t_0)\|_{L^{3,\infty}}$
  small enough on $[t_0, t_0 + \delta]$ that the trilinear convective bound absorbs into $2\int_{t_0}^t \|\mathbb{P}u\|_{L^2}^2$ in the
  $\dot H^{-1}$ energy balance, forcing $\mathbb{P}u = 0$ and hence $u = 0$ across $[0,T]$ by connectedness. -/)]
  CriticalNS.uniqueness_of_continuous_weakL3

attribute [blueprint "cor:critical-w1p-uniqueness"
  (title := "Critical $W^{1,3/2}$ and $L^3$ Uniqueness from Rest")
  (latexEnv := "corollary")
  (statement := /-- Every weak Navier--Stokes solution on $(0,T) \times \mathbb{T}^3$ belonging to $C(\mathbb{R}; W^{1,3/2}(\mathbb{T}^3))$
  (or $C(\mathbb{R}; L^3(\mathbb{T}^3))$) with $u(0) = 0$ a.e. vanishes a.e. on $[0,T]$. Consequently, the subcritical exponents
  $q < 3$ and $p < 3/2$ in Theorems 1.1 and 1.2 are sharp. -/)
  (proof := /-- Combines the critical embedding $W^{1,3/2}(\mathbb{T}^3) \hookrightarrow L^3(\mathbb{T}^3) \hookrightarrow L^{3,\infty}(\mathbb{T}^3)$
  with Proposition 1.3. -/)]
  CriticalNS.unique_of_continuousW1p_three_halves

-- ============================================================================
-- Chapter 3 (L3 Scales): Unified Pace Hierarchy, Peak Blowup & Series Closure
-- ============================================================================

attribute [blueprint "def:unified-pace"
  (title := "Unified Cubic and Logarithmic Pace Scale Hierarchy")
  (latexEnv := "definition")
  (statement := /-- Over any admissible 6-parameter step-exponent configuration
  $(\alpha, \gamma_1, \gamma_2, \sigma, \rho_s, q_{\mathrm{shell}})$ in the symbolic cone
  $1/2 < \alpha \le 2/3 + \gamma_2/3$, $0 < \gamma_1 < \gamma_2$, $3\gamma_2 < 2\sigma$,
  $\gamma_1 + 2\gamma_2 < 2\alpha - 1$, $\sigma < 1/2$, $\gamma_2 + 3\sigma < 2\rho_s$,
  $\gamma_1 + 2\rho_s < 1$, $1/4 < \rho_s$, $0 < q_{\mathrm{shell}} \le 1$ (with
  $e_{\mathrm{shell}} = 1 + q_{\mathrm{shell}}$), the unified scale parameter $\mathrm{Pace}$ switches
  between standard cubic growth (\texttt{Pace.cubic}, $\log B_n = m_n^3$) and parametric logarithmic growth
  (\texttt{Pace.logarithmic}, $B_n = m_n^{K m_n}$ for $8 + 4 e_{\mathrm{shell}} < r$ and
  $r + e_{\mathrm{shell}} < K \le N$), sharing a single stage-iteration relation $L_n = \delta_n / B_n$
  throughout all stages. -/)]
  CriticalNS.Pace

attribute [blueprint "thm:increment-limit-closure"
  (title := "Localized Weak-Solution Closure from Stage Increments")
  (latexEnv := "proposition")
  (statement := /-- Let $\{w_n\}_{n \ge 0}$ be smooth mean-zero stage increments satisfying summable $C_t L^q$ ($2 \le q < 3$)
  and $C_t W^{1,p}$ ($1 \le p < 3/2$) bounds, energy-gap decay $|E(t) - \|u_n(t)\|_{L^2}^2| \le G \delta_n$, weak residual decay,
  core peak lower bounds at $E(t) > 0$, and curl vanishing outside $\overline{B(x_0, \frac{3}{4}c\sqrt{E(t)})}$. Then the series
  $u = \sum_{n=0}^\infty w_n$ satisfies $\mathrm{Profile}(E, u)$ and $\operatorname{supp}\operatorname{curl} u(t) \subseteq \overline{B(x_0, c\sqrt{E(t)})}$. -/)
  (proof := /-- Passes nonlinear momentum pairings, kinetic energy, distributional curl vanishing, and core $L^{3,\infty}$ peak blowup
  to the uniform-in-time $L^2$ and $W^{1,p}$ series limit. -/)]
  CriticalNS.localized_of_increments

attribute [blueprint "thm:pace-core-peaks"
  (title := "Core Concentration Peaks Excluding Weak-$L^3$")
  (latexEnv := "lemma")
  (statement := /-- Under any $\mathrm{Pace}$ hierarchy, if stage increments $w_n$ satisfy $\|w_n(t)\|_{L^\infty} \le C B_n^2 / L_n$
  and concentrate above $a B_n^2 / L_n$ on a ball of radius $r_{\mathrm{core}}(n)$ at time $t$ with $E(t) > 0$, then the partial sums
  retain concentrated peaks that force $\lim_{n \to \infty} u_n(t) \notin L^{3,\infty}(\mathbb{T}^3)$. -/)
  (proof := /-- Controls prior stages in $L^\infty$ via peak-level growth ratios and tail stages in $L^2$ via Chebyshev's inequality. -/)]
  CriticalNS.Pace.hasPeaks_of_core

-- ============================================================================
-- Chapter 4 (L4 Transport): Characteristic Flows, Damped Advection & Dual Residual
-- ============================================================================

attribute [blueprint "thm:torus-characteristic-flow"
  (title := "Volume-Preserving Torus Characteristic Flow")
  (latexEnv := "proposition")
  (statement := /-- Every jointly continuous, spatially smooth, $\mathbb{Z}^3$-periodic, divergence-free drift field
  $u : [a,b] \times \mathbb{R}^3 \to \mathbb{R}^3$ generates a cocycle of $\mathbb{Z}^3$-equivariant diffeomorphisms descending to
  Haar-measure-preserving maps $\Phi_{t,s} : \mathbb{T}^3 \to \mathbb{T}^3$. -/)
  (proof := /-- Bridges nonautonomous ODE flows and first-variation determinant evolution ($\partial_t \det D\Phi = (\operatorname{tr} Du)\det D\Phi = 0$)
  from \texttt{PDEAtlas} to the quotient torus chart. -/)]
  CriticalNS.Flow.measurePreserving_torusFlow

attribute [blueprint "thm:positive-band-envelope"
  (title := "Strictly Scheme Band-Limited Envelope Kernel")
  (latexEnv := "lemma")
  (statement := /-- There exists a smooth, integrable, strictly positive band-limited radial kernel $W : \mathbb{R}^3 \to (0,\infty)$
  whose rescaled convolutions majorize all spatial derivatives up to sixth order of every retained dyadic velocity band while remaining
  slowly varying along characteristic trajectories. -/)
  (proof := /-- Constructs $W$ as an algebraic-decay square of compactly supported frequency packets and verifies sixth-order derivative domination. -/)]
  CriticalNS.Scheme.actual_kernel

attribute [blueprint "thm:damped-advection-decay"
  (title := "Weighted Jet Lyapunov Estimate for Damped Transport")
  (latexEnv := "proposition")
  (statement := /-- Along a divergence-free $\mathbb{Z}^3$-periodic drift field $u$ damped by $c\,m(r,x)$ where the positive envelope $m$
  majorizes spatial derivatives of $u$ and $m$ up to order $k \le 6$, the weighted spatial derivative jet sum along characteristic flow lines
  decays by $\exp\bigl(-(c - \mathrm{cost}(c,\theta))\int_s^t m(r,\Phi_{r,s}(x))\,dr\bigr)$. -/)
  (proof := /-- Differentiates the weighted multi-index jet norm along characteristic trajectories and absorbs all commutator terms into the damping reserve. -/)]
  CriticalNS.Damped.transport_estimate

attribute [blueprint "thm:dual-residual-bands"
  (title := "Dual Measure Representation and Band-Projected Residual $L^1$ Bounds")
  (latexEnv := "proposition")
  (statement := /-- Every solenoidal momentum residual functional $G$ with finite stress norm $\|G\|_{\mathrm{stress}, D}$ admits minimal tensor-measure
  representations via Hahn--Banach and Riesz representation, yielding smooth finite-band projections $T_m G$ whose $L^1(\mathbb{T}^3)$ norm is controlled
  by the kernel gradient $L^1$ norm times $\|G\|_{\mathrm{stress}, D}$. -/)
  (proof := /-- Represents $G$ on divergence-free tests by a finite symmetric matrix Radon measure and applies Fubini's theorem against reflected Leray test kernels. -/)]
  CriticalNS.Fourier.FiniteSymbol.residual_stress_L1

-- ============================================================================
-- Chapter 5 (L5 Vortex): Hill Vortices, Octahedral Orbits & Bogovskii Kernels
-- ============================================================================

attribute [blueprint "thm:periodic-hill-ring"
  (title := "Periodized Traveling Hill Spherical Vortex Ring")
  (latexEnv := "proposition")
  (statement := /-- The rescaled Hill spherical vortex ring periodized onto $\mathbb{T}^3$ is smooth on the fundamental cube away from the matching sphere,
  strictly divergence-free ($\operatorname{div} v_{\mathrm{Hill}} = 0$), mean-zero, satisfies the traveling-wave Euler stress identity, and has curl supported inside the core ball. -/)
  (proof := /-- Matches interior rotational Hill flow with exterior dipole potential flow across the unit sphere and lifts to $\mathbb{T}^3$ via fundamental-cube wrapping. -/)]
  CriticalNS.Hill.periodVelocity_div

attribute [blueprint "thm:octahedral-orbit-cancellation"
  (title := "Octahedral Orbit Impulse Cancellation and Stress Spanning")
  (latexEnv := "proposition")
  (statement := /-- Averaging radial traveling-vortex impulses over the 24-element orientation-preserving octahedral signed-permutation group
  $\Gamma \subset SO(3)$ (and unit-sphere directions) cancels net linear momentum identically while spanning arbitrary positive-definite isotropic
  and traceless symmetric Reynolds stresses. -/)
  (proof := /-- Applies antipodal and octahedral equivariance on $S^2$ and decomposes symmetric $3\times 3$ tensors into nine rank-one edge/axis dyads. -/)]
  CriticalNS.Directions.radialImpulse_zero

attribute [blueprint "thm:bogovskii-segment-inverse"
  (title := "Bogovskii-Localized Solenoidal Cutoff Vanishing Outside Core Ball")
  (latexEnv := "proposition")
  (statement := /-- Applying the nonsingular three-dimensional Bogovskii segment curl- and divergence-inverse operator inside radial shell cutoffs produces
  a smooth divergence-free localized field $\mathrm{unitLocal}$ on $\mathbb{T}^3$ that agrees with the band potential in the inner core and vanishes identically outside the outer localization ball. -/)
  (proof := /-- Combines affine segment ray integration toward an interior bump (\texttt{SegmentUse}) with compact convex-hull support containment on the torus chart. -/)]
  CriticalNS.Fourier.unitLocal_outside

attribute [blueprint "thm:dynamic-shell-radius"
  (title := "Dynamic Spatial Shell Radius and Relative Derivative Control")
  (latexEnv := "lemma")
  (statement := /-- For a nonnegative Lipschitz energy profile $E$, the spatial localization shell radius $R(t)$ tracking $c\sqrt{E(t)}$ is
  differentiable a.e. on $\{t : R(t) > 0\}$ and satisfies $|\dot R(t)| / R(t) \le c^2 b^{-1/2} \mathrm{Lip}(E) / (2 R(t)^2)$ uniformly across all nested radial shells. -/)
  (proof := /-- Differentiates $R(t) = \sqrt{R(t)^2}$ a.e. via Rademacher's theorem applied to the globally Lipschitz square $R^2$. -/)]
  CriticalNS.Scale.shellRadius_rate

-- ============================================================================
-- Chapter 6 (L6 Correction): 4D Dyadic Rounding & Localized Lamb Equation
-- ============================================================================

attribute [blueprint "thm:untruncated-temporal-correction"
  (title := "4D Dyadic Block Rounding and Untruncated Damped Temporal Correction")
  (latexEnv := "proposition")
  (statement := /-- Across all retained spatial frequency bands on the compact stage window $[-r, r]$, deterministic 4D dyadic grouped rounding
  selects discrete pulse centers whose damped advection-diffusion temporal correction cancels the low-frequency cell misfit with polynomial logarithmic loss and zero time-truncation error. -/)
  (proof := /-- Combines dyadic 4D jet sampling (\texttt{DampedJets}), grouped rounding (\texttt{Rounding}), and untruncated Duhamel heat-advection prefix bounds (\texttt{DampedSelection}). -/)]
  CriticalNS.Damped.correction_uncut

attribute [blueprint "thm:localized-lamb-equation"
  (title := "Localized Lamb-Form Stage Momentum and Residual Decomposition")
  (latexEnv := "proposition")
  (statement := /-- Applying nested radial shell cutoffs and Bogovskii segment corrections to the stage velocity perturbation yields an exact
  localized weak step equation $\partial_t V - \Delta V + \operatorname{div}(V \otimes V) = -\nabla p + F_{\mathrm{res}}$ whose curl vanishes outside the prescribed ball around the origin. -/)
  (proof := /-- Rewrites convective self-interactions in Lamb vector form $(\operatorname{curl} v) \times v + \frac{1}{2}\nabla|v|^2$ so exterior irrotational tails become pure pressure gradients. -/)]
  CriticalNS.Scheme.StepEquation.localAt

-- ============================================================================
-- Chapter 7 (L7 Iteration): Multi-Scale Grid Assembly & Unified Inductive Step
-- ============================================================================

attribute [blueprint "def:inductive-stage"
  (title := "Pace-Parameterized Inductive Stage State")
  (latexEnv := "definition")
  (statement := /-- At generation $n$ with base threshold $N$ and scale mode $\mathrm{pace} \in \{\mathrm{cubic}, \mathrm{logarithmic}\}$,
  $\mathrm{Stage}(\mathrm{pace}, E, c, N, n)$ packages the pre-projected velocity potential $W$, temporal slope $Y$, time-indexed residual functional $A(t)$,
  and finite history of prior waves and corrections together with their spatial curl localization and physical norm budgets. -/)]
  CriticalNS.Scheme.Stage

attribute [blueprint "thm:inductive-stage-step"
  (title := "Uniform Threshold and Single-Step Inductive Stage Advance")
  (latexEnv := "theorem")
  (statement := /-- For every Lipschitz compactly supported energy profile $E \ge 0$ and localization constant $0 < c$ with $c\sqrt{1+\sup E} < 1/40$,
  there exists $N_0 \in \mathbb{N}$ (uniform in $n$) such that for all $N \ge N_0$ and all $n \in \mathbb{N}$, every state
  $s \in \mathrm{Stage}(\mathrm{pace}, E, c, N, n)$ advances to $s' \in \mathrm{Stage}(\mathrm{pace}, E, c, N, n+1)$ via a smooth increment
  $u = s'.\mathrm{velocity} - s.\mathrm{velocity}$ satisfying the core peak lower bound $\mathrm{StepPeak}$ and scale-sharp $L^2$, $L^\infty$, and $W^{1,p}$ increment bounds. -/)
  (proof := /-- Assembles the space-time grid options (\texttt{UniformGrid}), avoids prior-generation vortex tubes along characteristic trajectories (\texttt{PriorMotion}),
  adds the damped temporal correction (\texttt{GridCorrectedAdvance}), and verifies kinetic-energy pumping, curl localization, and residual contraction. -/)]
  CriticalNS.Scheme.eventual_stage_step

attribute [blueprint "thm:slow-tail-asymptotics"
  (title := "Two-Sided Critical Logarithmic Superlevel Asymptotics")
  (latexEnv := "proposition")
  (statement := /-- Under slow logarithmic scales $B_n = m_n^{K m_n}$ ($K > 0$), let $a_* = 3K/\sqrt{\gamma_1 K} = 3\sqrt{K/\gamma_1} > 0$. Any limit field
  $u = \sum_{n=0}^\infty w_n$ satisfying $\mathrm{IncrementBounds}$ and $\mathrm{HasPeaks}$ obeys:
  (i) for every $H > a_*$, eventually for all large $R$ and uniformly in $t \in \mathbb{R}$,
  $R^3 |\{|u(t)| > R\}| \le \exp\bigl(H\sqrt{\log R \log\log R}\bigr)$; and
  (ii) for every $c < a_*$ and every $t$ with $E(t) > 0$, there exists $r_j \to \infty$ such that
  $r_j^3 |\{|u(t)| > r_j\}| \ge \exp\bigl(c\sqrt{\log r_j \log\log r_j}\bigr)$. -/)
  (proof := /-- Combines Chebyshev moment summation over prefix/tail stages with single-generation core ball concentration at $r_n \asymp B_n^2 / L_n$. -/)]
  CriticalNS.Slow.tails

-- ============================================================================
-- Chapter 8 (L8 Results): Main Theorems (1.1, 1.2+, Prop. 4.2) & Continuum
-- ============================================================================

attribute [blueprint "thm:theorem-1-2"
  (title := "Theorem 1.2+: Unconditional Vorticity-Localized Prescribed-Energy Weak Solutions")
  (latexEnv := "theorem")
  (statement := /-- For every nonnegative compactly supported Lipschitz profile $E : \mathbb{R} \to \mathbb{R}$, center $x_0 \in \mathbb{T}^3$,
  and arbitrary localization scale $c > 0$, there exists a weak Navier--Stokes solution $u$ on $\mathbb{R} \times \mathbb{T}^3$
  satisfying $\mathrm{Profile}(E, u)$ (in particular $u \in C_t L^q \cap C_t W^{1,p}$ for all $q < 3$, $p < 3/2$, and $u(t) \notin L^{3,\infty}$ whenever $E(t) > 0$)
  such that $\operatorname{supp}\operatorname{curl} u(t) \subseteq \overline{\{x \in \mathbb{T}^3 : \mathrm{dist}(x, x_0) < c\sqrt{E(t)}\}}$ for all $t \in \mathbb{R}$. -/)
  (proof := /-- Runs the inductive construction with $\mathrm{Pace.cubic}$ centered at the origin (\texttt{Scheme.construct}), closes the series via
  \texttt{Iterates.localized} and \texttt{Scheme.stage\_residual}, lifts small-$c$ localization to arbitrary $c > 0$, and translates spatially to $x_0$. -/)]
  CriticalNS.exists_localized_prescribed_energy

attribute [blueprint "thm:theorem-1-1"
  (title := "Theorem 1.1: Sharp Spatial Integrability for Navier-Stokes Nonuniqueness")
  (latexEnv := "theorem")
  (statement := /-- For every smooth compactly supported profile $E : \mathbb{R} \to [0,\infty)$, there exists a mean-zero weak Navier--Stokes solution $u$
  on $\mathbb{R} \times \mathbb{T}^3$ with kinetic energy $\|u(t)\|_{L^2}^2 = E(t)$ for all $t \in \mathbb{R}$, belonging to
  $C(\mathbb{R}; L^q(\mathbb{T}^3)) \cap C(\mathbb{R}; W^{1,p}(\mathbb{T}^3))$ for all $1 \le q < 3$ and $1 \le p < 3/2$, while failing to belong to
  weak $L^{3,\infty}(\mathbb{T}^3)$ at every time $t$ with $E(t) > 0$. -/)
  (proof := /-- Deduces Lipschitz continuity of $E$ from smoothness and compact support and applies Theorem 1.2+ with $x_0 = 0$ and $c = 1$. -/)]
  CriticalNS.exists_prescribed_energy

attribute [blueprint "thm:localized-distribution"
  (title := "Parametric Critical Superlevel Realization for All $a > 3\\sqrt{91}$")
  (latexEnv := "theorem")
  (statement := /-- For every nonnegative compactly supported Lipschitz profile $E$, center $x_0 \in \mathbb{T}^3$, arbitrary $c > 0$,
  and every critical superlevel growth rate $a > 3\sqrt{91}$ ($= \inf 3\sqrt{K/\gamma_1}$ over the open symbolic exponent and radial-shell cone,
  where $\gamma_1 \nearrow 1/7$ and $K \searrow 13$),
  there exists a weak Navier--Stokes solution $u$ satisfying $\mathrm{Profile}(E, u)$,
  $\operatorname{supp}\operatorname{curl} u(t) \subseteq \overline{B(x_0, c\sqrt{E(t)})}$ for all $t \in \mathbb{R}$, and the exact two-sided
  superlevel rate $\mathrm{SuperlevelRate}(E, u, a)$ on $W(R) = \sqrt{\log R \log\log R}$. -/)
  (proof := /-- Selects $(\alpha, \gamma_1, \gamma_2, \sigma, \rho_s, q_{\mathrm{shell}}, r, K)$ inside the symbolic cone along $\alpha = 2/3 + \gamma_2/3$, $\sigma = 2/9$, $\rho_s = 53/126$ matching $3\sqrt{K/\gamma_1} = a$ and runs \texttt{Pace.logarithmic}. -/)]
  CriticalNS.exists_localized_superlevel_rate

attribute [blueprint "thm:non-equimeasurable-continuum"
  (title := "Continuum of Mutually Non-Equimeasurable Vorticity-Localized Solutions")
  (latexEnv := "theorem")
  (statement := /-- For every nonnegative compactly supported Lipschitz profile $E$, center $x_0 \in \mathbb{T}^3$, and $c > 0$,
  there exists a continuum-indexed family $\{u_a\}_{a > 3\sqrt{91}}$ of vorticity-localized weak solutions sharing kinetic energy $E$
  whose spatial velocity distribution functions $r \mapsto |\{|u_a(t)| > r\}|$ at every positive-energy time $E(t) > 0$ are pairwise distinct
  (achieving cardinality at least $\mathfrak{c} = |\mathbb{R}|$ modulo all volume-preserving rearrangements of $\mathbb{T}^3$). -/)
  (proof := /-- Separates distinct rates $a_1 < a_2$ at large thresholds via \texttt{SuperlevelRate.ne\_superlevel} and embeds $[4\sqrt{91}, 5\sqrt{91}]$ injectively. -/)]
  CriticalNS.uncountable_non_equimeasurable_solutions

attribute [blueprint "thm:proposition-4-2"
  (title := "Proposition 4.2: Quantitative Near-Weak-$L^3$ Superlevel Bounds")
  (latexEnv := "proposition")
  (statement := /-- For every smooth compactly supported $E : \mathbb{R} \to [0,\infty)$, there exist a weak solution $u$ satisfying $\mathrm{Profile}(E, u)$
  and constants $0 < c < H$ such that $\sup_{t \in \mathbb{R}} R^3 |\{|u(t)| > R\}| \le \exp\bigl(H\sqrt{\log R \log\log R}\bigr)$ for all sufficiently large $R$,
  while at every time $t$ with $E(t) > 0$ there exists a sequence $r_j \to \infty$ (which may depend on $t$) with
  $r_j^3 |\{|u(t)| > r_j\}| \ge \exp\bigl(c\sqrt{\log r_j \log\log r_j}\bigr)$. -/)
  (proof := /-- Specializes \texttt{localized\_with\_superlevel\_rate} to smooth compactly supported $E$ with $c = a_*/2$ and $H = 2a_*$ ($a_* = 4\sqrt{91}$). -/)]
  CriticalNS.exists_quantitative_superlevel_bounds

attribute [blueprint "cor:zero-trace-continuum"
  (title := "Zero-Initial-Trace Nonuniqueness, Energy Inequality Failure and Continuum Orbits")
  (latexEnv := "corollary")
  (statement := /-- For every $T > 0$, there exist distinct weak solutions $u, v$ on $(0,T) \times \mathbb{T}^3$ starting and ending at rest ($u(0)=v(0)=u(T)=v(T)=0$ a.e.)
  that define continuous paths in $C([0,T]; L^q(\mathbb{T}^3))$ for all $1 \le q < 3$, violate the energy inequality from $t = 0$, and generate continuum-many
  ($|\mathbb{R}|$) distinct $L^2(\mathbb{T}^3)$ spatial equivalence classes at every positive-energy time via torus translation. -/)
  (proof := /-- Applies Theorem 1.1 to a smooth compactly supported bump profile inside $(T/4, 3T/4)$ and evaluates non-zero Fourier modes along $\mathbb{T}^3$ translations. -/)]
  CriticalNS.periodic_zero_trace_pair

end
