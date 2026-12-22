module

public import CriticalNS
public import Architect

/-!
# Interactive Blueprint Milestone Graph for `CriticalNS`

Maps 86 core mathematical definitions, lemmas, propositions, and theorems onto their kernel-verified
Lean 4 declarations with **1:1 coverage across all 69 monograph chapters** (plus `CriticalNS.Statement`)
organized along the 8 acyclic architectural layers. `LeanArchitect` traverses the full Lean kernel
environment to infer the exact irreflexive transitive dependency DAG and sorry-free `\leanok`
verification status.
-/

public section

-- ============================================================================
-- Chapter 1 (Statement + L1 Foundation: 5 chapters, 7 nodes)
-- ============================================================================

attribute [blueprint "def:weak-solution"
  (title := "Weak Navier--Stokes Solutions on Time-Torus Domains")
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

attribute [blueprint "lem:fundamental-cube-chart"
  (title := "Fundamental Cube Chart and Normalized Torus Measure")
  (latexEnv := "lemma")
  (statement := /-- The canonical fundamental-cube section $\mathrm{rep} : \mathbb{T}^3 \to [-1/2, 1/2)^3$
  is a measure-preserving measurable embedding between normalized Haar measure $dx$ on $\mathbb{T}^3$ and
  Lebesgue measure on the unit cube, with octahedral signed-permutation group $\Gamma \subset SO(3)$ acting
  by measure-preserving flat isometries. -/)
  (proof := /-- Matches coordinate-wise unit-circle representatives on $[-1/2, 1/2)$ with product Haar measure. -/)]
  CriticalNS.Chart.cube_volume

attribute [blueprint "thm:biot-savart-leray"
  (title := "Periodic Leray Projection and Poisson Regularity on the Torus")
  (latexEnv := "lemma")
  (statement := /-- For every smooth vector field $u$ on $\mathbb{T}^3$, the zero-mean periodic Leray projection
  $\mathbb{P}u = u - \int_{\mathbb{T}^3} u - \nabla(-\Delta)^{-1}(\operatorname{div} u)$ is smooth, divergence-free,
  mean-zero, and orthogonal to gradients in $L^2(\mathbb{T}^3)$. -/)
  (proof := /-- Solves the periodic Poisson equation mode-by-mode on $\mathbb{Z}^3 \setminus \{0\}$ with rapid Fourier decay and differentiates termwise. -/)]
  CriticalNS.Fourier.smooth_leray

attribute [blueprint "lem:biot-savart-identity"
  (title := "Periodic Biot--Savart Vector Potential Identity")
  (latexEnv := "lemma")
  (statement := /-- For every smooth vector field $u$ on $\mathbb{T}^3$, the periodic Biot--Savart potential
  $\mathcal{K}(w) = (-\Delta)^{-1}\operatorname{curl} w$ satisfies $\mathcal{K}(\operatorname{curl} u) = \mathbb{P}u$
  and commutes with translations and octahedral symmetries. -/)
  (proof := /-- Combines the double-curl vector Laplacian identity $\operatorname{curl}\operatorname{curl} u = -\Delta \mathbb{P}u$ with Poisson inversion. -/)]
  CriticalNS.Fourier.vectorPotential_curlX

attribute [blueprint "lem:band-green-multiplier"
  (title := "Finite Spectral Band Green Multipliers")
  (latexEnv := "lemma")
  (statement := /-- Every finite-support real Fourier symbol $m$ yields a smooth periodic Green multiplier
  solving $-\Delta G_m u = T_m u - \widehat{T_m u}(0)$ on $\mathbb{T}^3$ with exact spectral localization. -/)
  (proof := /-- Divides each nonzero mode by $4\pi^2|k|^2$ on the finite support of $m$ and synthesizes termwise. -/)]
  CriticalNS.Fourier.FiniteSymbol.laplacian_green

attribute [blueprint "thm:lowpass-mollification"
  (title := "Low-Pass Fourier Multiplier Commutation with Weak Partials")
  (latexEnv := "lemma")
  (statement := /-- Let $u, v \in L^1(\mathbb{T}^3; \mathbb{R}^3)$ satisfy $\partial_j u = v$ in the weak distributional sense.
  Every band-limited radial Fourier multiplier $T_m$ with finite symbol $m$ produces smooth fields satisfying
  $\partial_j (T_m u) = T_m v$ classically, with uniform $L^p$ operator bounds via Schwartz Poisson summation. -/)
  (proof := /-- Pairs finite trigonometric syntheses against periodic test functions and exchanges weak differentiation with finite mode summation. -/)]
  CriticalNS.Fourier.FiniteSymbol.vector_weakPartial

-- ============================================================================
-- Chapter 2 (L2 Uniqueness: 5 chapters, 7 nodes)
-- ============================================================================

attribute [blueprint "thm:critical-sobolev-torus"
  (title := "Sharp Critical Torus Sobolev Embeddings")
  (latexEnv := "lemma")
  (statement := /-- On $\mathbb{T}^3$, every vector field $u \in W^{1,p}(\mathbb{T}^3)$ with $1 \le p < 3$ embeds into
  $L^{3p/(3-p)}(\mathbb{T}^3)$; in particular $W^{1,1}(\mathbb{T}^3) \hookrightarrow L^{3/2}(\mathbb{T}^3)$,
  $W^{1,3/2}(\mathbb{T}^3) \hookrightarrow L^3(\mathbb{T}^3)$, and $H^1(\mathbb{T}^3) \hookrightarrow L^6(\mathbb{T}^3)$. -/)
  (proof := /-- Integrates along one-dimensional coordinate circles, applies the Loomis--Whitney inequality on
  $\mathbb{T}^3$ to obtain $W^{1,1} \hookrightarrow L^{3/2}$, raises smooth fields to real powers, and passes to general weak derivatives by low-pass approximation. -/)]
  CriticalNS.Sobolev.embedding

attribute [blueprint "lem:weak-l3-flux-regularity"
  (title := "Subcritical $L^{12/5}$ Flux Regularity from Weak-$L^3$")
  (latexEnv := "lemma")
  (statement := /-- Every spatial slice $u \in L^{3,\infty}(\mathbb{T}^3)$ satisfies $u \in L^q(\mathbb{T}^3)$ for all
  $1 \le q < 3$; in particular, its quadratic convective flux $u_j u$ belongs to $L^{6/5}(\mathbb{T}^3)$ with explicit
  control in terms of the weak-$L^3$ quasi-norm. -/)
  (proof := /-- Applies layer-cake integration to $L^{3,\infty} \hookrightarrow L^{12/5}$ and Hölder's inequality for the quadratic product. -/)]
  CriticalNS.Regularity.flux_mem

attribute [blueprint "thm:weak-l3-h1-pairing"
  (title := "Weak-$L^3$ by $H^1$ Trilinear Convective Flux Estimate")
  (latexEnv := "proposition")
  (statement := /-- There exists an explicit constant $C_{\mathrm{prod}} > 0$ such that for every $v \in L^2(\mathbb{T}^3) \cap L^{3,\infty}(\mathbb{T}^3)$
  with $\sup_{r > 0} r^3 |\{|v| > r\}| \le C$ and every test field $w \in H^1(\mathbb{T}^3)$,
  \[
    \sum_{j=1}^3 \left|\int_{\mathbb{T}^3} \langle v_j v, w_j \rangle\,dx\right|
    \le C_{\mathrm{prod}}\, C^{1/3}\, \|v\|_{L^2(\mathbb{T}^3)} \Bigl(\|w\|_{L^2}^2 + \|\nabla w\|_{L^2}^2\Bigr)^{1/2}.
  \] -/)
  (proof := /-- Splits $v$ across dyadic superlevel shells via layer-cake integration and pairs low/high pieces against $H^1(\mathbb{T}^3) \hookrightarrow L^6(\mathbb{T}^3)$. -/)]
  CriticalNS.Distribution.flux_pairing_le

attribute [blueprint "lem:truncated-h-minus-one"
  (title := "Frequency-Cube Truncated $\\dot{H}^{-1}$ Energy Identity")
  (latexEnv := "lemma")
  (statement := /-- Testing a weak Navier--Stokes solution $u \in C([0,T]; L^{3,\infty}(\mathbb{T}^3))$ against
  time-mollified finite frequency-cube truncations $P_{\le n}(-\Delta)^{-1}\mathbb{P}u$ yields the exact
  truncated negative-Sobolev evolution identity on every closed subinterval $[s, t] \subseteq [0, T]$. -/)
  (proof := /-- Differentiates each finite-mode energy term after time mollification and passes the mollification radius to zero via uniform $L^{12/5}$ continuity. -/)]
  CriticalNS.truncated_negative_energy_identity

attribute [blueprint "thm:h-minus-one-balance"
  (title := "Negative-Sobolev $\\dot{H}^{-1}$ Energy Equality")
  (latexEnv := "proposition")
  (statement := /-- Let $u$ solve the weak Navier--Stokes equations on $(0,T) \times \mathbb{T}^3$ with
  $u \in C([0,T]; L^{3,\infty}(\mathbb{T}^3))$. Then the negative-Sobolev norm square
  $\|u(t)\|_{\dot H^{-1}}^2 = \sum_{k \neq 0} (2\pi|k|)^{-2} |\widehat{\mathbb{P}u}(t,k)|^2$ satisfies for all $0 \le s \le t \le T$:
  \[
    \tfrac{1}{2}\|u(t)\|_{\dot H^{-1}}^2 + \int_s^t \|u(\tau)\|_{L^2}^2\,d\tau
    = \tfrac{1}{2}\|u(s)\|_{\dot H^{-1}}^2 + \int_s^t \sum_{j=1}^3 \int_{\mathbb{T}^3} \langle u_j u, \partial_j (-\Delta)^{-1}\mathbb{P}u \rangle\,dx\,d\tau.
  \] -/)
  (proof := /-- Passes $n \to \infty$ in the frequency-cube truncated identity using uniform $L^2$ and $H^1 \hookrightarrow L^6$ tail equi-smallness. -/)]
  CriticalNS.negative_energy_balance

attribute [blueprint "thm:proposition-1-3"
  (title := "Proposition 1.3: Endpoint Weak-$L^3$ Uniqueness from Rest")
  (latexEnv := "proposition")
  (statement := /-- Let $T > 0$ and let $u$ be a weak Navier--Stokes solution on $(0,T) \times \mathbb{T}^3$ belonging to
  $C([0,T]; L^{3,\infty}(\mathbb{T}^3))$ with $u(0) = 0$ almost everywhere. Without assuming zero spatial mean or an energy inequality,
  $u(t) = 0$ almost everywhere for every $t \in [0,T]$. -/)
  (proof := /-- Near any rest time $t_0 \in [0,T)$, right-continuity in $L^{3,\infty}$ renders $\|u(\tau)\|_{L^{3,\infty}}$
  small enough on $[t_0, t_0 + \delta]$ to absorb the trilinear convective integral into the viscous dissipation term in the
  $\dot H^{-1}$ energy balance, forcing $u = 0$ across $[0,T]$ by connectedness. -/)]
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
-- Chapter 3 (L3 Scales: 3 chapters, 6 nodes)
-- ============================================================================

attribute [blueprint "def:symbolic-exponent-cone"
  (title := "Six-Parameter Symbolic Step-Exponent Cone")
  (latexEnv := "definition")
  (statement := /-- The typeclass \texttt{CriticalNS.Scale.Exponents} packages any admissible six-tuple
  $(\alpha, \gamma_1, \gamma_2, \sigma, \rho_s, q_{\mathrm{shell}})$ satisfying the open linear cone
  $1/2 < \alpha \le 2/3 + \gamma_2/3$, $0 < \gamma_1 < \gamma_2$, $3\gamma_2 < 2\sigma$,
  $\gamma_1 + 2\gamma_2 < 2\alpha - 1$, $\sigma < 1/2$, $\gamma_2 + 3\sigma < 2\rho_s$,
  $\gamma_1 + 2\rho_s < 1$, $1/4 < \rho_s$, and $0 < q_{\mathrm{shell}} \le 1$. -/)]
  CriticalNS.Scale.Exponents

attribute [blueprint "lem:regime-iii-cone-bound"
  (title := "Commutator-Balance Supremum $\\gamma_1 < 1/7$")
  (latexEnv := "lemma")
  (statement := /-- Every admissible configuration in \texttt{Scale.Exponents} obeys the sharp linear-programming
  barrier $\gamma_1 < 1/7$, attained arbitrarily closely along the commutator-balance edge $\alpha = 2/3 + \gamma_2/3$
  as $\gamma_1, \gamma_2 \nearrow 1/7$. -/)
  (proof := /-- Eliminates $\alpha$ and $\gamma_2$ directly from $\gamma_1 + 2\gamma_2 < 2\alpha - 1$, $\alpha \le 2/3 + \gamma_2/3$, and $\gamma_1 < \gamma_2$. -/)]
  CriticalNS.Scale.γ₁_lt_one_seventh

attribute [blueprint "def:unified-pace"
  (title := "Unified Cubic and Logarithmic Pace Scale Hierarchy")
  (latexEnv := "definition")
  (statement := /-- Over any admissible \texttt{Scale.Exponents} configuration (with $e_{\mathrm{shell}} = 1 + q_{\mathrm{shell}}$),
  the unified scale parameter \texttt{Pace} switches between standard cubic growth (\texttt{Pace.cubic}, $\log B_n = m_n^3$)
  and parametric logarithmic growth (\texttt{Pace.logarithmic}, $B_n = m_n^{K m_n}$ for $8 + 4 e_{\mathrm{shell}} < r$ and
  $r + e_{\mathrm{shell}} < K \le N$), sharing the single stage relation $L_n = \delta_n / B_n$ throughout all stages. -/)]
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
  (statement := /-- Under any \texttt{Pace} hierarchy, if stage increments $w_n$ satisfy $\|w_n(t)\|_{L^\infty} \le C B_n^2 / L_n$
  and concentrate above $a B_n^2 / L_n$ on a ball of radius $r_{\mathrm{core}}(n)$ at time $t$ with $E(t) > 0$, then the partial sums
  retain concentrated peaks that force $\lim_{n \to \infty} u_n(t) \notin L^{3,\infty}(\mathbb{T}^3)$. -/)
  (proof := /-- Controls prior stages in $L^\infty$ via peak-level growth ratios and tail stages in $L^2$ via Chebyshev's inequality. -/)]
  CriticalNS.Pace.hasPeaks_of_core

attribute [blueprint "lem:logarithmic-upper-tail"
  (title := "Uniform Logarithmic Superlevel Upper Envelope")
  (latexEnv := "lemma")
  (statement := /-- Under slow logarithmic scales $B_n = m_n^{K m_n}$ and $\delta_n = d \exp(-g K S_n)$, any series limit
  with $L^\infty$ increment bounds $C B_n^2 / L_n$ and summable $L^2$ tail obeys $R^3 |\{|u(t)| > R\}| \le \exp(H W(R))$
  uniformly in $t$ for all sufficiently large $R$ whenever $H > 3\sqrt{K / g}$. -/)
  (proof := /-- Splits partial sums at the threshold-matched stage $n(R)$, bounding the prefix in $L^\infty$ and the tail via Chebyshev's inequality in $L^2$. -/)]
  CriticalNS.Slow.upper_tail

-- ============================================================================
-- Chapter 4 (L4 Transport: 7 chapters, 9 nodes)
-- ============================================================================

attribute [blueprint "lem:damped-characteristic-jet"
  (title := "Weighted Characteristic Derivative Jet Inequality")
  (latexEnv := "lemma")
  (statement := /-- Along nonautonomous smooth flows generated by a drift field whose spatial derivatives up to order $k$
  are dominated by a positive envelope $m$, the weighted multi-index jet norm decays exponentially along characteristics
  whenever the damping coefficient exceeds the combinatorial Fa\`a di Bruno commutator cost. -/)
  (proof := /-- Differentiates the weighted multi-index jet norm along flow trajectories via \texttt{PDEAtlas} ODE calculus and applies Gr\"onwall's inequality. -/)]
  CriticalNS.Damped.characteristic_estimate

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
  (title := "Strictly Positive Band-Limited Envelope Kernel")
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

attribute [blueprint "lem:hill-core-ball-mass"
  (title := "Hill Vortex Spherical Core Mass and Gradient Scaling")
  (latexEnv := "lemma")
  (statement := /-- On $\mathbb{R}^3$, radial kernels with inverse-power tails $(r + |x|)^{-k}$ ($k \in \{3, 4\}$)
  integrate over balls and the fundamental cube with explicit logarithmic and inverse-radius scaling laws. -/)
  (proof := /-- Evaluates radial integrals in polar coordinates using exact antiderivatives of $s^2 / (r + s)^k$. -/)]
  CriticalNS.Chart.ball_mass

attribute [blueprint "lem:scaled-radial-box-mass"
  (title := "Rescaled Box-Volume Mass Bounds for Localized Tails")
  (latexEnv := "lemma")
  (statement := /-- Under the rescaled box measure $l^{-3}\,dx$, any continuous periodic function bounded pointwise by
  $(r + \mathrm{dist}(x, c) / l)^{-3}$ obeys a logarithmic $L^1$ bound controlled by $1 + \log(1 / (l r))$. -/)
  (proof := /-- Reduces the torus box integral to the fundamental cube via \texttt{Chart.cube\_volume} and applies the radial tail integral bound. -/)]
  CriticalNS.Chart.scaled_mass

attribute [blueprint "lem:annular-heat-stress"
  (title := "Annular Heat-Projected Physical Stress and Derivative Estimates")
  (latexEnv := "lemma")
  (statement := /-- Finite-band Leray-projected heat convolutions of periodic stress measures satisfy uniform physical
  $L^1$, $L^\infty$, and spatial-derivative bounds scaled cleanly by the band wavelength and macroscopic box length $D$. -/)
  (proof := /-- Combines finite-symbol kernel synthesis with heat-semigroup $L^1$ contraction and Minkowski's integral inequality. -/)]
  CriticalNS.Fourier.physicalStress_estimates

attribute [blueprint "lem:pulse-cell-balance"
  (title := "Inter-Generation Pulse Separation and Cell Balance")
  (latexEnv := "lemma")
  (statement := /-- At each stage, the active pulse grid length scale and kinetic-energy gap satisfy the exact algebraic
  cell-balance relation coupling macroscopic energy injection to microscopic core concentration. -/)
  (proof := /-- Rewrites physical cell amplitudes and frequency ratios using the stage identity $B_n L_n = \delta_n$. -/)]
  CriticalNS.Scale.cell_balance

attribute [blueprint "thm:dual-residual-bands"
  (title := "Dual Measure Representation and Band-Projected Residual $L^1$ Bounds")
  (latexEnv := "proposition")
  (statement := /-- Every solenoidal momentum residual functional $G$ with finite stress norm $\|G\|_{\mathrm{stress}, D}$ admits minimal tensor-measure
  representations via Hahn--Banach and Riesz representation, yielding smooth finite-band projections $T_m G$ whose $L^1(\mathbb{T}^3)$ norm is controlled
  by the kernel gradient $L^1$ norm times $\|G\|_{\mathrm{stress}, D}$. -/)
  (proof := /-- Represents $G$ on divergence-free tests by a finite symmetric matrix Radon measure and applies Fubini's theorem against reflected Leray test kernels. -/)]
  CriticalNS.Fourier.FiniteSymbol.residual_stress_L1

-- ============================================================================
-- Chapter 5 (L5 Vortex: 13 chapters, 14 nodes)
-- ============================================================================

attribute [blueprint "lem:sublinear-radial-shell"
  (title := "Sublinear Radial Shell Width Lower Bound")
  (latexEnv := "lemma")
  (statement := /-- For any radial shell decay exponent $q_{\mathrm{shell}} \in (0, 1]$, the nested collar widths
  $\zeta_n = (\beta_{n+1} - \beta_n) / 20$ derived from the convergent tail $\beta_n = 1 - \frac{1}{4}(n+2)^{-q_{\mathrm{shell}}}$
  satisfy $\zeta_n^{-1} \le \frac{80}{q_{\mathrm{shell}}} (n + 2)^{1 + q_{\mathrm{shell}}}$. -/)
  (proof := /-- Applies the Mean Value Theorem to $x \mapsto x^{-q_{\mathrm{shell}}}$ on $[n + 2, n + 3]$ and bounds $(n + 3)^{1 + q_{\mathrm{shell}}} / (n + 2)^{1 + q_{\mathrm{shell}}} \le 4$. -/)]
  CriticalNS.Radial.inv_zeta_rpow

attribute [blueprint "thm:dynamic-shell-radius"
  (title := "Dynamic Spatial Shell Radius and Relative Derivative Control")
  (latexEnv := "lemma")
  (statement := /-- For a nonnegative Lipschitz energy profile $E$, the spatial localization shell radius $R(t)$ tracking $c\sqrt{E(t)}$ is
  differentiable a.e. on $\{t : R(t) > 0\}$ and satisfies $|\dot R(t)| / R(t) \le c^2 b^{-1/2} \mathrm{Lip}(E) / (2 R(t)^2)$ uniformly across all nested radial shells. -/)
  (proof := /-- Differentiates $R(t) = \sqrt{R(t)^2}$ a.e. via Rademacher's theorem applied to the globally Lipschitz square $R^2$. -/)]
  CriticalNS.Scale.shellRadius_rate

attribute [blueprint "lem:bogovskii-segment-log-mass"
  (title := "Nonsingular Bogovskii Segment Operator Logarithmic First-Derivative Bound")
  (latexEnv := "lemma")
  (statement := /-- The nonsingular three-dimensional segment operator $\mathcal{V}_w(\varrho_R, f)$ preserves smoothness and compact
  convex-hull support while obeying the critical logarithmic $L^1$ gradient bound
  $\|\partial_v \mathcal{V}_w(\varrho_R, f)\|_{L^1} \le C \bigl((1 + \log(R/s))\|f\|_{L^1} + s\|\partial_v f\|_{L^1}\bigr)$ for all $0 < s \le R$. -/)
  (proof := /-- Splits the segment parameter $t \in [0, 1]$ at $s / R$, integrating by parts in displacement on $[s/R, 1]$ and differentiating directly on $[0, s/R]$. -/)]
  CriticalNS.Bogovskii.mass_first_log

attribute [blueprint "lem:compact-band-correction"
  (title := "Compactly Supported Solenoidal Band Inverse")
  (latexEnv := "lemma")
  (statement := /-- Every band-limited divergence-free perturbation supported in a sub-cube admits a compactly supported
  smooth correction restoring exact zero divergence with quantitatively controlled spatial derivative masses. -/)
  (proof := /-- Combines rescaled Bogovskii segment inversion with torus fundamental-cube periodization. -/)]
  CriticalNS.Fourier.compactCorrection_band

attribute [blueprint "lem:damped-heat-impulse-bounds"
  (title := "Damped Heat-Advection Impulse Evolution Bounds")
  (latexEnv := "lemma")
  (statement := /-- Solutions of the damped heat-advection equation forced by localized band-limited impulses satisfy
  simultaneous mixed-order $L^1$ and $L^\infty$ bounds weighted by the fine-scale damping exponent $\sigma(d)$. -/)
  (proof := /-- Interpolates pointwise and integral norms of the damped Duhamel propagator across intermediate and far time scales. -/)]
  CriticalNS.Damped.heat_impulse_bounds

attribute [blueprint "lem:isotropic-direction-covariance"
  (title := "Quadratic Covariance Envelope for Averaged Vortex Directions")
  (latexEnv := "lemma")
  (statement := /-- Averaging periodized traveling Hill vortices over directions and octahedral orbits produces an exact
  isotropic-plus-traceless symmetric stress covariance with quadratic control of higher-order directional derivatives. -/)
  (proof := /-- Decomposes the directional stress covariance over the unit sphere and bounds rotated partial derivatives via linear isometry invariance. -/)]
  CriticalNS.Hill.covariance_V_quadratic

attribute [blueprint "lem:biot-savart-green-tails"
  (title := "Exterior Biot--Savart Green Comparison and Tail Decay")
  (latexEnv := "lemma")
  (statement := /-- Outside the vortex core ball, the periodized Leray-projected Hill vortex matches the Euclidean dipole
  Green kernel up to smooth harmonic periodic and mollification remainders with explicit first-derivative decay. -/)
  (proof := /-- Compares the periodic Poisson kernel against the fundamental solution $|x|^{-1} / (4\pi)$ on the punctured fundamental cube. -/)]
  CriticalNS.Hill.GreenComparison.error_first

attribute [blueprint "lem:hill-commutator-starts"
  (title := "Collision-Free Orbit Starting Center Selection")
  (latexEnv := "lemma")
  (statement := /-- Given a finite family of prior characteristic trajectories and a prescribed separation scale, there
  exists a discrete set of starting centers whose 24-element octahedral orbits avoid all prior collision tubes while
  retaining uniform mass control. -/)
  (proof := /-- Estimates the total tubular measure excluded by pairwise and octahedral self-collisions and selects centers from the complement. -/)]
  CriticalNS.Scheme.exists_starts

attribute [blueprint "lem:finite-band-options"
  (title := "Finite Primary-Window Option Space for Grid Placement")
  (latexEnv := "lemma")
  (statement := /-- Within every active time window and frequency band, the admissible orbit-placement family restricts
  to a finite option space satisfying uniform primary amplitude, support, and separation bounds. -/)
  (proof := /-- Quantizes admissible direction and center parameters onto a finite lattice compatible with the primary separation margin. -/)]
  CriticalNS.Scheme.finite_band_options

attribute [blueprint "thm:periodic-hill-ring"
  (title := "Periodized Traveling Hill Spherical Vortex Ring")
  (latexEnv := "proposition")
  (statement := /-- The rescaled Hill spherical vortex ring periodized onto $\mathbb{T}^3$ is strictly divergence-free
  ($\operatorname{div} v_{\mathrm{Hill}} = 0$), mean-zero, satisfies the traveling-wave Euler stress identity, and has
  curl supported inside the core ball. -/)
  (proof := /-- Matches interior rotational Hill flow with exterior dipole potential flow across the unit sphere and lifts to $\mathbb{T}^3$ via fundamental-cube wrapping. -/)]
  CriticalNS.Hill.periodVelocity_div

attribute [blueprint "thm:octahedral-orbit-cancellation"
  (title := "Octahedral Orbit Impulse Cancellation and Stress Spanning")
  (latexEnv := "proposition")
  (statement := /-- Averaging radial traveling-vortex impulses over the 24-element orientation-preserving octahedral signed-permutation group
  $\Gamma \subset SO(3)$ cancels net linear momentum identically while spanning arbitrary positive-definite isotropic
  and traceless symmetric stress tensors. -/)
  (proof := /-- Applies antipodal and octahedral equivariance on $S^2$ and decomposes symmetric $3\times 3$ tensors into rank-one edge and axis dyads. -/)]
  CriticalNS.Directions.radialImpulse_zero

attribute [blueprint "lem:position-band-residual"
  (title := "Dyadic Position-Band Residual Tensor Decomposition")
  (latexEnv := "lemma")
  (statement := /-- Splitting a symmetric stress residual across dyadic spatial frequency shells preserves octahedral
  equivariance and bounds each shell's force and stress dual norms by the low-pass convolution kernels. -/)
  (proof := /-- Telescopes consecutive low-pass stress projections and estimates each difference via Young's convolution inequality. -/)]
  CriticalNS.Fourier.positionBand_residual_bounds

attribute [blueprint "lem:transport-commutator-weighted"
  (title := "Weighted Physical-Order Transport Commutator Bounds")
  (latexEnv := "lemma")
  (statement := /-- Along a time-dependent solenoidal drift, spatial differentiation commutes with the damped advection-diffusion
  propagator up to lower-order jet terms controlled uniformly in physical $L^1$ and $L^\infty$ norms. -/)
  (proof := /-- Iterates the first-order transport commutator identity along characteristic blocks and sums the geometric series. -/)]
  CriticalNS.Damped.weighted_order_physical

attribute [blueprint "thm:bogovskii-segment-inverse"
  (title := "Bogovskii-Localized Solenoidal Cutoff Vanishing Outside Core Ball")
  (latexEnv := "proposition")
  (statement := /-- Applying the nonsingular three-dimensional Bogovskii segment curl- and divergence-inverse operator inside radial shell cutoffs produces
  a smooth divergence-free localized field \texttt{unitLocal} on $\mathbb{T}^3$ that agrees with the band potential in the inner core and vanishes identically outside the outer localization ball. -/)
  (proof := /-- Combines affine segment ray integration toward an interior bump with compact convex-hull support containment on the torus chart. -/)]
  CriticalNS.Fourier.unitLocal_outside

-- ============================================================================
-- Chapter 6 (L6 Correction: 15 chapters, 15 nodes)
-- ============================================================================

attribute [blueprint "lem:bogovskii-jet-dual-norms"
  (title := "Rescaled Dual Force and Stress Norms under Bogovskii Localization")
  (latexEnv := "lemma")
  (statement := /-- Rescaling smooth test fields onto the localized shell radius $R$ transfers physical dual stress
  and force norms with exact powers of $R / D$ and explicit Bogovskii jet prefactors. -/)
  (proof := /-- Evaluates the rescaled dual pairings against compactly supported radial test functions on the fundamental cube. -/)]
  CriticalNS.Fourier.stressNorm_scaled

attribute [blueprint "lem:bogovskii-ray-localization"
  (title := "Dual Stress Norm Localization via Adjoint Curl Ray Kernels")
  (latexEnv := "lemma")
  (statement := /-- Restricting a solenoidal residual through the adjoint curl-ray localization operator bounds its
  localized dual stress norm cleanly in terms of the global stress norm and shell geometry. -/)
  (proof := /-- Applies torus Taylor moment identities to the adjoint Bogovskii ray kernel and integrates over the radial collar. -/)]
  CriticalNS.Fourier.stressNorm_localize

attribute [blueprint "lem:corrected-cell-law"
  (title := "Corrected Cell Average Law for Local Sources")
  (latexEnv := "lemma")
  (statement := /-- Each time cell's local source combines the selected discrete vortex impulses with its smooth cell mean
  to satisfy the quantitative local stress and force cancellation law uniformly across all active grid cells. -/)
  (proof := /-- Combines the ideal cell-average cancellation identity with the octahedral symmetry and off-grid vanishing of localized sources. -/)]
  CriticalNS.Scheme.LocalSource.cell_law

attribute [blueprint "lem:eventual-cell-misfit"
  (title := "Uniform Eventual Contraction of Spatial Cell Misfits")
  (latexEnv := "lemma")
  (statement := /-- Across all retained dyadic frequency shells and active time cells, the low-frequency spatial misfit
  between the discrete vortex-grid stress and the target residual contracts polynomially below any prescribed threshold
  for sufficiently large base stage $N$. -/)
  (proof := /-- Pairs the polynomial cell-misfit bound in \texttt{Scale.cellLayerScale} with the uniform regime absorption lemma. -/)]
  CriticalNS.Fourier.eventual_cell_misfit_uniform

attribute [blueprint "lem:damped-advection-joint-error"
  (title := "Joint Damped Advection Potential Error Bound")
  (latexEnv := "lemma")
  (statement := /-- The damped advection-diffusion potential solving the cell-misfit cancellation equation satisfies a
  simultaneous bound on its velocity, gradient, and commutator residual errors over the active stage window. -/)
  (proof := /-- Combines the pointwise damped potential equation with short-time advection-rate bounds and Lamb-form rewriting. -/)]
  CriticalNS.Damped.JointBound.error

attribute [blueprint "thm:localized-lamb-equation"
  (title := "Localized Lamb-Form Stage Momentum and Residual Decomposition")
  (latexEnv := "proposition")
  (statement := /-- Applying nested radial shell cutoffs and Bogovskii segment corrections to the stage velocity perturbation yields an exact
  localized weak step equation $\partial_t V - \Delta V + \operatorname{div}(V \otimes V) = -\nabla p + F_{\mathrm{res}}$ whose curl vanishes outside the prescribed ball around the origin. -/)
  (proof := /-- Rewrites convective self-interactions in Lamb vector form $(\operatorname{curl} v) \times v + \frac{1}{2}\nabla|v|^2$ so exterior irrotational tails become pure pressure gradients. -/)]
  CriticalNS.Scheme.StepEquation.localAt

attribute [blueprint "lem:damped-prefix-potential"
  (title := "Time-Integrated Band Potential Primitives for Local Sources")
  (latexEnv := "lemma")
  (statement := /-- Time-integrating a band-localized residual source commutes with the finite-band potential operator
  and preserves spatial smoothness and disjoint-interval vanishing. -/)
  (proof := /-- Applies Fubini's theorem componentwise against finite-band kernel test functionals. -/)]
  CriticalNS.Damped.BandSource.integral_bandPotential

attribute [blueprint "lem:dyadic-axis-differences"
  (title := "Dyadic Axis Difference Masses and Abel Summation Weights")
  (latexEnv := "lemma")
  (statement := /-- Summing discrete dyadic axis differences of damped heat-advection potentials obeys a controlled
  geometric-progression $L^1$ mass bound driven by Abel summation over age-indexed temporal blocks. -/)
  (proof := /-- Expresses each four-dimensional block difference as a telescoping sum of coordinate increments and sums the weighted exponential decay. -/)]
  CriticalNS.Damped.sum_axisDiff_mass

attribute [blueprint "lem:four-d-rounding-prefix"
  (title := "Four-Dimensional Dyadic Grouped Rounding Prefix Bounds")
  (latexEnv := "lemma")
  (statement := /-- Deterministic four-dimensional grouped rounding selects discrete pulse activations on each space-time
  cell whose cumulative prefix distributions stay uniformly bounded against the target continuous weights across every
  frequency band and coordinate axis. -/)
  (proof := /-- Iterates linear-algebraic rounding on protected high-mass rows across dyadic space-time cubes. -/)]
  CriticalNS.Damped.prefix_distribution

attribute [blueprint "lem:harmonic-annuli-decay"
  (title := "Harmonic Annulus Leray Bump Decay Estimate")
  (latexEnv := "lemma")
  (statement := /-- Away from the core support of a compactly supported vector field, its periodic Leray projection is
  harmonic and satisfies quantitative pointwise and gradient decay estimates across concentric spherical annuli. -/)
  (proof := /-- Exploits $\Delta \mathbb{P}u = 0$ on the exterior annulus together with mean-value gradient bounds for harmonic functions. -/)]
  CriticalNS.HarmonicMean.norm_leray_bump_decay

attribute [blueprint "lem:layer-misfit-jet-bound"
  (title := "Nested Radial Layer Cutoff Jet and Misfit Estimates")
  (latexEnv := "lemma")
  (statement := /-- Differentiating nested radial shell cutoffs $\chi_n$ incurs explicit algebraic powers of the collar
  factor $\zeta_n^{-1}$, uniformly bounding the localized Leray jet norms across all radial shells. -/)
  (proof := /-- Applies the multivariate Leibniz rule to smooth radial transitions scaled by the collar width $\zeta_n R$. -/)]
  CriticalNS.Fourier.rawJetMax_layer

attribute [blueprint "thm:untruncated-temporal-correction"
  (title := "4D Dyadic Block Rounding and Untruncated Damped Temporal Correction")
  (latexEnv := "proposition")
  (statement := /-- Across all retained spatial frequency bands on the compact stage window $[-r, r]$, deterministic 4D dyadic grouped rounding
  selects discrete pulse centers whose damped advection-diffusion temporal correction cancels the low-frequency cell misfit with polynomial logarithmic loss and zero time-truncation error. -/)
  (proof := /-- Combines dyadic 4D jet sampling, grouped rounding, and untruncated Duhamel heat-advection prefix bounds. -/)]
  CriticalNS.Damped.correction_uncut

attribute [blueprint "lem:orbit-impulse-selection-budget"
  (title := "Orbit Impulse Selection Band-Count and Error Budget")
  (latexEnv := "lemma")
  (statement := /-- Summing the rounded impulse errors over all active octahedral orbits and retained frequency bands
  yields an explicit grid error budget controlled polynomially in the stage scale parameter. -/)
  (proof := /-- Weights each frequency band by its active cell count and aggregates the per-band damped correction errors. -/)]
  CriticalNS.Damped.selection_grid_error_budget

attribute [blueprint "lem:position-tail-law"
  (title := "Orbit Position Probability Law and Tail Variation")
  (latexEnv := "lemma")
  (statement := /-- The spatially localized orbit activation weights satisfy a normalized probability law with controlled
  temporal variation rate and negligible far-field convolution tails. -/)
  (proof := /-- Combines radial shell energy localization with Lipschitz time-variation bounds for the cell weights. -/)]
  CriticalNS.Scheme.position_law

attribute [blueprint "lem:projected-green-profile-gradient"
  (title := "Projected Periodic Pulse Profile Gradient Bounds")
  (latexEnv := "lemma")
  (statement := /-- The Leray-projected periodized vortex pulse obeys sharp $L^\infty$ and inverse-fourth-power spatial
  gradient tail bounds controlled uniformly by the exterior Green kernel constants. -/)
  (proof := /-- Differentiates the periodic Green decomposition inside and outside the vortex core ball. -/)]
  CriticalNS.Pulse.profile_gradient_top

-- ============================================================================
-- Chapter 7 (L7 Iteration: 19 chapters, 20 nodes)
-- ============================================================================

attribute [blueprint "lem:advection-bands-sum"
  (title := "Dyadic Band-Summed Advection Energy and Stress Bounds")
  (latexEnv := "lemma")
  (statement := /-- Summing localized band-cutoff advection terms across all retained dyadic frequency bands yields
  uniform force, stress, and kinetic-energy bounds controlled by the band-switch cost. -/)
  (proof := /-- Aggregates the per-band short- and long-range advection bounds over the finite dyadic frequency spectrum. -/)]
  CriticalNS.Fourier.AdvectionBase.sum

attribute [blueprint "lem:advection-prices-pair-sum"
  (title := "Bilinear Energy Pair Sum and Grid Scale Pricing")
  (latexEnv := "lemma")
  (statement := /-- Under admissible \texttt{GridScale} and \texttt{DriftBounds} hypotheses, the pairwise kinetic-energy
  cross terms across all retained dyadic bands sum cleanly with explicit polynomial dependence on the Leray depth. -/)
  (proof := /-- Evaluates each pairwise band interaction using the short/long advection pricing lemmas and sums over dyadic indices. -/)]
  CriticalNS.Fourier.AdvectionBase.pair_sum

attribute [blueprint "lem:damped-budgets-local-source"
  (title := "Equivariant Local Source Construction from Stage Inputs")
  (latexEnv := "lemma")
  (statement := /-- Every admissible stage input induces an octahedrally equivariant, curl-localized local source
  obeying the global epoch vanishing and logarithmic damped budget bounds. -/)
  (proof := /-- Propagates octahedral equivariance through the step equation and verifies the logarithmic force/stress budgets. -/)]
  CriticalNS.Scheme.LocalSource.of_input

attribute [blueprint "lem:damped-linear-step"
  (title := "Linearized Damped Temporal Correction Step")
  (latexEnv := "lemma")
  (statement := /-- The linearized damped temporal correction cancels the low-frequency cell-average residual while
  maintaining uniform moving-band derivative and stress series bounds across the full stage time interval. -/)
  (proof := /-- Combines moving-band primitive differentiation with the linearized band-series force and stress estimates. -/)]
  CriticalNS.Damped.TimeCorrection.linear_step

attribute [blueprint "lem:damped-time-segment-deriv"
  (title := "Time Differentiation of Weighted Bogovskii Segment Operators")
  (latexEnv := "lemma")
  (statement := /-- For time-dependent compactly supported fields with strong time control, the weighted Bogovskii
  segment operator is differentiable in time under the integral sign with controlled time-derivative norm. -/)
  (proof := /-- Applies dominated convergence to the parameter-dependent segment fiber integral on $[0, 1] \times \mathbb{R}^3$. -/)]
  CriticalNS.Bogovskii.weighted_time_deriv

attribute [blueprint "lem:defect-budgets-remainder"
  (title := "Eventual Contraction of Untruncated Local Defect Remainders")
  (latexEnv := "lemma")
  (statement := /-- For sufficiently large base threshold $N$, the localized stage defect remainder—combining cutoff,
  linearization, and damped temporal correction remainders—contracts strictly below the next-stage target budget. -/)
  (proof := /-- Pairs \texttt{LocatedInput.localres} with eventual geometric remainder contraction across the symbolic exponent cone. -/)]
  CriticalNS.Scheme.eventual_remainder_uncut

attribute [blueprint "lem:energy-switches-mix"
  (title := "Outer and Large-Scale Advection-Mix Switching Estimates")
  (latexEnv := "lemma")
  (statement := /-- Across inner, outer, and large-scale frequency regimes controlled by the smooth kinetic-energy switch,
  all advection-mixing force terms decay strictly faster than the target stage residual rate. -/)
  (proof := /-- Separates the active energy window from the quiet collar and applies the regime-specific exponent bounds in each region. -/)]
  CriticalNS.Fourier.mix_large

attribute [blueprint "lem:global-traces-input"
  (title := "Global Space-Time Trace of Localized Grid Wave Inputs")
  (latexEnv := "lemma")
  (statement := /-- Assembling the active octahedral grid wave produces a smooth, equivariant, curl-localized space-time
  velocity input admitting a global weak momentum trace compatible with subcritical $L^q$ and $W^{1,p}$ norms. -/)
  (proof := /-- Combines finite-support pulse regularity with equivariant sum preservation across the active time cells. -/)]
  CriticalNS.Scheme.gridWaveInput_trace

attribute [blueprint "thm:slow-tail-asymptotics"
  (title := "Two-Sided Critical Logarithmic Superlevel Asymptotics")
  (latexEnv := "proposition")
  (statement := /-- Under slow logarithmic scales $B_n = m_n^{K m_n}$ ($K > 0$), let $a_* = 3K/\sqrt{\gamma_1 K} = 3\sqrt{K/\gamma_1} > 0$. Any limit field
  $u = \sum_{n=0}^\infty w_n$ satisfying \texttt{IncrementBounds} and \texttt{HasPeaks} obeys:
  (i) for every $H > a_*$, eventually for all large $R$ and uniformly in $t \in \mathbb{R}$,
  $R^3 |\{|u(t)| > R\}| \le \exp\bigl(H\sqrt{\log R \log\log R}\bigr)$; and
  (ii) for every $c < a_*$ and every $t$ with $E(t) > 0$, there exists $r_j \to \infty$ such that
  $r_j^3 |\{|u(t)| > r_j\}| \ge \exp\bigl(c\sqrt{\log r_j \log\log r_j}\bigr)$. -/)
  (proof := /-- Combines Chebyshev moment summation over prefix/tail stages with single-generation core ball concentration at $r_n \asymp B_n^2 / L_n$. -/)]
  CriticalNS.Slow.tails

attribute [blueprint "lem:grid-advance-corrected"
  (title := "Eventual Corrected Grid Advance and Core Peak Preservation")
  (latexEnv := "lemma")
  (statement := /-- At sufficiently large base threshold $N$, adding the damped temporal correction to the active
  grid wave advances the stage energy gap, residual norms, and curl localization while preserving the core peak lower bound. -/)
  (proof := /-- Combines the decomposed grid advance, energy gap, and corrected step bounds with core peak perturbation estimates. -/)]
  CriticalNS.Scheme.eventual_grid_corrected

attribute [blueprint "lem:grid-orbits-broad-sum"
  (title := "Solenoidal Multi-Orbit Grid Wave Sums")
  (latexEnv := "lemma")
  (statement := /-- Summing modulated traveling vortex pulses over all active octahedral grid orbits preserves exact
  solenoidality and yields uniform bounds on the broad-scale velocity and gradient amplitudes. -/)
  (proof := /-- Sums divergence-free individual orbit waves over the finite active index set and applies disjoint-core summation bounds. -/)]
  CriticalNS.Pulse.broad_sum

attribute [blueprint "lem:grid-viscosity-laplace"
  (title := "Grid Viscosity and Laplacian Dissipation Control")
  (latexEnv := "lemma")
  (statement := /-- The viscous Laplacian term of the localized grid wave is uniformly dominated by the stage
  Laplacian budget, contracting strictly faster than the target force and stress residual rates. -/)
  (proof := /-- Bounds the second-order spatial derivatives of each vortex pulse via \texttt{LocatedInput.laplace} and absorbs polynomial losses into $B_n$. -/)]
  CriticalNS.Scheme.LocatedInput.grid_laplace

attribute [blueprint "lem:inner-advection-components"
  (title := "Componentwise Inner-Core Localization Error Split")
  (latexEnv := "lemma")
  (statement := /-- Inside the inner radial core, the difference between the Bogovskii-localized field and the ambient
  Leray-projected flow splits sharply into a velocity error scaled by $\zeta_n^{-3}$ and a gradient error scaled by $\zeta_n^{-4}$. -/)
  (proof := /-- Applies harmonic mean-value velocity and gradient bounds separately on the inner collar of width $3\zeta_n R$. -/)]
  CriticalNS.Fourier.innerComponents

attribute [blueprint "lem:moving-layers-slope"
  (title := "Moving Radial Layer Cutoff Time-Slope Control")
  (latexEnv := "lemma")
  (statement := /-- As the dynamic shell radius $R(t)$ varies with $E(t)$, the time derivative of the moving radial
  layer cutoff obeys a uniform global bound controlled by the relative radius rate $|\dot R(t)| / R(t)$. -/)
  (proof := /-- Differentiates the moving radial cutoff via the chain rule and applies the dynamic shell radius rate estimate. -/)]
  CriticalNS.Scale.movingSlope_all

attribute [blueprint "lem:prior-anchors-broad"
  (title := "Prior-Generation Broad Drift Regularity and Equivariance")
  (latexEnv := "lemma")
  (statement := /-- Summing all saved prior-generation waves over their active time windows produces a continuous,
  octahedrally equivariant broad drift field with controlled amplitude and gradient away from prior vortex cores. -/)
  (proof := /-- Aggregates the saved-wave validity invariants over the finite prior history using uniform anchor separation. -/)]
  CriticalNS.Scheme.Prior.Valid.broad_equivariant

attribute [blueprint "lem:projected-pairs-correction-energy"
  (title := "Eventual Smallness of Projected Correction Kinetic Energy")
  (latexEnv := "lemma")
  (statement := /-- For sufficiently large base threshold $N$, the kinetic energy contributed by the localized temporal
  correction and its cross-pairing with the grid wave is arbitrarily small compared to the stage energy gap $\delta_n$. -/)
  (proof := /-- Combines projected band-series energy bounds with polynomial absorption along the symbolic exponent cone. -/)]
  CriticalNS.Scheme.eventual_correction_energy

attribute [blueprint "lem:pulse-families-extension"
  (title := "Lipschitz Pulse Family Time Extension and Derivative Bounds")
  (latexEnv := "lemma")
  (statement := /-- Admissible pulse amplitude modulations defined on active cell intervals extend globally in time as
  compactly supported Lipschitz functions preserving all pairwise transport and stress bounds. -/)
  (proof := /-- Composes the cell-interval modulation with metric projection onto the active closed interval. -/)]
  CriticalNS.Pulse.pulse_extension

attribute [blueprint "lem:residual-scales-grid-mix"
  (title := "Eventual Contraction of Grid-Mix Residual Scales")
  (latexEnv := "lemma")
  (statement := /-- Under any \texttt{Pace} regime, all mixed residual scales coupling the new grid wave to prior waves
  and temporal corrections contract uniformly below the next-stage residual threshold for all sufficiently large $N$. -/)
  (proof := /-- Combines the regime-generic price-restoration and Laplacian-factor absorption lemmas with the corrected-step estimate. -/)]
  CriticalNS.Scheme.eventual_grid_mix

attribute [blueprint "lem:wave-equations-advection-grid"
  (title := "Eventual Grid Wave Advection Equation Assembly")
  (latexEnv := "lemma")
  (statement := /-- On every active energy shell, the assembled grid wave satisfies the approximate Navier--Stokes
  advection-momentum balance with all pairwise self- and cross-interaction remainders controlled below stage tolerances. -/)
  (proof := /-- Synthesizes active-radius lower bounds, pairwise wave-interaction bounds, and layer commutator prices. -/)]
  CriticalNS.Scale.eventual_advection_grid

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
  $u = s'.\mathrm{velocity} - s.\mathrm{velocity}$ satisfying the core peak lower bound \texttt{StepPeak} and scale-sharp $L^2$, $L^\infty$, and $W^{1,p}$ increment bounds. -/)
  (proof := /-- Assembles the space-time grid options, avoids prior-generation vortex tubes along characteristic trajectories,
  adds the damped temporal correction, and verifies kinetic-energy pumping, curl localization, and residual contraction. -/)]
  CriticalNS.Scheme.eventual_stage_step

-- ============================================================================
-- Chapter 8 (L8 Results: 2 chapters, 7 nodes)
-- ============================================================================

attribute [blueprint "lem:weak-pressure-recovery"
  (title := "Distributional Pressure Recovery on Product Domains")
  (latexEnv := "lemma")
  (statement := /-- For any $u \in L^2_{\mathrm{loc}}(I \times \mathbb{T}^3)$, the space-time pressure pairing
  integrates cleanly against arbitrary smooth compactly supported test fields, connecting divergence-free weak
  solutions to the full pressure-coupled Navier--Stokes formulation. -/)
  (proof := /-- Bounds the periodic pressure potential $(-\Delta)^{-1}\operatorname{div}\operatorname{div}(u \otimes u)$ via $L^1$ test duality on compact time slabs. -/)]
  CriticalNS.LocalL2.pressure_abs

attribute [blueprint "thm:theorem-1-2"
  (title := "Theorem 1.2+: Unconditional Vorticity-Localized Prescribed-Energy Weak Solutions")
  (latexEnv := "theorem")
  (statement := /-- For every nonnegative compactly supported Lipschitz profile $E : \mathbb{R} \to \mathbb{R}$, center $x_0 \in \mathbb{T}^3$,
  and arbitrary localization scale $c > 0$, there exists a weak Navier--Stokes solution $u$ on $\mathbb{R} \times \mathbb{T}^3$
  satisfying $\mathrm{Profile}(E, u)$ (in particular $u \in C_t L^q \cap C_t W^{1,p}$ for all $q < 3$, $p < 3/2$, and $u(t) \notin L^{3,\infty}$ whenever $E(t) > 0$)
  such that $\operatorname{supp}\operatorname{curl} u(t) \subseteq \overline{\{x \in \mathbb{T}^3 : \mathrm{dist}(x, x_0) < c\sqrt{E(t)}\}}$ for all $t \in \mathbb{R}$. -/)
  (proof := /-- Runs the inductive construction with \texttt{Pace.cubic} centered at the origin, closes the series via
  \texttt{Iterates.localized} and \texttt{Scheme.stage\_residual}, lifts small-$c$ localization to arbitrary $c > 0$, and translates spatially to $x_0$. -/)]
  CriticalNS.exists_localized_prescribed_energy

attribute [blueprint "thm:theorem-1-1"
  (title := "Theorem 1.1: Sharp Spatial Integrability for Navier--Stokes Nonuniqueness")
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
  (proof := /-- Constructs an open-cone witness via \texttt{Scale.Exponents.of\_superlevel\_rate} along $\alpha = 2/3 + \gamma_2/3$ matching $3\sqrt{K/\gamma_1} = a$ and runs \texttt{Pace.logarithmic}. -/)]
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
  (proof := /-- Specializes \texttt{exists\_localized\_superlevel\_rate} to smooth compactly supported $E$ with $c = a_*/2$ and $H = 2a_*$ ($a_* = 4\sqrt{91}$). -/)]
  CriticalNS.exists_quantitative_superlevel_bounds

attribute [blueprint "cor:zero-trace-continuum"
  (title := "Zero-Initial-Trace Nonuniqueness, Energy Inequality Failure and Continuum Orbits")
  (latexEnv := "corollary")
  (statement := /-- For every $T > 0$, there exist distinct weak solutions $u, v$ on $(0,T) \times \mathbb{T}^3$ starting and ending at rest ($u(0)=v(0)=u(T)=v(T)=0$ a.e.)
  that define continuous paths in $C([0,T]; L^q(\mathbb{T}^3))$ for all $1 \le q < 3$, violate the energy inequality from $t = 0$, and generate continuum-many
  ($|\mathbb{R}|$) distinct $L^2(\mathbb{T}^3)$ spatial equivalence classes at every positive-energy time via torus translation. -/)
  (proof := /-- Applies Theorem 1.1 to a smooth compactly supported bump profile inside $(T/4, 3T/4)$ and evaluates nonzero Fourier modes along $\mathbb{T}^3$ translations. -/)]
  CriticalNS.periodic_zero_trace_pair

end
