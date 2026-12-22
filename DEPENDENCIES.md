# Hexagon 2612.03896v1 Dependency Graph

This document maps the logical dependency structure of [Hexagon 2612.03896v1](https://hexagonmath.org/2612.03896v1) across all 79 proof nodes (`TeX` lines `85` through `3336`) and records how each component is realized in Lean 4. Directed edges point from prerequisites to downstream steps, and `python3 scripts/graph.py` verifies that the 79-node, 135-edge graph is acyclic and consistent with [`INDEX.md`](INDEX.md).

```mermaid
flowchart TD
  D["Torus & Distributional Solutions"] --> B["Error Duality & Normalization"]
  B --> K["Lemma 2.2 (Band & Heat Kernels)"]
  H["Lemma 2.3 (Hill's Spherical Vortex)"] --> P["Lemma 2.4 & Single-Vortex Impulse"]
  K --> O["Lemma 2.5 & Discrete Options"]
  P --> O
  K --> T["Lemma 3.1 (Damped Transport)"]
  R["Lemma 3.2 (Grouped Rounding)"] --> S["Lemma 3.3 (Joint Selection)"]
  T --> S
  S --> C["Proposition 3.4 (Time Correction)"]
  O --> A["First Iteration Data & Time Correction"]
  C --> A
  A --> F["Lemma 4.1 & Vortex Interaction"]
  F --> I["Proposition 2.1 (Single Step)"]
  I --> L["Strong Limit & Subcritical Regularity"]
  F --> Q["Pointwise-in-Time Peaks & Tail"]
  Q --> M["Theorem 1.1"]
  L --> M
  I --> V["Proposition 4.2 (Slow-Pace Tail Rate)"]
  Q --> V
  B --> U["Lemma 5.1 (Nonsingular Segment Kernel)"]
  U --> Z["Lemma 5.2 (Compact Equivariant Stress)"]
  Z --> G["Octahedral Rotation & Recentering"]
  O --> G
  G --> W["Localized Correction & Commutators"]
  C --> W
  W --> J["Localized Iteration & Vorticity Support"]
  J --> N["Theorem 1.2"]
  D --> E["Zero Mode & Negative Sobolev Energy"]
  D --> Y["Weak-L³ Quadratic Product Estimate"]
  E --> X["Proposition 1.3 (Endpoint Uniqueness)"]
  Y --> X
```

## Node-by-Node Coverage Table

`TeX Lines` covers lines `85`–`3336` of the `2612.03896v1` LaTeX manuscript. `Prerequisites` lists direct mathematical inputs (`0` denotes a root node depending only on foundational definitions/Mathlib). Exact labels and line numbers for all 16 numbered results and 204 numbered equations are indexed in [`INDEX.md`](INDEX.md).

| Node | TeX Lines | Mathematical Content | Prerequisites |
|---|---|---|---|
| D | 85:113 | Navier-Stokes equations, solenoidal test fields, kinetic energy, local $L^2$, pressure and zero-mean conventions | 0 |
| REST | 98:113 | Zero field, constant-field energy, velocity rest set, time support, and triviality under global energy inequality from rest | D |
| MAIN | 114:132 | Theorem 1.1: single distributional solution simultaneously satisfying `(1.3)`–`(1.6)` | LIMIT PEAK REST |
| BUMP | 133:145 | Explicit smooth bump energy profile, positive value at $T/2$, nonuniqueness from rest, violation of energy inequality | MAIN REST |
| ORBIT | 146:147 | Translation invariance, $L^2$-continuous spatial translation orbit, connectedness, uncountably many solutions | MAIN |
| ROOT | 148:149 | Lipschitz regularity of $\sqrt{E}$ for nonnegative $E \in C^\infty_c(\mathbb{R})$ vs. closed-interval counterexample | 0 |
| LOCAL | 150:161 | Theorem 1.2: Lipschitz energy profile with smallness condition and time-dependent distributional vorticity support `(1.7)` | LOCALEND REST |
| ANY | 150:163 | Arbitrary-$c > 0$ corollary via coefficient shrinking and deduction of Theorem 1.1 from Theorem 1.2 | LOCAL |
| INTERVAL | 162:163 | Piecewise linear extension outside a compact interval, zero initial data, rest at both endpoints, harmonicity outside support ball | LOCAL REST |
| UNIQUE | 164:175 | Proposition 1.3: uniqueness from rest on $[0, T]$ including the right endpoint $T$ | CONTINUE |
| END | 176:182 | Endpoint uniqueness corollaries `(1.8)` and `(1.9)` in $C_t L^3_x$ and $C_t W^{1,3/2}_x$ | UNIQUE REG |
| SCALE | 183:199 | Euclidean scaling, critical mixed norms, weak-$L^3$ / $L^2$ interpolation, and pointwise weak-$L^3$ bounds | D |
| SMOOTH | 200:214 | Exclusion of nontrivial solutions under positive-time smoothness, energy equality, and strong zero initial trace | REST |
| CL | 215:232 | Periodic zero-trace application and fixed-interval continuous path counterexamples | BUMP |
| TUBE | 233:249 | Cross-sectional radial integrals and normalization cost | 0 |
| IDEA | 250:300 | Long-trajectory exponent comparison, short-trajectory integration by parts, total variation, and scaling heuristics | PULSE GAINS |
| MEASURE | 301:308 | Weak measurability and time integration of time-dependent finite measures on rescaled unnormalized tori | D |
| DUAL | 309:349 | Force and stress dual norms, zero-mode projection, Hahn-Banach extension, and vector/tensor measure representation | MEASURE |
| PARAM | 350:376 | Initial scales, inductive recurrence, frequency ratios, logarithmic order, and uniform constants | 0 |
| IND | 377:455 | Inductive hypotheses, common full-measure time-derivative set, physical/rescaled unit conversion, preservation of quiet windows | PARAM DUAL |
| STEP | 456:502 | Proposition 2.1: general single iteration step with full residual, energy-gap, velocity, and gradient outputs | ASSEMBLE GAP |
| KERNEL | 503:579 | Lemma 2.2: dyadic band decomposition, vector potential, heat kernel decay, low/high-frequency and dual measure bounds | DUAL |
| HILL | 580:682 | Lemma 2.3: interior/exterior profiles of Hill's spherical vortex, interface trace, traveling-wave identity, impulse, energy, and stress integral | 0 |
| PERIOD | 683:778 | Lemma 2.4: mollification, torus periodization, Green's kernel comparison, exterior tail bounds, and error tensor | HILL |
| PULSE | 779:816 | Actual vs. idealized trajectories, single-vortex evolution, endpoint vanishing, and impulse divergence identity | PERIOD |
| STRESS | 817:843 | Time grid, time-averaged forces, bandwise symmetric stress decomposition, and dual measure representatives | IND KERNEL |
| POS | 844:939 | Lemma 2.5: nine-direction tensor basis, positive envelope kernel, short-path averaged inverse operator, and tail bounds | KERNEL |
| PRIMARY | 940:987 | Primary vortex parameters, probability weights, expected impulse cancellation, and active-window energy threshold | STRESS POS PULSE |
| FILL | 988:1060 | Prior-field and energy-gap derivatives, square-root allocation, energy-filling pulses, nominal energy, and conditional expectation | PRIMARY ROOT |
| OPTIONS | 1061:1112 | Full-window source terms, centering, finite-moment Carathéodory matching, and discretization preserving joint expectations | FILL MEASURE |
| GRID | 1113:1120 | Active grid cells, support hypotheses, and interface between unlocalized and localized constructions | IND |
| DRIFT | 1121:1179 | Drift band splitting, short-wave remainder, strain domination, and damped transport operators | KERNEL IND |
| DAMP | 1180:1218 | Lemma 3.1: nonautonomous characteristics, volume preservation, weighted higher derivatives up to order $6$, and endpoint bounds | DRIFT |
| PAIR | 1219:1240 | Damped pairing estimates and long-wave uniformity | DRIFT |
| ROUND | 1241:1265 | Lemma 3.2: grouped discrepancy rounding with sharp $2\Lambda$ bound (including $\Lambda = 0$) | 0 |
| CHOOSE | 1266:1393 | Lemma 3.3: column $\ell^1$ bounds, parameter grids, continuous index intervals, decoupled transport/heat times, and rounded weights | ROUND DAMP KERNEL |
| JUMP | 1394:1448 | Short-time primitives, long heat-transport terms, and midpoint jump cancellation | GRID KERNEL |
| TWOTIME | 1449:1509 | Two-time summation, $L^1$ absolute sums, uniform bounds, and curl estimates | CHOOSE JUMP |
| COMM | 1510:1596 | Diffusion-transport commutator via independent heat and transport times, and time-cutoff derivatives | TWOTIME PAIR |
| POT | 1597:1645 | Distributional time derivative of the vector potential, short-time remainders, and error summation | COMM JUMP |
| CURL | 1646:1706 | Taking the curl, linear and quadratic cross terms, and fine-wavelength products | POT PAIR |
| CORRECTION | 1707:1751 | Proposition 3.4: evolution equation, spatial derivatives, and dual force/stress error bounds of the time correction | CURL TWOTIME |
| FIRST | 1710:1754 | Instantiation and time truncation of the time correction for the unlocalized iteration | CORRECTION OPTIONS |
| PATH | 1752:1816 | Prior vortex radii and speeds, coarse drift, and actual center displacement | IND PULSE |
| PLACE | 1817:1836 | Lemma 4.1: excluded volume across overlapping time windows and simultaneous trajectory separation | PATH |
| CROSS | 1837:1930 | Pulse norms, coarse-drift cancellation, old/new vortex cross terms, and kinetic energy inner products | PLACE PERIOD |
| ASSEMBLE | 1931:2059 | Residual assembly, modulated impulse differences, viscosity terms, and next-stage dual error budget | FIRST CROSS PULSE |
| GAP | 2060:2106 | Energy error, transition intervals, zero-set time margin, and next-stage energy gap | CROSS FIRST FILL |
| BUDGET | 2107:2131 | Physical-unit rescaling, zero initial iterate, and uniform inductive closure for a single offset $N$ | STEP PARAM |
| GAINS | 2132:2157 | Velocity and gradient $L^p$ interpolation, quartic log growth, and summability for all subcritical exponents | BUDGET |
| LIMIT | 2158:2181 | Common strong limit, weak derivatives, joint measurability, local $L^2$, nonlinear convergence, energy profile, and time support | GAINS DUAL REST |
| PRESSURE | 2175:2180 | Recovery of the zero-mean distributional pressure `(4.25)` and pressured momentum equation | LIMIT |
| CORE | 2182:2197 | Fixed positive-energy time, late-stage filler amplitude, core lower bound, and control of competing vortices and prior field | FILL PERIOD PLACE FIRST BUDGET |
| REMAINDER | 2198:2204 | Tail $L^2$ remainder sum relative to peak-squared core volume | GAINS |
| SURVIVE | 2205:2216 | Chebyshev bound on the bad set and retention of at least half the core measure in the strict superlevel set | D |
| PEAK | 2217:2222 | Equations `(4.26)` and `(4.27)`, stage shifting at fixed $t$ with $E(t) > 0$, and divergence of the weak-$L^3$ quasinorm | CORE REMAINDER SURVIVE |
| FOURIER | 2223:2238 | Spatial mean conservation and vanishing, weak-$L^3$ embeddings into $L^2$ and $L^{12/5}$, modal evolution, and truncated tests | D |
| NEG | 2239:2249 | Uniform $L^2$ projection convergence on compact images, $(-\Delta)^{-1}$ regularity, and negative Sobolev energy balance `(4.28)` | FOURIER |
| PRODUCT | 2250:2279 | Layer-cake distribution integral, smooth dyadic transitions, dyadic gradient annuli, and weak-$L^3$ quadratic product bound `(4.29)` | D |
| ABSORB | 2278:2287 | Parseval identity, convective trilinear pairing bound, and small-interval absorption in $\dot{H}^{-1}$ | PRODUCT NEG |
| CONTINUE | 2286:2287 | Strong weak-$L^3$ continuity and openness/closedness propagation of the maximal rest interval $[0, T]$ | ABSORB |
| REG | 2288:2317 | Extra fractional $H^s$ ($s < 1/2$) and temporal Hölder/Lipschitz regularity for solutions with compact time support | KERNEL D |
| SLOW | 2318:2390 | Slow logarithmic frequency schedule, re-audited constants, $K$-selection, and asymptotic log equivalence | ASSEMBLE GAP |
| TAIL | 2391:2414 | Proposition 4.2: minimal-stage selection, time-uniform upper superlevel bound, and time-dependent lower sequence | SLOW SURVIVE |
| INPUT | 2415:2482 | Octahedral rotation group ($24$ elements), localized input and radius margin, Lipschitz energy on active set, and raw residual | IND |
| CUTOFF | 2483:2541 | Spatial cutoff on solenoidal tests, equivariant averaging, local identity, and dual error bounds | INPUT DUAL |
| SEGMENT | 2542:2600 | Lemma 5.1: nonsingular segment kernel, divergence identity, convex-hull support, and $L^1$/$L^\infty$/logarithmic curl-adjoint bounds | INPUT |
| COST | 2601:2640 | Scale derivatives, spatial commutators, and Laplacian reordering estimates | SEGMENT CUTOFF |
| COMPACT | 2641:2755 | Lemma 5.2: compactly supported equivariant symmetric stress, quadratic divergence correction, and re-projection | SEGMENT CUTOFF STRESS |
| TRUNC | 2756:2843 | Re-banding, truncation of distant starting cells, and dual force/stress cost of omitted average stress | COMPACT POS |
| GROUP | 2844:2891 | Full $24$-element octahedral group orbits, energy filling, recentering, and projected moments of discrete options | TRUNC PRIMARY PULSE |
| ROTATE | 2892:2918 | Untruncated time correction, separation near and away from rotation axes, trajectory displacement, and support | GROUP CORRECTION PLACE |
| LCOST | 2919:3021 | Time-dependent spatial cutoff, nonlocal projection cost, and bandwise summation | ROTATE COST |
| LINEAR | 3022:3065 | Time-differentiation and diffusion errors, positive-radius regularization, and transition zone | LCOST COST |
| OUTER | 3066:3106 | Compact Laplacian of the prior field, moment cancellation, interior/exterior splitting, and harmonic decay | INPUT |
| INNER | 3107:3141 | Inner-ball projection difference between localized and unlocalized time corrections | LCOST SEGMENT |
| ADVECT | 3142:3222 | Advection commutation, short/long wavelength regimes, and pointwise kinetic-energy pairing | OUTER INNER |
| LSTEP | 3223:3313 | Next-stage localized residual, ordered filtering, equivariant sources, transition zone, and new energy gap | ADVECT LINEAR CROSS GROUP |
| LOCALEND | 3314:3336 | Preservation of localized hypotheses, reuse of strong limit and core peak arguments, vorticity support `(1.7)`, and translation | LSTEP ROTATE SURVIVE REST |

## Unified Proof Architecture in Lean 4

While the table above preserves the exact section order of `2612.03896v1`, the Lean formalization unifies the two existence constructions and records each standalone proposition independently:

* **Unified Localized Iteration (`LOCAL` $\implies$ `MAIN` and `TAIL`)**: [`Hexagon/IterateStep.lean`](Hexagon/IterateStep.lean), [`Hexagon/IterateConstruction.lean`](Hexagon/IterateConstruction.lean), and [`Hexagon/Existence.lean`](Hexagon/Existence.lean) parameterize the localized Section 5 convex-integration construction by an explicit frequency schedule `Pace`. Instantiating `Pace.cubic` yields `Hexagon.theorem12` (`Theorem 1.2`), from which `main_of_localized` deduces `Hexagon.theorem11` (`Theorem 1.1`). Instantiating `Pace.logarithmic` with offset $N \ge 28$ inside the same localized engine yields `Hexagon.localized_with_distribution` (combining `Profile E u`, localized vorticity support, and quantitative weak-$L^3$ superlevel bounds for Lipschitz $E$), from which `Hexagon.proposition42` (`Proposition 4.2`) in [`Hexagon/Quantitative.lean`](Hexagon/Quantitative.lean) establishes for smooth compactly supported nonnegative $E$ a single solution with `Profile E u`, a time-uniform upper superlevel bound for all sufficiently large thresholds $R$, and a time-dependent sequence lower bound $r_j \to \infty$ at each positive-energy time (without including the vorticity-support clause in its stated conclusion).
* **Standalone Unlocalized Single Step (`STEP`)**: `Hexagon.proposition21` (`Proposition 2.1`) is proved independently in [`Hexagon/DampedSingleIteration.lean`](Hexagon/DampedSingleIteration.lean) for general prior histories, sharing the pulse, damped-transport, and physical-rescaling infrastructure; `lemma41` (`Lemma 4.1`) is proved in [`Hexagon/PlainDriftPrice.lean`](Hexagon/PlainDriftPrice.lean).
* **Global Patching of Time Corrections (`POS`, `CORRECTION`)**: General $L^1$ positive-envelope estimates are proved in [`Hexagon/PositiveGeneral.lean`](Hexagon/PositiveGeneral.lean) and [`Hexagon/PositiveLemma.lean`](Hexagon/PositiveLemma.lean). [`Hexagon/GlobalCorrection.lean`](Hexagon/GlobalCorrection.lean) and [`Hexagon/CorrectionPatching.lean`](Hexagon/CorrectionPatching.lean) patch finite-window rounded selections (`Damped.proposition_3_4_global`) so the full-line and truncated time corrections share a common discrete selection.
* **Extra Regularity, Pressure, and Introductory Corollaries (`REG`, `PRESSURE`, `SCALE`, `SMOOTH`, `CL`, `ORBIT`, `IDEA`)**: Fractional spatial regularity $C_t H^s_x$ ($s < 1/2$) and temporal regularity are established in [`Hexagon/RegularityHs.lean`](Hexagon/RegularityHs.lean) and [`Hexagon/RegularityHolder.lean`](Hexagon/RegularityHolder.lean); pressure recovery `(4.25)` in [`Hexagon/PressureEquation.lean`](Hexagon/PressureEquation.lean), [`Hexagon/PressureDistribution.lean`](Hexagon/PressureDistribution.lean), [`Hexagon/PressureAt.lean`](Hexagon/PressureAt.lean), and [`Hexagon/PressurePath.lean`](Hexagon/PressurePath.lean); translation orbits in [`Hexagon/TranslationOrbit.lean`](Hexagon/TranslationOrbit.lean); Euclidean scaling and weak-$L^3$ invariance in [`Hexagon/EuclideanScale.lean`](Hexagon/EuclideanScale.lean), [`Hexagon/EuclideanEquation.lean`](Hexagon/EuclideanEquation.lean), and [`Hexagon/EuclideanWeak.lean`](Hexagon/EuclideanWeak.lean); smooth zero-trace triviality in [`Hexagon/SmoothEnergyBalance.lean`](Hexagon/SmoothEnergyBalance.lean) and [`Hexagon/SmoothEnergyTrace.lean`](Hexagon/SmoothEnergyTrace.lean); periodic continuous-path examples in [`Hexagon/PeriodicApplication.lean`](Hexagon/PeriodicApplication.lean); and trajectory impulse/measure identities in [`Hexagon/PathIdentity.lean`](Hexagon/PathIdentity.lean) and [`Hexagon/HillPathTest.lean`](Hexagon/HillPathTest.lean).
* **Critical Endpoint Uniqueness (`FOURIER`, `NEG`, `PRODUCT`, `ABSORB`, `CONTINUE`, `UNIQUE`, `END`)**: [`Hexagon/NegativeOperator.lean`](Hexagon/NegativeOperator.lean), [`Hexagon/IntervalEvolution.lean`](Hexagon/IntervalEvolution.lean), and [`Hexagon/NegativeBalance.lean`](Hexagon/NegativeBalance.lean) establish mean conservation/vanishing and the $\dot{H}^{-1}$ negative Sobolev energy balance `(4.28)`. [`Hexagon/WeakProduct.lean`](Hexagon/WeakProduct.lean) proves the weak-$L^3$ dyadic quadratic product estimate `(4.29)`. [`Hexagon/EndpointUniqueness.lean`](Hexagon/EndpointUniqueness.lean) combines absorption and continuity propagation across $[0, T]$ to prove `Hexagon.proposition13` (`Proposition 1.3`) and the endpoint uniqueness corollaries `(1.8)`–`(1.9)`, without invoking any property specific to the constructed nonunique solutions.
