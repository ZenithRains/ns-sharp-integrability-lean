# Critical Spatial Integrability for 3D Navier–Stokes Nonuniqueness (`CriticalNS`)

This repository contains the monograph-grade **Lean 4 (`v4.36.0`)** formalization of sharp spatial integrability and vorticity-localized nonuniqueness for the three-dimensional incompressible Navier–Stokes equations on $\mathbb{T}^3 = (\mathbb{R}/\mathbb{Z})^3$, accompanying:

> **Sharp Spatial Integrability for Navier–Stokes Nonuniqueness**  
> Ruiyi Zhang and Xiaoxin Zheng

Every theorem, proposition, and lemma is machine-checked unconditionally on **Lean `v4.36.0`** and **Mathlib `v4.36.0`**, with **zero `sorry`**, **zero compiler warnings** (`warningAsError = true` enforced in `lakefile.toml`), **zero custom axioms** outside Lean's foundational triple `{propext, Classical.choice, Quot.sound}`, strict 10-rank acyclic layer isolation, and fresh-environment replay through **Lean's kernel** (`scripts/Replay.lean` via `scripts/check.py --require-english`).

---

## 10-Minute Referee & Reader Guide

The library (`CriticalNS`, **80 `.lean` modules** totaling **78,152 lines**: `Statement`, `Overview`, 8 layer barrels, 69 monograph chapters, and root aggregator; **11,677** kernel-verified project constants across **82,693** declarations, every file $\le 2,110$ lines and 67 of 69 chapters $< 1,500$ lines) is organized so a mathematician or referee can audit the statements and traverse the complete proof chain in ten minutes:

1. **Read the standalone Mathlib-only PDE specification — [`CriticalNS/Statement.lean`](CriticalNS/Statement.lean) (~325 lines)**  
   Imports **only five standard Mathlib modules** (zero internal proof files) and declares the native scoped PDE notations (`∫𝕋`, `‖·‖_{L[p]}`, `‖·‖_{L[3,∞]}`, `∂[j]`, `Δₓ`). Defines the flat three-torus `Torus = Fin 3 → UnitAddCircle` with normalized Haar measure `dx`, weak Navier–Stokes solutions (`SolvesOn`), subcritical Lebesgue/Sobolev spaces (`ContinuousLp`, `ContinuousW1p`), the scale-critical Lorentz endpoint (`WeakThree`, `eWeakLpNorm`, `MemWeakLp`, `ContinuousWeakThreeOn`), prescribed-energy solution profiles (`Profile`), distributional spatial vorticity support (`curlSupport`), and two-sided critical logarithmic superlevel asymptotics (`SuperlevelRate`).

2. **Walk the end-to-end two-act proof spine — [`CriticalNS/Overview.lean`](CriticalNS/Overview.lean) (~215 lines)**  
   Traces the entire proof top-to-bottom across ten milestone theorems in two self-contained acts:
   * **Act I — Critical Endpoint Uniqueness in $C([0, T]; L^{3,\infty}(\mathbb{T}^3))$**: Torus Sobolev embedding $W^{1,p}(\mathbb{T}^3) \hookrightarrow L^{3p/(3-p)}(\mathbb{T}^3)$ $\to$ endpoint Lorentz–Sobolev trilinear convective flux estimate $L^{3,\infty} \cdot H^1 \to L^2$ $\to$ exact $\dot{H}^{-1}(\mathbb{T}^3)$ negative-Sobolev energy equality $\to$ right-continuity absorption and forward uniqueness from rest (without zero-mean or energy-inequality assumptions).
   * **Act II — Unified Vorticity-Localized Convex Integration & Non-Equimeasurable Continuum**: Symbolic 6-parameter step-exponent and radial-shell cone `[Scale.Exponents]` $\to$ `Pace`-parameterized inductive stage advance (traveling Hill spherical vortices on 24-element octahedral $SO(3)$ orbits, 4D dyadic grouped rounding with untruncated damped advection-diffusion temporal corrections, and nonsingular 3D Bogovskii segment localization) $\to$ subcritical series closure $\to$ unconditional $\forall c > 0$ vorticity localization under `Pace.cubic` and parametric $\forall a > 3\sqrt{91}$ critical superlevel rates + continuum-many mutually non-equimeasurable solutions under `Pace.logarithmic r K`.

3. **Explore the interactive dependency DAG — [`Blueprint.lean`](Blueprint.lean) & `blueprint/`**  
   `LeanArchitect` extracts the exact kernel-verified declaration DAG across **86 core mathematical milestones** achieving **1:1 coverage across all 69 monograph chapters** into a clickable web dependency graph (`blueprint/web/dep_graph_document.html`) and print monograph (`blueprint/print/print.pdf`).

---

## Main Formalized Results

| Result | Lean Declaration | Monograph Chapter | Mathematical Statement |
|---|---|---|---|
| **Endpoint Uniqueness (Prop. 1.3)** | `CriticalNS.uniqueness_of_continuous_weakL3` | [`CriticalNS/Uniqueness/EndpointUniqueness.lean`](CriticalNS/Uniqueness/EndpointUniqueness.lean) | Every weak Navier–Stokes solution on $(0, T) \times \mathbb{T}^3$ belonging to $C([0, T]; L^{3,\infty}(\mathbb{T}^3))$ with $u(0) = 0$ a.e. vanishes a.e. on $[0, T]$, without assuming zero spatial mean or an energy inequality. |
| **Critical $L^3$ & $W^{1,3/2}$ Corollaries** | `CriticalNS.unique_of_continuousLp_three`, `CriticalNS.unique_of_continuousW1p_three_halves` | [`CriticalNS/Uniqueness/EndpointUniqueness.lean`](CriticalNS/Uniqueness/EndpointUniqueness.lean) | Uniqueness from rest in $C(\mathbb{R}; L^3(\mathbb{T}^3))$ and $C(\mathbb{R}; W^{1,3/2}(\mathbb{T}^3))$, proving sharpness of $q < 3$ and $p < 3/2$. |
| **Unconditional Localized Nonuniqueness (Thm. 1.2+)** | `CriticalNS.exists_localized_prescribed_energy` | [`CriticalNS/Results/Nonuniqueness.lean`](CriticalNS/Results/Nonuniqueness.lean) | For every nonnegative compactly supported Lipschitz profile $E$, center $x_0 \in \mathbb{T}^3$, and **arbitrary** $c > 0$, there exists a weak solution realizing `Profile E u` ($u \in \bigcap_{q < 3} C_t L^q \cap \bigcap_{p < 3/2} C_t W^{1,p}$, $\|u(t)\|_{L^2}^2 = E(t)$, $u(t) \notin L^{3,\infty}$ when $E(t) > 0$) with $\operatorname{supp}\operatorname{curl} u(t) \subseteq \overline{B(x_0, c\sqrt{E(t)})}$ for all $t \in \mathbb{R}$. |
| **Smooth Prescribed Energy (Thm. 1.1)** | `CriticalNS.exists_prescribed_energy` | [`CriticalNS/Results/Nonuniqueness.lean`](CriticalNS/Results/Nonuniqueness.lean) | Smooth compactly supported nonnegative kinetic-energy realization in $\bigcap_{1 \le q < 3} C(\mathbb{R}; L^q(\mathbb{T}^3)) \cap \bigcap_{1 \le p < 3/2} C(\mathbb{R}; W^{1,p}(\mathbb{T}^3))$ blowing up in $L^{3,\infty}(\mathbb{T}^3)$ whenever $E(t) > 0$. |
| **Parametric Critical Superlevel Rate** | `CriticalNS.exists_localized_superlevel_rate` | [`CriticalNS/Results/Nonuniqueness.lean`](CriticalNS/Results/Nonuniqueness.lean) | Every critical superlevel rate $a > 3\sqrt{91}$ ($= \inf 3\sqrt{K/\gamma_1} \approx 28.6182$ over the open symbolic exponent and radial-shell cone with $\gamma_1 \nearrow 1/7$ and $K \searrow 13$) on $W(R) = \sqrt{\log R \log\log R}$ is realized jointly with $\forall c > 0$ vorticity localization. |
| **Non-Equimeasurable Continuum** | `CriticalNS.uncountable_non_equimeasurable_solutions` | [`CriticalNS/Results/Nonuniqueness.lean`](CriticalNS/Results/Nonuniqueness.lean) | Continuum-many ($\ge \mathfrak{c} = |\mathbb{R}|$) vorticity-localized weak solutions sharing the same kinetic energy $E$ whose spatial velocity fields have pairwise distinct distribution functions at every positive-energy time (hence are mutually non-equimeasurable modulo all volume-preserving rearrangements of $\mathbb{T}^3$). |
| **Quantitative Superlevel Bounds (Prop. 4.2)** | `CriticalNS.exists_quantitative_superlevel_bounds` | [`CriticalNS/Results/Nonuniqueness.lean`](CriticalNS/Results/Nonuniqueness.lean) | Uniform-in-time upper bound $\sup_t R^3 |\{|u(t)| > R\}| \le \exp(H\sqrt{\log R \log\log R})$ for large $R$ and positive-energy lower bound $\exp(c\sqrt{\log r_j \log\log r_j}) \le r_j^3 |\{|u(t)| > r_j\}|$ along $r_j \to \infty$. |
| **Zero-Trace Nonuniqueness** | `CriticalNS.periodic_zero_trace_pair` | [`CriticalNS/Results/Nonuniqueness.lean`](CriticalNS/Results/Nonuniqueness.lean) | Distinct weak solutions on $(0, T) \times \mathbb{T}^3$ starting and ending at rest in $\bigcap_{1 \le q < 3} C([0, T]; L^q(\mathbb{T}^3))$ that violate the energy inequality from $t = 0$. |

---

## 8-Layer Acyclic Monograph Architecture

`scripts/check.py` enforces a strict forward-only 10-rank DAG (`Statement` $\to$ `Foundation` $\to$ `Uniqueness` $\perp$ `Scales` $\to$ `Transport` $\to$ `Vortex` $\to$ `Correction` $\to$ `Iteration` $\to$ `Results` $\to$ `Overview`), where `CriticalNS.Uniqueness` is physically decoupled from all convex-integration layers (`Scales`–`Iteration`):

| Rank | Layer | Chapters | Scope |
|---|---|---:|---|
| 0 | [`CriticalNS/Statement.lean`](CriticalNS/Statement.lean) | 1 | Pure Mathlib-only PDE definitions, native scoped PDE notation (`∫𝕋`, `‖·‖_{L[p]}`, `‖·‖_{L[3,∞]}`, `∂[j]`, `Δₓ`), Lorentz/Sobolev predicates, and main specification types |
| 1 | [`CriticalNS/Foundation/`](CriticalNS/Foundation/) | 5 | Space-time tests, torus Fourier analysis, Leray/Biot–Savart calculus, dyadic band multipliers, heat/Sobolev kernels |
| 2 | [`CriticalNS/Uniqueness/`](CriticalNS/Uniqueness/) | 5 | Loomis–Whitney torus Sobolev embedding, Lorentz layer-cake interpolation, dyadic weak-product trilinear flux estimate, $\dot{H}^{-1}$ evolution, endpoint uniqueness from rest |
| 3 | [`CriticalNS/Scales/`](CriticalNS/Scales/) | 3 | Symbolic step-exponent cone `Scale.Exponents` & LP entry points, logarithmic superlevel asymptotics, `Pace` (`cubic` vs. `logarithmic r K`) & `StepContext` |
| 4 | [`CriticalNS/Transport/`](CriticalNS/Transport/) | 7 | Inter-pulse separation, `PDEAtlas` volume-preserving torus flows, positive band-limited envelopes, weighted damped-advection Lyapunov jet decay, Hill spherical vortex & Riesz dual measures |
| 5 | [`CriticalNS/Vortex/`](CriticalNS/Vortex/) | 13 | Nonsingular 3D Bogovskii segment operator, transport commutators, 24-element octahedral $SO(3)$ stress frames & disjoint orbit placement, compact divergence inversion, Biot–Savart Green tails |
| 6 | [`CriticalNS/Correction/`](CriticalNS/Correction/) | 15 | Adjoint curl ray kernels, Abel damped weights, harmonic annular decay, 4D dyadic grouped rounding, untruncated damped advection-diffusion temporal corrections, localized Lamb equation |
| 7 | [`CriticalNS/Iteration/`](CriticalNS/Iteration/) | 19 | Multi-scale space-time grid assembly, prior-wave trajectory separation, defect & viscosity budgets, uniform-threshold inductive stage advance (`Stage`, `construct`), weak space-time limit closure |
| 8 | [`CriticalNS/Results/`](CriticalNS/Results/) | 2 | Pressure recovery, exterior harmonicity, fractional $H^s$ regularity ($s < 1/2$), unconditional $\forall c > 0$ localization, $\forall a > 3\sqrt{91}$ superlevel continuum, zero-trace corollaries |
| 9 | [`CriticalNS/Overview.lean`](CriticalNS/Overview.lean) | 1 | Two-act end-to-end proof spine synthesizing Act I (Uniqueness) and Act II (Convex Integration) |

---

## Reproducible Build & Independent Kernel Verification

### Prerequisites

Install [`elan`](https://github.com/leanprover/elan). The pinned toolchain (`leanprover/lean4:v4.36.0`), Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), and `LeanArchitect` (`4b28c63de73395e13f36f4e4af598964c1d6eeae`) are locked in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).

### Verification Commands

```sh
# 1. Isolated build of the endpoint uniqueness branch (zero convex-integration dependencies)
lake build CriticalNS.Uniqueness

# 2. Full library + interactive Blueprint compilation
lake build CriticalNS Blueprint

# 3. Source hygiene (100% English, <= 2,500 lines/file), 10-rank acyclic DAG check,
#    vendored PDEAtlas SHA-1 audit, standard-axiom whitelist, and fresh Lean kernel replay
lake env python3 scripts/check.py --require-english

# 4. Interactive Blueprint LaTeX JSON/TeX extraction (print PDF & clickable web DAG)
lake build Blueprint:blueprint Blueprint:blueprintJson
```

For additional module-by-module cross-replay via `leanchecker`, append `--per-module` to `scripts/check.py`.

---

## License & Attribution

Original code in this repository is Copyright 2026 Ruiyi Zhang and Xiaoxin Zheng, distributed under the **Apache License, Version 2.0** (see [`LICENSE`](LICENSE)). Adapted and vendored Apache-2.0 components from `lean-dojo/PDEAtlas`, `openai/NavierStokesAndEuler`, `google-deepmind/formal-papers` (`PaperLib`), and `TauCetiProject/TauCeti` retain their full upstream attribution notices in [`SOURCES.md`](SOURCES.md), [`LICENSES/`](LICENSES/), and [`vendor/PDEAtlas/`](vendor/PDEAtlas/).
