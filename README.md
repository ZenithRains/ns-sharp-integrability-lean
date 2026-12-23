# Sharp Spatial Integrability for Navier-Stokes Nonuniqueness (Lean 4 Formalization)

[![Lean 4 Kernel Verification](https://github.com/ZenithRains/ns-sharp-integrability-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/ZenithRains/ns-sharp-integrability-lean/actions/workflows/verify.yml)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-22-000075.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000075)

This repository contains the complete Lean 4 formalization of the paper:

> **Sharp Spatial Integrability for Navier-Stokes Nonuniqueness**  
> Ruiyi Zhang and Xiaoxin Zheng  
> [Hexagon 2612.03896v1](https://hexagonmath.org/2612.03896v1)

Every numbered theorem, proposition, and lemma in the paper (**16/16 results**) is formalized and proved unconditionally on **Lean `v4.36.0`** and **Mathlib `v4.36.0`**, with zero `sorry` in the proof development, zero custom axioms, repository-wide fresh-environment replay through **Lean's kernel** across all **849 local modules** (`Hexagon.*`) and **13 vendored upstream ODE modules** (`PDE.*`), and `Comparator` verification of the proof export for the four advertised theorems in [`Challenge.lean`](Challenge.lean) under Lean's kernel, `con-ron`, and `NanoDa`.

---

## Main Results

The definitions of the three Section 1 target propositions (`Theorem11`, `Theorem12`, `Proposition13`) live in a standalone 160-line file, [`Hexagon/Statement.lean`](Hexagon/Statement.lean), which imports **only Mathlib** (no internal proof modules).

| Paper Result | Statement Type | Proof Term | Source File | Description |
|---|---|---|---|---|
| **Theorem 1.1** | `Hexagon.Theorem11` | `Hexagon.theorem11` | [`Hexagon/Existence.lean`](Hexagon/Existence.lean) | Unforced distributional Navier-Stokes flows on $\mathbb{T}^3$ with arbitrary smooth compactly supported nonnegative kinetic energy $E$, simultaneously in $C_t L^q_x$ ($1 \le q < 3$) and $C_t W^{1,p}_x$ ($1 \le p < 3/2$), outside weak $L^3$ whenever $E(t) > 0$. |
| **Theorem 1.2** | `Hexagon.Theorem12` | `Hexagon.theorem12` | [`Hexagon/Existence.lean`](Hexagon/Existence.lean) | Prescribed nonnegative compactly supported Lipschitz energy $E$ with distributional vorticity support confined at every time $t$ to $\overline{B(x_0, c\sqrt{E(t)})}$ (arbitrary-$c > 0$ corollary: `Hexagon.theorem12_chinese`). |
| **Proposition 1.3** | `Hexagon.Proposition13` | `Hexagon.proposition13` | [`Hexagon/EndpointUniqueness.lean`](Hexagon/EndpointUniqueness.lean) | Uniqueness from rest on $[0, T]$ for any distributional solution on $(0, T)$ strongly continuous into weak $L^3$ on $[0, T]$ (without zero-mean, pressure, or energy-inequality assumptions); critical $C_t L^3_x$ and $C_t W^{1,3/2}_x$ corollaries included. |
| **Proposition 2.1** | — | `Hexagon.proposition21` | [`Hexagon/DampedSingleIteration.lean`](Hexagon/DampedSingleIteration.lean) | General torus single convex-integration iteration step for arbitrary prior velocity histories satisfying the inductive residual and energy-gap bounds. |
| **Proposition 4.2** | — | `Hexagon.proposition42` | [`Hexagon/Quantitative.lean`](Hexagon/Quantitative.lean) | For nonnegative $E \in C^\infty_c(\mathbb{R})$, existence of one velocity field $u$ satisfying `Profile E u` and constants $0 < c < H$ (chosen prior to time) giving an upper bound $\sup_t R^3 |\{|u(t)| > R\}| \le \exp(H\sqrt{\log R \log \log R})$ uniform in time for all sufficiently large thresholds $R$, and at each positive-energy time $t$ ($E(t) > 0$) a lower bound $\exp(c\sqrt{\log r_j \log \log r_j}) \le r_j^3 |\{|u(t)| > r_j\}|$ along a sequence of thresholds $r_j \to \infty$ that may depend on $t$ (joint vorticity-support localization and these tail bounds for Lipschitz $E$: `Hexagon.localized_with_distribution`). |

### Supporting Numbered Propositions and Lemmas

| Paper Result | Representative Lean Declarations | Source Modules |
|---|---|---|
| **Lemma 2.2** (`lem:kernel`) | `heat_vector_measure`, `heat_stress_measure`, `residualBand_estimates` | [`Hexagon/HeatTensor.lean`](Hexagon/HeatTensor.lean), [`Hexagon/ResidualBands.lean`](Hexagon/ResidualBands.lean), [`Hexagon/ResidualCutoff.lean`](Hexagon/ResidualCutoff.lean) |
| **Lemma 2.3** (`lem:hill`) | `Hill.traveling_vortex` | [`Hexagon/HillMass.lean`](Hexagon/HillMass.lean) |
| **Lemma 2.4** (`lem:periodic`) | `periodic_lemma` | [`Hexagon/PeriodicLemma.lean`](Hexagon/PeriodicLemma.lean) |
| **Lemma 2.5** (`lem:positive`) | `lemma_2_5` | [`Hexagon/PositiveLemma.lean`](Hexagon/PositiveLemma.lean) |
| **Lemma 3.1** (`lem:damped`) | `damped_transport` | [`Hexagon/DampedSobolev.lean`](Hexagon/DampedSobolev.lean), [`Hexagon/DampedPhysical.lean`](Hexagon/DampedPhysical.lean) |
| **Lemma 3.2** (`lem:round`) | `Rounding.grouped_rounding_nonempty`, `Rounding.grouped_rounding` | [`Hexagon/Rounding.lean`](Hexagon/Rounding.lean) |
| **Lemma 3.3** (`lem:choose`) | `lemma_3_3`, `lemma_3_3_tests` | [`Hexagon/DampedJoint.lean`](Hexagon/DampedJoint.lean), [`Hexagon/FiniteJoint.lean`](Hexagon/FiniteJoint.lean) |
| **Proposition 3.4** (`prop:time`) | `Damped.proposition_3_4_global` | [`Hexagon/GlobalCorrection.lean`](Hexagon/GlobalCorrection.lean) |
| **Lemma 4.1** (`lem:placement`) | `lemma41` | [`Hexagon/PlainDriftPrice.lean`](Hexagon/PlainDriftPrice.lean) |
| **Lemma 5.1** (`lem:segment`) | `mass_higher`, `norm_higher`, `mass_curlAdj_both_log` | [`Hexagon/SegmentHigher.lean`](Hexagon/SegmentHigher.lean), [`Hexagon/SegmentAdjLog.lean`](Hexagon/SegmentAdjLog.lean) |
| **Lemma 5.2** (`lem:compact`) | `exists_layerStress`, `eventual_actual_layerStress` | [`Hexagon/LayerStress.lean`](Hexagon/LayerStress.lean), [`Hexagon/ActualLayerStress.lean`](Hexagon/ActualLayerStress.lean) |

---

## Quick Referee Audit

1. **Read the standalone Mathlib-only problem statements**: Inspect [`Challenge.lean`](Challenge.lean) (or [`Hexagon/Statement.lean`](Hexagon/Statement.lean)) together with the definition and quantifier checklist in [`REVIEW.md`](REVIEW.md). Both `Challenge.lean` and `Hexagon/Statement.lean` import **only four standard Mathlib modules**, so verifying statement fidelity requires no familiarity with the 800+ internal proof files.
2. **Verify with `lake comparator` (Palomar Registry layout)**: [`comparator.json`](comparator.json) compares the four selected theorems (`Hexagon.theorem11`, `Hexagon.theorem12`, `Hexagon.proposition13`, and `Hexagon.proposition42`) between [`Challenge.lean`](Challenge.lean) and [`Solution.lean`](Solution.lean) and checks their exported proof graph under Lean's kernel and the independent external kernels `con-ron` and `NanoDa`, permitting only `{propext, Quot.sound, Classical.choice}`; project metadata is recorded in [`formalization.yaml`](formalization.yaml). Repository-wide replay across all 862 modules (including standalone results not imported by `Solution.lean`, such as `Hexagon.proposition21`) is performed separately through Lean's kernel by `scripts/check.py`.
3. **Inspect types and transitive axioms interactively**:
   ```lean
   import Hexagon.Quantitative
   import Hexagon.DampedSingleIteration
   import Hexagon.EndpointUniqueness

   #check (Hexagon.theorem11 : Hexagon.Theorem11)
   #check (Hexagon.theorem12 : Hexagon.Theorem12)
   #check (Hexagon.proposition13 : Hexagon.Proposition13)
   #check Hexagon.proposition21
   #check Hexagon.proposition42

   #print axioms Hexagon.theorem11
   #print axioms Hexagon.theorem12
   #print axioms Hexagon.proposition13
   #print axioms Hexagon.proposition21
   #print axioms Hexagon.proposition42
   ```
   Every declaration depends exclusively on Lean's three standard foundational axioms: `propext`, `Classical.choice`, and `Quot.sound`.

---

## Building and Independent Kernel Replay

### Prerequisites

Install [`elan`](https://github.com/leanprover/elan) (the Lean version manager). The pinned toolchain (`leanprover/lean4:v4.36.0`) and locked Mathlib revision (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) are configured automatically by [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).

### Reproducible Verification Commands

```sh
# 1. Download precompiled Mathlib cache for the imported Mathlib slice
lake exe cache get $(awk '/^(public )?import Mathlib[.]/{print $NF}' Hexagon/*.lean $(find vendor -name '*.lean') | sort -u)

# 2. Full project compilation (8,384 build jobs)
lake build

# 3. Axiom audit, vendored SHA-1 check, and shared-environment kernel replay
lake env python3 scripts/check.py

# 4. Dependency DAG and manuscript label index consistency check
python3 scripts/graph.py
```

For exhaustive per-module cross-replay through the standalone `leanchecker` binary, run:

```sh
lake env python3 scripts/check.py --per-module
```

### What `scripts/check.py` Verifies

* **Axiom Whitelist (`Audit.lean`)**: Evaluates `#print axioms` across **8,095** project declarations and verifies that no axioms outside `{propext, Classical.choice, Quot.sound}` appear.
* **Root Module Completeness (`Hexagon.lean`)**: Confirms that `Hexagon.lean` imports every `.lean` module under `Hexagon/` without omission.
* **Upstream Integrity (`vendor/PDEAtlas/UPSTREAM.json`)**: Verifies the exact Git blob SHA-1 digest of all **13** vendored `PDEAtlas` files.
* **Fresh-Environment Kernel Replay (`scripts/Replay.lean`)**: Loads only external library `.olean` imports (`Init`, `Std`, `Lean`, `Mathlib`), rejects any preloaded `Hexagon.*` or `PDE.*` assumptions, and replays **15,788 constants** across **862 modules** (**80,294** transitive declarations) through `Lean.Environment.replay` in topological order. Only **11** compiler-generated `_unsafe_rec` structural recursion helpers are skipped and explicitly printed; none occur in the transitive dependency closure of any theorem.

---

## Repository Guide

* [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml) — Palomar Registry / `lake comparator` challenge-solution pair and v0.4 project metadata.
* [`Hexagon/Statement.lean`](Hexagon/Statement.lean) — Standalone Mathlib-only mathematical definitions and Section 1 theorem statements (`Theorem11`, `Theorem12`, `Proposition13`).
* [`Hexagon/`](Hexagon/) — All 849 Lean 4 proof modules.
* [`Audit.lean`](Audit.lean) — Automated `#print axioms` audit target covering 8,095 declarations.
* [`REVIEW.md`](REVIEW.md) — Quantifier-by-quantifier and definition-by-definition audit guide comparing `Statement.lean` against pages 1–3 of `Hexagon 2612.03896v1`.
* [`DEPENDENCIES.md`](DEPENDENCIES.md) — Complete 79-node, 135-edge mathematical dependency DAG and Lean module mapping.
* [`INDEX.md`](INDEX.md) — Cross-reference index mapping all 16 numbered results and 204 numbered equations of `Hexagon 2612.03896v1` to dependency nodes.
* [`SOURCES.md`](SOURCES.md) — Declaration-level provenance and attribution for vendored and adapted open-source code ([`vendor/PDEAtlas/`](vendor/PDEAtlas/) and [`LICENSES/`](LICENSES/)).
* [`scripts/`](scripts/) — Kernel replay harness (`Replay.lean`), axiom/manifest audit runner (`check.py`), and dependency DAG verifier (`graph.py`).

---

## License and Attribution

Original code in this repository is Copyright 2026 Ruiyi Zhang and Xiaoxin Zheng, distributed under the **Apache License, Version 2.0** (see [`LICENSE`](LICENSE)). Third-party adapted and vendored Apache-2.0 components from `lean-dojo/PDEAtlas`, `openai/NavierStokesAndEuler`, `google-deepmind/formal-papers` (`PaperLib`), and `TauCetiProject/TauCeti` retain their upstream notices in [`SOURCES.md`](SOURCES.md), [`LICENSES/`](LICENSES/), and [`vendor/PDEAtlas/`](vendor/PDEAtlas/).
