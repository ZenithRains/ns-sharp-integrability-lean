# Statement and Definition Audit Guide

This guide compares the standalone formal definitions in [`Challenge.lean`](Challenge.lean) and [`Hexagon/Statement.lean`](Hexagon/Statement.lean) line-by-line against Section 1 (pages 1–3) and Proposition 4.2 of [Hexagon 2612.03896v1](https://hexagonmath.org/2612.03896v1).

`Hexagon/Statement.lean` imports **only four Mathlib modules** (`AddCircleMulti`, `ContDiff.Deriv`, `PiL2`, `Integral.Prod`) and defines `Theorem11`, `Theorem12`, and `Proposition13` as pure `Prop` targets at the bottom of the file.

---

## Quantifier Order and Scope

* **Theorem 1.1** (page 2, TeX lines 115–131; `Hexagon.Theorem11`):
  Given any nonnegative $E \in C^\infty_c(\mathbb{R})$, there exists **a single** distributional velocity field $u : \mathbb{R} \to \mathbb{T}^3 \to \mathbb{R}^3$ satisfying `Profile E u`:
  1. $u$ solves the unforced unit-viscosity incompressible Navier-Stokes equations on $\mathbb{R} \times \mathbb{T}^3$ (`SolvesOn univ u`) and has spatial mean zero at every time (`MeanZero u`);
  2. for every $t \in \mathbb{R}$, $\int_{\mathbb{T}^3} |u(t, x)|^2 \, \mathrm{d}x = E(t)$, and $\operatorname{supp}_t u = \operatorname{supp} E$;
  3. for every $1 \le q < 3$, $u \in C(\mathbb{R}; L^q(\mathbb{T}^3))$ (`ContinuousLp q u`), and for every $1 \le p < 3/2$, $u \in C(\mathbb{R}; W^{1,p}(\mathbb{T}^3))$ (`ContinuousW1p p u`);
  4. at every time $t$ with $E(t) > 0$, $u(t) \notin L^{3,\infty}(\mathbb{T}^3)$ (`¬ WeakThree (u t)`).
  One single velocity witness $u$ simultaneously discharges all time and exponent quantifiers.

* **Theorem 1.2** (page 3, TeX lines 150–161; `Hexagon.Theorem12`):
  Given any nonnegative compactly supported Lipschitz profile $E$ (`LipEnergy E`), any center $x_0 \in \mathbb{T}^3$, and any $c > 0$ satisfying the smallness condition $c \sqrt{1 + \|E\|_\infty} < 1/40$, there exists a velocity field $u$ satisfying `Profile E u` together with equation `(1.7)` at every time $t$:
  $$\operatorname{supp} \operatorname{curl} u(t, \cdot) \subseteq \overline{\{x \in \mathbb{T}^3 : \operatorname{dist}(x, x_0) < c \sqrt{E(t)}\}}.$$
  No Lipschitz assumption is imposed on $\sqrt{E}$. When $E(t) = 0$, the open ball $\{x : \operatorname{dist}(x, x_0) < 0\}$ and its closure are empty, forcing the distributional curl of $u(t)$ to vanish everywhere (`curlSupport_empty_of_rest`). An arbitrary-radius corollary removing the $1/40$ smallness hypothesis via rescaling is also proved as `Hexagon.theorem12_chinese` in [`Hexagon/Existence.lean`](Hexagon/Existence.lean).

* **Proposition 1.3** (page 3, TeX lines 164–175; `Hexagon.Proposition13`):
  For every $T > 0$ and every velocity field $u$, assuming:
  1. the distributional Navier-Stokes equations hold **only on the open interval $(0, T)$** (`SolvesOn (Ioo 0 T) u`),
  2. $u$ is strongly continuous into weak $L^3$ on the closed interval $[0, T]$ (`ContinuousWeakThreeOn (Icc 0 T) u`), and
  3. the initial slice vanishes almost everywhere (`AtRest (u 0)`),
  it follows that `AtRest (u t)` ($u(t, \cdot) = 0$ a.e. on $\mathbb{T}^3$) holds for **every $t \in [0, T]$**, including the right endpoint $T$. No spatial zero-mean hypothesis, pressure hypothesis, mild-solution assumption, energy inequality, or extension outside $[0, T]$ is assumed.

* **Proposition 4.2** (Section 4.3, TeX lines 2318–2328; `Hexagon.proposition42` in `Challenge.lean` and `Hexagon/Quantitative.lean`):
  Given any nonnegative $E \in C^\infty_c(\mathbb{R})$, there exist **a single** velocity field $u$ satisfying `Profile E u` and constants $0 < c < H$ (chosen prior to time) such that:
  1. **Time-uniform upper bound for all sufficiently large thresholds**: eventually as $R \to +\infty$ (`∀ᶠ R : ℝ in atTop`), $\sup_{t \in \mathbb{R}} R^3 \, |\{x \in \mathbb{T}^3 : |u(t, x)| > R\}| \le \exp\bigl(H \sqrt{\log R \log \log R}\bigr)$ (note that for fixed $R > 0$, `superlevel (u t) R ≤ 1`, so the real supremum `⨆ t : ℝ` is bounded above and exact);
  2. **Sequence lower bound at each positive-energy time**: for every $t \in \mathbb{R}$ with $E(t) > 0$, there exists a sequence of positive thresholds $r_j \to +\infty$ (which may depend on $t$) such that $\exp\bigl(c \sqrt{\log r_j \log \log r_j}\bigr) \le r_j^3 \, |\{x \in \mathbb{T}^3 : |u(t, x)| > r_j\}|$ for all $j \in \mathbb{N}$.
  Matching Proposition 4.2 of the paper, `Hexagon.proposition42` does not assert vorticity-support localization in its stated conclusion; the stronger Lipschitz-energy theorem combining `Profile E u`, vorticity-support localization `(1.7)`, and these quantitative superlevel bounds is proved separately as `Hexagon.localized_with_distribution` in [`Hexagon/Quantitative.lean`](Hexagon/Quantitative.lean).

---

## Definition-by-Definition Checklist

| Paper Reference | Lean Definition (`Statement.lean`) | Audit Details |
|---|---|---|
| Page 1, `(1.1)` | `Torus`, `Vec`, `dx`, `flatDist` | Unit period $\mathbb{T}^3 = (\mathbb{R}/\mathbb{Z})^3$ (`UnitAddTorus (Fin 3)`), product of normalized Haar measures (total volume $1$), Euclidean vector codomain $\mathbb{R}^3$, and flat quotient metric $\sqrt{\sum_{j=1}^3 \operatorname{dist}(x_j, y_j)^2}$. |
| Page 2, `(1.2)` | `project`, `partialX`, `laplacianX`, `Test`, `SolenoidalTest` | Directional derivatives along coordinate circles; $C^\infty$ smoothness defined via the periodic lift on $\mathbb{R} \times \mathbb{R}^3$; time support contained in a compact subset $K \subseteq I$. |
| Page 2, §1 para. 2 | `timeSpace`, `LocalL2`, `SolvesOn` | Strong measurability on $I \times \mathbb{T}^3$ and $L^2(K \times \mathbb{T}^3)$ integrability on every compact $K \subseteq I$. Distributional solenoidality tested against smooth scalar fields; momentum equation tested against smooth solenoidal vector fields (eliminating pressure). Both integrals explicitly assert `Integrable` so Lean's default value `0` for non-integrable functions can never vacuously satisfy an equation. |
| Page 2, tensor conventions | `divPair`, `momentumPair` | Unit viscosity $\nu = 1$, zero external force, positive $(\partial_t + \Delta)\phi$, and convective pairing $\sum_{i,j} u_i u_j \partial_j \phi_i$. |
| Page 2, normalizations & `(1.3)` | `MeanZero`, `energy`, `AtRest`, `timeSupport` | Spatial mean zero at every time $t$ for constructed solutions (`Profile`). Energy normalized as $E_u(t) = \int_{\mathbb{T}^3} |u(t, x)|^2 \, \mathrm{d}x$ (without a factor of $1/2$). `AtRest (u t)` means $u(t) = 0$ a.e. wrt `dx`; `timeSupport u` is the closure in $\mathbb{R}$ of $\{t : \neg \text{AtRest}(u(t))\}$. |
| `(1.4)` and `(1.5)` | `ContinuousLp`, `WeakPartial`, `ContinuousW1p` | Pointwise-in-time `MemLp` membership and $\lim_{s \to t} \|u(s) - u(t)\|_{L^p} = 0$. Each weak spatial derivative $g_j = \partial_j u$ satisfies integration by parts against every smooth periodic scalar test $\psi$ (with minus sign) and itself belongs to `ContinuousLp p`. |
| `(1.6)` & page 3 quasinorm | `superlevel`, `WeakThreeBound`, `WeakThree`, `ContinuousWeakThreeOn` | Strict superlevel measure $\mu(\{x : r < |f(x)|\})$. The cube of the weak-$L^3$ quasinorm is bounded by $C$ via $\forall r > 0,\; r^3 \mu(\{|f| > r\}) \le C$ (avoiding defaulted unbounded `sSup` on $\mathbb{R}$). Relative-neighborhood continuity on $J = [0, T]$ requires a single relative neighborhood of $t$ in $J$ to control all thresholds $r > 0$ uniformly by $\varepsilon$. |
| `(1.7)` | `curlSupport` | Complement of the open union of neighborhoods $U \subseteq \mathbb{T}^3$ on which all antisymmetric pairings $\int_{\mathbb{T}^3} (f_j \partial_i \psi - f_i \partial_j \psi)\, \mathrm{d}x = 0$ vanish for every smooth scalar test $\psi$ with $\operatorname{supp}\psi \subseteq U$. |

---

## Companion Consistency Lemmas Verified in the Proof Library

To prevent vacuous or degenerate interpretations of the definitions in `Statement.lean`, the library also proves the following sanity checks:

* **Non-vacuity and normalization** ([`Hexagon/Profile.lean`](Hexagon/Profile.lean)): `volume_one` ($\operatorname{vol}(\mathbb{T}^3) = 1$), `solvesOn_zero`, `profile_zero`, `energy_const` (nonzero constant fields have positive energy and fail `MeanZero`), and `energy_eq_zero_iff` ($E_u(t) = 0 \iff \text{AtRest}(u(t))$ for $L^2$ slices).
* **Automatic integrability** ([`Hexagon/WeakLimit.lean`](Hexagon/WeakLimit.lean)): `solvesOn_iff` confirms that `LocalL2 I u` combined with compact test support automatically implies absolute integrability of both `divPair` and `momentumPair`.
* **Pressure recovery** ([`Hexagon/PressureEquation.lean`](Hexagon/PressureEquation.lean), [`Hexagon/PressureDistribution.lean`](Hexagon/PressureDistribution.lean)): Recovers the zero-mean distributional pressure $\pi$ of `(4.25)` from the solenoidal-test formulation `SolvesOn`.
