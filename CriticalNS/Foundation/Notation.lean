module

public import CriticalNS.Foundation.Profile
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Positivity.Core
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Positivity

/-!
# Scoped Analytic Notation, `ENNReal` Norm Ergonomics, and Domain `positivity` Extensions

Provides:
* `open scoped CriticalNS` notation for torus integration (`∫𝕋 x, f`), spatial `L^p` / weak-`L³`
  norms (`‖f‖_{L[p]}`, `‖f‖_{L[3,∞]}`), directional derivatives (`∂[j]`), and spatial Laplacian (`Δₓ`);
* `ℝ`-valued `eLpNorm (...).toReal` triangle, monotonicity, and `L²` Cauchy–Schwarz helpers avoiding
  manual `ENNReal.toReal_add` / `eLpNorm_ne_top` boilerplate;
* `positivity` tactic extensions for `CriticalNS.energy`, `CriticalNS.superlevel`, and
  `CriticalNS.flatDist`.
-/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

section ScopedNotation
set_option quotPrecheck false

/-- Torus Haar integral `∫ x, f ∂dx`. -/
scoped[CriticalNS] notation "∫𝕋 " x ", " f => ∫ x, f ∂CriticalNS.dx

/-- Real-valued spatial `L^p(𝕋³)` norm `(eLpNorm f p dx).toReal`. -/
scoped[CriticalNS] notation "‖" f "‖_{L[" p "]}" =>
  ENNReal.toReal (MeasureTheory.eLpNorm f p CriticalNS.dx)

/-- Canonical `ℝ≥0∞`-valued weak-`L³` quasi-seminorm `eWeakLpNorm f 3 dx`. -/
scoped[CriticalNS] notation "‖" f "‖_{L[3,∞]}" => CriticalNS.eWeakLpNorm f 3 CriticalNS.dx

/-- Spatial directional derivative `partialX j` on `𝕋³`. -/
scoped[CriticalNS] notation "∂[" j "]" => CriticalNS.partialX j

/-- Spatial Laplacian `laplacianX` on `𝕋³`. -/
scoped[CriticalNS] notation "Δₓ" => CriticalNS.laplacianX

end ScopedNotation

theorem superlevel_nonneg (f : Slice) (r : ℝ) : 0 ≤ superlevel f r :=
  measureReal_nonneg

theorem flatDist_nonneg (x y : Torus) : 0 ≤ flatDist x y :=
  Real.sqrt_nonneg _

section ENNRealNormErgonomics

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
  {f g : α → E} {p : ℝ≥0∞}

/-- Real-valued `L^p` triangle inequality without manual `ENNReal.toReal_add` plumbing. -/
theorem eLpNorm_toReal_add_le (hf : MemLp f p μ) (hg : MemLp g p μ) (hp : 1 ≤ p) :
    (eLpNorm (f + g) p μ).toReal ≤ (eLpNorm f p μ).toReal + (eLpNorm g p μ).toReal := by
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp)

/-- Real-valued `L^p` difference triangle inequality without manual `ENNReal.toReal_add` plumbing. -/
theorem eLpNorm_toReal_sub_le (hf : MemLp f p μ) (hg : MemLp g p μ) (hp : 1 ≤ p) :
    (eLpNorm (f - g) p μ).toReal ≤ (eLpNorm f p μ).toReal + (eLpNorm g p μ).toReal := by
  simpa only [sub_eq_add_neg, eLpNorm_neg] using eLpNorm_toReal_add_le hf hg.neg hp

/-- Real-valued `L²` Cauchy–Schwarz bound for products of norms `∫ ‖f‖ ‖g‖ dμ ≤ ‖f‖_{L²} ‖g‖_{L²}`. -/
theorem integral_norm_mul_le_eLpNorm_two {F : Type*} [NormedAddCommGroup F]
    {g : α → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hint : Integrable (fun x => ‖f x‖ * ‖g x‖) μ := hf.norm.integrable_mul hg.norm
  have hnn : ∀ x, 0 ≤ ‖f x‖ * ‖g x‖ := fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let _ : ENNReal.HolderTriple 2 2 1 :=
    ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
  have heq : ENNReal.ofReal (∫ x, ‖f x‖ * ‖g x‖ ∂μ) =
      eLpNorm (fun x => ‖f x‖ • ‖g x‖) 1 μ := by
    have habs : (∫ x, ‖f x‖ * ‖g x‖ ∂μ) = ∫ x, ‖‖f x‖ * ‖g x‖‖ ∂μ :=
      integral_congr_ae (ae_of_all _ fun x => (Real.norm_of_nonneg (hnn x)).symm)
    rw [habs, ofReal_integral_norm_eq_lintegral_eNorm hint,
      ← eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
    rfl
  have hle : ENNReal.ofReal (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤
      eLpNorm (fun x => ‖f x‖) 2 μ * eLpNorm (fun x => ‖g x‖) 2 μ := by
    rw [heq]
    exact eLpNorm_smul_le_mul_eLpNorm hf.norm.aestronglyMeasurable hg.norm.aestronglyMeasurable
  have hfin : eLpNorm (fun x => ‖f x‖) 2 μ * eLpNorm (fun x => ‖g x‖) 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top hf.norm.eLpNorm_ne_top hg.norm.eLpNorm_ne_top
  have htr := ENNReal.toReal_mono hfin hle
  rwa [ENNReal.toReal_ofReal (integral_nonneg hnn), ENNReal.toReal_mul,
    eLpNorm_norm f hf.aestronglyMeasurable, eLpNorm_norm g hg.aestronglyMeasurable] at htr

@[simp]
theorem ofReal_le_ofReal_pos_iff {a b : ℝ} (hb : 0 ≤ b) :
    ENNReal.ofReal a ≤ ENNReal.ofReal b ↔ a ≤ b :=
  ENNReal.ofReal_le_ofReal_iff hb

end ENNRealNormErgonomics

end CriticalNS

namespace Mathlib.Meta.Positivity

open Lean Qq CriticalNS

/-- `positivity` extension: `CriticalNS.energy u t ≥ 0`. -/
@[positivity CriticalNS.energy _ _]
meta def evalCriticalNSEnergy : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.energy $v $t) =>
    assertInstancesCommute
    pure (.nonnegative q(CriticalNS.energy_nonneg $v $t))
  | _, _, _ => throwError "not CriticalNS.energy"

/-- `positivity` extension: `CriticalNS.superlevel f r ≥ 0`. -/
@[positivity CriticalNS.superlevel _ _]
meta def evalCriticalNSSuperlevel : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.superlevel $f $r) =>
    assertInstancesCommute
    pure (.nonnegative q(CriticalNS.superlevel_nonneg $f $r))
  | _, _, _ => throwError "not CriticalNS.superlevel"

/-- `positivity` extension: `CriticalNS.flatDist x y ≥ 0`. -/
@[positivity CriticalNS.flatDist _ _]
meta def evalCriticalNSFlatDist : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(CriticalNS.flatDist $x $y) =>
    assertInstancesCommute
    pure (.nonnegative q(CriticalNS.flatDist_nonneg $x $y))
  | _, _, _ => throwError "not CriticalNS.flatDist"

end Mathlib.Meta.Positivity
