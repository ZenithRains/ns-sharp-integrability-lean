module

public import Hexagon.HeatDerivative
public import Hexagon.MeasureMultiplier
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
有限频带热算子作用于带密度的测度。微分在有限频谱上完成，
无需源对时间或空间光滑。源固定，t ∈ ℝ 是热演化时间。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Fourier
open MeasureTheory UnitAddTorus
open scoped Real ContDiff FourierTransform

variable {m : (Axis → ℤ) → ℂ} {μ : Measure Torus} {f : Torus → ℝ} {u : Slice}
  {χ : Vec → ℂ} {r b t A c : ℝ}

theorem hasDerivAt_vec {F : ℝ → Vec} {v : Vec}
    (h : ∀ i, HasDerivAt (fun s => F s i) (v i) t) : HasDerivAt F v t := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.toContinuousLinearMap
  have hp : HasDerivAt (fun s => (F s).ofLp) v.ofLp t := hasDerivAt_pi.mpr h
  exact L.hasFDerivAt.comp_hasDerivAt t hp

theorem densitySymbol_heat (μ : Measure Torus) (f : Torus → ℝ) (r τ : ℝ)
    (m : (Axis → ℤ) → ℂ) :
    densitySymbol μ f (heatSymbol r τ m) = heatSymbol r τ (densitySymbol μ f m) := by
  funext k
  rw [densitySymbol, heatSymbol, heatSymbol, densitySymbol, smul_mul_assoc]

theorem densitySymbol_time (μ : Measure Torus) (f : Torus → ℝ) (r b : ℝ)
    (i : ℕ) (m : (Axis → ℤ) → ℂ) :
    densitySymbol μ f (timeSymbol r b i m) = timeSymbol r b i (densitySymbol μ f m) := by
  funext k
  rw [densitySymbol, timeSymbol, timeSymbol, densitySymbol, smul_mul_assoc]

theorem FiniteSymbol.hasDerivAt_scalarDensity (hm : FiniteSymbol m) (hf : Integrable f μ)
    (r b t : ℝ) (i : ℕ) (x : Torus) :
    HasDerivAt (fun s => scalarDensity (heatSymbol r (b*s) (timeSymbol r b i m)) μ f x)
      (scalarDensity (heatSymbol r (b*t) (timeSymbol r b (i+1) m)) μ f x) t := by
  simp_rw [((hm.time _ _ _).heat _ _).scalarDensity_eq hf, densitySymbol_heat, densitySymbol_time]
  exact (hm.density μ f).hasDerivAt_heat_time r b t i x

theorem FiniteSymbol.hasDerivAt_vectorDensity (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b t : ℝ) (i : ℕ) (x : Torus) :
    HasDerivAt (fun s => vectorDensity (heatSymbol r (b*s) (timeSymbol r b i m)) μ u x)
      (vectorDensity (heatSymbol r (b*t) (timeSymbol r b (i+1) m)) μ u x) t := by
  apply hasDerivAt_vec
  intro j
  simp_rw [((hm.time _ _ _).heat _ _).vectorDensity_apply hu]
  exact hm.hasDerivAt_scalarDensity (integrable_coord hu j) r b t i x

theorem FiniteSymbol.iteratedDeriv_scalarDensity (hm : FiniteSymbol m) (hf : Integrable f μ)
    (r b : ℝ) (i : ℕ) (x : Torus) :
    iteratedDeriv i (fun s : ℝ => scalarDensity (heatSymbol r (b*s) m) μ f x) =
      fun t => scalarDensity (heatSymbol r (b*t) (timeSymbol r b i m)) μ f x := by
  induction i with
  | zero => rw [iteratedDeriv_zero, timeSymbol_zero]
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => (hm.hasDerivAt_scalarDensity hf r b t i x).deriv

theorem FiniteSymbol.iteratedDeriv_vectorDensity (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b : ℝ) (i : ℕ) (x : Torus) :
    iteratedDeriv i (fun s : ℝ => vectorDensity (heatSymbol r (b*s) m) μ u x) =
      fun t => vectorDensity (heatSymbol r (b*t) (timeSymbol r b i m)) μ u x := by
  induction i with
  | zero => rw [iteratedDeriv_zero, timeSymbol_zero]
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => (hm.hasDerivAt_vectorDensity hu r b t i x).deriv

theorem FiniteSymbol.mixed_scalarDensity (hm : FiniteSymbol m) (hf : Integrable f μ)
    (r b : ℝ) (i : ℕ) (js : List Axis) (x : Torus) (t : ℝ) :
    iteratedDeriv i (fun s : ℝ => partials js (scalarDensity (heatSymbol r (b*s) m) μ f) x) t =
      scalarDensity (derivsSymbol js (heatSymbol r (b*t) (timeSymbol r b i m))) μ f x := by
  simp_rw [(hm.heat _ _).partials_scalarDensity hf, ← heatSymbol_derivs,
    (hm.derivs _).iteratedDeriv_scalarDensity hf, timeSymbol_derivs]

theorem FiniteSymbol.mixed_vectorDensity (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b : ℝ) (i : ℕ) (js : List Axis) (x : Torus) (t : ℝ) :
    iteratedDeriv i (fun s : ℝ => partialsSlice js (vectorDensity (heatSymbol r (b*s) m) μ u) x) t =
      vectorDensity (derivsSymbol js (heatSymbol r (b*t) (timeSymbol r b i m))) μ u x := by
  simp_rw [(hm.heat _ _).partials_vectorDensity hu, ← heatSymbol_derivs,
    (hm.derivs _).iteratedDeriv_vectorDensity hu, timeSymbol_derivs]

theorem FiniteSymbol.smooth_mixed_vectorDensity (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b : ℝ) (i : ℕ) (js : List Axis) (t : ℝ) :
    SmoothSlice (fun x => iteratedDeriv i
      (fun s : ℝ => partialsSlice js (vectorDensity (heatSymbol r (b*s) m) μ u) x) t) := by
  simp_rw [hm.mixed_vectorDensity hu]
  exact (((hm.time _ _ _).heat _ _).derivs _).smooth_vectorDensity hu



theorem FiniteSymbol.heat_equation_scalarDensity (hm : FiniteSymbol m) (hf : Integrable f μ)
    (r b t : ℝ) (x : Torus) :
    HasDerivAt (fun s => scalarDensity (heatSymbol r (b*s) m) μ f x)
      (r^2 * b * laplacianX (scalarDensity (heatSymbol r (b*t) m) μ f) x) t := by
  simp_rw [(hm.heat _ _).scalarDensity_eq hf, densitySymbol_heat]
  exact (hm.density μ f).heat_equation r b t x

theorem FiniteSymbol.heat_equation_vectorDensity (hm : FiniteSymbol m) (hu : Integrable u μ)
    (r b t : ℝ) (x : Torus) :
    HasDerivAt (fun s => vectorDensity (heatSymbol r (b*s) m) μ u x)
      ((r^2 * b) • laplacianSlice (vectorDensity (heatSymbol r (b*t) m) μ u) x) t := by
  apply hasDerivAt_vec
  intro j
  simp only [PiLp.smul_apply, smul_eq_mul, laplacianSlice_apply,
    (hm.heat _ _).vectorDensity_apply hu]
  exact hm.heat_equation_scalarDensity (integrable_coord hu j) r b t x

def mixedHeatSymbol (r b t : ℝ) (i : ℕ) (js : List Axis) (m : (Axis → ℤ) → ℂ) :
    (Axis → ℤ) → ℂ := derivsSymbol js (heatSymbol r (b*t) (timeSymbol r b i m))

theorem FiniteSymbol.mixed (hm : FiniteSymbol m) (r b t : ℝ) (i : ℕ) (js : List Axis) :
    FiniteSymbol (mixedHeatSymbol r b t i js m) :=
  ((hm.time r b i).heat r (b*t)).derivs js

theorem FiniteSymbol.kernel_mixed (hm : FiniteSymbol m) (r b t : ℝ)
    (i : ℕ) (js : List Axis) (x : Torus) :
    kernel (mixedHeatSymbol r b t i js m) x =
      iteratedDeriv i (fun s : ℝ => partials js (kernel (heatSymbol r (b*s) m)) x) t := by
  rw [hm.iteratedDeriv_heat_partials, ((hm.time _ _ _).heat _ _).partialXs_kernel]
  rfl

theorem AnnularSupport.exists_mixed_L1 (h : AnnularSupport χ) (hχ : ContDiff ℝ ∞ χ)
    (hc : c < 1/4) (i : ℕ) (js : List Axis) :
    ∃ C > (0 : ℝ), ∀ {r b t A : ℝ} {m : (Axis → ℤ) → ℂ},
      FiniteSymbol m → 0 < r → 0 ≤ b*t → (∀ k, m k = A • χ (scaledFrequency r k)) →
      (∫ x, |kernel (mixedHeatSymbol r b t i js m) x| ∂dx)
        ≤ |A| * |b|^i * (C * Real.exp (-(c * (b*t)))) / r ^ js.length := by
  obtain ⟨C, hC, hL⟩ := h.exists_heat_deriv_L1 hχ hc i js
  refine ⟨C, hC, ?_⟩
  intro r b t A m hm hr ht hs
  simp_rw [hm.kernel_mixed]
  exact hL hm hr ht hs

theorem AnnularSupport.exists_density_L1 (h : AnnularSupport χ) (hχ : ContDiff ℝ ∞ χ)
    (hc : c < 1/4) (i : ℕ) (js : List Axis) :
    ∃ C > (0 : ℝ), ∀ {r b t A : ℝ} {m : (Axis → ℤ) → ℂ},
      FiniteSymbol m → 0 < r → 0 ≤ b*t → (∀ k, m k = A • χ (scaledFrequency r k)) →
      ∀ {μ : Measure Torus} [SFinite μ] {u : Slice}, Integrable u μ →
      (∫ x, ‖vectorDensity (mixedHeatSymbol r b t i js m) μ u x‖ ∂dx) ≤
        |A| * |b|^i * (C * Real.exp (-(c * (b*t)))) / r ^ js.length * ∫ y, ‖u y‖ ∂μ := by
  obtain ⟨C, hC, hL⟩ := h.exists_mixed_L1 hχ hc i js
  refine ⟨C, hC, ?_⟩
  intro r b t A m hm hr ht hs μ _ u hu
  exact ((hm.mixed _ _ _ _ _).integral_norm_density hu).trans
    (mul_le_mul_of_nonneg_right (hL hm hr ht hs) (integral_nonneg fun _ => norm_nonneg _))

theorem FiniteSymbol.abs_kernel_mixed (hm : FiniteSymbol m) (h : AnnularSupport χ)
    (hr : 0 < r) (ht : 0 ≤ b*t) (hs : ∀ k, m k = A • χ (scaledFrequency r k))
    (i : ℕ) (js : List Axis) {M : ℝ} (hb : ∀ ξ, ‖derivsProfile js (timeProfile i χ) ξ‖ ≤ M)
    (x : Torus) :
    |kernel (mixedHeatSymbol r b t i js m) x| ≤
      (3/(π*r))^3 * (|A| * |b|^i / r^js.length * (M * Real.exp (-(b*t/4)))) := by
  rw [hm.kernel_mixed]
  exact hm.abs_heat_deriv h hr ht hs i js hb x

theorem FiniteSymbol.norm_density_mixed (hm : FiniteSymbol m) (h : AnnularSupport χ)
    (hr : 0 < r) (ht : 0 ≤ b*t) (hs : ∀ k, m k = A • χ (scaledFrequency r k))
    (i : ℕ) (js : List Axis) {M : ℝ} (hb : ∀ ξ, ‖derivsProfile js (timeProfile i χ) ξ‖ ≤ M)
    (hu : Integrable u μ) (x : Torus) :
    ‖vectorDensity (mixedHeatSymbol r b t i js m) μ u x‖ ≤
      (3/(π*r))^3 * (|A| * |b|^i / r^js.length * (M * Real.exp (-(b*t/4)))) * ∫ y, ‖u y‖ ∂μ :=
  norm_density_of_bound hu (hm.abs_kernel_mixed h hr ht hs i js hb) x

end Hexagon.Fourier
