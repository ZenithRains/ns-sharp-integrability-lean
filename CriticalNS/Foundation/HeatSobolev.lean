module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Integral.Prod
public import CriticalNS.Foundation.BandMultipliers
public import CriticalNS.Foundation.TestSpace
public import CriticalNS.Foundation.VectorCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heat Kernels, Low-Pass Convolutions, Young Bounds, and Torus Sobolev Approximation

Monograph chapter `CriticalNS.Foundation.HeatSobolev` consolidating 6 topological layer sections.
-/

public section
noncomputable section

section Shard_KernelHeat

/-!
# Compact families of multipliers and annular heat decay

The target is motivated by TauCetiProject/TauCeti,
TauCeti/Analysis/PDE/HeatKernel/FrequencyLocalized.lean at
d91980bdc255e6e50506be147ad9bcb88eb9fcc0, theorem
`TauCeti.exists_integral_norm_fourierInv_mul_exp_le`.
Independent proof by smooth compactification of the time parameter.
-/

namespace CriticalNS.Kernel

open Set MeasureTheory FourierTransform Bornology
open scoped SchwartzMap ContDiff

section Family
variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem continuous_iteratedFDeriv_slice {f : P × E → F} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) : Continuous fun p : P × E ↦ iteratedFDeriv ℝ n (fun x ↦ f (p.1, x)) p.2 := by
  let L := ContinuousLinearMap.inr ℝ P E
  have h := (ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    (fun _ : Fin n ↦ L)).continuous.comp
    (hf.continuous_iteratedFDeriv (m := n) (by simp))
  refine h.congr fun p ↦ ?_
  let g : P × E → F := fun z ↦ f ((p.1, (0 : E)) + z)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  have he : (fun x ↦ f (p.1, x)) = g ∘ L := by
    funext x
    simp [g, L]
  rw [he, L.iteratedFDeriv_comp_right hg _ (by simp)]
  unfold g
  rw [iteratedFDeriv_comp_add_left]
  have hL : (p.1, (0 : E)) + L p.2 = p := by simp [L]
  rw [hL]
  rfl

private theorem bounded_schwartz_family {g : P → 𝓢(E, F)} {s : Set P} {K : Set E}
    (hs : IsCompact s) (hK : IsCompact K) (hg : ContDiff ℝ ∞ (fun p : P × E ↦ g p.1 p.2))
    (hsupp : ∀ t ∈ s, tsupport (g t) ⊆ K) : IsVonNBounded ℝ (g '' s) := by
  refine ((schwartz_withSeminorms ℝ E F).image_isVonNBounded_iff_seminorm_bounded g).2 ?_
  rintro ⟨k,n⟩
  have hc : Continuous (fun p : P × E ↦ ‖p.2‖ ^ k * ‖iteratedFDeriv ℝ n (g p.1) p.2‖) :=
    (continuous_snd.norm.pow k).mul (continuous_iteratedFDeriv_slice hg n).norm
  obtain ⟨C, hC⟩ := (hs.prod hK).bddAbove_image hc.continuousOn
  refine ⟨max C 0 + 1, by positivity, fun t ht ↦ ?_⟩
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n (g t) (le_max_right C 0) ?_)
    (lt_add_one _)
  intro x
  by_cases hx : x ∈ K
  · exact (hC (mem_image_of_mem _ (show (t,x) ∈ s ×ˢ K from ⟨ht,hx⟩))).trans (le_max_left _ _)
  have hzero : iteratedFDeriv ℝ n (g t) x = 0 := by
    by_contra hne
    exact hx (hsupp t ht (support_iteratedFDeriv_subset n hne))
  simp [hzero]

end Family

section Fourier
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integral_norm_fourierInv_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × E → ℂ} {s : Set P} {K : Set E} (hs : IsCompact s) (hK : IsCompact K)
    (hf : ContDiff ℝ ∞ f) (hsupp : ∀ t, Function.support (fun x ↦ f (t, x)) ⊆ K) :
    ∃ C : ℝ, ∀ t ∈ s, (∫ x, ‖𝓕⁻ (fun y ↦ f (t, y)) x‖) ≤ C := by
  let g (t : P) : 𝓢(E, ℂ) :=
    (HasCompactSupport.of_support_subset_isCompact hK (hsupp t)).toSchwartzMap
      (hf.comp (contDiff_const.prodMk contDiff_id))
  have h : IsVonNBounded ℝ (g '' s) :=
    bounded_schwartz_family hs hK hf (fun t _ ↦ closure_minimal (hsupp t) hK.isClosed)
  let L := (SchwartzMap.toLpCLM ℝ ℂ 1 (volume : Measure E)).comp
    (fourierInvCLM ℝ 𝓢(E, ℂ))
  obtain ⟨C, hC⟩ := (NormedSpace.image_isVonNBounded_iff ℝ).mp (h.image L)
  refine ⟨C, fun t ht ↦ ?_⟩
  have hb : ‖(𝓕⁻ (g t)).toLp 1 volume‖ ≤ C := hC (g t) (mem_image_of_mem _ ht)
  rw [SchwartzMap.norm_toLp_one, SchwartzMap.fourierInv_coe] at hb
  exact hb


/-! The unnormalized Fourier convention makes inverse Fourier L¹ invariant under dilation. -/
private theorem integral_norm_fourierInv_dilate (f : E → ℂ) {N : ℝ} (hN : 0 < N) :
    (∫ x, ‖𝓕⁻ (fun y : E ↦ f (N⁻¹ • y)) x‖) = ∫ x, ‖𝓕⁻ f x‖ := by
  have hscale (x : E) : 𝓕⁻ (fun y : E ↦ f (N⁻¹ • y)) x =
      N ^ Module.finrank ℝ E • 𝓕⁻ f (N • x) := by
    rw [Real.fourierInv_eq, Real.fourierInv_eq,
      ← Measure.integral_comp_inv_smul_of_nonneg volume _ hN.le]
    simp_rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      inv_mul_cancel₀ hN.ne', one_mul]
  simp_rw [hscale, norm_smul, Real.norm_of_nonneg (pow_nonneg hN.le _)]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun z ↦ ‖𝓕⁻ f z‖) N (hR := hN.le),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hN.ne'), one_mul]

/-- The normalization removes every exponential rate strictly below the minimum
of `a` on the support. The remaining time dependence extends smoothly to compact
parameter space via `u = (1+t)⁻¹`, with all derivatives vanishing at `u = 0`. -/
theorem integral_norm_fourierInv_damped {χ : E → ℂ} {a : E → ℝ} {c : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (ha : ContDiff ℝ ∞ a)
    (hc : ∀ x ∈ tsupport χ, c < a x) :
    ∃ C > (0 : ℝ), ∀ t : ℝ, 0 ≤ t →
      (∫ x, ‖𝓕⁻ (fun y ↦ Real.exp (-(a y * t)) • χ y) x‖) ≤ C * Real.exp (-(c * t)) := by
  let b (x : E) := a x - c
  have hb : ContDiff ℝ ∞ b := ha.sub contDiff_const
  let f (p : ℝ × E) : ℂ := (Real.exp (b p.2) * expNegInvGlue (p.1 / b p.2)) • χ p.2
  have hf : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hx : p.2 ∈ tsupport χ
    · have hpos : 0 < b p.2 := sub_pos.mpr (hc p.2 hx)
      have hb' := (hb.comp (contDiff_snd (E := ℝ))).contDiffAt (x := p)
      have hd : ContDiffAt ℝ ∞ (fun q : ℝ × E ↦ q.1 / b q.2) p :=
        contDiffAt_fst.div hb' hpos.ne'
      exact (hb'.exp.mul ((expNegInvGlue.contDiff (n := ⊤)).contDiffAt.comp p hd)).smul
        (hχ.comp contDiff_snd).contDiffAt
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (notMem_tsupport_iff_eventuallyEq.mp hx)]
        with q hq
      change χ q.2 = 0 at hq
      simp [f, hq]
  have hsupp (u : ℝ) : Function.support (fun x ↦ f (u, x)) ⊆ tsupport χ := by
    intro x hx
    apply subset_closure
    intro hzero
    exact hx (by simp [f, hzero])
  obtain ⟨C, hC⟩ := integral_norm_fourierInv_family (s := Icc (0:ℝ) 1)
    isCompact_Icc hχc.isCompact hf hsupp
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  let u := (1 + t)⁻¹
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.le, inv_le_one_of_one_le₀ (by linarith)⟩
  have hrepr : (fun y ↦ Real.exp (-(a y * t)) • χ y) =
      Real.exp (-(c * t)) • (fun y ↦ f (u, y)) := by
    funext y
    by_cases hy : χ y = 0
    · simp [f, hy]
    have hpos : 0 < b y := sub_pos.mpr (hc y (subset_closure hy))
    have glue : expNegInvGlue (u / b y) = Real.exp (-(b y * (1 + t))) := by
      rw [expNegInvGlue, ite_eq_right (div_pos hu hpos).not_ge, inv_div, div_eq_mul_inv]
      simp [u]
    simp only [Pi.smul_apply, f, glue, smul_smul, ← Real.exp_add]
    unfold b
    congr 2
    ring
  have hsmul (r : ℝ) (φ : E → ℂ) : 𝓕⁻ (r • φ) = r • 𝓕⁻ φ := by
    funext x
    rw [Pi.smul_apply, Real.fourierInv_eq, Real.fourierInv_eq, ← integral_smul]
    simp_rw [Pi.smul_apply, smul_comm r]
  rw [hrepr, hsmul]
  simp_rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [integral_const_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC u hu').trans (le_max_left _ _)) (Real.exp_pos _).le


open Real

theorem inverse_kernel {m : E → ℂ} (hm : ContDiff ℝ ∞ m) (hm' : HasCompactSupport m) :
    Integrable (𝓕⁻ m) ∧ 𝓕 (𝓕⁻ m) = m := by
  let f : 𝓢(E, ℂ) := hm'.toSchwartzMap hm
  have hi := (𝓕⁻ f).integrable (μ := volume)
  rw [SchwartzMap.fourierInv_coe] at hi
  exact ⟨hi, hm.continuous.fourier_fourierInv_eq f.integrable (𝓕 f).integrable⟩

private theorem inverse_heat_kernel {χ : E → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {N : ℝ} (hN : N ≠ 0) (t : ℝ) :
    let m := fun y : E ↦ Real.exp (-(4 * π ^ 2 * t * ‖y‖ ^ 2)) • χ (N⁻¹ • y)
    Integrable (𝓕⁻ m) ∧ 𝓕 (𝓕⁻ m) = m := by
  apply inverse_kernel
  · exact ((contDiff_const (c := 4 * π ^ 2 * t)).mul (contDiff_norm_sq ℝ)).neg.exp.smul
      (hχ.comp ((contDiff_const (c := N⁻¹)).smul contDiff_id))
  · exact (hχc.comp_smul (inv_ne_zero hN)).smul_left
      (f := fun y : E ↦ Real.exp (-(4 * π ^ 2 * t * ‖y‖ ^ 2)))

/-- Complex cutoff, arbitrary strictly subcritical spectral gap, all scales and times.
The constant depends only on E, χ, and c. -/
private theorem integral_norm_fourierInv_heat {χ : E → ℂ} {c : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hc : ∀ y ∈ tsupport χ, c < 4 * π ^ 2 * ‖y‖ ^ 2) :
    ∃ C > (0 : ℝ), ∀ N : ℝ, 0 < N → ∀ t : ℝ, 0 ≤ t →
      (∫ x, ‖𝓕⁻ (fun y : E ↦ Real.exp (-(4 * π ^ 2 * t * ‖y‖ ^ 2)) • χ (N⁻¹ • y)) x‖)
        ≤ C * Real.exp (-(c * (N ^ 2 * t))) := by
  obtain ⟨C,hC,he⟩ := integral_norm_fourierInv_damped hχ hχc
    ((contDiff_const (c := 4 * π ^ 2)).mul (contDiff_norm_sq ℝ)) hc
  refine ⟨C,hC,fun N hN t ht ↦ ?_⟩
  have h := he (N ^ 2 * t) (by positivity)
  rw [← integral_norm_fourierInv_dilate _ hN] at h
  have eq (y : E) : 4 * π ^ 2 * ‖N⁻¹ • y‖ ^ 2 * (N ^ 2 * t) =
      4 * π ^ 2 * t * ‖y‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
    field_simp
  simp_rw [eq] at h
  exact h

private theorem integral_norm_fourierInv_annulus {χ : E → ℂ} {c r : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hr : 0 ≤ r) (hχr : ∀ y, ‖y‖ < r → χ y = 0) (hc : c < 4 * π ^ 2 * r ^ 2) :
    ∃ C > (0 : ℝ), ∀ N : ℝ, 0 < N → ∀ t : ℝ, 0 ≤ t →
      (∫ x, ‖𝓕⁻ (fun y : E ↦ Real.exp (-(4 * π ^ 2 * t * ‖y‖ ^ 2)) • χ (N⁻¹ • y)) x‖)
        ≤ C * Real.exp (-(c * (N ^ 2 * t))) := by
  have hsub : tsupport χ ⊆ {y | r ≤ ‖y‖} :=
    closure_minimal (fun y hy ↦ le_of_not_gt fun h ↦ hy (hχr y h))
      (isClosed_le continuous_const continuous_norm)
  apply integral_norm_fourierInv_heat hχ hχc
  intro y hy
  have hle : r ≤ ‖y‖ := hsub hy
  exact hc.trans_le (by gcongr)


/-- Direct specialization to the real-valued cutoff and rate in
TauCeti's `exists_integral_norm_fourierInv_mul_exp_le`. -/
private theorem exists_integral_norm_fourierInv_mul_exp_le {χ : E → ℝ} {r : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hr : 0 < r) (hχr : ∀ ξ, ‖ξ‖ < r → χ ξ = 0) :
    ∃ C, ∀ ν : ℝ, 0 < ν → ∀ t : ℝ, 0 ≤ t →
      (∫ x, ‖𝓕⁻ (fun ξ : E ↦ ((χ (ν⁻¹ • ξ) * Real.exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ)) x‖)
        ≤ C * Real.exp (-(π ^ 2 * r ^ 2 * (ν ^ 2 * t))) := by
  let φ : E → ℂ := fun ξ ↦ χ ξ
  have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hχ
  have hφc : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    hχc.isCompact (fun ξ h ↦ subset_closure (fun h0 ↦ h (by simp [φ, h0])))
  have hφr : ∀ ξ, ‖ξ‖ < r → φ ξ = 0 := fun ξ h ↦ by simp [φ, hχr ξ h]
  have hgap : π ^ 2 * r ^ 2 < 4 * π ^ 2 * r ^ 2 := by
    have h : 0 < π ^ 2 * r ^ 2 := by positivity
    linarith
  obtain ⟨C,_,h⟩ := integral_norm_fourierInv_annulus hφ hφc hr.le hφr hgap
  refine ⟨C, fun ν hν t ht ↦ ?_⟩
  have eq (y : E) : ((χ (ν⁻¹ • y) * Real.exp (-(4 * π ^ 2 * t * ‖y‖ ^ 2)) : ℝ) : ℂ) =
      Real.exp (-(4 * π ^ 2 * t * ‖y‖ ^ 2)) • φ (ν⁻¹ • y) := by
    rw [mul_comm, Complex.ofReal_mul, Complex.real_smul]
  simp_rw [eq]
  exact h ν hν t ht

/-- Unit-torus normalization of the Euclidean symbol. The dimensional
derivative factors are separate from this estimate. -/
private theorem integral_norm_fourierInv_physical {χ : E → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχr : ∀ y, ‖y‖ < (1:ℝ)/2 → χ y = 0) :
    ∃ C > (0 : ℝ), ∀ d D : ℝ, 0 < d → 0 < D → ∀ s : ℝ, 0 ≤ s →
      (∫ x, ‖𝓕⁻ (fun y : E ↦ Real.exp (-(4 * π ^ 2 * (s / D ^ 2) * ‖y‖ ^ 2)) •
        χ ((2 * π * (d / D)) • y)) x‖) ≤ C * Real.exp (-(s / (16 * d ^ 2))) := by
  have hgap : π ^ 2 / 4 < 4 * π ^ 2 * ((1:ℝ)/2) ^ 2 := by
    nlinarith [Real.pi_pos]
  obtain ⟨C,hC,h⟩ := integral_norm_fourierInv_annulus hχ hχc (by norm_num) hχr hgap
  refine ⟨C,hC,fun d D hd hD s hs ↦ ?_⟩
  have h' := h (2 * π * (d / D))⁻¹ (by positivity) (s / D ^ 2) (by positivity)
  have eq : π ^ 2 / 4 * (((2 * π * (d / D))⁻¹)^2 * (s / D ^ 2)) = s / (16 * d ^ 2) := by
    have hp := Real.pi_pos
    field_simp
    ring
  rw [inv_inv, eq] at h'
  exact h'

end Fourier
end CriticalNS.Kernel

end Shard_KernelHeat

section Shard_LowKernel

/-!
Weighted moments and arbitrary-order spatial derivatives of torus low-pass kernels, with weights
normalized by `r = d / D`. The Euclidean moments depend only on the fixed symbol, the derivative
index list, and the weight exponent; each unit-torus derivative extracts a factor `r⁻¹`.
-/

namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Rotations Chart Set
open scoped Real FourierTransform RealInnerProductSpace SchwartzMap ContDiff

@[expose] def derivsSymbol : List Axis → ((Axis → ℤ) → ℂ) → (Axis → ℤ) → ℂ
  | [], m => m
  | j :: js, m => derivSymbol j (derivsSymbol js m)

@[expose] def derivsProfile : List Axis → (Vec → ℂ) → Vec → ℂ
  | [], χ => χ
  | j :: js, χ => fun ξ => Complex.I * ξ j * derivsProfile js χ ξ

variable {m : (Axis → ℤ) → ℂ} {χ : Vec → ℂ}

theorem FiniteSymbol.derivs (hm : FiniteSymbol m) (js : List Axis) :
    FiniteSymbol (derivsSymbol js m) := by
  induction js with
  | nil => exact hm
  | cons j _ ih => exact ih.deriv j

theorem FiniteSymbol.partialXs_kernel (hm : FiniteSymbol m) (js : List Axis) :
    partials js (kernel m) = kernel (derivsSymbol js m) := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [partials_cons, ih, (hm.derivs js).partialX_kernel, derivsSymbol]

theorem FiniteSymbol.partialXs_scalar (hm : FiniteSymbol m) (js : List Axis) (f : Torus → ℝ) :
    partials js (scalarMultiplier m f) = scalarMultiplier (derivsSymbol js m) f := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [partials_cons, ih, (hm.derivs js).partialX_scalar, derivsSymbol]

theorem FiniteSymbol.partialSlices_vector (hm : FiniteSymbol m) (js : List Axis) (u : Slice) :
    partialsSlice js (vectorMultiplier m u) = vectorMultiplier (derivsSymbol js m) u := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [partialsSlice_cons, ih, (hm.derivs js).partialSlice_vector, derivsSymbol]

theorem smooth_derivsProfile (hχ : ContDiff ℝ ∞ χ) (js : List Axis) :
    ContDiff ℝ ∞ (derivsProfile js χ) := by
  induction js with
  | nil => exact hχ
  | cons j _ ih =>
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).contDiff)).mul ih

private theorem compactSupport_derivsProfile (hχ : HasCompactSupport χ) (js : List Axis) :
    HasCompactSupport (derivsProfile js χ) := by
  induction js with
  | nil => exact hχ
  | cons j _ ih => exact ih.mul_left (f := fun ξ : Vec => Complex.I * ξ j)

theorem derivsProfile_zero (js : List Axis) {ξ : Vec} (h : χ ξ = 0) :
    derivsProfile js χ ξ = 0 := by
  induction js with
  | nil => exact h
  | cons j _ ih => simp only [derivsProfile, ih, mul_zero]

theorem derivsSymbol_eq {r : ℝ} (hr : 0 < r) {A : ℝ}
    (hs : ∀ k, m k = A • χ (scaledFrequency r k)) (js : List Axis) (k : Axis → ℤ) :
    derivsSymbol js m k = (A / r ^ js.length) • derivsProfile js χ (scaledFrequency r k) := by
  induction js with
  | nil => simpa [derivsSymbol, derivsProfile] using hs k
  | cons j js ih =>
    rw [derivsSymbol, derivSymbol, ih, derivsProfile, List.length_cons, pow_succ]
    have he : scaledFrequency r k j = 2 * π * r * (k j : ℝ) := rfl
    simp only [he, Complex.real_smul]
    push_cast
    have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp

theorem integrable_weighted_schwartz (f : 𝓢(Vec, ℂ)) (c : ℝ) (p : ℕ) :
    Integrable (fun x => ‖f x‖ * (1 + c * ‖x‖)^p) := by
  have h (n : ℕ) : Integrable (fun x => ‖x‖^n * ‖f x‖ * (1 + c * ‖x‖)^p) := by
    induction p generalizing n with
    | zero => simpa using f.integrable_pow_mul volume n
    | succ p ih =>
      convert! (ih n).add ((ih (n+1)).const_mul c) using 1
      ext x
      simp only [Pi.add_apply]
      ring
  simpa using h 0

@[expose] def kernelMoment (χ : Vec → ℂ) (p : ℕ) : ℝ :=
  ∫ x, ‖𝓕⁻ χ x‖ * (1 + 2 * π * ‖x‖)^p

private theorem integrable_kernelMoment (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (p : ℕ) :
    Integrable (fun x => ‖𝓕⁻ χ x‖ * (1 + 2 * π * ‖x‖)^p) := by
  have h := integrable_weighted_schwartz (𝓕⁻ (hc.toSchwartzMap hχ)) (2 * π) p
  rw [SchwartzMap.fourierInv_coe] at h
  exact h

theorem kernelMoment_nonneg (χ : Vec → ℂ) (p : ℕ) : 0 ≤ kernelMoment χ p :=
  integral_nonneg fun _ => by positivity

private theorem flatDist_scaled_le {r : ℝ} (hr : 0 < r) (x : Vec) :
    flatDist (wrap ((2 * π * r) • x)) 0 / r ≤ 2 * π * ‖x‖ := by
  have h := flatDist_wrap_le ((2 * π * r) • x) 0
  rw [wrap_zero, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*π*r)] at h
  rw [div_le_iff₀ hr]
  exact h.trans_eq (by ring)

private theorem FiniteSymbol.weighted_scaled (hm : FiniteSymbol m)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {r : ℝ} (hr : 0 < r)
    {A : ℝ} (hs : ∀ k, m k = A • χ (scaledFrequency r k)) (p : ℕ) :
    (∫ x, |kernel m x| * (1 + flatDist x 0/r)^p ∂dx) ≤ |A| * kernelMoment χ p := by
  obtain ⟨hi, hF⟩ := Kernel.inverse_kernel hχ hc
  rw [kernelMoment, ← integral_const_mul]
  refine hm.weighted_transfer (hi.smul A) (a := 2*π*r) ?_
    ((continuous_const.add ((continuous_flatDist 0).div_const r)).pow p)
    (fun x => pow_nonneg (add_nonneg zero_le_one
      (div_nonneg (flatDist_nonneg _ _) hr.le)) _)
    ((integrable_kernelMoment hχ hc p).const_mul _) ?_
  · intro k
    rw [hs k]
    have hei := congrFun hF (scaledFrequency r k)
    rw [← hei, scaledFrequency]
    simp only [Real.fourier_eq', Pi.smul_apply, Complex.real_smul, smul_eq_mul,
      mul_left_comm _ (A : ℂ), integral_const_mul]
  · intro y
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ?_ (add_le_add_right (flatDist_scaled_le hr y) _) _) (norm_nonneg _))
      (abs_nonneg _)
    exact add_nonneg zero_le_one (div_nonneg (flatDist_nonneg _ _) hr.le)

theorem FiniteSymbol.weighted_partialXs (hm : FiniteSymbol m)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {r : ℝ} (hr : 0 < r)
    {A : ℝ} (hs : ∀ k, m k = A • χ (scaledFrequency r k)) (p : ℕ) (js : List Axis) :
    (∫ x, |partials js (kernel m) x| * (1 + flatDist x 0/r)^p ∂dx)
      ≤ |A| * kernelMoment (derivsProfile js χ) p / r ^ js.length := by
  rw [hm.partialXs_kernel]
  refine ((hm.derivs js).weighted_scaled (smooth_derivsProfile hχ js)
    (compactSupport_derivsProfile hc js) hr (derivsSymbol_eq hr hs js) p).trans_eq ?_
  rw [abs_div, abs_of_pos (pow_pos hr _), div_mul_eq_mul_div]

@[expose] def lowProfile (ξ : Vec) : ℂ := cutoff ξ

theorem smooth_lowProfile : ContDiff ℝ ∞ lowProfile :=
  Complex.ofRealCLM.contDiff.comp smooth_cutoff

theorem compactSupport_lowProfile : HasCompactSupport lowProfile :=
  compactSupport_cutoff.comp_left Complex.ofReal_zero

theorem weighted_partialXs_low {r : ℝ} (hr : 0 < r) (p : ℕ) (js : List Axis) :
    (∫ x, |partials js (kernel (lowSymbol r)) x| * (1 + flatDist x 0/r)^p ∂dx)
      ≤ kernelMoment (derivsProfile js lowProfile) p / r ^ js.length := by
  simpa only [abs_one, one_mul] using (finite_lowSymbol hr).weighted_partialXs
    smooth_lowProfile compactSupport_lowProfile hr (A := 1) (fun _ => (one_smul _ _).symm) p js

private theorem weighted_low {r : ℝ} (hr : 0 < r) (p : ℕ) :
    (∫ x, |kernel (lowSymbol r) x| * (1 + flatDist x 0/r)^p ∂dx) ≤ kernelMoment lowProfile p := by
  simpa only [partials_nil, partials_cons, derivsProfile, List.length_nil, pow_zero, div_one] using
    weighted_partialXs_low hr p []

private theorem weighted_partialX_low {r : ℝ} (hr : 0 < r) (p : ℕ) (j : Axis) :
    (∫ x, |partialX j (kernel (lowSymbol r)) x| * (1 + flatDist x 0/r)^p ∂dx)
      ≤ kernelMoment (derivsProfile [j] lowProfile) p / r := by
  simpa only [partials_nil, partials_cons, List.length_cons, List.length_nil, zero_add, pow_one] using
    weighted_partialXs_low hr p [j]

private theorem exists_weighted_partialX_low (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ j,
      (∫ x, |partialX j (kernel (lowSymbol r)) x| * (1 + flatDist x 0/r)^p ∂dx) ≤ C / r := by
  let C := fun j => kernelMoment (derivsProfile [j] lowProfile) p
  have hc (j : Axis) : 0 ≤ C j := kernelMoment_nonneg _ _
  refine ⟨1 + ∑ i, C i, add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => hc _), fun r hr j => ?_⟩
  refine (weighted_partialX_low hr p j).trans (div_le_div_of_nonneg_right ?_ hr.le)
  exact (Finset.single_le_sum (f := C) (fun _ _ => hc _) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_left zero_le_one)

/-! Homogeneous power weights preserve the Euclidean moment order; in particular, `p = 1` needs no zeroth-order term. -/
private theorem FiniteSymbol.flatDist_moment (hm : FiniteSymbol m)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {r : ℝ} (hr : 0 < r)
    (hs : ∀ k, m k = χ (scaledFrequency r k)) (p : ℕ) :
    (∫ x, |kernel m x| * (flatDist x 0)^p ∂dx)
      ≤ (2*π*r)^p * ∫ y, ‖y‖^p * ‖𝓕⁻ χ y‖ := by
  obtain ⟨hi, hF⟩ := Kernel.inverse_kernel hχ hc
  have hI : Integrable (fun y => ‖y‖^p * ‖𝓕⁻ χ y‖) := by
    have h := (𝓕⁻ (hc.toSchwartzMap hχ)).integrable_pow_mul volume p
    rw [SchwartzMap.fourierInv_coe] at h
    exact h
  rw [← integral_const_mul]
  refine hm.weighted_transfer hi (a := 2*π*r) (fun k => by rw [hF, hs k]; rfl)
    ((continuous_flatDist 0).pow p)
    (fun x => pow_nonneg (flatDist_nonneg _ _) _) (hI.const_mul _) ?_
  intro y
  have h := flatDist_wrap_le ((2 * π * r) • y) 0
  rw [wrap_zero, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*π*r)] at h
  rw [← mul_assoc, ← mul_pow, mul_comm ‖𝓕⁻ χ y‖]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (flatDist_nonneg _ _) h _) (norm_nonneg _)

theorem integral_kernel_low {r : ℝ} (hr : 0 < r) :
    (∫ x, kernel (lowSymbol r) x ∂dx) = 1 := by
  rw [← Complex.ofReal_eq_one, (finite_lowSymbol hr).integral_kernel, lowSymbol_zero]

theorem integral_abs_low {r : ℝ} (hr : 0 < r) :
    (∫ x, |kernel (lowSymbol r) x| ∂dx) ≤ ∫ y, ‖𝓕⁻ lowProfile y‖ := by
  simpa only [kernelMoment, pow_zero, mul_one] using weighted_low hr 0

theorem first_moment_low {r : ℝ} (hr : 0 < r) :
    (∫ x, |kernel (lowSymbol r) x| * flatDist x 0 ∂dx) ≤
      2*π*r * ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖ := by
  simpa only [pow_one] using (finite_lowSymbol hr).flatDist_moment
    smooth_lowProfile compactSupport_lowProfile hr (fun _ => rfl) 1

@[expose] def bandProfile (ξ : Vec) : ℂ := annular ξ

theorem smooth_bandProfile : ContDiff ℝ ∞ bandProfile :=
  Complex.ofRealCLM.contDiff.comp smooth_annular

private theorem compactSupport_bandProfile : HasCompactSupport bandProfile :=
  compactSupport_annular.comp_left Complex.ofReal_zero

theorem bandProfile_ne_zero_iff (ξ : Vec) :
    bandProfile ξ ≠ 0 ↔ 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 2 := by
  rw [bandProfile, Ne, Complex.ofReal_eq_zero, ← Ne, annular_ne_zero_iff]

theorem weighted_partialXs_band {r : ℝ} (hr : 0 < r) (p : ℕ) (js : List Axis) :
    (∫ x, |partials js (kernel (bandSymbol r)) x| * (1 + flatDist x 0/r)^p ∂dx)
      ≤ kernelMoment (derivsProfile js bandProfile) p / r ^ js.length := by
  simpa only [abs_one, one_mul] using (finite_bandSymbol hr).weighted_partialXs
    smooth_bandProfile compactSupport_bandProfile hr (A := 1)
    (fun k => (bandSymbol_eq r k).trans (one_smul _ _).symm) p js

theorem integral_kernel_band {r : ℝ} (hr : 0 < r) :
    (∫ x, kernel (bandSymbol r) x ∂dx) = 0 := by
  rw [← Complex.ofReal_eq_zero, (finite_bandSymbol hr).integral_kernel, bandSymbol_zero]

theorem integral_abs_band {r : ℝ} (hr : 0 < r) :
    (∫ x, |kernel (bandSymbol r) x| ∂dx) ≤ ∫ y, ‖𝓕⁻ bandProfile y‖ := by
  simpa only [kernelMoment, partials_nil, derivsProfile, List.length_nil, pow_zero, mul_one, div_one]
    using weighted_partialXs_band hr 0 []

theorem first_moment_band {r : ℝ} (hr : 0 < r) :
    (∫ x, |kernel (bandSymbol r) x| * flatDist x 0 ∂dx) ≤
      2*π*r * ∫ y, ‖y‖ * ‖𝓕⁻ bandProfile y‖ := by
  simpa only [pow_one] using (finite_bandSymbol hr).flatDist_moment
    smooth_bandProfile compactSupport_bandProfile hr (bandSymbol_eq r) 1

end CriticalNS.Fourier

end Shard_LowKernel

section Shard_KernelYoung

/-!
Endpoint Young inequalities for finite-multiplier kernels. General convolutions of integrable
densities against a base measure are treated first and then specialized to real scalar and vector
multipliers; on the unit-volume torus both endpoints have constant `1`.
-/

namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Rotations
open scoped Real FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Torus} {f : Torus → E} {K : Torus → ℝ} {m : (Axis → ℤ) → ℂ}
  {u : Slice} {v : Torus → ℝ}

theorem integral_reflect (f : Torus → E) (x : Torus) :
    (∫ y, f (x-y) ∂dx) = ∫ y, f y ∂dx := by
  let _ : Measure.IsAddHaarMeasure dx := by unfold dx; infer_instance
  let _ : Measure.IsNegInvariant dx := Measure.IsAddHaarMeasure.isNegInvariant_of_regular dx
  exact integral_sub_left_eq_self f dx x

theorem integrable_smul_convolution (hK : Continuous K) (hf : Integrable f μ) (x : Torus) :
    Integrable (fun y => K (x-y) • f y) μ :=
  hf.bdd_smul ‖(⟨K, hK⟩ : C(Torus, ℝ))‖
    (hK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun y => (⟨K, hK⟩ : C(Torus, ℝ)).norm_coe_le_norm (x-y))

theorem integrable_smul_prod [SFinite μ] (hK : Continuous K) (hf : Integrable f μ) :
    Integrable (fun z : Torus × Torus => K (z.1-z.2) • f z.2) (dx.prod μ) :=
  (hf.comp_snd dx).bdd_smul ‖(⟨K, hK⟩ : C(Torus, ℝ))‖
    (hK.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    (ae_of_all _ fun z => (⟨K, hK⟩ : C(Torus, ℝ)).norm_coe_le_norm (z.1-z.2))

theorem integral_norm_smul_prod [SFinite μ] (hK : Continuous K) (hf : Integrable f μ) :
    (∫ x, ∫ y, ‖K (x-y) • f y‖ ∂μ ∂dx) =
      (∫ z, |K z| ∂dx) * ∫ y, ‖f y‖ ∂μ := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  rw [integral_integral_swap (integrable_smul_prod hK hf).norm]
  simp_rw [norm_smul, Real.norm_eq_abs, integral_mul_const,
    integral_sub_right_eq_self (fun z => |K z|)]
  exact integral_const_mul _ _

theorem integral_norm_convolution_le [SFinite μ] (hK : Continuous K) (hf : Integrable f μ) :
    (∫ x, ‖∫ y, K (x-y) • f y ∂μ‖ ∂dx) ≤
      (∫ z, |K z| ∂dx) * ∫ y, ‖f y‖ ∂μ := by
  rw [← integral_norm_smul_prod hK hf]
  have hi := integrable_smul_prod hK hf
  exact integral_mono hi.integral_prod_left.norm hi.norm.integral_prod_left
    fun x => norm_integral_le_integral_norm _

private theorem norm_convolution_le_of_bound (hf : Integrable f μ) {C : ℝ}
    (hb : ∀ z, |K z| ≤ C) (x : Torus) :
    ‖∫ y, K (x-y) • f y ∂μ‖ ≤ C * ∫ y, ‖f y‖ ∂μ := by
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) (hf.norm.const_mul C) ?_)
  filter_upwards with y
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

theorem norm_convolution_le (hK : Continuous K) {C : ℝ}
    (hb : ∀ᵐ y ∂dx, ‖f y‖ ≤ C) (x : Torus) :
    ‖∫ y, K (x-y) • f y ∂dx‖ ≤ (∫ z, |K z| ∂dx) * C := by
  have hc : Continuous (fun y => |K (x-y)|) := (hK.comp (continuous_const.sub continuous_id)).abs
  have hi : Integrable (fun y => |K (x-y)|) dx :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_reflect (fun z => |K z|) x, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) (hi.mul_const C) ?_)
  filter_upwards [hb] with y hy
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

theorem FiniteSymbol.integral_norm_vector_le (hm : FiniteSymbol m) (hu : Integrable u dx) :
    (∫ x, ‖vectorMultiplier m u x‖ ∂dx) ≤ (∫ x, |kernel m x| ∂dx) * ∫ y, ‖u y‖ ∂dx := by
  simp_rw [hm.vector_eq_integral hu]
  exact integral_norm_convolution_le hm.smooth_kernel.continuous hu

theorem FiniteSymbol.norm_vector_le (hm : FiniteSymbol m) (hu : Integrable u dx)
    {C : ℝ} (hb : ∀ᵐ y ∂dx, ‖u y‖ ≤ C) (x : Torus) :
    ‖vectorMultiplier m u x‖ ≤ (∫ z, |kernel m z| ∂dx) * C := by
  rw [hm.vector_eq_integral hu]
  exact norm_convolution_le hm.smooth_kernel.continuous hb x

theorem FiniteSymbol.integral_abs_scalar_le (hm : FiniteSymbol m) (hv : Integrable v dx) :
    (∫ x, |scalarMultiplier m v x| ∂dx) ≤ (∫ x, |kernel m x| ∂dx) * ∫ y, |v y| ∂dx := by
  simp_rw [hm.scalar_eq_integral hv]
  simpa only [smul_eq_mul, Real.norm_eq_abs] using
    integral_norm_convolution_le hm.smooth_kernel.continuous hv

theorem FiniteSymbol.abs_scalar_le (hm : FiniteSymbol m) (hv : Integrable v dx)
    {C : ℝ} (hb : ∀ᵐ y ∂dx, |v y| ≤ C) (x : Torus) :
    |scalarMultiplier m v x| ≤ (∫ z, |kernel m z| ∂dx) * C := by
  rw [hm.scalar_eq_integral hv]
  have h : ∀ᵐ y ∂dx, ‖v y‖ ≤ C := by simpa only [Real.norm_eq_abs] using hb
  simpa only [smul_eq_mul, Real.norm_eq_abs] using
    norm_convolution_le hm.smooth_kernel.continuous h x

private theorem norm_convolution_sub_le [CompleteSpace E] (hK : Continuous K) (hf : Integrable f dx)
    {L : ℝ} (hl : ∀ x y, ‖f y - f x‖ ≤ L * flatDist x y) (x : Torus) :
    ‖(∫ y, K (x-y) • f y ∂dx) - (∫ z, K z ∂dx) • f x‖ ≤
      (∫ z, |K z| * flatDist z 0 ∂dx) * L := by
  have hc : Continuous (fun y => K (x-y)) := hK.comp (continuous_const.sub continuous_id)
  have hi : Integrable (fun y => K (x-y) • f x) dx :=
    (hc.smul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hw : Continuous (fun y => |K (x-y)| * flatDist (x-y) 0) :=
    hc.abs.mul ((continuous_flatDist 0).comp (continuous_const.sub continuous_id))
  rw [← integral_reflect K x, ← integral_smul_const, ← integral_sub (integrable_smul_convolution hK hf x) hi,
    ← integral_reflect (fun z => |K z| * flatDist z 0) x, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _)
    ((hw.integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const L) ?_)
  filter_upwards with y
  have hdist : flatDist (x-y) 0 = flatDist x y := by
    simpa only [sub_self] using flatDist_sub x y y
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, hdist, mul_assoc, mul_comm _ L]
  exact mul_le_mul_of_nonneg_left (hl x y) (abs_nonneg _)

private theorem FiniteSymbol.vector_lip_error (hm : FiniteSymbol m) (hu : Integrable u dx)
    {L : ℝ} (hl : ∀ x y, ‖u y - u x‖ ≤ L * flatDist x y) (x : Torus) :
    ‖vectorMultiplier m u x - (∫ z, kernel m z ∂dx) • u x‖ ≤
      (∫ z, |kernel m z| * flatDist z 0 ∂dx) * L := by
  rw [hm.vector_eq_integral hu]
  exact norm_convolution_sub_le hm.smooth_kernel.continuous hu hl x

theorem norm_low_sub_le {r : ℝ} (hr : 0 < r) (hu : Integrable u dx)
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ x y, ‖u y - u x‖ ≤ L * flatDist x y) (x : Torus) :
    ‖vectorMultiplier (lowSymbol r) u x - u x‖ ≤
      (2*π*r * ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖) * L := by
  have h := (finite_lowSymbol hr).vector_lip_error hu hl x
  rw [integral_kernel_low hr, one_smul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (first_moment_low hr) hL)

private theorem norm_band_of_lip {r : ℝ} (hr : 0 < r) (hu : Integrable u dx)
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ x y, ‖u y - u x‖ ≤ L * flatDist x y) (x : Torus) :
    ‖vectorMultiplier (bandSymbol r) u x‖ ≤
      (2*π*r * ∫ y, ‖y‖ * ‖𝓕⁻ bandProfile y‖) * L := by
  have h := (finite_bandSymbol hr).vector_lip_error hu hl x
  rw [integral_kernel_band hr, zero_smul, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (first_moment_band hr) hL)


private theorem kernel_lowPass {r : ℝ} (hr : 0 < r) :
    kernel (lowPassSymbol r) = fun x => kernel (lowSymbol r) x - 1 := by
  have h := finite_lowSymbol hr
  have hc : SmoothScalar (fun _ => 1) := contDiff_const
  refine smooth_ext_of_mFourierCoeff (finite_lowPassSymbol hr).smooth_kernel
    (ContDiff.sub h.smooth_kernel hc) ?_
  intro k
  rw [(finite_lowPassSymbol hr).coeff_kernel, mFourierCoeff_real_sub h.smooth_kernel hc,
    h.coeff_kernel, mFourierCoeff_real_const, lowPassSymbol]
  by_cases hk : k = 0
  · simp [hk, lowSymbol_zero]
  simp [hk]

private theorem vector_lowPass {r : ℝ} (hr : 0 < r) (hu : Integrable u dx) (x : Torus) :
    vectorMultiplier (lowPassSymbol r) u x =
      vectorMultiplier (lowSymbol r) u x - ∫ y, u y ∂dx := by
  have h := finite_lowSymbol hr
  rw [(finite_lowPassSymbol hr).vector_eq_integral hu, h.vector_eq_integral hu, kernel_lowPass hr]
  simp_rw [sub_smul, one_smul]
  exact integral_sub (integrable_smul_convolution h.smooth_kernel.continuous hu x) hu

theorem vector_lowPass_of_mean_zero {r : ℝ} (hr : 0 < r) (hu : Integrable u dx)
    (hz : (∫ y, u y ∂dx) = 0) :
    vectorMultiplier (lowPassSymbol r) u = vectorMultiplier (lowSymbol r) u := by
  funext x
  rw [vector_lowPass hr hu, hz, sub_zero]

private theorem norm_highPass_of_lip {r : ℝ} (hr : 0 < r) (hu : Integrable u dx)
    (hz : (∫ y, u y ∂dx) = 0)
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ x y, ‖u y - u x‖ ≤ L * flatDist x y) (x : Torus) :
    ‖u x - vectorMultiplier (lowPassSymbol r) u x‖ ≤
      (2*π*r * ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖) * L := by
  rw [vector_lowPass_of_mean_zero hr hu hz, norm_sub_rev]
  exact norm_low_sub_le hr hu hL hl x

private theorem norm_lowPass_of_bound {r : ℝ} (hr : 0 < r) (hu : Integrable u dx)
    (hz : (∫ y, u y ∂dx) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ y ∂dx, ‖u y‖ ≤ C) (x : Torus) :
    ‖vectorMultiplier (lowPassSymbol r) u x‖ ≤ (∫ y, ‖𝓕⁻ lowProfile y‖) * C := by
  rw [vector_lowPass_of_mean_zero hr hu hz]
  exact ((finite_lowSymbol hr).norm_vector_le hu hb x).trans
    (mul_le_mul_of_nonneg_right (integral_abs_low hr) hC)

private theorem norm_highPass_of_bound {r : ℝ} (hr : 0 < r) (hu : Integrable u dx)
    (hz : (∫ y, u y ∂dx) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, ‖u y‖ ≤ C) (x : Torus) :
    ‖u x - vectorMultiplier (lowPassSymbol r) u x‖ ≤ (1 + ∫ y, ‖𝓕⁻ lowProfile y‖) * C := by
  rw [add_mul, one_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb x)
    (norm_lowPass_of_bound hr hu hz hC (ae_of_all _ hb) x))


end CriticalNS.Fourier

end Shard_KernelYoung

section Shard_MeasureMultiplier

/-!
Source representations by integrable densities with respect to an arbitrary base measure on the
unit torus, unifying smooth inputs, point forces, and mixed measures under one kernel formula.
The base measure need not be a probability measure, and spatial derivatives fall solely on the kernel.
-/

namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus
open scoped Real ComplexConjugate

@[expose] def densityCoeff (μ : Measure Torus) (f : Torus → ℝ) (k : Axis → ℤ) : ℂ :=
  ∫ y, (f y : ℂ) * mFourier (-k) y ∂μ

@[expose] def densitySymbol (μ : Measure Torus) (f : Torus → ℝ) (m : (Axis → ℤ) → ℂ)
    (k : Axis → ℤ) : ℂ := m k * densityCoeff μ f k

@[expose] def scalarDensity (m : (Axis → ℤ) → ℂ) (μ : Measure Torus) (f : Torus → ℝ)
    (x : Torus) : ℝ := ∫ y, kernel m (x-y) * f y ∂μ

@[expose] def vectorDensity (m : (Axis → ℤ) → ℂ) (μ : Measure Torus) (u : Slice) (x : Torus) : Vec :=
  ∫ y, kernel m (x-y) • u y ∂μ

variable {m : (Axis → ℤ) → ℂ} {μ : Measure Torus} {f : Torus → ℝ} {u : Slice}

private theorem densityCoeff_dx (f : Torus → ℝ) (k : Axis → ℤ) :
    densityCoeff dx f k = mFourierCoeff (fun x => (f x : ℂ)) k :=
  (mFourierCoeff_eq_integral_dx _ _).symm

private theorem densityCoeff_neg (μ : Measure Torus) (f : Torus → ℝ) (k : Axis → ℤ) :
    densityCoeff μ f (-k) = conj (densityCoeff μ f k) := by
  rw [densityCoeff, densityCoeff, ← integral_conj]
  simp only [neg_neg, mFourier_neg, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]

private theorem densitySymbol_derivs (μ : Measure Torus) (f : Torus → ℝ)
    (js : List Axis) (m : (Axis → ℤ) → ℂ) :
    densitySymbol μ f (derivsSymbol js m) = derivsSymbol js (densitySymbol μ f m) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [derivsSymbol, derivsSymbol, ← ih]
    funext k
    rw [densitySymbol, derivSymbol, derivSymbol, densitySymbol, mul_assoc]

theorem FiniteSymbol.density (hm : FiniteSymbol m) (μ : Measure Torus) (f : Torus → ℝ) :
    FiniteSymbol (densitySymbol μ f m) :=
  ⟨hm.1.subset (Function.support_mul_subset_left _ _), fun k => by
    rw [densitySymbol, densitySymbol, hm.2, densityCoeff_neg, map_mul]⟩

theorem FiniteSymbol.scalarDensity_eq (hm : FiniteSymbol m) (hf : Integrable f μ) :
    scalarDensity m μ f = kernel (densitySymbol μ f m) := by
  funext x
  apply Complex.ofReal_inj.mp
  rw [scalarDensity, hm.integral_eq_synthesis hf, (hm.density μ f).ofReal_kernel]
  rfl

private theorem FiniteSymbol.scalarDensity_dx (hm : FiniteSymbol m) (hf : Integrable f dx) :
    scalarDensity m dx f = scalarMultiplier m f :=
  funext fun x => (hm.scalar_eq_integral hf x).symm

theorem FiniteSymbol.vectorDensity_dx (hm : FiniteSymbol m) (hu : Integrable u dx) :
    vectorDensity m dx u = vectorMultiplier m u :=
  funext fun x => (hm.vector_eq_integral hu x).symm

private theorem vectorDensity_dirac (m : (Axis → ℤ) → ℂ) (a : Torus) (u : Slice) (x : Torus) :
    vectorDensity m (Measure.dirac a) u x = kernel m (x-a) • u a := by
  rw [vectorDensity, integral_dirac]

theorem integrable_coord (hu : Integrable u μ) (j : Axis) :
    Integrable (fun y => u y j) μ :=
  (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).integrable_comp hu

theorem FiniteSymbol.vectorDensity_apply (hm : FiniteSymbol m) (hu : Integrable u μ)
    (x : Torus) (j : Axis) :
    vectorDensity m μ u x j = scalarDensity m μ (fun y => u y j) x := by
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj j
  change L (∫ y, kernel m (x-y) • u y ∂μ) = ∫ y, kernel m (x-y) * L (u y) ∂μ
  rw [← L.integral_comp_comm (integrable_smul_convolution hm.smooth_kernel.continuous hu x)]
  simp only [map_smul, smul_eq_mul]

private theorem FiniteSymbol.smooth_scalarDensity (hm : FiniteSymbol m) (hf : Integrable f μ) :
    SmoothScalar (scalarDensity m μ f) := by
  rw [hm.scalarDensity_eq hf]
  exact (hm.density μ f).smooth_kernel

theorem FiniteSymbol.smooth_vectorDensity (hm : FiniteSymbol m) (hu : Integrable u μ) :
    SmoothSlice (vectorDensity m μ u) := by
  intro j
  simp_rw [hm.vectorDensity_apply hu]
  exact hm.smooth_scalarDensity (integrable_coord hu j)

private theorem FiniteSymbol.coeff_scalarDensity (hm : FiniteSymbol m) (hf : Integrable f μ)
    (k : Axis → ℤ) :
    mFourierCoeff (fun x => (scalarDensity m μ f x : ℂ)) k = m k * densityCoeff μ f k := by
  rw [hm.scalarDensity_eq hf, (hm.density μ f).coeff_kernel]
  rfl

theorem FiniteSymbol.coeff_vectorDensity (hm : FiniteSymbol m) (hu : Integrable u μ)
    (k : Axis → ℤ) :
    sliceCoeff (vectorDensity m μ u) k = m k • fun i => densityCoeff μ (fun y => u y i) k := by
  funext i
  simp only [sliceCoeff, hm.vectorDensity_apply hu, hm.coeff_scalarDensity (integrable_coord hu i),
    Pi.smul_apply, smul_eq_mul]

theorem FiniteSymbol.partials_scalarDensity (hm : FiniteSymbol m) (hf : Integrable f μ)
    (js : List Axis) :
    partials js (scalarDensity m μ f) = scalarDensity (derivsSymbol js m) μ f := by
  rw [hm.scalarDensity_eq hf, (hm.density μ f).partialXs_kernel,
    (hm.derivs js).scalarDensity_eq hf, densitySymbol_derivs]

theorem FiniteSymbol.partials_vectorDensity (hm : FiniteSymbol m) (hu : Integrable u μ)
    (js : List Axis) :
    partialsSlice js (vectorDensity m μ u) = vectorDensity (derivsSymbol js m) μ u := by
  ext x i
  simp only [partialsSlice_apply, hm.vectorDensity_apply hu, (hm.derivs js).vectorDensity_apply hu,
    hm.partials_scalarDensity (integrable_coord hu i)]

theorem FiniteSymbol.integral_norm_density [SFinite μ] (hm : FiniteSymbol m) (hu : Integrable u μ) :
    (∫ x, ‖vectorDensity m μ u x‖ ∂dx) ≤ (∫ x, |kernel m x| ∂dx) * ∫ y, ‖u y‖ ∂μ :=
  integral_norm_convolution_le hm.smooth_kernel.continuous hu

theorem norm_density_of_bound (hu : Integrable u μ) {C : ℝ} (hb : ∀ x, |kernel m x| ≤ C) (x : Torus) :
    ‖vectorDensity m μ u x‖ ≤ C * ∫ y, ‖u y‖ ∂μ :=
  norm_convolution_le_of_bound hu hb x

/-! Indicator symbol retaining only the active frequencies of `m`, allowing smooth-field identities to transfer to general measures. -/
@[expose] def supportSymbol (m : (Axis → ℤ) → ℂ) (k : Axis → ℤ) : ℂ := if m k = 0 then 0 else 1

theorem FiniteSymbol.support (hm : FiniteSymbol m) : FiniteSymbol (supportSymbol m) := by
  refine ⟨hm.1.subset (fun k hk hz => hk (by rw [supportSymbol, ite_eq_left hz])), ?_⟩
  intro k
  by_cases hk : m k = 0 <;> simp [supportSymbol, hm.2, hk]

theorem FiniteSymbol.realize_density (hm : FiniteSymbol m) (hu : Integrable u μ)
    {n : (Axis → ℤ) → ℂ} (hn : FiniteSymbol n) (hs : ∀ k, m k = 0 → n k = 0) :
    vectorDensity n μ u = vectorMultiplier n (vectorDensity (supportSymbol m) μ u) := by
  refine smoothSlice_ext_of_coeff (hn.smooth_vectorDensity hu) (hn.smooth_vector _) ?_
  intro k
  rw [hn.coeff_vectorDensity hu, hn.coeff_vector, hm.support.coeff_vectorDensity hu, supportSymbol]
  by_cases hk : m k = 0
  · rw [hs k hk, zero_smul, zero_smul]
  rw [ite_eq_right hk, one_smul]

theorem FiniteSymbol.potential_density (hm : FiniteSymbol m) (hu : Integrable u μ) :
    vectorPotential (vectorDensity m μ u) = curlX (vectorDensity (greenSymbol m) μ u) := by
  rw [hm.realize_density hu hm (fun _ h => h), hm.potential_eq_curl,
    hm.realize_density hu hm.green (fun k hk => by rw [greenSymbol, hk, zero_div])]

theorem FiniteSymbol.leray_density_apply (hm : FiniteSymbol m) (hz : m 0 = 0) (hu : Integrable u μ)
    (x : Torus) (i : Axis) :
    leray (vectorDensity m μ u) x i =
      scalarDensity m μ (fun y => u y i) x +
      ∑ j, scalarDensity (derivSymbol i (derivSymbol j (greenSymbol m))) μ (fun y => u y j) x := by
  rw [← hm.vectorDensity_apply hu, hm.realize_density hu hm (fun _ h => h),
    hm.leray_apply hz, vectorMultiplier_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := (hm.green.deriv j).deriv i
  rw [← h.vectorDensity_apply hu, hm.realize_density hu h (fun k hk => by
    simp only [derivSymbol, greenSymbol, hk, zero_div, mul_zero])]
  rfl

theorem FiniteSymbol.potential_density_apply (hm : FiniteSymbol m) (hu : Integrable u μ)
    (x : Torus) (i : Axis) :
    vectorPotential (vectorDensity m μ u) x i =
      scalarDensity (derivSymbol (i+1) (greenSymbol m)) μ (fun y => u y (i+2)) x -
      scalarDensity (derivSymbol (i+2) (greenSymbol m)) μ (fun y => u y (i+1)) x := by
  rw [hm.potential_density hu, curlX_apply]
  have h (j : Axis) (k : Axis) :
      partialX j (fun y => vectorDensity (greenSymbol m) μ u y k) =
        scalarDensity (derivSymbol j (greenSymbol m)) μ (fun y => u y k) := by
    simp_rw [hm.green.vectorDensity_apply hu]
    exact hm.green.partials_scalarDensity (integrable_coord hu k) [j]
  rw [h, h]


private theorem FiniteSymbol.integral_abs_density [SFinite μ] (hm : FiniteSymbol m) (hf : Integrable f μ) :
    (∫ x, |scalarDensity m μ f x| ∂dx) ≤ (∫ x, |kernel m x| ∂dx) * ∫ y, |f y| ∂μ := by
  simpa only [scalarDensity, smul_eq_mul, Real.norm_eq_abs] using
    integral_norm_convolution_le hm.smooth_kernel.continuous hf

private theorem abs_density_of_bound (hf : Integrable f μ) {C : ℝ} (hb : ∀ x, |kernel m x| ≤ C) (x : Torus) :
    |scalarDensity m μ f x| ≤ C * ∫ y, |f y| ∂μ := by
  simpa only [scalarDensity, smul_eq_mul, Real.norm_eq_abs] using
    norm_convolution_le_of_bound hf hb x

private theorem integral_abs_coord_le (hu : Integrable u μ) (j : Axis) :
    (∫ y, |u y j| ∂μ) ≤ ∫ y, ‖u y‖ ∂μ :=
  integral_mono (integrable_coord hu j).abs hu.norm fun y => by
    change |u y j| ≤ ‖u y‖
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _

private theorem FiniteSymbol.integrable_density (hm : FiniteSymbol m) (hu : Integrable u μ) :
    Integrable (vectorDensity m μ u) dx :=
  (hm.smooth_vectorDensity hu).integrable

private theorem FiniteSymbol.integral_density_zero (hm : FiniteSymbol m) (hz : m 0 = 0)
    (hu : Integrable u μ) : (∫ x, vectorDensity m μ u x ∂dx) = 0 := by
  rw [hm.realize_density hu hm (fun _ h => h)]
  exact hm.integral_vector_zero hz _


end CriticalNS.Fourier

end Shard_MeasureMultiplier

section Shard_SobolevApprox

/-!
Approximation of weak derivatives on the torus by zero-mode-preserving low-pass multipliers.
Strong `L¹` convergence preserves the original constant, while `L∞` incurs only the fixed `L¹`
norm of the low-pass kernel.
-/

namespace CriticalNS.Fourier

open MeasureTheory Filter Set UnitAddTorus
open scoped ENNReal Topology Real FourierTransform

variable {u v : Slice} {m : (Axis → ℤ) → ℂ}

theorem FiniteSymbol.vector_sub_integrable (hm : FiniteSymbol m)
    (hu : Integrable u dx) (hv : Integrable v dx) :
    vectorMultiplier m (u - v) = vectorMultiplier m u - vectorMultiplier m v := by
  funext x
  rw [Pi.sub_apply, hm.vector_eq_integral (hu.sub hv), hm.vector_eq_integral hu,
    hm.vector_eq_integral hv, ← integral_sub
    (integrable_smul_convolution hm.smooth_kernel.continuous hu x)
    (integrable_smul_convolution hm.smooth_kernel.continuous hv x)]
  simp_rw [Pi.sub_apply, smul_sub]

theorem FiniteSymbol.vector_weakPartial (hm : FiniteSymbol m)
    (hu : Integrable u dx) (hv : Integrable v dx) {j : Axis} (hd : WeakPartial j u v) :
    partialSlice j (vectorMultiplier m u) = vectorMultiplier m v := by
  ext x i
  apply congrFun (smooth_ext_of_mFourierCoeff
    (((hm.smooth_vector u) i).partialX j) ((hm.smooth_vector v) i) ?_) x
  intro k
  simp only [vectorMultiplier_apply]
  rw [mFourierCoeff_partialX (hm.smooth_scalar _), hm.coeff_scalar,
    hm.coeff_scalar, mFourierCoeff_weakPartial hu hv hd]
  exact mul_left_comm _ _ _

/-! Classical partial derivatives of the low-pass approximation inherited from the weak-derivative relations. -/
theorem FiniteSymbol.vector_weakPartials {k : ℕ} {g : List Axis → Slice}
    (hm : FiniteSymbol m) (hg : ∀ l, l.length ≤ k → Integrable (g l) dx)
    (hd : ∀ l, l.length < k → ∀ j, WeakPartial j (g l) (g (j :: l)))
    (l : List Axis) (hl : l.length ≤ k) :
    partialsSlice l (vectorMultiplier m (g [])) = vectorMultiplier m (g l) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have h : l.length < k := hl
    rw [partialsSlice_cons, ih h.le]
    exact hm.vector_weakPartial (hg l h.le) (hg _ hl) (hd l h j)

private theorem FiniteSymbol.eLpNorm_one_vector_le (hm : FiniteSymbol m) (hu : Integrable u dx) :
    eLpNorm (vectorMultiplier m u) 1 dx ≤
      ENNReal.ofReal (∫ z, |kernel m z| ∂dx) * eLpNorm u 1 dx := by
  have hi := (hm.smooth_vector u).integrable
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi,
    eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hu,
    ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hm.integral_norm_vector_le hu)

private theorem FiniteSymbol.eLpNorm_top_vector_le (hm : FiniteSymbol m) (hu : MemLp u ∞ dx) :
    eLpNorm (vectorMultiplier m u) ∞ dx ≤
      ENNReal.ofReal (∫ z, |kernel m z| ∂dx) * eLpNorm u ∞ dx := by
  have hb : ∀ᵐ x ∂dx, ‖u x‖ ≤ (eLpNorm u ∞ dx).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := dx)] with x hx
    rw [← eLpNorm_exponent_top hu.aestronglyMeasurable] at hx
    exact (toReal_eNorm _).symm.le.trans (ENNReal.toReal_mono hu.eLpNorm_ne_top hx)
  rw [eLpNorm_exponent_top (hm.smooth_vector u).integrable.aestronglyMeasurable]
  refine (eLpNormEssSup_le_of_ae_bound (ae_of_all _ (hm.norm_vector_le
    (hu.integrable le_top) hb))).trans_eq ?_
  rw [ENNReal.ofReal_mul (integral_nonneg fun _ ↦ abs_nonneg _),
    ENNReal.ofReal_toReal hu.eLpNorm_ne_top]

theorem exists_flat_modulus (hu : Continuous u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L ≥ (0 : ℝ), ∀ x y, ‖u y - u x‖ ≤ δ + L * flatDist x y := by
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hu) δ hδ
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  have hb : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0 (mem_univ _))
  refine ⟨(B + B) / r, by positivity, fun x y ↦ ?_⟩
  rcases lt_or_ge (flatDist x y) r with hxy|hxy
  · have hd : dist y x < r := by
      rw [dist_comm]
      exact ((dist_pi_le_iff (flatDist_nonneg x y)).mpr (dist_le_flatDist x y)).trans_lt hxy
    have hi := h hd
    rw [dist_eq_norm] at hi
    exact hi.le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (flatDist_nonneg x y)))
  · refine (norm_sub_le _ _).trans ((add_le_add (hB y (mem_univ _)) (hB x (mem_univ _))).trans ?_)
    apply le_add_of_nonneg_of_le hδ.le
    exact (div_mul_cancel₀ (B + B) hr.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hxy (by positivity))

/-- Pointwise low-pass approximation error in terms of a first-order modulus of continuity with offset. -/
theorem norm_low_sub_le_modulus {r δ L : ℝ} (hr : 0 < r) (hu : Integrable u dx)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hl : ∀ x y, ‖u y - u x‖ ≤ δ + L * flatDist x y) (x : Torus) :
    ‖vectorMultiplier (lowSymbol r) u x - u x‖ ≤
      (∫ y, ‖𝓕⁻ lowProfile y‖) * δ + (2*π*r * ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖) * L := by
  let K := kernel (lowSymbol r)
  have hK : Continuous K := (finite_lowSymbol hr).smooth_kernel.continuous
  have ht : (∫ y, K (x-y) • u x ∂dx) = u x := by
    rw [integral_smul_const, integral_reflect K x, integral_kernel_low hr, one_smul]
  have hc : Continuous (fun y ↦ K (x-y)) := hK.comp (continuous_const.sub continuous_id)
  have hi : Integrable (fun y ↦ K (x-y) • u x) dx :=
    (hc.smul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h0 : Integrable (fun y ↦ |K (x-y)|) dx :=
    hc.abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : Integrable (fun y ↦ |K (x-y)| * flatDist (x-y) 0) dx :=
    (hc.abs.mul ((continuous_flatDist 0).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hm : (∫ y, |K (x-y)| * δ + (|K (x-y)| * flatDist (x-y) 0) * L ∂dx) ≤
      (∫ y, ‖𝓕⁻ lowProfile y‖) * δ + (2*π*r * ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖) * L := by
    rw [integral_add (h0.mul_const δ) (h1.mul_const L), integral_mul_const, integral_mul_const,
      integral_reflect (fun z ↦ |K z|) x, integral_reflect (fun z ↦ |K z| * flatDist z 0) x]
    exact add_le_add (mul_le_mul_of_nonneg_right (integral_abs_low hr) hδ)
      (mul_le_mul_of_nonneg_right (first_moment_low hr) hL)
  rw [(finite_lowSymbol hr).vector_eq_integral hu]
  rw [← ht]
  rw [← integral_sub (integrable_smul_convolution hK hu x) hi]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ norm_nonneg _) ((h0.mul_const δ).add (h1.mul_const L)) ?_).trans hm)
  filter_upwards with y
  have hdist : flatDist (x-y) 0 = flatDist x y := by simpa only [sub_self] using flatDist_sub x y y
  change ‖K (x-y) • u y - K (x-y) • u x‖ ≤ |K (x-y)| * δ + |K (x-y)| * flatDist (x-y) 0 * L
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, hdist, mul_assoc, mul_comm (flatDist x y),
    ← mul_add]
  exact mul_le_mul_of_nonneg_left (hl x y) (abs_nonneg _)

/-- Integrated approximation error isolating the data approximation error, modulus offset, and first absolute moment. -/
private theorem integral_norm_low_sub_le {r δ L : ℝ} (hr : 0 < r)
    (hu : Integrable u dx) (hv : Integrable v dx) (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hl : ∀ x y, ‖v y - v x‖ ≤ δ + L * flatDist x y) :
    (∫ x, ‖vectorMultiplier (lowSymbol r) u x - u x‖ ∂dx) ≤
      ((∫ y, ‖𝓕⁻ lowProfile y‖) + 1) * (∫ x, ‖u x - v x‖ ∂dx) +
      (∫ y, ‖𝓕⁻ lowProfile y‖) * δ + (2*π*r * ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖) * L := by
  let M := ∫ y, ‖𝓕⁻ lowProfile y‖
  let J := ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖
  let e := M * δ + (2*π*r * J) * L
  let T := vectorMultiplier (lowSymbol r)
  have hm := finite_lowSymbol hr
  have hd : (∫ x, ‖T (u - v) x‖ ∂dx) ≤ M * (∫ x, ‖u x - v x‖ ∂dx) :=
    (hm.integral_norm_vector_le (hu.sub hv)).trans
      (mul_le_mul_of_nonneg_right (integral_abs_low hr) (integral_nonneg fun _ ↦ norm_nonneg _))
  have he (x : Torus) : ‖T u x - u x‖ ≤ ‖T (u - v) x‖ + ‖u x - v x‖ + e := by
    have h : ‖T v x - v x‖ ≤ e := norm_low_sub_le_modulus hr hv hδ hL hl x
    have hid : T u x - u x = (T (u - v) x - (u x - v x)) + (T v x - v x) := by
      unfold T
      rw [hm.vector_sub_integrable hu hv, Pi.sub_apply]
      abel
    rw [hid]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) h)
  have h1 := (hm.smooth_vector (u - v)).integrable.norm
  have h2 := (hu.sub hv).norm
  have h3 : Integrable (fun _ : Torus ↦ e) dx := integrable_const _
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    ((h1.add h2).add h3) (ae_of_all _ he)).trans ?_
  rw [integral_add' (h1.add h2) h3, integral_add' h1 h2, integral_const]
  simp only [probReal_univ, one_smul, Pi.sub_apply]
  change (∫ x, ‖T (u-v) x‖ ∂dx) + (∫ x, ‖u x - v x‖ ∂dx) + e ≤
    (M + 1) * (∫ x, ‖u x - v x‖ ∂dx) + M * δ + (2*π*r * J) * L
  rw [add_mul, one_mul, add_assoc (_ + _) (M * δ)]
  exact add_le_add_left (add_le_add_left hd _) _

theorem tendsto_integral_norm_low_sub (hu : Integrable u dx)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, ‖vectorMultiplier (lowSymbol (r n)) u x - u x‖ ∂dx)
      atTop (𝓝 0) := by
  let _ : dx.Regular := by unfold dx; infer_instance
  let M := ∫ y, ‖𝓕⁻ lowProfile y‖
  let J := ∫ y, ‖y‖ * ‖𝓕⁻ lowProfile y‖
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  apply tendsto_order.2
  refine ⟨fun a ha ↦ .of_forall fun n ↦ ha.trans_le
    (integral_nonneg fun _ ↦ norm_nonneg _), fun ε hε ↦ ?_⟩
  let δ := ε / (4 * M + 2)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨v,_,hv,hvc,hvi⟩ := hu.exists_hasCompactSupport_integral_sub_le hδ
  obtain ⟨L,hL,hl⟩ := exists_flat_modulus hvc hδ
  have hz : Tendsto (fun n ↦ 2*π*r n * J * L) atTop (𝓝 0) := by
    simpa using ((hlim.const_mul (2*π)).mul_const J).mul_const L
  filter_upwards [hz.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have hδe : δ * (4*M + 2) = ε := div_mul_cancel₀ _ (by positivity)
  refine (integral_norm_low_sub_le (hr n) hu hvi hδ.le hL hl).trans_lt ?_
  have ht := mul_le_mul_of_nonneg_left hv (show 0 ≤ M + 1 from by positivity)
  change (M + 1) * _ + M * δ + 2 * π * r n * J * L < ε
  linarith

private theorem strongLimit_low (hu : Integrable u dx) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hlim : Tendsto r atTop (𝓝 0)) :
    StrongLimit dx 1 (fun n ↦ vectorMultiplier (lowSymbol (r n)) u) u := by
  have hi n := ((finite_lowSymbol (hr n)).smooth_vector u).integrable
  refine ⟨fun n ↦ memLp_one_iff_integrable.mpr (hi n), memLp_one_iff_integrable.mpr hu, ?_⟩
  have h := ENNReal.tendsto_ofReal (tendsto_integral_norm_low_sub hu hr hlim)
  rw [ENNReal.ofReal_zero] at h
  exact h.congr' (.of_forall fun n ↦ (ofReal_integral_norm_eq_lintegral_eNorm
    ((hi n).sub hu)).trans (eLpNorm_one_eq_lintegral_eNorm
      ((hi n).sub hu).aestronglyMeasurable).symm)

/-- Single sequence of smooth approximations across all derivative orders; the endpoint operator constant depends only on the fixed low-pass cutoff. -/
private theorem exists_smooth_weakPartials {k : ℕ} {g : List Axis → Slice}
    (hg : ∀ l, l.length ≤ k → Integrable (g l) dx)
    (hd : ∀ l, l.length < k → ∀ j, WeakPartial j (g l) (g (j :: l))) :
    ∃ Y : ℕ → Slice, (∀ n, SmoothSlice (Y n)) ∧
      ∀ l : List Axis, l.length ≤ k →
        StrongLimit dx 1 (fun n ↦ partialsSlice l (Y n)) (g l) ∧
        ∀ p : ℝ≥0∞, (p = 1 ∨ p = ∞) → MemLp (g l) p dx → ∀ n,
          eLpNorm (partialsSlice l (Y n)) p dx ≤
            ENNReal.ofReal (∫ y, ‖𝓕⁻ lowProfile y‖) * eLpNorm (g l) p dx := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr n : 0 < r n := by unfold r; positivity
  have hm n := finite_lowSymbol (hr n)
  refine ⟨fun n ↦ vectorMultiplier (lowSymbol (r n)) (g []),
    fun n ↦ (hm n).smooth_vector _, fun l hl ↦ ?_⟩
  have he n := (hm n).vector_weakPartials hg hd l hl
  simp_rw [he]
  refine ⟨strongLimit_low (hg l hl) hr tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  intro p hp hmem n
  have h := ENNReal.ofReal_le_ofReal (integral_abs_low (hr n))
  rcases hp with rfl|rfl
  · exact ((hm n).eLpNorm_one_vector_le (hg l hl)).trans (mul_le_mul_left h _)
  · exact ((hm n).eLpNorm_top_vector_le hmem).trans (mul_le_mul_left h _)

/-- At the exponent of strong convergence, no kernel-norm loss factor is incurred. -/
private theorem weighted_limit_bound {ι : Type*} {s : Finset ι}
    {f g : ι → ℕ → Slice} {u v : ι → Slice} {w : ι → ℝ≥0∞} {C p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hw : ∀ i ∈ s, w i ≠ ∞) (hC : C ≠ ∞)
    (hf : ∀ i ∈ s, StrongLimit dx p (f i) (u i))
    (hg : ∀ i ∈ s, StrongLimit dx 1 (g i) (v i))
    (hb : ∀ᶠ n in atTop, (∑ i ∈ s, w i * eLpNorm (g i n) p dx) ≤
      C * ∑ i ∈ s, w i * eLpNorm (f i n) p dx) :
    (∑ i ∈ s, w i * eLpNorm (v i) p dx) ≤ C * ∑ i ∈ s, w i * eLpNorm (u i) p dx := by
  have ht : Tendsto (fun n ↦ ∑ i ∈ s, w i * eLpNorm (f i n) p dx) atTop
      (𝓝 (∑ i ∈ s, w i * eLpNorm (u i) p dx)) := by
    refine tendsto_finsetSum s fun i hi ↦ ?_
    have hi' := (hf i hi).tendsto.eNorm
    simp only [Lp.eNorm_toLp] at hi'
    exact ENNReal.Tendsto.const_mul hi' (.inr (hw i hi))
  have hle := (weighted_eLpNorm_le_liminf hg one_ne_zero p w).trans (liminf_le_liminf hb)
  exact hle.trans_eq (ENNReal.Tendsto.const_mul (a := C) ht (.inr hC)).liminf_eq

theorem partialsSlice_sub (hu : SmoothSlice u) (hv : SmoothSlice v) (l : List Axis) :
    partialsSlice l (u - v) = partialsSlice l u - partialsSlice l v := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [partialsSlice_cons, ih, partialsSlice_cons, partialsSlice_cons]
    ext x i
    exact congrFun (partialX_sub (smooth_partialsSlice hu l i)
      (smooth_partialsSlice hv l i) j) x

/-- Nonsmooth initial data step for Lemma 3.1, requiring only the uniform weighted estimate on
smooth fields in `L¹` and at the target exponent `p`. Measure preservation and the damped modulus
bound identify the zeroth-order limit, while higher orders follow by weak-derivative closedness. -/
private theorem sobolev_pullback_of_smooth {k : ℕ} {p A C : ℝ≥0∞}
    {s : Finset (List Axis)} {w : List Axis → ℝ≥0∞}
    {F : Torus → Torus} {a : Torus → ℝ} {g : List Axis → Slice}
    (hs : ∀ l, l ∈ s ↔ l.length ≤ k) (hw : ∀ l ∈ s, w l ≠ 0 ∧ w l ≠ ∞)
    (hp : p = 1 ∨ p = ∞) (hA : A ≠ ∞) (hC : C ≠ ∞)
    (hF : MeasurePreserving F dx dx) (ha : AEStronglyMeasurable a dx)
    (ha' : ∀ᵐ x ∂dx, ‖a x‖ ≤ 1)
    (hsmooth : ∀ u : Slice, SmoothSlice u → SmoothSlice (a • (u ∘ F)))
    (h1 : ∀ u : Slice, SmoothSlice u →
      (∑ l ∈ s, w l * eLpNorm (partialsSlice l (a • (u ∘ F))) 1 dx) ≤
        A * ∑ l ∈ s, w l * eLpNorm (partialsSlice l u) 1 dx)
    (hbound : ∀ u : Slice, SmoothSlice u →
      (∑ l ∈ s, w l * eLpNorm (partialsSlice l (a • (u ∘ F))) p dx) ≤
        C * ∑ l ∈ s, w l * eLpNorm (partialsSlice l u) p dx)
    (hg : ∀ l, l.length ≤ k → MemLp (g l) p dx)
    (hd : ∀ l, l.length < k → ∀ j, WeakPartial j (g l) (g (j :: l))) :
    ∃ G : List Axis → Slice, G [] = a • (g [] ∘ F) ∧
      (∀ l, l.length ≤ k → MemLp (G l) p dx) ∧
      (∀ l, l.length < k → ∀ j, WeakPartial j (G l) (G (j :: l))) ∧
      (∑ l ∈ s, w l * eLpNorm (G l) p dx) ≤
        C * ((if p = 1 then 1 else ENNReal.ofReal (∫ y, ‖𝓕⁻ lowProfile y‖)) *
          ∑ l ∈ s, w l * eLpNorm (g l) p dx) := by
  have hp' : 1 ≤ p := hp.elim (fun h ↦ h.ge) (fun h ↦ h ▸ le_top)
  obtain ⟨Y,hY,hy⟩ := exists_smooth_weakPartials
    (fun l hl ↦ (hg l hl).integrable hp') hd
  let T (u : Slice) := a • (u ∘ F)
  let M := ENNReal.ofReal (∫ y, ‖𝓕⁻ lowProfile y‖)
  let S := ∑ l ∈ s, w l * eLpNorm (g l) p dx
  have hfinite : C * (M * S) ≠ ∞ := by
    apply ENNReal.mul_ne_top hC
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    exact ENNReal.sum_ne_top.mpr fun l hl ↦
      ENNReal.mul_ne_top (hw l hl).2 (hg l ((hs l).mp hl)).eLpNorm_ne_top
  have hb (n : ℕ) :
      (∑ l ∈ s, w l * eLpNorm (partialsSlice l (T (Y n))) p dx) ≤ C * (M * S) := by
    apply (hbound _ (hY n)).trans
    apply mul_le_mul_right
    unfold S
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hlen := (hs l).mp hl
    rw [mul_left_comm M]
    exact mul_le_mul_right ((hy _ hlen).2 p hp (hg l hlen) n) _
  have hdiff (m n : ℕ) :
      (∑ l ∈ s, w l * eLpNorm (partialsSlice l (T (Y m)) - partialsSlice l (T (Y n))) 1 dx) ≤
        A * ∑ l ∈ s, w l * eLpNorm (partialsSlice l (Y m) - partialsSlice l (Y n)) 1 dx := by
    have he : T (Y m - Y n) = T (Y m) - T (Y n) := smul_sub a _ _
    have hh := h1 _ ((hY m).sub (hY n))
    change (∑ l ∈ s, w l * eLpNorm (partialsSlice l (T (Y m - Y n))) 1 dx) ≤ _ at hh
    have hT (i : ℕ) : SmoothSlice (T (Y i)) := hsmooth _ (hY i)
    simp_rw [he, partialsSlice_sub (hT m) (hT n),
      partialsSlice_sub (hY m) (hY n)] at hh
    exact hh
  have hz : StrongLimit dx 1 Y (g []) := (hy [] (Nat.zero_le k)).1
  have hstrong (l : List Axis) (hl : l ∈ s) := (hy l ((hs l).mp hl)).1
  obtain ⟨G,h0,hG,hm,hd',hS⟩ := exists_weak_partials_of_smooth_estimate
    (Y := T ∘ Y) ((hs []).mpr (Nat.zero_le k)) hw hA hfinite hstrong
    (fun n ↦ hsmooth _ (hY n)) (hz.damped_pullback hF ha ha') hdiff (.of_forall hb)
  refine ⟨G,h0,fun l hl ↦ hm _ ((hs l).mpr hl),
    fun l hl j ↦ hd' _ ((hs l).mpr hl.le) j ((hs _).mpr hl), ?_⟩
  by_cases he : p = 1
  · subst p
    rw [ite_eq_left rfl, one_mul]
    exact weighted_limit_bound (fun i hi ↦ (hw i hi).2) hC hstrong hG
      (.of_forall fun n ↦ hbound _ (hY n))
  · rw [ite_eq_right he]
    exact hS

end CriticalNS.Fourier

end Shard_SobolevApprox

section Shard_KernelTest

/-! Reflected-kernel test functions, spatial partial derivatives, and Leray projection kernel identities for finite Fourier symbols. -/

namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus
open scoped Real RealInnerProductSpace ENNReal ComplexConjugate

variable {m : (Axis → ℤ) → ℂ}

@[expose] def reflectedSymbol (m : (Axis → ℤ) → ℂ) (k : Axis → ℤ) : ℂ := m (-k)

theorem FiniteSymbol.reflect (hm : FiniteSymbol m) : FiniteSymbol (reflectedSymbol m) := by
  refine ⟨hm.1.subset ?_, fun k => hm.2 (-k)⟩
  intro k hk hz
  exact hk (by rw [reflectedSymbol, hm.2, hz, map_zero])

private theorem mFourier_at_neg (k : Axis → ℤ) (x : Torus) :
    mFourier k (-x) = mFourier (-k) x := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply, smul_neg, neg_smul]

theorem kernel_reflect (m : (Axis → ℤ) → ℂ) (x : Torus) :
    kernel (reflectedSymbol m) x = kernel m (-x) := by
  unfold kernel realSynthesis synthesis
  congr 1
  simpa only [reflectedSymbol, Equiv.neg_apply, neg_neg, mFourier_at_neg] using
    (Equiv.neg (Axis → ℤ)).tsum_eq (fun k => m k * mFourier k (-x))

private theorem kernel_neg_symbol (m : (Axis → ℤ) → ℂ) (x : Torus) : kernel (-m) x = -kernel m x := by
  simp only [kernel, realSynthesis, synthesis, Pi.neg_apply, neg_mul, tsum_neg, Complex.neg_re]

private theorem deriv_reflect (j : Axis) (m : (Axis → ℤ) → ℂ) :
    derivSymbol j (reflectedSymbol m) = -reflectedSymbol (derivSymbol j m) := by
  funext k
  simp [derivSymbol, reflectedSymbol]

private theorem hessian_reflect (i j : Axis) (m : (Axis → ℤ) → ℂ) :
    derivSymbol j (derivSymbol i (greenSymbol (reflectedSymbol m))) =
      reflectedSymbol (derivSymbol i (derivSymbol j (greenSymbol m))) := by
  funext k
  simp only [derivSymbol, greenSymbol, reflectedSymbol, frequencySquare_neg, Pi.neg_apply, Int.cast_neg]
  ring

@[expose] def kernelTest (m : (Axis → ℤ) → ℂ) (x : Torus) (i : Axis) : Slice :=
  fun y => kernel m (x-y) • EuclideanSpace.single i 1

theorem kernelTest_eq (m : (Axis → ℤ) → ℂ) (x : Torus) (i : Axis) :
    kernelTest m x i = vectorDensity (reflectedSymbol m) (Measure.dirac x)
      (fun _ => EuclideanSpace.single i 1) := by
  funext y
  rw [kernelTest, vectorDensity_dirac, kernel_reflect, neg_sub]

theorem FiniteSymbol.smooth_kernelTest (hm : FiniteSymbol m) (x : Torus) (i : Axis) :
    SmoothSlice (kernelTest m x i) := by
  rw [kernelTest_eq]
  exact hm.reflect.smooth_vectorDensity (integrable_const _)

theorem FiniteSymbol.partial_kernelTest (hm : FiniteSymbol m) (x : Torus) (i j : Axis) :
    partialSlice j (kernelTest m x i) = -kernelTest (derivSymbol j m) x i := by
  have hi : Integrable (fun _ => EuclideanSpace.single i (1 : ℝ)) (Measure.dirac x) :=
    integrable_const _
  have h := hm.reflect.partials_vectorDensity hi [j]
  rw [partialsSlice_cons, partialsSlice_nil, derivsSymbol, derivsSymbol, deriv_reflect] at h
  rw [kernelTest_eq, h]
  funext y
  rw [vectorDensity_dirac, kernel_neg_symbol, kernel_reflect, neg_sub, neg_smul]
  rfl

theorem FiniteSymbol.leray_kernelTest (hm : FiniteSymbol m) (hz : m 0 = 0)
    (x y : Torus) (i j : Axis) :
    leray (kernelTest m x i) y j =
      kernel m (x-y) * EuclideanSpace.single i (1:ℝ) j +
      kernel (derivSymbol i (derivSymbol j (greenSymbol m))) (x-y) := by
  have hz' : reflectedSymbol m 0 = 0 := by rw [reflectedSymbol, neg_zero, hz]
  have hi : Integrable (fun _ => EuclideanSpace.single i (1:ℝ)) (Measure.dirac x) :=
    integrable_const _
  rw [kernelTest_eq, hm.reflect.leray_density_apply hz' hi]
  simp only [scalarDensity, integral_dirac, kernel_reflect, neg_sub, hessian_reflect]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro l _ hl
    simp [hl]

theorem FiniteSymbol.partial_leray_kernelTest (hm : FiniteSymbol m)
    (x : Torus) (i j : Axis) :
    partialSlice j (leray (kernelTest m x i)) = -leray (kernelTest (derivSymbol j m) x i) := by
  rw [← leray_partialSlice (hm.smooth_kernelTest _ _), hm.partial_kernelTest,
    ← neg_one_smul ℝ (kernelTest _ _ _), leray_smul ((hm.deriv j).smooth_kernelTest _ _),
    neg_one_smul]

end CriticalNS.Fourier

end Shard_KernelTest
