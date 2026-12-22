module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Compact families of multipliers and annular heat decay

The target is motivated by TauCetiProject/TauCeti,
TauCeti/Analysis/PDE/HeatKernel/FrequencyLocalized.lean at
d91980bdc255e6e50506be147ad9bcb88eb9fcc0, theorem
`TauCeti.exists_integral_norm_fourierInv_mul_exp_le`.
Independent proof by smooth compactification of the time parameter.
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Kernel

open Set MeasureTheory FourierTransform Bornology
open scoped SchwartzMap ContDiff

section Family
variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem continuous_iteratedFDeriv_slice {f : P × E → F} (hf : ContDiff ℝ ∞ f)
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

theorem bounded_schwartz_family {g : P → 𝓢(E, F)} {s : Set P} {K : Set E}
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

theorem integral_norm_fourierInv_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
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


/-- The unnormalized Fourier convention makes inverse Fourier L¹ invariant under dilation. -/
theorem integral_norm_fourierInv_dilate (f : E → ℂ) {N : ℝ} (hN : 0 < N) :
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

theorem inverse_heat_kernel {χ : E → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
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
theorem integral_norm_fourierInv_heat {χ : E → ℂ} {c : ℝ} (hχ : ContDiff ℝ ∞ χ)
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

theorem integral_norm_fourierInv_annulus {χ : E → ℂ} {c r : ℝ}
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
theorem exists_integral_norm_fourierInv_mul_exp_le {χ : E → ℝ} {r : ℝ}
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
theorem integral_norm_fourierInv_physical {χ : E → ℂ}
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
