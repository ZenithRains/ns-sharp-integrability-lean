module

public import CriticalNS.Foundation.DyadicBands
public import CriticalNS.Foundation.ListPartials
public import CriticalNS.Foundation.KernelTransfer
public import CriticalNS.Foundation.Chart
public import CriticalNS.Foundation.KernelHeat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
环面低通核的带权矩和任意阶空间导数。权重按 r = d / D 归一化。
欧氏矩只依赖固定符号、导数列表与权重次数。每个单位环面导数恰提出 r⁻¹。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Rotations Chart Set
open scoped Real FourierTransform RealInnerProductSpace SchwartzMap ContDiff

def derivsSymbol : List Axis → ((Axis → ℤ) → ℂ) → (Axis → ℤ) → ℂ
  | [], m => m
  | j :: js, m => derivSymbol j (derivsSymbol js m)

def derivsProfile : List Axis → (Vec → ℂ) → Vec → ℂ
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

theorem compactSupport_derivsProfile (hχ : HasCompactSupport χ) (js : List Axis) :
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

def kernelMoment (χ : Vec → ℂ) (p : ℕ) : ℝ :=
  ∫ x, ‖𝓕⁻ χ x‖ * (1 + 2 * π * ‖x‖)^p

theorem integrable_kernelMoment (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (p : ℕ) :
    Integrable (fun x => ‖𝓕⁻ χ x‖ * (1 + 2 * π * ‖x‖)^p) := by
  have h := integrable_weighted_schwartz (𝓕⁻ (hc.toSchwartzMap hχ)) (2 * π) p
  rw [SchwartzMap.fourierInv_coe] at h
  exact h

theorem kernelMoment_nonneg (χ : Vec → ℂ) (p : ℕ) : 0 ≤ kernelMoment χ p :=
  integral_nonneg fun _ => by positivity

theorem flatDist_scaled_le {r : ℝ} (hr : 0 < r) (x : Vec) :
    flatDist (wrap ((2 * π * r) • x)) 0 / r ≤ 2 * π * ‖x‖ := by
  have h := flatDist_wrap_le ((2 * π * r) • x) 0
  rw [wrap_zero, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*π*r)] at h
  rw [div_le_iff₀ hr]
  exact h.trans_eq (by ring)

theorem FiniteSymbol.weighted_scaled (hm : FiniteSymbol m)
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

def lowProfile (ξ : Vec) : ℂ := cutoff ξ

theorem smooth_lowProfile : ContDiff ℝ ∞ lowProfile :=
  Complex.ofRealCLM.contDiff.comp smooth_cutoff

theorem compactSupport_lowProfile : HasCompactSupport lowProfile :=
  compactSupport_cutoff.comp_left Complex.ofReal_zero

theorem weighted_partialXs_low {r : ℝ} (hr : 0 < r) (p : ℕ) (js : List Axis) :
    (∫ x, |partials js (kernel (lowSymbol r)) x| * (1 + flatDist x 0/r)^p ∂dx)
      ≤ kernelMoment (derivsProfile js lowProfile) p / r ^ js.length := by
  simpa only [abs_one, one_mul] using (finite_lowSymbol hr).weighted_partialXs
    smooth_lowProfile compactSupport_lowProfile hr (A := 1) (fun _ => (one_smul _ _).symm) p js

theorem weighted_low {r : ℝ} (hr : 0 < r) (p : ℕ) :
    (∫ x, |kernel (lowSymbol r) x| * (1 + flatDist x 0/r)^p ∂dx) ≤ kernelMoment lowProfile p := by
  simpa only [partials_nil, partials_cons, derivsProfile, List.length_nil, pow_zero, div_one] using
    weighted_partialXs_low hr p []

theorem weighted_partialX_low {r : ℝ} (hr : 0 < r) (p : ℕ) (j : Axis) :
    (∫ x, |partialX j (kernel (lowSymbol r)) x| * (1 + flatDist x 0/r)^p ∂dx)
      ≤ kernelMoment (derivsProfile [j] lowProfile) p / r := by
  simpa only [partials_nil, partials_cons, List.length_cons, List.length_nil, zero_add, pow_one] using
    weighted_partialXs_low hr p [j]

theorem exists_weighted_partialX_low (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ j,
      (∫ x, |partialX j (kernel (lowSymbol r)) x| * (1 + flatDist x 0/r)^p ∂dx) ≤ C / r := by
  let C := fun j => kernelMoment (derivsProfile [j] lowProfile) p
  have hc (j : Axis) : 0 ≤ C j := kernelMoment_nonneg _ _
  refine ⟨1 + ∑ i, C i, add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => hc _), fun r hr j => ?_⟩
  refine (weighted_partialX_low hr p j).trans (div_le_div_of_nonneg_right ?_ hr.le)
  exact (Finset.single_le_sum (f := C) (fun _ _ => hc _) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_left zero_le_one)

/-- 纯幂权时保留欧氏核的同阶矩。特别地 p = 1 不需要零阶项。 -/
theorem FiniteSymbol.flatDist_moment (hm : FiniteSymbol m)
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

def bandProfile (ξ : Vec) : ℂ := annular ξ

theorem smooth_bandProfile : ContDiff ℝ ∞ bandProfile :=
  Complex.ofRealCLM.contDiff.comp smooth_annular

theorem compactSupport_bandProfile : HasCompactSupport bandProfile :=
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
