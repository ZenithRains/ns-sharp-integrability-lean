module

public import Hexagon.ThreeExponent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 从两个端点矩直接得到目标矩和开根后的上界。有限指数可以相等。 -/
@[expose] public section
noncomputable section
namespace Hexagon

open MeasureTheory Filter
open scoped ENNReal

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
    {p q r : ℝ}

theorem norm_moment_interp {f : X → F} (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp f (ENNReal.ofReal r) μ) :
    let a := (r-q)/(r-p)
    (∫ x, ‖f x‖ ^ q ∂μ) ≤ (∫ x, ‖f x‖ ^ p ∂μ) ^ a * (∫ x, ‖f x‖ ^ r ∂μ) ^ (1-a) := by
  intro a
  let b := p*(r-q)/(q*(r-p))
  have hq := hp.trans_le hpq
  have hr := hq.trans_le hqr
  have hi := lp_interpolate_finite hp hpq hqr hf hg le_rfl le_rfl
  have ha : b*q = p*a ∧ (1-b)*q = r*(1-a) := by
    rcases (hpq.trans hqr).eq_or_lt with h | h
    · have h' := hpq.antisymm (hqr.trans h.ge)
      subst p r
      simp [a,b]
    have hrp := sub_pos.mpr h
    unfold a b
    constructor <;> field_simp
    ring
  rw [← lp_rpow_eq_integral hq (memLp_interpolate hp hpq hqr hf hg),
    ← lp_rpow_eq_integral hp hf, ← lp_rpow_eq_integral hr hg]
  apply (Real.rpow_le_rpow ENNReal.toReal_nonneg hi hq.le).trans_eq
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul ENNReal.toReal_nonneg,
    ha.1,ha.2,Real.rpow_mul ENNReal.toReal_nonneg,Real.rpow_mul ENNReal.toReal_nonneg]

theorem memLp_of_nonneg_moment {f : X → ℝ} (hp : 0 < p) (hn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hi : Integrable (fun x => f x ^ p) μ) : MemLp f (ENNReal.ofReal p) μ := by
  have hf : AEStronglyMeasurable f μ := by
    refine (hi.aestronglyMeasurable.aemeasurable.pow_const p⁻¹).aestronglyMeasurable.congr ?_
    filter_upwards [hn] with x hx
    exact Real.rpow_rpow_inv hx hp.ne'
  rw [← integrable_norm_rpow_iff hf (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  apply hi.congr
  filter_upwards [hn] with x hx
  simp [Real.norm_eq_abs,abs_of_nonneg hx]

theorem moment_interp {f : X → ℝ} (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hn : ∀ᵐ x ∂μ, 0 ≤ f x) (hf : Integrable (fun x => f x ^ p) μ)
    (hg : Integrable (fun x => f x ^ r) μ) :
    let a := (r-q)/(r-p)
    (∫ x, f x ^ q ∂μ) ≤ (∫ x, f x ^ p ∂μ) ^ a * (∫ x, f x ^ r ∂μ) ^ (1-a) := by
  have hi := norm_moment_interp hp hpq hqr (memLp_of_nonneg_moment hp hn hf)
    (memLp_of_nonneg_moment ((hp.trans_le hpq).trans_le hqr) hn hg)
  have he (s : ℝ) : (∫ x, ‖f x‖ ^ s ∂μ) = ∫ x, f x ^ s ∂μ := by
    apply integral_congr_ae
    filter_upwards [hn] with x hx
    simp [Real.norm_eq_abs,abs_of_nonneg hx]
  simpa only [he] using hi

theorem moment_root {f : X → ℝ} (hp : 0 < p) (hn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    (∫ x, f x ^ p ∂μ) ^ (1/p) = (eLpNorm f (ENNReal.ofReal p) μ).toReal := by
  have he : (∫ x, f x ^ p ∂μ) = ∫ x, ‖f x‖ ^ p ∂μ := by
    apply integral_congr_ae
    filter_upwards [hn] with x hx
    simp [Real.norm_eq_abs,abs_of_nonneg hx]
  rw [he,← lp_rpow_eq_integral hp hf,one_div,Real.rpow_rpow_inv ENNReal.toReal_nonneg hp.ne']

theorem moment_interp_root {f : X → ℝ} {A D : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hn : ∀ᵐ x ∂μ, 0 ≤ f x) (hf : Integrable (fun x => f x ^ p) μ)
    (hg : Integrable (fun x => f x ^ r) μ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (ha : (∫ x, f x ^ p ∂μ) ≤ A ^ p) (hd : (∫ x, f x ^ r ∂μ) ≤ D ^ r) :
    let β := p*(r-q)/(q*(r-p))
    (∫ x, f x ^ q ∂μ) ^ (1/q) ≤ A ^ β * D ^ (1-β) := by
  have hq := hp.trans_le hpq
  have hr := hq.trans_le hqr
  have h₁ := memLp_of_nonneg_moment hp hn hf
  have h₂ := memLp_of_nonneg_moment hr hn hg
  rw [moment_root hq hn (memLp_interpolate hp hpq hqr h₁ h₂)]
  apply lp_interpolate_finite hp hpq hqr h₁ h₂
  · rw [← moment_root hp hn h₁]
    have hi := integral_nonneg_of_ae (hn.mono fun _ hx => Real.rpow_nonneg hx p)
    exact (Real.rpow_le_rpow hi ha (by positivity : 0 ≤ 1/p)).trans_eq
      (by rw [one_div, Real.rpow_rpow_inv hA hp.ne'])
  · rw [← moment_root hr hn h₂]
    have hi := integral_nonneg_of_ae (hn.mono fun _ hx => Real.rpow_nonneg hx r)
    exact (Real.rpow_le_rpow hi hd (by positivity : 0 ≤ 1/r)).trans_eq
      (by rw [one_div, Real.rpow_rpow_inv hD hr.ne'])

theorem moment_interp_one_two {f : X → ℝ} {A D : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hn : ∀ᵐ x ∂μ, 0 ≤ f x) (hf : Integrable f μ) (hg : Integrable (fun x => f x ^ 2) μ)
    (hD : 0 ≤ D) (ha : (∫ x, f x ∂μ) ≤ A) (hd : (∫ x, f x ^ 2 ∂μ) ≤ D ^ 2) :
    (∫ x, f x ^ p ∂μ) ^ (1/p) ≤ A ^ (2/p - 1) * D ^ (1-(2/p-1)) := by
  have hp₀ := zero_lt_one.trans_le hp
  have hA := (integral_nonneg_of_ae hn).trans ha
  have h := moment_interp_root zero_lt_one hp hp' hn (by simpa using hf)
    (by simpa using hg) hA hD (by simpa using ha) (by simpa using hd)
  have he : (1:ℝ)*(2-p)/(p*(2-1)) = 2/p - 1 := by field_simp; ring
  simpa only [he] using h

end Hexagon
