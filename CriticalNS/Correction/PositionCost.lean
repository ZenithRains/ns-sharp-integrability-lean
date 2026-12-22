module

public import CriticalNS.Correction.ConvolutionTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 位置截断的质量与除以 min(d,1) 后的质量。只要求紧支撑输入的积分有限。
按 (d/d₀)¹⁰ 求和，代价不含频带数，也不含最小波长的倒数。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


variable {D d d₀ ρ : ℝ} {s : Set Torus} {F : TensorField}

def positionCost (d₀ ρ : ℝ) :=
  upperMass * tailCost * positionMoment 0 [] * (d₀/ρ)^11 +
    (∫ z, positiveKernel z) * positionMoment 12 [] * (d₀/ρ)^12

theorem positionCost_nonneg (h₀ : 0 ≤ d₀) (hr : 0 < ρ) : 0 ≤ positionCost d₀ ρ := by
  have ha := upperMass_nonneg
  have hb := tailCost_nonneg
  have hc := positionMoment_nonneg 0 []
  have he := positionMoment_nonneg 12 []
  have hk : 0 ≤ ∫ z, positiveKernel z := integral_nonneg fun z => (kernel_pos z).le
  unfold positionCost
  positivity

theorem positionBand_L1 (hD : 0 < D) (h₀ : 0 < d₀)
    (hF : Integrable (tensorValue F) dx) (j : ℕ) :
    tensorMass (boxVolume D⁻¹) (positionBand D d₀ j F) ≤
      positionMoment 0 [] * tensorMass (boxVolume D⁻¹) F := by
  simpa only [Measure.restrict_univ,pow_zero,div_one] using
    positionBand_tail hD h₀ (le_refl 0) hF MeasurableSet.univ
      (fun x _ y _ => mul_nonneg hD.le (flatDist_nonneg x y)) j 0

theorem positionCost_band (hD : 0 < D) (h₀ : 0 < d₀) (hr : 0 < ρ)
    (hF : Integrable (tensorValue F) dx) (hs : MeasurableSet s)
    (hsep : ∀ x ∈ s, ∀ y, tensorValue F y ≠ 0 → 2*ρ ≤ D * flatDist x y) (j : ℕ) :
    (∫ x in s, positiveAverage (wavelength d₀ j/D) (positionBand D d₀ j F) x ∂boxVolume D⁻¹) ≤
      positionCost d₀ ρ * tensorMass (boxVolume D⁻¹) F * (wavelength d₀ j/d₀)^11 := by
  let d := wavelength d₀ j
  have hd : 0 < d := wavelength_pos h₀ j
  have hp := positionMoment_nonneg 12 []
  have hk : 0 ≤ ∫ z, positiveKernel z := integral_nonneg fun z => (kernel_pos z).le
  have ha := upperMass_nonneg
  have hb := tailCost_nonneg
  have hw : positionMoment 12 [] / (1+ρ/d)^12 ≤
      positionMoment 12 [] / (ρ/d)^12 := div_le_div_of_nonneg_left hp (by positivity)
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _)
  have hq : positionMoment 12 [] / (ρ/d)^12 ≤
      positionMoment 12 [] * (d₀/ρ)^12 * (d/d₀)^11 := by
    calc
      _ = positionMoment 12 [] * (d/ρ)^11 * (d/ρ) := by field_simp
      _ ≤ positionMoment 12 [] * (d/ρ)^11 * (d₀/ρ) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (wavelength_le h₀.le j) hr.le)
          (by positivity)
      _ = _ := by field_simp
  refine (positionAverage_tail hD h₀ hr hF hs hsep j 12).trans ?_
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (positionBand_L1 hD h₀ hF j)
      (by change 0 ≤ upperMass * tailCost / (ρ/d)^11; positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw.trans hq)
      (tensorMass_nonneg _ _)) hk)).trans_eq ?_
  unfold positionCost
  rw [add_mul, add_mul]
  congr 1
  · change upperMass * tailCost / (ρ/d)^11 * _ = _
    dsimp only [d] at *
    field_simp
  · ring

theorem ratio_inv (hd : 0 < d) (hle : d ≤ d₀) (h₀ : 1 ≤ d₀) :
    (d/d₀)^11 ≤ (d/d₀)^10 * min d 1 := by
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left (le_min
    (div_le_self hd.le h₀) ((div_le_one (hd.trans_le hle)).mpr hle))
    (by have := hd.trans_le hle; positivity)

theorem sum_ratio (h₀ : 0 < d₀) (n : ℕ) :
    (∑ j : Fin (n+1), (wavelength d₀ j.val / d₀)^10) ≤ 1024/1023 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (wavelength d₀ i/d₀)^10)]
  have h := sum_geometric_falling (by norm_num : (1:ℝ) < 1024)
    (fun i => pow_nonneg (div_nonneg (wavelength_pos h₀ i).le h₀.le) 10)
    (fun i => by rw [wavelength_succ]; ring) zero_le_one (J := Finset.range (n+1))
    (fun i _ => pow_le_one₀ (div_nonneg (wavelength_pos h₀ i).le h₀.le)
      ((div_le_one h₀).mpr (wavelength_le h₀.le i)))
  norm_num at h ⊢
  exact h


end CriticalNS.Scheme
