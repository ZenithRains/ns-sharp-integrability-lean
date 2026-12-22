module

public import CriticalNS.Vortex.TensorMultiplier
public import CriticalNS.Transport.DampedDyadic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
第 5 节的初始位置频带。只用 d₀ 与其逐次减半的波长。
首项包括常数模，故有限和恰好是一份保留均值的低通。
对任意光滑输入分别保留质量和梯度总量，再代入共同上界。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Damped
open scoped Real

variable {D d₀ ρ : ℝ} {F : TensorField} {N : ℕ}

theorem wavelength_strictAnti (hD : 0 < D) : StrictAnti (wavelength D) := by
  refine strictAnti_nat_of_succ_lt fun n => ?_
  rw [wavelength_succ]
  exact half_lt_self (wavelength_pos hD n)

theorem wavelength_add (D : ℝ) (k j : ℕ) :
    wavelength (wavelength D k) j = wavelength D (k+j) := by
  rw [wavelength, wavelength, wavelength, pow_add]
  field_simp

theorem position_depth (hD : 1 ≤ D) (hN : wavelength D N ≤ 1) :
    ∃ k ≤ N, 1 ≤ wavelength D k ∧ wavelength D k < 2 ∧
      wavelength (wavelength D k) (N-k) = wavelength D N ∧
      ∀ j, (1 ≤ wavelength D j ∧ wavelength D j < 2) ↔ j = k := by
  obtain ⟨k, hl, hu⟩ := exists_nat_pow_near hD (one_lt_two : (1:ℝ) < 2)
  have hm := wavelength_strictAnti (zero_lt_one.trans_le hD)
  have h₀ : 1 ≤ wavelength D k := (one_le_div (by positivity)).mpr hl
  have h₁ : wavelength D k < 2 := by
    rw [wavelength, div_lt_iff₀ (by positivity)]
    simpa only [pow_succ'] using hu
  have hk := hm.le_iff_ge.mp (hN.trans h₀)
  refine ⟨k, hk, h₀, h₁, by rw [wavelength_add, Nat.add_sub_of_le hk], ?_⟩
  intro j
  refine ⟨fun ⟨hj, hj'⟩ => ?_, fun he => he.symm ▸ And.intro h₀ h₁⟩
  rcases lt_trichotomy j k with hjk | he | hkj
  · have h := hm.antitone (show j+1 ≤ k from hjk)
    rw [wavelength_succ] at h
    linarith
  · exact he
  · have h := hm.antitone (show k+1 ≤ j from hkj)
    rw [wavelength_succ] at h
    linarith

theorem position_indices (hD : 0 < D) {k N : ℕ} (hk : k ≤ N) (i : ℕ) :
    wavelength D N ≤ wavelength D i ∧ wavelength D i ≤ wavelength D k ↔
      ∃ j : Fin (N-k+1), i = k+j.val := by
  rw [(wavelength_strictAnti hD).le_iff_ge, (wavelength_strictAnti hD).le_iff_ge]
  constructor
  · intro hi
    exact ⟨⟨i-k, by omega⟩, (Nat.add_sub_of_le hi.2).symm⟩
  · rintro ⟨j, rfl⟩
    omega

def positionSymbol (D d₀ : ℝ) (j : ℕ) : (Axis → ℤ) → ℂ :=
  if j = 0 then lowSymbol (d₀/D) else bandSymbol (wavelength d₀ j / D)

def positionBand (D d₀ : ℝ) (j : ℕ) (F : TensorField) : TensorField :=
  tensorMultiplier (positionSymbol D d₀ j) F

theorem positionSymbol_zero (D d₀ : ℝ) :
    positionSymbol D d₀ 0 = lowSymbol (d₀/D) := ite_eq_left rfl

theorem positionSymbol_succ (D d₀ : ℝ) (j : ℕ) :
    positionSymbol D d₀ (j+1) = bandSymbol (wavelength d₀ (j+1) / D) := ite_eq_right (Nat.succ_ne_zero _)

theorem positionSymbol_mean (D d₀ : ℝ) (j : ℕ) :
    positionSymbol D d₀ j 0 = if j = 0 then 1 else 0 := by
  cases j <;> simp [positionSymbol_zero, positionSymbol_succ, lowSymbol_zero, bandSymbol_zero]

theorem finite_positionSymbol (hD : 0 < D) (h₀ : 0 < d₀) (j : ℕ) :
    FiniteSymbol (positionSymbol D d₀ j) := by
  cases j with
  | zero => rw [positionSymbol_zero]; exact finite_lowSymbol (div_pos h₀ hD)
  | succ j => rw [positionSymbol_succ]; exact finite_bandSymbol (div_pos (wavelength_pos h₀ _) hD)

theorem positionSymbol_sum (D d₀ : ℝ) (n : ℕ) (k : Axis → ℤ) :
    (∑ j : Fin (n+1), positionSymbol D d₀ j.val k) = lowSymbol (wavelength d₀ n / D) k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => positionSymbol D d₀ j k)]
  induction n with
  | zero => simp [positionSymbol_zero, wavelength]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, positionSymbol_succ, bandSymbol]
    have he : 2 * (wavelength d₀ (n+1) / D) = wavelength d₀ n / D := by
      rw [wavelength_succ]
      ring
    rw [he, add_sub_cancel]

theorem positionBand_sum (hD : 0 < D) (h₀ : 0 < d₀) (n : ℕ) (F : TensorField) :
    (∑ j : Fin (n+1), positionBand D d₀ j.val F) =
      tensorMultiplier (lowSymbol (wavelength d₀ n / D)) F := by
  have he := funext (positionSymbol_sum D d₀ n)
  funext i l x
  rw [← he, tensorMultiplier, scalarMultiplier_sum _
    (a := fun j : Fin (n+1) => positionSymbol D d₀ j.val)
    (fun j _ => finite_positionSymbol hD h₀ j.val)]
  simp only [Finset.sum_apply, positionBand, tensorMultiplier]

theorem positionSymbol_support (D d₀ : ℝ) (j : ℕ) {k : Axis → ℤ}
    (hk : positionSymbol D d₀ j k ≠ 0) : ‖scaledFrequency (wavelength d₀ j / D) k‖ < 2 := by
  cases j with
  | zero =>
    rw [positionSymbol_zero] at hk
    simp only [wavelength, pow_zero, div_one]
    exact lt_of_not_ge fun h => hk ((lowSymbol_eq_zero_iff _ _).mpr h)
  | succ j =>
    rw [positionSymbol_succ] at hk
    exact ((bandSymbol_ne_zero_iff _ _).mp hk).2

theorem positionBand_mem (hD : 0 < D) (h₀ : 0 < d₀) (j : ℕ) (F : TensorField) (i l : Axis) :
    positionBand D d₀ j F i l ∈ Scheme.band (Scheme.freqBall (wavelength d₀ j / D) 2) :=
  (finite_positionSymbol hD h₀ j).tensor_mem (div_pos (wavelength_pos h₀ j) hD)
    (fun _ hk => (positionSymbol_support D d₀ j hk).le) F i l

theorem positionBand_symmetric (D d₀ : ℝ) (j : ℕ) (h : ∀ x i l, F i l x = F l i x)
    (x : Torus) (i l : Axis) :
    positionBand D d₀ j F i l x = positionBand D d₀ j F l i x :=
  tensorMultiplier_symmetric _ h x i l

theorem positionBand_smooth (hD : 0 < D) (h₀ : 0 < d₀) (j : ℕ) (F : TensorField) :
    SmoothTensor (positionBand D d₀ j F) := (finite_positionSymbol hD h₀ j).smooth_tensor _

theorem positionBand_top_mass (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F) :
    tensorMass (boxVolume D⁻¹) (positionBand D d₀ 0 F) ≤
      lowMass * tensorMass (boxVolume D⁻¹) F := by
  rw [positionBand, positionSymbol_zero]
  exact lowTensor_mass h₀ hD ((continuous_tensorValue hF).integrable_of_hasCompactSupport
    (.of_compactSpace _))

theorem positionBand_fine_mass (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F) (j : ℕ) :
    tensorMass (boxVolume D⁻¹) (positionBand D d₀ (j+1) F) ≤
      min (bandMassKernel * tensorMass (boxVolume D⁻¹) F)
        (bandMoment * wavelength d₀ (j+1) * tensorGradientMass D F) := by
  rw [positionBand, positionSymbol_succ]
  have hd := wavelength_pos h₀ (j+1)
  exact le_min (bandTensor_mass hd hD ((continuous_tensorValue hF).integrable_of_hasCompactSupport
    (.of_compactSpace _))) (bandTensor_mass_derivative hd hD hF)

theorem positionBand_mass (hD : 0 < D) (h₀ : 1 ≤ d₀) (h₂ : d₀ < 2) (hF : SmoothTensor F)
    (hM : tensorMass (boxVolume D⁻¹) F ≤ ρ) (hG : tensorGradientMass D F ≤ ρ) (j : ℕ) :
    tensorMass (boxVolume D⁻¹) (positionBand D d₀ j F) ≤
      max lowMass bandMoment * ρ * min (wavelength d₀ j) 1 := by
  have hp := zero_lt_one.trans_le h₀
  cases j with
  | zero =>
    simp only [wavelength, pow_zero, div_one, min_eq_right h₀, mul_one]
    exact (positionBand_top_mass hD hp hF).trans (mul_le_mul
      (le_max_left _ _) hM (tensorMass_nonneg _ _) (lowMass_pos.le.trans (le_max_left _ _)))
  | succ j =>
    have hw : wavelength d₀ (j+1) ≤ 1 := by
      rw [wavelength_succ]
      linarith [wavelength_le hp.le j]
    rw [min_eq_left hw, mul_right_comm]
    exact ((positionBand_fine_mass hD hp hF j).trans (min_le_right _ _)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (wavelength_pos hp _).le)
        hG (tensorGradientMass_nonneg _ _) (mul_nonneg (lowMass_pos.le.trans (le_max_left _ _))
          (wavelength_pos hp _).le))

theorem positionBand_error (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F) (n : ℕ) :
    let H := ∑ j : Fin (n+1), positionBand D d₀ j.val F
    tensorMass (boxVolume D⁻¹) (H - F) ≤ lowMoment * wavelength d₀ n * tensorGradientMass D F ∧
    tensorGradientMass D (H - F) ≤ (1 + lowMass) * tensorGradientMass D F := by
  rw [positionBand_sum hD h₀]
  exact ⟨lowTensor_mass_error (wavelength_pos h₀ n) hD hF,
    lowTensor_gradient_error (wavelength_pos h₀ n) hD hF⟩

/-- 细带的质量求和只损失首末波长之差，不损失频带数。 -/
theorem positionBand_mass_sum (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F) (n : ℕ) :
    (∑ j : Fin (n+1), tensorMass (boxVolume D⁻¹) (positionBand D d₀ j.val F)) ≤
      lowMass * tensorMass (boxVolume D⁻¹) F +
      bandMoment * (d₀ - wavelength d₀ n) * tensorGradientMass D F := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_castSucc]
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.val_last, wavelength, pow_zero, div_one, sub_self,
      mul_zero, zero_mul, add_zero] using positionBand_top_mass hD h₀ hF
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    refine (add_le_add ih ((positionBand_fine_mass hD h₀ hF n).trans (min_le_right _ _))).trans_eq ?_
    rw [wavelength_succ]
    ring

theorem positionBand_inverse_mass_sum (hD : 0 < D) (h₀ : 0 < d₀) (hF : SmoothTensor F) (n : ℕ) :
    (∑ j : Fin (n+1), (wavelength d₀ j.val)⁻¹ *
      tensorMass (boxVolume D⁻¹) (positionBand D d₀ j.val F)) ≤
      d₀⁻¹ * (lowMass * tensorMass (boxVolume D⁻¹) F) +
      n * (bandMoment * tensorGradientMass D F) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_castSucc]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.val_last, wavelength, pow_zero, div_one, Nat.cast_zero,
      zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (positionBand_top_mass hD h₀ hF) (inv_pos.mpr h₀).le
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    refine add_le_add ih ?_
    rw [inv_mul_le_iff₀ (wavelength_pos h₀ _), ← mul_assoc, mul_comm (wavelength d₀ (n+1))]
    exact (positionBand_fine_mass hD h₀ hF n).trans (min_le_right _ _)

end CriticalNS.Fourier
