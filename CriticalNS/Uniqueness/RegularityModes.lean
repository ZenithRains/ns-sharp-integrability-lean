module

public import CriticalNS.Uniqueness.RegularityBand
public import CriticalNS.Foundation.SobolevApprox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 弱梯度的投影能量与高频代价。只要求各列属于同一个 Lᵖ 球。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Regularity

open CriticalNS.Fourier MeasureTheory Filter
open scoped Real RealInnerProductSpace ENNReal

variable {u v : Slice} {p q s M : ℝ} {n : ℕ} {k : Axis → ℤ}

def gradientControl (p M : ℝ) (u : Slice) : Prop :=
  ∀ j : Axis, ∃ v : Slice, WeakPartial j u v ∧ MemLp v (ENNReal.ofReal p) dx ∧
    (eLpNorm v (ENNReal.ofReal p) dx).toReal ≤ M

theorem project_weak (n : ℕ) (hu : Integrable u dx) (hv : Integrable v dx)
    {j : Axis} (h : WeakPartial j u v) :
    partialSlice j (project n u) = project n v :=
  (cube_finite n).vector_weakPartial hu hv h

theorem derivative_mass (n : ℕ) (hu : Integrable u dx) (hv : Integrable v dx)
    {j : Axis} (h : WeakPartial j u v) :
    (∑ k ∈ frequencyCube n, (2*π*(k j:ℝ))^2 * modeEnergy u k) = squareMass n v := by
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [modeEnergy, Finset.mul_sum,sliceCoeff,mFourierCoeff_weakPartial hu hv h,
    norm_mul,Complex.norm_ofNat,Complex.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I,mul_one,Complex.norm_intCast,mul_pow,sq_abs]

theorem derivative_Lq (n : ℕ) (hu : Integrable u dx)
    (hpq : Real.HolderConjugate p q) (hp' : p ≤ 2) (h : gradientControl p M u) (j : Axis) :
    (eLpNorm (partialSlice j (project n u)) (ENNReal.ofReal q) dx).toReal ≤
      (2*(n:ℝ)+1)^(2*loss p) * M := by
  obtain ⟨v,hv,hm,hM⟩ := h j
  rw [project_weak n hu (hm.integrable (by simpa using ENNReal.ofReal_le_ofReal hpq.lt.le)) hv]
  exact (project_Lp_Lq n hpq hp' hm).trans (mul_le_mul_of_nonneg_left hM (by positivity))

theorem gradient_mass (n : ℕ) (hu : Integrable u dx) (hp : 1 < p) (hp' : p ≤ 2)
    (h : gradientControl p M u) :
    (∑ k ∈ frequencyCube n, frequencySquare k * modeEnergy u k) ≤
      3 * ((2*(n:ℝ)+1)^loss p * M)^2 := by
  simp only [frequencySquare,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => ((2*(n:ℝ)+1)^loss p * M)^2) ?_).trans_eq ?_
  · intro j _
    obtain ⟨v,hv,hm,hM⟩ := h j
    rw [derivative_mass n hu (hm.integrable (by simpa using ENNReal.ofReal_le_ofReal hp.le)) hv]
    have ht := (project_Lp_L2 n hp hp' hm).trans (mul_le_mul_of_nonneg_left hM (by positivity))
    exact (Real.sq_sqrt (squareMass_nonneg n v)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2)
  · simp [Axis]

def mode (s : ℝ) (u : Slice) (k : Axis → ℤ) :=
  (1 + frequencySquare k)^s * modeEnergy u k

theorem mode_nonneg (s : ℝ) (u : Slice) (k : Axis → ℤ) : 0 ≤ mode s u k :=
  mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (frequencySquare_nonneg k)) _)
    (modeEnergy_nonneg _ _)

theorem mode_zero (u : Slice) : mode 0 u = modeEnergy u := by
  funext k
  simp [mode]

theorem frequency_le (hk : k ∈ frequencyCube n) :
    frequencySquare k ≤ (2*π)^2 * (3*(n:ℝ)^2) := by
  rw [frequencySquare_eq]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (Finset.sum_le_sum (g := fun _ => (n:ℝ)^2) ?_).trans_eq ?_
  · intro j _
    have hj := (norm_le_pi_norm k j).trans (mem_frequencyCube.mp hk)
    rw [Int.norm_eq_abs] at hj
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hj 2)
  · simp [Axis]

theorem frequency_high (hk : k ∉ frequencyCube n) : (n:ℝ)^2 ≤ frequencySquare k := by
  have hl := (not_le.mp (mt mem_frequencyCube.mpr hk)).le
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (hl.trans (le_mul_of_one_le_left
    (norm_nonneg _) (by linarith [Real.two_le_pi] : 1 ≤ 2*π))) 2).trans
    (frequencySquare_lower k)


def highFactor (s : ℝ) := (1+((2*π)^2)⁻¹)^s * ((2*π)^2)^(s-1)

theorem highFactor_pos (s : ℝ) : 0 < highFactor s := by unfold highFactor; positivity

theorem mode_low (hs : 0 ≤ s) (hk : k ∈ frequencyCube n) (u : Slice) :
    mode s u k ≤ (1+(2*π)^2 * (3*(n:ℝ)^2))^s * modeEnergy u k :=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (add_nonneg zero_le_one (frequencySquare_nonneg _))
    (add_le_add le_rfl (frequency_le hk)) hs) (modeEnergy_nonneg _ _)

theorem mode_high (hs : 0 ≤ s) (hs' : s ≤ 1) (hn : 1 ≤ n)
    (hk : k ∉ frequencyCube n) (u : Slice) :
    mode s u k ≤ highFactor s * (n:ℝ)^(2*(s-1)) * (frequencySquare k * modeEnergy u k) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₀ : 0 < (2*π)^2 := by positivity
  have h₁ : (2*π)^2 * (n:ℝ)^2 ≤ frequencySquare k := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (not_le.mp (mt mem_frequencyCube.mpr hk)).le (by positivity)) 2).trans
        (frequencySquare_lower k)
  have h₂ := (le_mul_of_one_le_right h₀.le (one_le_pow₀ hn')).trans h₁
  have h₃ := h₀.trans_le h₂
  have hinv := one_div_le_one_div_of_le h₀ h₂
  simp only [one_div] at hinv
  have h₄ := Real.rpow_le_rpow (by positivity : 0 ≤ 1+(frequencySquare k)⁻¹)
    (add_le_add le_rfl hinv) hs
  have h₅ := Real.rpow_le_rpow_of_nonpos (by positivity) h₁ (sub_nonpos.mpr hs')
  have h₆ := mul_le_mul h₄ h₅ (by positivity) (by positivity)
  have hpow : (n:ℝ)^(2*(s-1)) = ((n:ℝ)^2)^(s-1) := by
    simpa using Real.rpow_natCast_mul (Nat.cast_nonneg n) 2 (s-1)
  rw [mode,← mul_assoc,highFactor,mul_assoc _ (((2*π)^2)^(s-1)),
    hpow,
    ←Real.mul_rpow h₀.le (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_right h₆ h₃.le))
    (modeEnergy_nonneg _ _)
  apply le_of_eq
  rw [mul_assoc,Real.rpow_sub_one h₃.ne',div_mul_cancel₀ _ h₃.ne',
    ← Real.mul_rpow (by positivity) h₃.le,add_mul,one_mul,inv_mul_cancel₀ h₃.ne',add_comm]

end CriticalNS.Regularity
