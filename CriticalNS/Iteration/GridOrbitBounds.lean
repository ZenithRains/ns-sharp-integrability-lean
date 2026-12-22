module

public import CriticalNS.Iteration.GridOrbits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 主脉冲的半径立方、质量和能量保持准确系数。统一上界保留尺度与振幅变化率的分工。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Scale Directions ChoiceSpace
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}

    {i : GridIndex J} {j : ↥J} {γ U : ℝ}

def gridRadiusFactor (Q : ℝ) := (amplitudeFactor / travel Q)^(1/3 : ℝ)
def gridRadiusLower (Q : ℝ) := min 1 (gridRadiusFactor Q)
def gridRadiusUpper (Q : ℝ) := max 1 (gridRadiusFactor Q)
def gridHeight (Q : ℝ) := max (travel Q) orbitHeight
def gridMass := max amplitudeFactor orbitHeight
def gridEnergy (Q : ℝ) := max (amplitudeFactor * travel Q) (orbitHeight ^ 2)
def gridDerivative (U : ℝ) := max (amplitudeFactor * primaryPeak) U

theorem gridRadiusFactor_pos (Q : ℝ) : 0 < gridRadiusFactor Q :=
  Real.rpow_pos_of_pos (div_pos amplitudeFactor_pos (travel_pos Q)) _

theorem gridRadiusLower_pos (Q : ℝ) : 0 < gridRadiusLower Q :=
  lt_min zero_lt_one (gridRadiusFactor_pos _)

theorem gridRadiusUpper_pos (Q : ℝ) : 0 < gridRadiusUpper Q :=
  lt_max_of_lt_left zero_lt_one

theorem gridHeight_pos (Q : ℝ) : 0 < gridHeight Q := lt_max_of_lt_left (travel_pos _)

theorem gridMass_pos : 0 < gridMass := lt_max_of_lt_left amplitudeFactor_pos

theorem gridEnergy_pos (Q : ℝ) : 0 < gridEnergy Q :=
  lt_max_of_lt_left (mul_pos amplitudeFactor_pos (travel_pos _))

theorem gridRadiusFactor_cube (Q : ℝ) :
    gridRadiusFactor Q ^ 3 = amplitudeFactor / travel Q := by
  rw [gridRadiusFactor,← Real.rpow_mul_natCast (div_pos amplitudeFactor_pos (travel_pos Q)).le]
  norm_num

theorem gridRadius_primary_cube (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hi : (j,false) ∈ selectedOrbits z) :
    (b * gridRadius Q d b z (j,false))^3 = amplitudeFactor / gridLength Q d z j := by
  change (b * primaryRadius _ _ _)^3 = _
  rw [mul_pow,primary_cube amplitudeFactor_pos (τ_pos hb) (gridLength_pos hd Q hi),← τ_sq hb]
  field_simp

theorem gridLength_le : gridLength Q d z j ≤ travel Q := by
  unfold gridLength
  cases kind (z j).1 with
  | inl _ => exact (travel_pos Q).le
  | inr k => exact mul_le_of_le_one_right (travel_pos Q).le (min_le_right (d k) 1)

theorem gridRadius_lower (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hi : i ∈ selectedOrbits z) :
    gridRadiusLower Q ≤ b * gridRadius Q d b z i := by
  rcases i with ⟨j,_|_⟩
  · refine (min_le_right _ _).trans ?_
    apply (pow_le_pow_iff_left₀ (gridRadiusFactor_pos Q).le
      (mul_pos hb (gridRadius_pos hb hd Q hi)).le (by decide : 3 ≠ 0)).mp
    rw [gridRadiusFactor_cube,gridRadius_primary_cube hb hd hi]
    apply div_le_div_of_nonneg_left amplitudeFactor_pos.le (gridLength_pos hd Q hi)
    exact gridLength_le
  · change gridRadiusLower Q ≤ b * b⁻¹
    rw [mul_inv_cancel₀ hb.ne']
    exact min_le_left _ _

theorem gridRadius_upper (hb : 1 ≤ b) (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hi : i ∈ selectedOrbits z) :
    gridRadius Q d b z i ≤ gridRadiusUpper Q * b^(-1+γ/3) := by
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  have hγ : b^(-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb (neg_nonpos.mpr hg)
  apply (mul_le_mul_iff_right₀ hb').mp
  rw [show b * (gridRadiusUpper Q * b^(-1+γ/3)) = gridRadiusUpper Q * b^(γ/3) by
    rw [mul_left_comm,mul_comm b,← Real.rpow_add_one hb'.ne']
    ring_nf]
  rcases i with ⟨j,_|_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hb' _).le)
    apply (pow_le_pow_iff_left₀ (mul_pos hb' (gridRadius_pos hb' hd' Q hi)).le
      (mul_pos (gridRadiusFactor_pos Q) (Real.rpow_pos_of_pos hb' _)).le (by decide : 3 ≠ 0)).mp
    have hlen : travel Q * b^(-γ) ≤ gridLength Q d z j := by
      have hn : kind (z j).1 ≠ Sum.inl () := (mem_selectedOrbits.mp hi).resolve_left (by simp)
      unfold gridLength
      cases h : kind (z j).1 with
      | inl a => exact (hn h).elim
      | inr k => exact mul_le_mul_of_nonneg_left (le_min (hd k) hγ) (travel_pos _).le
    rw [gridRadius_primary_cube hb' hd' hi,mul_pow,gridRadiusFactor_cube,
      ← Real.rpow_mul_natCast hb'.le,show γ/3*(↑(3:ℕ):ℝ) = γ by push_cast; ring]
    refine (div_le_div_of_nonneg_left amplitudeFactor_pos.le
      (mul_pos (travel_pos _) (Real.rpow_pos_of_pos hb' _)) hlen).trans_eq ?_
    rw [Real.rpow_neg hb'.le,div_mul_eq_div_div,div_inv_eq_mul]
  · change b * b⁻¹ ≤ _
    rw [mul_inv_cancel₀ hb'.ne']
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (Real.one_le_rpow hb (by positivity))

theorem gridAmplitude_height (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) :
    |gridAmplitude Q d b m e G z i t| ≤ gridHeight Q / τ b := by
  have ht := τ_pos hb
  rcases i with ⟨j,_|_⟩
  · rw [abs_of_nonneg (gridAmplitude_nonneg hb hd _ _ _ _ _ _ _)]
    have hl : 0 ≤ gridLength Q d z j := (choiceLength_mem Q hd _).1
    change gridLength Q d z j / τ b * primaryWindow _ ≤ _
    exact (mul_le_of_le_one_right (div_nonneg hl ht.le) (window_le_one _)).trans
      (div_le_div_of_nonneg_right (gridLength_le.trans (le_max_left _ _)) ht.le)
  · exact (cellAmp_size ht hm hd hG Q e j (kind (z j).1) t).2.trans
      (div_le_div_of_nonneg_right (le_max_right _ _) ht.le)

theorem gridAmplitude_primary_mass (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hi : (j,false) ∈ selectedOrbits z) :
    gridAmplitude Q d b m e G z (j,false) t * gridRadius Q d b z (j,false)^3 =
      amplitudeFactor * τ b * primaryWindow ((t-midpoint b j)/τ b) :=
  primary_mass amplitudeFactor_pos (τ_pos hb) (gridLength_pos hd Q hi) _

theorem gridAmplitude_primary_energy (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hi : (j,false) ∈ selectedOrbits z) :
    gridAmplitude Q d b m e G z (j,false) t ^ 2 * gridRadius Q d b z (j,false)^3 =
      amplitudeFactor * gridLength Q d z j * primaryWindow ((t-midpoint b j)/τ b)^2 := by
  rw [sq,mul_assoc,gridAmplitude_primary_mass hb hd hi]
  change (gridLength Q d z j / τ b * primaryWindow _) * _ = _
  have ht := τ_pos hb
  field_simp

theorem gridAmplitude_mass (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hi : i ∈ selectedOrbits z) :
    |gridAmplitude Q d b m e G z i t| * gridRadius Q d b z i^3 ≤ gridMass * τ b := by
  have ht := τ_pos hb
  rcases i with ⟨j,_|_⟩
  · rw [abs_of_nonneg (gridAmplitude_nonneg hb hd _ _ _ _ _ _ _),
      gridAmplitude_primary_mass hb hd hi]
    exact (mul_le_of_le_one_right (mul_pos amplitudeFactor_pos ht).le (window_le_one _)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
  · change |cellAmp _ _ _ _ _ _ _ _ _| * (b⁻¹)^3 ≤ _
    rw [τ_sq hb]
    refine (mul_le_mul_of_nonneg_right (cellAmp_size ht hm hd hG Q e _ _ _).2
      (sq_nonneg _)).trans ?_
    rw [show orbitHeight / τ b * τ b ^ 2 = orbitHeight * τ b by field_simp]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le

theorem gridAmplitude_energy (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hi : i ∈ selectedOrbits z) :
    gridAmplitude Q d b m e G z i t ^ 2 * gridRadius Q d b z i^3 ≤ gridEnergy Q := by
  have ht := τ_pos hb
  rcases i with ⟨j,_|_⟩
  · rw [gridAmplitude_primary_energy hb hd hi]
    have hl : 0 ≤ gridLength Q d z j := (choiceLength_mem Q hd _).1
    exact (mul_le_of_le_one_right (mul_nonneg amplitudeFactor_pos.le hl)
      (pow_le_one₀ (window_nonneg _) (window_le_one _))).trans
        ((mul_le_mul_of_nonneg_left gridLength_le amplitudeFactor_pos.le).trans (le_max_left _ _))
  · change cellAmp _ _ _ _ _ _ _ _ _ ^ 2 * (b⁻¹)^3 ≤ _
    rw [τ_sq hb,← sq_abs]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (cellAmp_size ht hm hd hG Q e _ _ _).2 2)
      (sq_nonneg _)).trans ?_
    rw [← mul_pow,div_mul_cancel₀ _ ht.ne']
    exact le_max_right _ _

theorem gridAmplitude_derivative_mass (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hU : 0 ≤ U) (hL : ∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1))) (hi : i ∈ selectedOrbits z) :
    |deriv (gridAmplitude Q d b m e G z i) t| * gridRadius Q d b z i^3 ≤
      gridDerivative U := by
  have ht := τ_pos hb
  rcases i with ⟨j,_|_⟩
  · rw [mul_comm,show gridRadius Q d b z (j,false) ^ 3 *
        |deriv (gridAmplitude Q d b m e G z (j,false)) t| = _ from
        primary_rate amplitudeFactor_pos ht (gridLength_pos hd Q hi) (midpoint b j) t]
    exact (mul_le_mul_of_nonneg_left (primaryPeak_bound _) amplitudeFactor_pos.le).trans
      (le_max_left _ _)
  · have h : |deriv (gridAmplitude Q d b m e G z (j,true)) t| ≤
        ((U / τ b ^ 2).toNNReal : ℝ) := by
      rw [← Real.norm_eq_abs]
      exact norm_deriv_le_of_lipschitz (hL j)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg (inv_pos.mpr hb).le _)).trans
      ((radius_rate_eq ht (τ_sq hb) hU).trans_le (le_max_right _ _))

theorem gridBand_lower {d₀ : ℝ} {k : ℕ} (h₀ : 0 < d₀) (h : b^(-γ) ≤ wavelength d₀ k)
    (a : Fin (k+1)) : b^(-γ) ≤ gridBand d₀ k a :=
  h.trans ((wavelength_strictAnti h₀).antitone (Nat.le_of_lt_succ a.isLt))

theorem gridAmplitude_height_rpow (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) :
    |gridAmplitude Q d b m e G z i t| ≤ gridHeight Q * b^(3/2 : ℝ) := by
  refine (gridAmplitude_height hb hd hm hG).trans_eq ?_
  rw [τ_rpow hb,Real.rpow_neg hb.le,div_inv_eq_mul]

theorem gridCenter_lip (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) {l M : ℝ} {V : Velocity} {X : ℝ → Vec}
    (hX : CenterMotion l (gridWindow b i) V (gridAmplitude Q d b m e G z i) (gridDir z i) X)
    (hV : ∀ t ∈ gridWindow b i, ‖V t (scaledWrap l (X t))‖ ≤ M) :
    LipschitzOnWith (gridHeight Q * b^(3/2 : ℝ) + M).toNNReal X (gridWindow b i) := by
  refine hX.lipschitzOnWith (M := M) (U := gridHeight Q * b^(3/2 : ℝ)) ?_ hV
  intro u _
  rw [gridDir_norm,mul_one]
  exact gridAmplitude_height_rpow hb hd hm hG

theorem gridCenter_speed (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) {l : ℝ} {V : Velocity} {X : ℝ → Vec}
    (hX : CenterMotion l (gridWindow b i) V (gridAmplitude Q d b m e G z i) (gridDir z i) X)
    (ht : t ∈ gridWindow b i) (hV : ‖V t (scaledWrap l (X t))‖ ≤ b^(3/2 : ℝ)) :
    ∃ v, HasDerivWithinAt X v (gridWindow b i) t ∧ ‖v‖ ≤ (gridHeight Q + 1)*b^(3/2 : ℝ) := by
  obtain ⟨v,hv,he⟩ := hX.speed ht (gridDir_norm _ _) (gridAmplitude_nonneg hb hd _ _ _ _ _ _ _) hV
  rw [add_mul,one_mul]
  exact ⟨v,hv,he.trans (add_le_add_left ((le_abs_self _).trans
    (gridAmplitude_height_rpow hb hd hm hG)) _)⟩

end CriticalNS.Scheme
