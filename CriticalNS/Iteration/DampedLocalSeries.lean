module

public import CriticalNS.Iteration.DampedProjectedBands
public import CriticalNS.Correction.BandMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 局域质量的分段几何和

梯度用到波长乘 σ，Laplacian 只用 σ。把计数区间分别限在
一至 R 和最短波长至一。大于等于 R 的波长以体积乘峰值给出几何尾项。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Scale Set
open scoped Real

variable {D ℓ R d b P Q r : ℝ} {J : Finset ℕ}

theorem wavelength_offset {i j : ℕ} (hij : i ≤ j) (D : ℝ) :
    wavelength (wavelength D i) (j-i) = wavelength D j := by
  rw [wavelength,wavelength,wavelength,div_div,← pow_add,Nat.add_sub_of_le hij]

theorem subbands_log (hr : 0 < r) (hR : r ≤ R)
    (h : ∀ i ∈ J, r ≤ wavelength D i ∧ wavelength D i ≤ R) :
    (J.card : ℝ) ≤ 1 + Real.log (R/r) / Real.log 2 := by
  refine le_trans ?_ (retained_card_log hr hR)
  norm_cast
  rcases J.eq_empty_or_nonempty with he | hj
  · simp [he]
  let a := J.min' hj
  have ha (i) (hi : i ∈ J) : a ≤ i := J.min'_le i hi
  have hb := (h a (J.min'_mem hj)).2
  refine Finset.card_le_card_of_injOn (fun i => i-a) ?_ ?_
  · intro i hi
    apply (mem_retained hr).mpr
    refine (h i hi).1.trans ?_
    rw [← wavelength_offset (ha i hi) D]
    exact div_le_div_of_nonneg_right hb (by positivity)
  intro i hi j hj heq
  have h₁ := ha i hi
  have h₂ := ha j hj
  dsimp only at heq
  omega

theorem sum_sigma_le (hD : 0 < D) (hr : 0 < r) (hr₁ : r ≤ 1)
    (h : ∀ i ∈ J, r ≤ wavelength D i) :
    ∑ i ∈ J, sigma (wavelength D i) ≤ 3 + Real.log (1/r) / Real.log 2 := by
  rw [← Finset.sum_filter_add_sum_filter_not J (fun i => wavelength D i < 1)]
  let S := J.filter fun i => wavelength D i < 1
  have hc : (S.card : ℝ) ≤ 1 + Real.log (1/r) / Real.log 2 :=
    subbands_log hr hr₁ fun i hi => ⟨h i (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2.le⟩
  have hs : (∑ i ∈ S, sigma (wavelength D i)) ≤ S.card :=
    (Finset.sum_le_sum (fun i _ => sigma_le_one (wavelength D i))).trans_eq (by simp)
  have ht : (∑ i ∈ J.filter (fun i => ¬wavelength D i < 1), sigma (wavelength D i)) ≤ 2 := by
    have hsub : J.filter (fun i => ¬wavelength D i < 1) ⊆ retained D 1 :=
      fun _ hi => (mem_retained zero_lt_one).mpr (le_of_not_gt (Finset.mem_filter.mp hi).2)
    refine (Finset.sum_le_sum (fun i _ => (min_le_right (1:ℝ) (wavelength D i)⁻¹))).trans ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ =>
      (inv_pos.mpr (wavelength_pos hD i)).le)).trans
      ((sum_retained_inv hD zero_lt_one).trans_eq (by norm_num))
  exact (add_le_add (hs.trans hc) ht).trans_eq (by ring)

theorem sum_mul_sigma_le (hD : 0 < D) (hR : 1 ≤ R) (hr : 0 < r)
    (h : ∀ i ∈ J, r ≤ wavelength D i ∧ wavelength D i ≤ R) :
    ∑ i ∈ J, wavelength D i * sigma (wavelength D i) ≤ 3 + Real.log R / Real.log 2 := by
  rw [← Finset.sum_filter_add_sum_filter_not J (fun i => wavelength D i < 1)]
  let S := J.filter fun i => ¬wavelength D i < 1
  have hc : (S.card : ℝ) ≤ 1 + Real.log R / Real.log 2 := by
    rw [← div_one R]
    exact subbands_log zero_lt_one hR (D := D) fun i hi =>
      ⟨le_of_not_gt (Finset.mem_filter.mp hi).2,(h i (Finset.mem_filter.mp hi).1).2⟩
  have hs : (∑ i ∈ S, wavelength D i * sigma (wavelength D i)) ≤ S.card :=
    (Finset.sum_le_sum (fun i _ => mul_sigma_le_one (wavelength_pos hD i))).trans_eq (by simp)
  have ht : (∑ i ∈ J.filter (fun i => wavelength D i < 1),
      wavelength D i * sigma (wavelength D i)) ≤ 2 := by
    have hsub : J.filter (fun i => wavelength D i < 1) ⊆ middle D r 1 := by
      intro i hi
      obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
      exact (mem_middle hr).mpr ⟨(h i hi).1,hi'⟩
    refine (Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (wavelength_pos hD i).le (sigma_le_one _)).trans ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (wavelength_pos hD i).le)).trans
      ((sum_middle hD hr zero_le_one).trans_eq (by norm_num))
  exact (add_le_add ht (hs.trans hc)).trans_eq (by ring)
def clipMass (b R d P Q : ℝ) :=
  min (Q * bandMass b d) (π*4/3*P * (R^3 * bandPeak b d))

def clipSeries (D ℓ b R P Q : ℝ) (j : ℕ) :=
  ∑ i : Bands D ℓ, clipMass b R (wavelength D i) P Q / (min (wavelength D i) R)^j

theorem clipMass_nonneg (hb : 0 < b) (hR : 0 < R) (hd : 0 < d) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    0 ≤ clipMass b R d P Q :=
  le_min (mul_nonneg hq (bandMass_pos hb hd).le)
    (mul_nonneg (by positivity) (mul_nonneg (by positivity) (bandPeak_pos hb hd).le))

theorem clipSeries_nonneg (hD : 0 < D) (hb : 0 < b) (hR : 0 < R)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (ℓ : ℝ) (j : ℕ) :
    0 ≤ clipSeries D ℓ b R P Q j :=
  Finset.sum_nonneg fun i _ => div_nonneg (clipMass_nonneg hb hR (wavelength_pos hD i) hp hq)
    (pow_nonneg (lt_min (wavelength_pos hD _) hR).le _)

theorem clipSeries_bound (hD : 0 < D) (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) (hb : 0 < b)
    (hp : 0 ≤ P) (Q : ℝ) (j : ℕ) :
    clipSeries D ℓ b R P Q j ≤
      Q * √b * ∑ i ∈ middle D ℓ R, ((wavelength D i)^2 * sigma (wavelength D i) / (wavelength D i)^j) +
        (8/7 * (π*4/3*P)) * τ b / R^j := by
  have hR := hℓ.trans_le hℓR
  have ht := τ_pos hb
  rw [clipSeries,Finset.sum_coe_sort (retained D ℓ)
      (fun i => clipMass b R (wavelength D i) P Q / (min (wavelength D i) R)^j),
    split_retained D hℓ hℓR]
  apply add_le_add
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [min_eq_left ((mem_middle hℓ).mp hi).2.le]
    exact (div_le_div_of_nonneg_right (min_le_left _ _)
      (pow_nonneg (wavelength_pos hD i).le j)).trans_eq (by unfold bandMass; ring)
  let C := π*4/3*P * (R^3 * τ b) / R^j
  have hC : 0 ≤ C := by unfold C; positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (sum_retained_inv_pow hD hR 2) hC).trans_eq ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [min_eq_right ((mem_retained hR).mp hi)]
    refine (div_le_div_of_nonneg_right (min_le_right _ _) (pow_nonneg hR.le j)).trans_eq ?_
    unfold C bandPeak
    ring
  unfold C
  norm_num
  field_simp

theorem clipSeries_one (hD : 0 < D) (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) (hb : 0 < b)
    (hR : 1 ≤ R) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    clipSeries D ℓ b R P Q 1 ≤
      Q * √b * (3 + Real.log R / Real.log 2) + (8/7 * (π*4/3*P)) * τ b / R := by
  have h := sum_mul_sigma_le (J := middle D ℓ R) hD hR hℓ fun i hi =>
    ⟨((mem_middle hℓ).mp hi).1,((mem_middle hℓ).mp hi).2.le⟩
  refine (clipSeries_bound hD hℓ hℓR hb hp Q 1).trans ?_
  simp only [pow_one]
  refine add_le_add (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h) (by positivity)) le_rfl
  exact Finset.sum_congr rfl fun i _ => by have := wavelength_pos hD i; field_simp

theorem clipSeries_two (hD : 0 < D) (hℓR : ℓ ≤ R) (hb : 0 < b)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hrℓ : r ≤ ℓ) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    clipSeries D ℓ b R P Q 2 ≤
      Q * √b * (3 + Real.log (1/r) / Real.log 2) + (8/7 * (π*4/3*P)) * τ b / R^2 := by
  have hℓ := hr.trans_le hrℓ
  have h := sum_sigma_le (J := middle D ℓ R) hD hr hr₁ fun i hi =>
    hrℓ.trans ((mem_middle hℓ).mp hi).1
  refine (clipSeries_bound hD hℓ hℓR hb hp Q 2).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h) (by positivity)) le_rfl
  exact Finset.sum_congr rfl fun i _ => by have := wavelength_pos hD i; field_simp

end CriticalNS.Damped
