module

public import CriticalNS.Foundation.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 粗漂移的保留波长和几何求和

下标 i 从零起，波长为 L/2^i。中段包含左端点而不含右端点。
几何和对任意有限子集成立，允许空集，常数不随波长个数变化。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set

variable {L r r₀ r₁ : ℝ} {J : Finset ℕ}

def wavelength (L : ℝ) (i : ℕ) : ℝ := L / 2 ^ i

theorem wavelength_pos (hL : 0 < L) (i : ℕ) : 0 < wavelength L i :=
  div_pos hL (by positivity)

theorem wavelength_succ (L : ℝ) (i : ℕ) : wavelength L (i + 1) = wavelength L i / 2 := by
  rw [wavelength, wavelength, pow_succ]
  field_simp

theorem wavelength_le (hL : 0 ≤ L) (i : ℕ) : wavelength L i ≤ L :=
  div_le_self hL (one_le_pow₀ (by norm_num))

theorem retained_finite (L : ℝ) (hr : 0 < r) : {i : ℕ | r ≤ wavelength L i}.Finite := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (L / r) (by norm_num : (1 : ℝ) < 2)
  refine (Set.finite_Iio n).subset (fun i hi => ?_)
  change r ≤ L / 2 ^ i at hi
  change i < n
  apply lt_of_not_ge
  intro hni
  have h : 2 ^ i ≤ L / r := (le_div_iff₀ hr).mpr (by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hi)
  exact hn.not_ge ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hni).trans h)

def retained (L r : ℝ) : Finset ℕ :=
  if hr : 0 < r then (retained_finite L hr).toFinset else ∅

theorem mem_retained (hr : 0 < r) {i : ℕ} : i ∈ retained L r ↔ r ≤ wavelength L i := by
  simp [retained, hr]

def middle (L r₀ r₁ : ℝ) : Finset ℕ :=
  (retained L r₀).filter (fun i => wavelength L i < r₁)

theorem mem_middle (hr : 0 < r₀) {i : ℕ} : i ∈ middle L r₀ r₁ ↔
    r₀ ≤ wavelength L i ∧ wavelength L i < r₁ := by
  rw [middle, Finset.mem_filter, mem_retained hr]

theorem retained_empty (hL : 0 ≤ L) (hr : L < r) : retained L r = ∅ := by
  ext i
  simp only [mem_retained (hL.trans_lt hr), Finset.notMem_empty, iff_false]
  exact (lt_of_le_of_lt (wavelength_le hL i) hr).not_ge

theorem split_retained {E : Type*} [AddCommMonoid E] (L : ℝ)
    (h₀ : 0 < r₀) (h₁ : r₀ ≤ r₁) (f : ℕ → E) :
    ∑ i ∈ retained L r₀, f i =
      (∑ i ∈ middle L r₀ r₁, f i) + ∑ i ∈ retained L r₁, f i := by
  have hfilter : (retained L r₀).filter (fun i => ¬wavelength L i < r₁) = retained L r₁ := by
    ext i
    rw [Finset.mem_filter, mem_retained h₀, mem_retained (h₀.trans_le h₁), not_lt,
      and_iff_right_of_imp (fun h => h₁.trans h)]
  rw [middle, ← hfilter, Finset.sum_filter_add_sum_filter_not]

section Series

variable {f : ℕ → ℝ} {q B : ℝ}

private theorem cover_Ico (hJ : J.Nonempty) (hn : ∀ i, 0 ≤ f i) :
    ∑ i ∈ J, f i ≤ ∑ i ∈ Finset.Ico (J.min' hJ) (J.max' hJ + 1), f i := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hn i)
  exact fun i hi => Finset.mem_Ico.mpr ⟨J.min'_le i hi, Nat.lt_succ_of_le (J.le_max' i hi)⟩

/-- 倒波长的正幂沿下标递增。 -/
theorem sum_geometric_rising (hq : 1 < q) (hn : ∀ i, 0 ≤ f i)
    (hstep : ∀ i, f (i+1) = q * f i) (hB : 0 ≤ B) (hb : ∀ i ∈ J, f i ≤ B) :
    ∑ i ∈ J, f i ≤ q / (q - 1) * B := by
  have hq₀ := zero_lt_one.trans hq
  have hq' := sub_pos.mpr hq
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · rw [Finset.sum_empty]; positivity
  let a := J.min' hJ
  let b := J.max' hJ + 1
  have hab : a ≤ b := (J.min'_le _ (J.max'_mem hJ)).trans (Nat.le_succ _)
  refine (cover_Ico hJ hn).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hq']
  calc
    _ = ∑ i ∈ Finset.Ico a b, (f (i+1) - f i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hstep]; ring
    _ = f b - f a := Finset.sum_Ico_sub f hab
    _ ≤ f b := sub_le_self _ (hn a)
    _ ≤ q * B := by
      unfold b
      rw [hstep]
      exact mul_le_mul_of_nonneg_left (hb _ (J.max'_mem _)) hq₀.le

/-- 波长的正幂沿下标递减。 -/
theorem sum_geometric_falling (hq : 1 < q) (hn : ∀ i, 0 ≤ f i)
    (hstep : ∀ i, q * f (i+1) = f i) (hB : 0 ≤ B) (hb : ∀ i ∈ J, f i ≤ B) :
    ∑ i ∈ J, f i ≤ q / (q - 1) * B := by
  have hq₀ := zero_lt_one.trans hq
  have hq' := sub_pos.mpr hq
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · rw [Finset.sum_empty]; positivity
  let a := J.min' hJ
  let b := J.max' hJ + 1
  have hab : a ≤ b := (J.min'_le _ (J.max'_mem hJ)).trans (Nat.le_succ _)
  refine (cover_Ico hJ hn).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hq']
  calc
    _ = -q * ∑ i ∈ Finset.Ico a b, (f (i+1) - f i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by linarith [hstep i]
    _ = q * (f a - f b) := by rw [Finset.sum_Ico_sub f hab]; ring
    _ ≤ q * B := mul_le_mul_of_nonneg_left
      ((sub_le_self _ (hn b)).trans (hb a (J.min'_mem _))) hq₀.le

end Series

theorem sum_middle (hL : 0 < L) (h₀ : 0 < r₀) (h₁ : 0 ≤ r₁) :
    ∑ i ∈ middle L r₀ r₁, wavelength L i ≤ 2 * r₁ := by
  have h := sum_geometric_falling (by norm_num : (1 : ℝ) < 2)
    (fun i => (wavelength_pos hL i).le)
    (fun i => by rw [wavelength_succ]; ring) h₁
    (J := middle L r₀ r₁) (fun _ hi => ((mem_middle h₀).mp hi).2.le)
  norm_num at h
  exact h

theorem sum_wavelength_sq (hL : 0 < L)
    (hJ : ∀ i ∈ J, wavelength L i ≤ r) :
    ∑ i ∈ J, (wavelength L i) ^ 2 ≤ 4 / 3 * r ^ 2 := by
  have h := sum_geometric_falling (by norm_num : (1 : ℝ) < 4)
    (fun i => sq_nonneg (wavelength L i))
    (fun i => by rw [wavelength_succ]; ring) (sq_nonneg r)
    (J := J) (fun i hi => pow_le_pow_left₀ (wavelength_pos hL i).le (hJ i hi) 2)
  norm_num at h
  exact h

theorem sum_retained_inv (hL : 0 < L) (hr : 0 < r) :
    ∑ i ∈ retained L r, (wavelength L i)⁻¹ ≤ 2 * r⁻¹ := by
  have h := sum_geometric_rising (by norm_num : (1 : ℝ) < 2)
    (fun i => (inv_pos.mpr (wavelength_pos hL i)).le)
    (fun i => by rw [wavelength_succ, inv_div, div_eq_mul_inv]) (inv_pos.mpr hr).le
    (J := retained L r) (fun i hi => inv_anti₀ hr ((mem_retained hr).mp hi))
  norm_num at h
  exact h

theorem sum_retained_inv_sq (hL : 0 < L) (hr : 0 < r) :
    ∑ i ∈ retained L r, ((wavelength L i) ^ 2)⁻¹ ≤ 4 / 3 * (r ^ 2)⁻¹ := by
  have h := sum_geometric_rising (by norm_num : (1 : ℝ) < 4)
    (fun i => (inv_pos.mpr (pow_pos (wavelength_pos hL i) 2)).le)
    (fun i => by rw [wavelength_succ, div_pow, inv_div, div_eq_mul_inv]; norm_num)
    (inv_pos.mpr (pow_pos hr 2)).le (J := retained L r)
    (fun i hi => inv_anti₀ (pow_pos hr 2)
      (pow_le_pow_left₀ hr.le ((mem_retained hr).mp hi) 2))
  norm_num at h
  exact h

end CriticalNS.Damped
