module

public import CriticalNS.Scales.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 间隔采样的热衰减和

无需将脉冲编号为连续整数，只要求不同起点之间的间距至少为 τ。
绝对求和保留完整热衰减率，仅用于 L¹ 端点和时间截断尾项。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set

variable {ι : Type*} {I : Finset ι} {s : ι → ℝ} {τ a t σ c T : ℝ}

/-- 只在实际出现的原子上施加间隔条件。 -/
def Spaced (I : Finset ι) (s : ι → ℝ) (τ : ℝ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → τ ≤ |s i - s j|

theorem Spaced.mono (hs : Spaced I s τ) {J : Finset ι} (h : J ⊆ I) : Spaced J s τ :=
  fun i hi j hj hij => hs i (h hi) j (h hj) hij

theorem spaced_integer (hτ : 0 ≤ τ) (I : Finset ℤ) :
    Spaced I (fun j => (j : ℝ) * τ) τ := by
  intro i _ j _ hij
  have h : 1 ≤ |(i : ℝ) - j| := by
    exact_mod_cast (show (1 : ℤ) ≤ |i-j| from Int.one_le_abs (sub_ne_zero.mpr hij))
  rw [← sub_mul, abs_mul, abs_of_nonneg hτ]
  exact le_mul_of_one_le_left hτ h

theorem exp_tail_mono (ha : 0 ≤ a) (t : ℝ) {s σ : ℝ} (hs : s ≤ σ) :
    Real.exp (-(a * (t-s))) ≤ Real.exp (-(a * (t-σ))) :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (sub_le_sub_left hs t) ha))

/-- 精确分母，允许中间时刻等于最后一个起点。 -/
theorem Spaced.sum_exp (h : Spaced I s τ) (hτ : 0 < τ) (ha : 0 < a)
    (hs : ∀ j ∈ I, s j ≤ σ) (t : ℝ) :
    (∑ j ∈ I, Real.exp (-(a * (t-s j)))) ≤
      Real.exp (-(a * (t-σ))) / (1 - Real.exp (-(a*τ))) := by
  classical
  have hden : 0 < 1 - Real.exp (-(a*τ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ha hτ)))
  induction I using Finset.strongInductionOn generalizing σ with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | hI
    · rw [Finset.sum_empty]; positivity
    obtain ⟨j, hj, hmax⟩ := I.exists_max_image s hI
    have hsub := Finset.erase_subset j I
    have he (i : ι) (hi : i ∈ I.erase j) : s i ≤ s j - τ := by
      have hle := hmax i (hsub hi)
      have hsep := h j hj i (hsub hi) (Finset.mem_erase.mp hi).1.symm
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsep
      exact le_sub_comm.mp hsep
    have hind := ih (I.erase j) (Finset.erase_ssubset hj) (h.mono hsub) he
    rw [← Finset.add_sum_erase _ _ hj]
    refine (add_le_add le_rfl hind).trans ?_
    have heq : Real.exp (-(a * (t - (s j - τ)))) =
        Real.exp (-(a * (t - s j))) * Real.exp (-(a * τ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    refine le_trans (le_of_eq ?_)
      (div_le_div_of_nonneg_right (exp_tail_mono ha.le t (hs _ hj)) hden.le)
    field_simp
    ring

/-- 分母的无损离散修正。无需预先假设 τ 比热时间短。 -/
theorem exp_gap_le (hτ : 0 < τ) (ha : 0 < a) :
    τ / (1 - Real.exp (-(a*τ))) ≤ τ + a⁻¹ := by
  have hden : 0 < 1 - Real.exp (-(a*τ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ha hτ)))
  rw [div_le_iff₀ hden, Real.exp_neg]
  have h := Real.add_one_le_exp (a * τ)
  field_simp
  rw [mul_comm a τ] at h
  linarith

theorem Spaced.weighted_sum_exp (h : Spaced I s τ) (hτ : 0 < τ) (ha : 0 < a)
    (hs : ∀ j ∈ I, s j ≤ σ) (t : ℝ) :
    (∑ j ∈ I, τ * Real.exp (-(a * (t-s j)))) ≤
      (τ + a⁻¹) * Real.exp (-(a * (t-σ))) := by
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (h.sum_exp hτ ha hs t) hτ.le).trans ?_
  rw [← mul_div_assoc, mul_comm τ, mul_div_assoc, mul_comm (τ + a⁻¹)]
  exact mul_le_mul_of_nonneg_left (exp_gap_le hτ ha) (Real.exp_pos _).le

/-- T 为物理热时间，若 τ ≤ T 可进一步统一常数。 -/
theorem Spaced.heat_tail (h : Spaced I s τ) (hτ : 0 < τ) (hc : 0 < c)
    (hτT : τ ≤ T) (hs : ∀ j ∈ I, s j ≤ σ) (t : ℝ) :
    (∑ j ∈ I, τ * Real.exp (-(c * ((t-s j)/T)))) ≤
      (1 + c⁻¹) * T * Real.exp (-(c * ((t-σ)/T))) := by
  have hT := hτ.trans_le hτT
  have h₁ := h.weighted_sum_exp hτ (div_pos hc hT) hs t
  simp_rw [div_mul_eq_mul_div] at h₁
  simp_rw [← mul_div_assoc]
  apply h₁.trans
  rw [inv_div, div_eq_mul_inv T, add_mul 1 c⁻¹ T, one_mul, mul_comm T]
  exact mul_le_mul_of_nonneg_right (add_le_add hτT le_rfl) (Real.exp_pos _).le

/-- 截断导数支撑在热龄至少 D 的区域时，额外保留 t−σ 和 D 中较大的衰减距离。 -/
theorem Spaced.weighted_prefix {D W : ℝ} {ω : ι → ℝ}
    (h : Spaced I s τ) (hτ : 0 < τ) (ha : 0 < a) (hW : 0 ≤ W)
    (hb : ∀ j ∈ I, s j ≤ σ → |ω j| ≤ W)
    (hs : ∀ j ∈ I, s j ≤ σ → ω j ≠ 0 → D ≤ t - s j) :
    (∑ j ∈ I.filter (fun j => s j ≤ σ), |ω j| * (τ * Real.exp (-(a * (t-s j))))) ≤
      W * ((τ + a⁻¹) * Real.exp (-(a * max (t-σ) D))) := by
  classical
  let J := I.filter (fun j => s j ≤ σ)
  let J' := J.filter (fun j => ω j ≠ 0)
  have hJ : J ⊆ I := Finset.filter_subset _ _
  have hJ' : J' ⊆ J := Finset.filter_subset _ _
  have hmax (j : ι) (hj : j ∈ J') : s j ≤ min σ (t-D) := by
    obtain ⟨hj', hω⟩ := Finset.mem_filter.mp hj
    obtain ⟨hi, hσ⟩ := Finset.mem_filter.mp hj'
    exact le_min hσ (le_sub_comm.mp (hs j hi hσ hω))
  have he : t - min σ (t-D) = max (t-σ) D := by
    rcases le_total σ (t-D) with hle | hle
    · rw [min_eq_left hle, max_eq_left (by linarith)]
    · rw [min_eq_right hle, max_eq_right (by linarith), sub_sub_cancel]
  have hsum := (h.mono (hJ'.trans hJ)).weighted_sum_exp hτ ha hmax t
  rw [he] at hsum
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hW)
  rw [Finset.mul_sum]
  have hr (j : ι) (hj : j ∈ J) (hj' : j ∉ J') :
      |ω j| * (τ * Real.exp (-(a * (t-s j)))) = 0 := by
    have h0 : ω j = 0 := by_contra fun hne => hj' (Finset.mem_filter.mpr ⟨hj, hne⟩)
    rw [h0, abs_zero, zero_mul]
  rw [← Finset.sum_subset hJ' hr]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
    (hb j (hJ (hJ' hj)) (Finset.mem_filter.mp (hJ' hj)).2) (by positivity)

end CriticalNS.Damped
