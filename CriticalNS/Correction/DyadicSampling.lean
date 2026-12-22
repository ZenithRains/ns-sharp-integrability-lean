module

public import CriticalNS.Correction.DyadicIntervals
public import CriticalNS.Correction.DampedAbel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 二进格上的有限差与变差

同一轴的全部块合计代价为单轴变差的 n+1 倍，复原一个前缀也只用 n+1 块。
空间轴乘以线性坐标，使左面贡献为零，积分估计中保留低阶项。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.DyadicIntervals

open MeasureTheory

variable {n : ℕ} {z : Index} {a x C : ℝ} {i : ℤ}

def left (z : Index) := start 0 z.1 z.2
def right (z : Index) := start 0 z.1 (z.2+1)

theorem left_le_right (z : Index) : left z ≤ right z :=
  (start_strictMono 0 z.1).monotone (Nat.le_succ z.2)

theorem left_nonneg (z : Index) : 0 ≤ left z := by
  unfold left start; positivity

theorem right_le (hz : z ∈ indices n) : right z ≤ 2^n := by
  have hi := block_subset 0 hz
  have he : right z - 1 ∈ block 0 z := by
    obtain ⟨j,hj⟩ := block_nonempty 0 z
    exact (block_last 0 z j hj).1
  have h := (Finset.mem_Ico.mp (hi he)).2
  omega

theorem sum_steps (F : ℤ → ℝ) {l r : ℤ} (h : l ≤ r) :
    ∑ j ∈ Finset.Ico l r, (F (j+1) - F j) = F r - F l := by
  rw [← neg_sub (F l), ← Damped.sum_Ico_diff F h, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => (neg_sub _ _).symm

theorem sum_differences_le (F : ℤ → ℝ)
    (h : ∀ i ∈ Finset.Ico 0 (2^n : ℤ), F i ≤ F (i+1)) :
    (∑ z ∈ indices n, (F (right z) - F (left z))) ≤
      (n+1 : ℝ) * (F (2^n) - F 0) := by
  let I := Finset.Ico 0 (2^n : ℤ)
  let d (i : ℤ) := F (i+1) - F i
  have he (z : Index) (hz : z ∈ indices n) :
      F (right z) - F (left z) = ∑ j ∈ I, if j ∈ block 0 z then d j else 0 := by
    rw [← sum_steps F (left_le_right z), ← Finset.sum_filter]
    have hEq : I.filter (fun j => j ∈ block 0 z) = block 0 z := by
      ext i
      rw [Finset.mem_filter]
      exact and_iff_right_of_imp fun hi => by
        simpa only [I, zero_add] using block_subset 0 hz hi
    rw [hEq]
    rfl
  rw [Finset.sum_congr rfl he, Finset.sum_comm, ← sum_steps F (by positivity : (0:ℤ) ≤ 2^n),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => sum_containing_le 0 j (sub_nonneg.mpr (h j hj)) ?_ ?_
  · intro z _ hz
    rw [ite_eq_left hz]
  · intro z _ hz
    rw [ite_eq_right hz]

def point (a : ℝ) (n : ℕ) (i : ℤ) : ℝ := a * i / 2^n
def lo (a : ℝ) (n : ℕ) (z : Index) : ℝ := point a n (left z)
def hi (a : ℝ) (n : ℕ) (z : Index) : ℝ := point a n (right z)
def difference (a : ℝ) (n : ℕ) (z : Index) (f : ℝ → ℝ) : ℝ :=
  f (hi a n z) - f (lo a n z)

def rampDiff (n : ℕ) (z : Index) (f : ℝ → ℝ) : ℝ :=
  difference 2 n z (fun t => t * f t)

@[simp] theorem point_zero (a : ℝ) (n : ℕ) : point a n 0 = 0 := by simp [point]
@[simp] theorem point_last (a : ℝ) (n : ℕ) : point a n (2^n) = a := by simp [point]

theorem point_mono (ha : 0 ≤ a) (n : ℕ) : Monotone (point a n) :=
  fun _ _ h => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h) ha)
    (by positivity)

theorem lo_nonneg (ha : 0 ≤ a) (n : ℕ) (z : Index) : 0 ≤ lo a n z :=
  (point_zero a n).symm.trans_le (point_mono ha n (left_nonneg z))

theorem lo_le_hi (ha : 0 ≤ a) (n : ℕ) (z : Index) : lo a n z ≤ hi a n z :=
  point_mono ha n (left_le_right z)

theorem hi_le (ha : 0 ≤ a) (hz : z ∈ indices n) : hi a n z ≤ a :=
  (point_mono ha n (right_le hz)).trans_eq (point_last a n)

theorem sum_length_le (ha : 0 ≤ a) (n : ℕ) :
    (∑ z ∈ indices n, (hi a n z - lo a n z)) ≤ (n+1 : ℝ) * a := by
  simpa only [hi, lo, point_last, point_zero, sub_zero] using
    sum_differences_le (n := n) (point a n) (fun _ _ => point_mono ha n (by omega))

theorem reconstruct {f : ℝ → ℝ} (h0 : f 0 = 0) (hC : 0 ≤ C)
    (hf : ∀ z ∈ indices n, |difference a n z f| ≤ C) (hi : i ∈ Finset.Icc 0 (2^n : ℤ)) :
    |f (point a n i)| ≤ (n+1 : ℝ) * C := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
  obtain ⟨S,hS,hcov,hcard⟩ := cover_prefix (o := 0) (n := n)
    (q := i) (by rwa [zero_add])
  let F := fun j => f (point a n j)
  have he : f (point a n i) = ∑ z ∈ S, difference a n z f := by
    have h := sum_steps F h₁
    rw [hcov.sum_eq] at h
    have hzero : F 0 = 0 := by simp [F, h0]
    rw [hzero, sub_zero] at h
    refine h.symm.trans (Finset.sum_congr rfl fun z _ => ?_)
    exact sum_steps F (left_le_right z)
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ C fun z hz => hf z (hS hz)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC

theorem reconstruct_ramp {f : ℝ → ℝ} (hC : 0 ≤ C)
    (hf : ∀ z ∈ indices n, |rampDiff n z f| ≤ C) (hi : i ∈ Finset.Icc 0 (2^n : ℤ))
    (hi' : 1 ≤ point 2 n i) : |f (point 2 n i)| ≤ (n+1 : ℝ) * C := by
  have h := reconstruct (a := 2) (f := fun t => t * f t) (zero_mul _) hC hf hi
  rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hi')] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) hi').trans h


theorem sum_rampDiff_le {f g : ℝ → ℝ} (n : ℕ)
    (h : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) :
    (∑ z ∈ indices n, |rampDiff n z f|) ≤
      (n+1 : ℝ) * ∫ t in (0:ℝ)..2, (|f t| + 2 * |g t|) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  let H (t : ℝ) := |f t| + 2 * |g t|
  have hc : Continuous H := hf.abs.add (continuous_const.mul hg.abs)
  let F (j : ℤ) := ∫ t in (0:ℝ)..point 2 n j, H t
  have he (i j : ℤ) : F j - F i = ∫ t in point 2 n i..point 2 n j, H t := by
    have h' := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (point 2 n i))
      (hc.intervalIntegrable _ (point 2 n j))
    unfold F
    linarith
  have hm (i : ℤ) (_ : i ∈ Finset.Ico 0 (2^n : ℤ)) : F i ≤ F (i+1) := by
    rw [← sub_nonneg, he]
    exact intervalIntegral.integral_nonneg (point_mono zero_le_two n (by omega))
      fun _ _ => add_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (abs_nonneg _))
  have hsum := sum_differences_le F hm
  rw [he, point_last, point_zero] at hsum
  refine (Finset.sum_le_sum ?_).trans hsum
  intro z hz
  have hder (t : ℝ) : HasDerivAt (fun t => t * f t) (f t + t * g t) t := by
    simpa only [one_mul] using (hasDerivAt_id' t).fun_mul (h t)
  have hcont : Continuous (fun t => f t + t*g t) := hf.add (continuous_id.mul hg)
  have hle := lo_le_hi zero_le_two n z
  rw [rampDiff, difference, he]
  refine (le_of_eq (congrArg abs (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := lo 2 n z) (b := hi 2 n z) (fun t _ => hder t)
    (hcont.intervalIntegrable _ _)).symm)).trans ?_
  refine (intervalIntegral.abs_integral_le_integral_abs hle).trans
    (intervalIntegral.integral_mono_on hle (hcont.abs.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) ?_)
  intro t ht
  have ht' := (lo_nonneg zero_le_two n z).trans ht.1
  have ht'' := ht.2.trans (hi_le zero_le_two hz)
  exact (abs_add_le _ _).trans (add_le_add le_rfl (by
    rw [abs_mul, abs_of_nonneg ht']; exact mul_le_mul_of_nonneg_right ht'' (abs_nonneg _)))

theorem point_below (ha : 0 < a) (hx : x ∈ Set.Icc 0 a) (n : ℕ) :
    ∃ i ∈ Finset.Icc 0 (2^n : ℤ), point a n i ≤ x ∧ x - point a n i ≤ a/2^n := by
  let t := x * 2^n / a
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hx.1 (by positivity)) ha.le
  have ht' : t ≤ 2^n := (div_le_iff₀ ha).mpr (by
    rw [mul_comm (2^n : ℝ)]
    exact mul_le_mul_of_nonneg_right hx.2 (by positivity))
  have hu : (⌊t⌋ : ℝ) ≤ 2^n := (Int.floor_le t).trans ht'
  refine ⟨⌊t⌋, Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr ht, by exact_mod_cast hu⟩, ?_, ?_⟩
  · rw [point, div_le_iff₀ (by positivity), mul_comm]
    exact (le_div_iff₀ ha).mp (Int.floor_le t)
  · have h := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one t)
    unfold point
    field_simp
    linarith

theorem point_above (ha : 0 < a) (hx : x ∈ Set.Icc 0 a) (n : ℕ) :
    ∃ i ∈ Finset.Icc 0 (2^n : ℤ), x ≤ point a n i ∧ point a n i - x ≤ a/2^n := by
  let t := x * 2^n / a
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hx.1 (by positivity)) ha.le
  have ht' : t ≤ 2^n := (div_le_iff₀ ha).mpr (by
    rw [mul_comm (2^n : ℝ)]
    exact mul_le_mul_of_nonneg_right hx.2 (by positivity))
  refine ⟨⌈t⌉, Finset.mem_Icc.mpr ⟨Int.ceil_nonneg ht, Int.ceil_le.mpr
    (by push_cast; exact ht')⟩, ?_, ?_⟩
  · rw [point, le_div_iff₀ (by positivity), mul_comm a]
    exact (div_le_iff₀ ha).mp (Int.le_ceil t)
  · have h := Int.ceil_lt_add_one t
    have h' := (lt_div_iff₀ ha).mp (show (⌈t⌉ : ℝ) - 1 < x * 2^n/a from
      sub_lt_iff_lt_add.mpr h)
    unfold point
    field_simp
    linarith

end CriticalNS.DyadicIntervals
