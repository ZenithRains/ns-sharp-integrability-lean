module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 补偿振幅。在主脉冲的能量为零处，平方根可以原样抵消。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Energy

open Set Filter
open scoped Topology ContDiff


variable {a b p q c M : ℝ}

theorem sqrt_lip_above (hc : 0 < c) (ha : c^2 ≤ a) (hb : c^2 ≤ b) :
    |√a - √b| ≤ |a - b| / (2 * c) := by
  have h1 : c ≤ √a := (Real.sqrt_sq hc.le).symm.le.trans (Real.sqrt_le_sqrt ha)
  have h2 : c ≤ √b := (Real.sqrt_sq hc.le).symm.le.trans (Real.sqrt_le_sqrt hb)
  have he : (√a - √b) * (√a + √b) = a - b := by
    nlinarith [Real.sq_sqrt ((sq_nonneg _).trans ha), Real.sq_sqrt ((sq_nonneg _).trans hb)]
  rw [le_div_iff₀ (by positivity : 0 < 2 * c), ← he, abs_mul, abs_of_nonneg
      (show 0 ≤ √a + √b by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

theorem sqrt_residual_eq (hc : 0 < c) (ha : 0 ≤ a) (hp0 : 0 ≤ p)
    (hp : p = 0 ∨ c^2 ≤ a^2 - p) :
    √(a^2 - p) = √(max (a^2 - p) (c^2)) - max (c-a) 0 := by
  rcases le_total a c with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    rcases hp with rfl | hp
    · rw [sub_zero, max_eq_right (by nlinarith), Real.sqrt_sq ha, Real.sqrt_sq hc.le]
      ring
    · rw [max_eq_left hp]
      have : a = c := by nlinarith
      rw [this]
      ring
  · rw [max_eq_right (sub_nonpos.mpr h), sub_zero, max_eq_left]
    rcases hp with rfl | hp
    · nlinarith
    · exact hp

theorem sq_sub_le (ha : 0 ≤ a) (hb : 0 ≤ b) (haM : a ≤ M) (hbM : b ≤ M) :
    |a^2 - b^2| ≤ 2 * M * |a-b| := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- 无须在时间轴上分解主脉冲支撑的连通分支。 -/
theorem sqrt_residual_lip (hc : 0 < c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haM : a ≤ M) (hbM : b ≤ M)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha' : p = 0 ∨ c^2 ≤ a^2-p) (hb' : q = 0 ∨ c^2 ≤ b^2-q) :
    |√(a^2-p) - √(b^2-q)| ≤
      |a-b| + (2*M*|a-b| + |p-q|)/(2*c) := by
  have hadd : |a^2-p-(b^2-q)| ≤ 2*M*|a-b| + |p-q| := by
    rw [show a^2-p-(b^2-q) = (a^2-b^2)-(p-q) by ring]
    exact (abs_sub _ _).trans (add_le_add (sq_sub_le ha hb haM hbM) le_rfl)
  have hdiff := (sqrt_lip_above hc (le_max_right (a^2-p) _) (le_max_right (b^2-q) _)).trans
    (div_le_div_of_nonneg_right ((abs_max_sub_max_le_abs _ _ _).trans hadd) (by positivity))
  have hmax := abs_max_sub_max_le_abs (c-a) (c-b) 0
  rw [show c-a-(c-b) = b-a by ring, abs_sub_comm b a] at hmax
  rw [sqrt_residual_eq hc ha hp ha', sqrt_residual_eq hc hb hq hb', sub_sub_sub_comm,
    add_comm |a-b|]
  exact (abs_sub _ _).trans (add_le_add hdiff hmax)

/-- e 是目标能量，d 为旧缺口，p 为本时刻全部主脉冲的名义能量。 -/
def cutoff (η e : ℝ) := Real.smoothTransition ((e / η - 6) / 2)
def target (η e d : ℝ) := cutoff η e * √(max (d - 2 * η) 0)
def fill (η e d p : ℝ) := √(target η e d ^ 2 - p)

variable {η e d : ℝ}

theorem cutoff_nonneg (η e : ℝ) : 0 ≤ cutoff η e := Real.smoothTransition.nonneg _
theorem cutoff_le_one (η e : ℝ) : cutoff η e ≤ 1 := Real.smoothTransition.le_one _

theorem cutoff_zero (hη : 0 < η) (he : e ≤ 6 * η) : cutoff η e = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith [(div_le_iff₀ hη).mpr he])

theorem cutoff_one (hη : 0 < η) (he : 8 * η ≤ e) : cutoff η e = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith [(le_div_iff₀ hη).mpr he])

theorem target_nonneg (η e d : ℝ) : 0 ≤ target η e d :=
  mul_nonneg (cutoff_nonneg _ _) (Real.sqrt_nonneg _)

theorem target_le (hη : 0 < η) (hd : d ≤ 10) (e : ℝ) : target η e d ≤ √10 := by
  refine (mul_le_of_le_one_left (Real.sqrt_nonneg _) (cutoff_le_one η e)).trans ?_
  exact Real.sqrt_le_sqrt (max_le (by linarith) (by norm_num))

theorem target_zero (hη : 0 < η) (he : e ≤ 6 * η) (d : ℝ) : target η e d = 0 := by
  rw [target, cutoff_zero hη he, zero_mul]

theorem target_sq (hsmall : η ≤ 1/16) (hl : min e 1 ≤ d)
    (he : 2 * η ≤ e) : target η e d ^ 2 = cutoff η e ^ 2 * (d - 2 * η) := by
  have hd := (le_min he (by linarith : 2 * η ≤ 1)).trans hl
  rw [target, mul_pow, max_eq_left (sub_nonneg.mpr hd), Real.sq_sqrt (sub_nonneg.mpr hd)]

theorem target_high (hη : 0 < η) (hsmall : η ≤ 1/16) (hl : min e 1 ≤ d)
    (he : 8 * η ≤ e) : target η e d ^ 2 = d - 2 * η := by
  rw [target_sq hsmall hl (by linarith), cutoff_one hη he, one_pow, one_mul]

theorem residual_lower (hη : 0 < η) (hsmall : η ≤ 1/16) (hl : min e 1 ≤ d)
    (he : 1 ≤ e) (hp : p ≤ 1/16) : 1 - 2*η - 1/16 ≤ target η e d ^ 2 - p := by
  rw [target_high hη hsmall hl (by linarith)]
  rw [min_eq_right he] at hl
  linarith

theorem residual_clearance (hη : 0 < η) (hsmall : η ≤ 1/16) (hl : min e 1 ≤ d)
    (hp : p ≤ 1/16) (hs : p = 0 ∨ 1 ≤ e) :
    p = 0 ∨ (1/2 : ℝ)^2 ≤ target η e d ^ 2 - p := by
  refine hs.imp id (fun he => ?_)
  linarith [residual_lower hη hsmall hl he hp]

theorem fill_balance (hη : 0 < η) (hsmall : η ≤ 1/16) (hl : min e 1 ≤ d)
    (hp : p ≤ 1/16) (hs : p = 0 ∨ 1 ≤ e) :
    p + fill η e d p ^ 2 = target η e d ^ 2 := by
  have h : 0 ≤ target η e d ^ 2 - p := by
    rcases residual_clearance hη hsmall hl hp hs with h | h
    · rw [h, sub_zero]; exact sq_nonneg _
    · exact (sq_nonneg _).trans h
  rw [fill, Real.sq_sqrt h, add_sub_cancel]

theorem fill_large (hη : 0 < η) (hsmall : η ≤ 1/16) (hl : min e 1 ≤ d)
    (he : 1 ≤ e) (hp : p ≤ 1/16) : 1/2 ≤ fill η e d p ^ 2 := by
  linarith [fill_balance hη hsmall hl hp (Or.inr he), residual_lower hη hsmall hl he hp]

theorem fill_le (hp : 0 ≤ p) (η e d : ℝ) : fill η e d p ≤ target η e d :=
  (Real.sqrt_le_sqrt (sub_le_self _ hp)).trans (Real.sqrt_sq (target_nonneg η e d)).le

theorem fill_zero (hp : 0 ≤ p) (hη : 0 < η) (he : e ≤ 6 * η) (d : ℝ) :
    fill η e d p = 0 :=
  le_antisymm ((fill_le hp η e d).trans (target_zero hη he d).le) (Real.sqrt_nonneg _)

theorem remaining_gap (hη : 0 < η) (hsmall : η ≤ 1/16) (hl : min e 1 ≤ d)
    (ho : e ≤ 2 → d = e) (he : 2 * η ≤ e) :
    2 * η ≤ d - target η e d ^ 2 ∧ d - target η e d ^ 2 ≤ 8 * η := by
  rcases le_total (8 * η) e with h | h
  · rw [target_high hη hsmall hl h]
    constructor <;> linarith
  rw [target_sq hsmall hl he, ho (by linarith)]
  have hc := cutoff_nonneg η e
  have hc' := cutoff_le_one η e
  have hc2 : cutoff η e ^ 2 ≤ 1 := by nlinarith
  constructor
  · linarith [mul_le_mul_of_nonneg_right hc2 (sub_nonneg.mpr he)]
  · linarith [mul_nonneg (sq_nonneg (cutoff η e)) (sub_nonneg.mpr he)]

theorem next_gap (hη : 0 < η) (hsmall : η ≤ 1/16) (hl : min e 1 ≤ d)
    (ho : e ≤ 2 → d = e) {v : ℝ} (hz : e ≤ 2 * η → v = 0)
    (herror : 2 * η < e → |v - (e-d) - target η e d ^ 2| ≤ η / 10) :
    min e η ≤ e - v ∧ e - v ≤ 10 * η := by
  rcases le_or_gt e (2 * η) with h | h
  · rw [hz h, sub_zero]
    exact ⟨min_le_left _ _, by linarith⟩
  have hg := remaining_gap hη hsmall hl ho h.le
  have herr := abs_le.mp (herror h)
  exact ⟨(min_le_right _ _).trans (by linarith), by linarith⟩


end CriticalNS.Energy
