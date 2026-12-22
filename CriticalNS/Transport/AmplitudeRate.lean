module

public import CriticalNS.Scales.Amplitude
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 用目标能量和旧缺口的不同变化率控制振幅的全局差商。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Energy

open Set Filter
open scoped Topology ContDiff


variable {η e f d d' p q K : ℝ}

theorem transition_lip : ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ,
    |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s-t| := by
  have hc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ := (hc.contDiffOn (s := Icc (0 : ℝ) 1)).exists_lipschitzOnWith
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  let clip (s : ℝ) := min (max s 0) 1
  have hmem (s : ℝ) : clip s ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have heq (s : ℝ) : Real.smoothTransition (clip s) = Real.smoothTransition s := by
    unfold clip
    rcases le_total s 0 with h | h
    · simp [max_eq_right h, Real.smoothTransition.zero_of_nonpos h]
    rw [max_eq_left h]
    rcases le_total s 1 with h | h
    · rw [min_eq_left h]
    · simp [min_eq_right h, Real.smoothTransition.one_of_one_le h]
  refine ⟨C, C.coe_nonneg, fun s t => ?_⟩
  have hh := hC.dist_le_mul _ (hmem s) _ (hmem t)
  rw [heq, heq, Real.dist_eq, Real.dist_eq] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  exact (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (abs_max_sub_max_le_abs s t 0) (by simp))

theorem cutoff_lip (hη : 0 < η) (hK : ∀ s t : ℝ,
    |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s-t|) (e f : ℝ) :
    |cutoff η e - cutoff η f| ≤ K * |e-f| / (2 * η) := by
  refine (hK ((e/η-6)/2) ((f/η-6)/2)).trans (le_of_eq ?_)
  rw [show (e/η-6)/2 - (f/η-6)/2 = (e-f)/(2*η) by ring, abs_div,
    abs_of_pos (show 0 < 2 * η by positivity), mul_div_assoc]

/-- 对目标函数的低能量段截断。被开方量有统一的正下界。 -/
def lowRoot (η e : ℝ) := √(max (min e 1 - 2*η) η)
def lowPart (η e : ℝ) := cutoff η e * lowRoot η e
def highRoot (η d : ℝ) := √(max (d - 2*η) (1-2*η))

theorem target_split (hη : 0 < η) (hsmall : η ≤ 1/16) (hl : min e 1 ≤ d)
    (ho : e ≤ 1 → d = e) :
    target η e d = lowPart η e + highRoot η d - √(1-2*η) := by
  unfold lowPart lowRoot highRoot
  rcases le_total e 1 with h | h
  · rw [ho h, min_eq_left h, max_eq_right (by linarith : e-2*η ≤ 1-2*η),
      add_sub_cancel_right]
    rcases le_total e (6*η) with h' | h'
    · rw [target_zero hη h', cutoff_zero hη h', zero_mul]
    · rw [target, max_eq_left (by linarith : 0 ≤ e-2*η),
        max_eq_left (by linarith : η ≤ e-2*η)]
  · rw [min_eq_right h] at hl ⊢
    rw [target, cutoff_one hη (by linarith), one_mul, one_mul,
      max_eq_left (by linarith : 0 ≤ d-2*η), max_eq_left (by linarith : η ≤ 1-2*η),
      max_eq_left (by linarith : 1-2*η ≤ d-2*η), add_sub_cancel_left]

theorem highRoot_lip (hsmall : η ≤ 1/16) (d d' : ℝ) :
    |highRoot η d - highRoot η d'| ≤ |d-d'| := by
  have h (x : ℝ) : (1/2 : ℝ)^2 ≤ max (x-2*η) (1-2*η) :=
    le_trans (by linarith) (le_max_right _ _)
  refine (sqrt_lip_above (by norm_num : (0:ℝ) < 1/2) (h d) (h d')).trans ?_
  norm_num
  simpa using abs_max_sub_max_le_abs (d-2*η) (d'-2*η) (1-2*η)

theorem lowRoot_lip (hη : 0 < η) (e f : ℝ) :
    |lowRoot η e - lowRoot η f| ≤ |e-f| / (2*√η) := by
  have h (x : ℝ) : √η ^ 2 ≤ max (min x 1 - 2*η) η := by
    rw [Real.sq_sqrt hη.le]
    exact le_max_right _ _
  refine (sqrt_lip_above (by positivity) (h e) (h f)).trans
    (div_le_div_of_nonneg_right ((abs_max_sub_max_le_abs _ _ _).trans ?_) (by positivity))
  simpa [max_eq_left (abs_nonneg (e-f))] using abs_min_sub_min_le_max e (1:ℝ) f 1

theorem lowRoot_small (hη : 0 < η) (he : e ≤ 8 * η) : lowRoot η e ≤ 3 * √η := by
  have h : max (min e 1 - 2*η) η ≤ (3 * √η)^2 := by
    rw [mul_pow, Real.sq_sqrt hη.le]
    exact max_le (by linarith [min_le_left e (1:ℝ)]) (by linarith)
  exact (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq (by positivity)).le

theorem lowPart_lip_of_le (hη : 0 < η) (hk : 0 ≤ K)
    (hK : ∀ s t : ℝ, |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s-t|)
    (hef : e ≤ f) :
    |lowPart η e - lowPart η f| ≤ (3*K+1) * |e-f| / (2*√η) := by
  have hprod : |cutoff η e - cutoff η f| * lowRoot η e ≤
      3*K * |e-f| / (2*√η) := by
    rcases le_total e (8*η) with h | h
    · refine (mul_le_mul (cutoff_lip hη hK e f) (lowRoot_small hη h)
        (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq ?_)
      have hs : 0 < √η := by positivity
      field_simp
      simp [Real.sq_sqrt hη.le]
    · rw [cutoff_one hη h, cutoff_one hη (h.trans hef), sub_self, abs_zero, zero_mul]
      positivity
  have h₀ := cutoff_nonneg η f
  have h₁ := cutoff_le_one η f
  have h₂ : 0 ≤ lowRoot η e := Real.sqrt_nonneg _
  rw [lowPart, lowPart, show cutoff η e * lowRoot η e - cutoff η f * lowRoot η f =
    (cutoff η e - cutoff η f) * lowRoot η e + cutoff η f * (lowRoot η e - lowRoot η f) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h₂, abs_of_nonneg h₀]
  exact (add_le_add hprod ((mul_le_of_le_one_left (abs_nonneg _) h₁).trans
    (lowRoot_lip hη e f))).trans (le_of_eq (by ring))

theorem lowPart_lip (hη : 0 < η) (hk : 0 ≤ K)
    (hK : ∀ s t : ℝ, |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s-t|)
    (e f : ℝ) :
    |lowPart η e - lowPart η f| ≤ (3*K+1) * |e-f| / (2*√η) := by
  rcases le_total e f with hef | hef
  · exact lowPart_lip_of_le hη hk hK hef
  · rw [abs_sub_comm, abs_sub_comm e f]
    exact lowPart_lip_of_le hη hk hK hef

theorem target_lip (hη : 0 < η) (hsmall : η ≤ 1/16) (hk : 0 ≤ K)
    (hK : ∀ s t : ℝ, |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s-t|)
    (hl : min e 1 ≤ d) (ho : e ≤ 1 → d = e) (hl' : min f 1 ≤ d') (ho' : f ≤ 1 → d' = f) :
    |target η e d - target η f d'| ≤ (3*K+1) * |e-f| / (2*√η) + |d-d'| := by
  rw [target_split hη hsmall hl ho, target_split hη hsmall hl' ho',
    sub_sub_sub_cancel_right, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (lowPart_lip hη hk hK e f) (highRoot_lip hsmall d d'))

theorem fill_lip (hη : 0 < η) (hsmall : η ≤ 1/16)
    (hl : min e 1 ≤ d) (hu : d ≤ 10) (hl' : min f 1 ≤ d') (hu' : d' ≤ 10)
    (hp : 0 ≤ p) (hp' : p ≤ 1/16) (hs : p = 0 ∨ 1 ≤ e)
    (hq : 0 ≤ q) (hq' : q ≤ 1/16) (hs' : q = 0 ∨ 1 ≤ f) :
    |fill η e d p - fill η f d' q| ≤ 9 * |target η e d - target η f d'| + |p-q| := by
  have hr : √10 ≤ 4 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]
  have hh := sqrt_residual_lip (by norm_num : (0:ℝ) < 1/2)
    (target_nonneg η e d) (target_nonneg η f d')
    ((target_le hη hu e).trans hr) ((target_le hη hu' f).trans hr)
    hp hq (residual_clearance hη hsmall hl hp' hs) (residual_clearance hη hsmall hl' hq' hs')
  exact hh.trans (le_of_eq (by ring))


/-- 只给目标能量变化率付出 η 的半阶损失，旧缺口与主脉冲能量均按原速率计。 -/
theorem fill_rate {I : Set ℝ} {E D P : ℝ → ℝ} {Lₑ L₀ Lₚ : ℝ}
    (hη : 0 < η) (hsmall : η ≤ 1/16) (hk : 0 ≤ K)
    (hK : ∀ s t : ℝ, |Real.smoothTransition s - Real.smoothTransition t| ≤ K * |s-t|)
    (hg : ∀ t ∈ I, min (E t) 1 ≤ D t ∧ D t ≤ 10 ∧ (E t ≤ 1 → D t = E t))
    (hp : ∀ t ∈ I, 0 ≤ P t ∧ P t ≤ 1/16 ∧ (P t = 0 ∨ 1 ≤ E t))
    (he : ∀ s ∈ I, ∀ t ∈ I, |E s - E t| ≤ Lₑ * |s-t|)
    (hd : ∀ s ∈ I, ∀ t ∈ I, |D s - D t| ≤ L₀ * |s-t|)
    (hp' : ∀ s ∈ I, ∀ t ∈ I, |P s - P t| ≤ Lₚ * |s-t|)
    (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) :
    |fill η (E s) (D s) (P s) - fill η (E t) (D t) (P t)| ≤
      (9 * ((3*K+1) * Lₑ / (2*√η) + L₀) + Lₚ) * |s-t| := by
  obtain ⟨hs₁, hs₂, hs₃⟩ := hg s hs
  obtain ⟨ht₁, ht₂, ht₃⟩ := hg t ht
  obtain ⟨ps₁, ps₂, ps₃⟩ := hp s hs
  obtain ⟨pt₁, pt₂, pt₃⟩ := hp t ht
  have h₁ := fill_lip hη hsmall hs₁ hs₂ ht₁ ht₂ ps₁ ps₂ ps₃ pt₁ pt₂ pt₃
  have h₂ := target_lip hη hsmall hk hK hs₁ hs₃ ht₁ ht₃
  have h₃ := h₂.trans (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (he s hs t ht) (by positivity)) (by positivity)) (hd s hs t ht))
  exact h₁.trans ((add_le_add (mul_le_mul_of_nonneg_left h₃ (by norm_num))
    (hp' s hs t ht)).trans (le_of_eq (by ring)))


end CriticalNS.Energy
