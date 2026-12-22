module

public import CriticalNS.Vortex.RadiusRate
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 第 5 节的能量开关。转接阈值为 2 和 5，两端的导数都为零，
在正区间保留 5/3 与固定光滑转接函数的导数界。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Scale

open Set Filter
open scoped Topology NNReal


open MeasureTheory
open Radial

theorem switch_rate {e θ : ℝ → ℝ} {m t v K : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (ht : HasDerivAt e v t) (hθ : Differentiable ℝ θ)
    (hd : ∀ r, |deriv θ r| ≤ K) (hz : ∀ r, r ≤ 0 ∨ 1 ≤ r → deriv θ r = 0) :
    let f := fun s => θ ((e s / m - 2)/3)
    DifferentiableAt ℝ f t ∧
    (e t ≤ 2*m ∨ 5*m ≤ e t → deriv f t = 0) ∧
    (0 < e t → |deriv f t| ≤ (5/3)*K*(|v|/e t)) := by
  intro f
  set r₀ : ℝ := (e t / m - 2) / 3
  have hg : HasDerivAt (fun s => (e s / m - 2) / 3) ((v / m) / 3) t := by
    exact ((ht.div_const m).sub_const 2).div_const 3
  have hf : HasDerivAt f (deriv θ r₀ * ((v / m) / 3)) t :=
    HasDerivAt.comp t (hθ r₀).hasDerivAt hg
  have hend : e t ≤ 2 * m ∨ 5 * m ≤ e t → deriv f t = 0 := by
    intro h
    rw [hf.deriv]
    have hr : r₀ ≤ 0 ∨ 1 ≤ r₀ := by
      rcases h with h1 | h2
      · left
        have : e t / m ≤ 2 := (div_le_iff₀ hm).mpr (by linarith)
        dsimp [r₀]; linarith
      · right
        have : 5 ≤ e t / m := (le_div_iff₀ hm).mpr (by linarith)
        dsimp [r₀]; linarith
    rw [hz r₀ hr, zero_mul]
  refine ⟨hf.differentiableAt, hend, ?_⟩
  intro he
  by_cases h5 : 5 * m ≤ e t
  · rw [hend (Or.inr h5), abs_zero]
    positivity
  · have h5' : e t < 5 * m := lt_of_not_ge h5
    rw [hf.deriv, abs_mul, abs_div, abs_div, abs_of_pos hm, abs_of_pos (by positivity : (0 : ℝ) < 3)]
    have h1 : |deriv θ r₀| * e t ≤ K * (5 * m) := by
      calc |deriv θ r₀| * e t
        _ ≤ K * e t := mul_le_mul_of_nonneg_right (hd r₀) he.le
        _ ≤ K * (5 * m) := mul_le_mul_of_nonneg_left h5'.le hK
    have h2 : |deriv θ r₀| * e t * |v| ≤ K * (5 * m) * |v| :=
      mul_le_mul_of_nonneg_right h1 (abs_nonneg v)
    field_simp
    linarith only [h2]


def switch (e : ℝ → ℝ) (m t : ℝ) := Real.smoothTransition ((e t / m - 2)/3)

theorem switch_mem (e : ℝ → ℝ) (m t : ℝ) : switch e m t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem switch_zero {e : ℝ → ℝ} {m t : ℝ} (hm : 0 < m) (ht : e t ≤ 2*m) :
    switch e m t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [(div_le_iff₀ hm).mpr ht])

theorem switch_one {e : ℝ → ℝ} {m t : ℝ} (hm : 0 < m) (ht : 5*m ≤ e t) :
    switch e m t = 1 := Real.smoothTransition.one_of_one_le (by linarith [(le_div_iff₀ hm).mpr ht])

theorem transition_flat (r : ℝ) (h : r ≤ 0 ∨ 1 ≤ r) : deriv Real.smoothTransition r = 0 := by
  rcases h with h|h
  · apply IsLocalMin.deriv_eq_zero
    exact Eventually.of_forall fun s => (Real.smoothTransition.zero_of_nonpos h).le.trans
      (Real.smoothTransition.nonneg s)
  · apply IsLocalMax.deriv_eq_zero
    exact Eventually.of_forall fun s => (Real.smoothTransition.le_one s).trans
      (Real.smoothTransition.one_of_one_le h).ge

theorem transition_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ r, |deriv Real.smoothTransition r| ≤ K := by
  obtain ⟨K,hK,h⟩ := Energy.transition_lip
  have hl : LipschitzWith ⟨K,hK⟩ (Real.smoothTransition : ℝ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun s t => by rw [Real.dist_eq,Real.dist_eq]; exact h s t
  exact ⟨K,hK,fun r => by rw [← Real.norm_eq_abs]; exact norm_deriv_le_of_lipschitz hl⟩


variable {b a c t m : ℝ} {E : ℝ → ℝ} {K : ℝ≥0}

theorem switch_sq (he : ∀ s, 0 ≤ E s) (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (m : ℝ) :
    switch (energyTime E b a) m =
      switch (fun t => shellRadius E c b a t ^ 2) (c^2*b^2/a * m) := by
  funext t
  rw [switch,switch,shellRadius_sq_energy he ha,
    mul_div_mul_left _ _ (by positivity : c^2*b^2/a ≠ 0)]

theorem switch_lip {e : ℝ → ℝ} {L H : ℝ} (hm : 0 < m)
    (hH : 0 ≤ H) (ht : ∀ s t, |Real.smoothTransition s - Real.smoothTransition t| ≤ H * |s-t|)
    (he : ∀ s t, |e s - e t| ≤ L * |s-t|) (s t : ℝ) :
    |switch e m s - switch e m t| ≤ H * L / (3*m) * |s-t| := by
  unfold switch
  refine (ht _ _).trans ?_
  rw [← sub_div,sub_sub_sub_cancel_right,← sub_div,abs_div,abs_div,
    abs_of_pos hm,abs_of_pos (by norm_num : (0:ℝ)<3)]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (he s t) hm.le) (by norm_num : (0:ℝ) ≤ 3)) hH).trans_eq ?_
  ring

theorem shell_switch_rate (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith K E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hm : 0 < m) :
    ∃ H : ℝ, 0 ≤ H ∧
      let e := energyTime E b a
      let R := shellRadius E c b a
      ∀ᵐ t, DifferentiableAt ℝ (switch e m) t ∧
        (e t ≤ 2*m ∨ 5*m ≤ e t → deriv (switch e m) t = 0) ∧
        (2*m < e t → |deriv (switch e m) t| + |deriv R t| / R t ≤
          (5/3*H + 1/2) * (c^2 * b^(-(1/2:ℝ)) * K / R t^2)) := by
  obtain ⟨H,hH,hh⟩ := transition_bound
  refine ⟨H,hH,?_⟩
  intro e R
  let L : ℝ≥0 := ⟨c^2 * b^(-(1/2:ℝ)) * K, by positivity⟩
  have hl : LipschitzWith L (fun t => R t ^ 2) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.dist_eq,Real.dist_eq]
    exact shellRadius_sq_lip he hK hb ha c s t
  have hw : 0 < c^2*b^2/a := by positivity
  unfold e
  rw [switch_sq he hc hb ha m]
  filter_upwards [hl.ae_differentiableAt_real, shellRadius_rate he hK hc hb ha] with t ht hr
  have h := switch_rate (mul_pos hw hm) hH ht.hasDerivAt
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero) hh transition_flat
  refine ⟨h.1,?_,?_⟩
  · intro hx
    apply h.2.1
    rw [shellRadius_sq_energy he ha]
    rcases hx with hx|hx
    · exact Or.inl ((mul_le_mul_of_nonneg_left hx hw.le).trans_eq (by ring))
    · exact Or.inr (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hx hw.le))
  · intro hx
    have hpos : 0 < R t ^ 2 := by
      rw [shellRadius_sq_energy he ha]
      exact mul_pos hw (by linarith)
    have ht' : 0 < R t := lt_of_le_of_ne (shellRadius_nonneg hc.le hb ha E _) fun h₀ =>
      hpos.ne' (by rw [show R t = 0 from h₀.symm];norm_num)
    have hv := norm_deriv_le_of_lipschitz (x₀ := t) hl
    rw [Real.norm_eq_abs] at hv
    change |deriv (fun y => R y^2) t| ≤ c^2 * b^(-(1/2:ℝ)) * K at hv
    refine (add_le_add ((h.2.2 hpos).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hv hpos.le) (by positivity))) (hr ht').2).trans_eq ?_
    dsimp only [R]
    ring


end CriticalNS.Scale
