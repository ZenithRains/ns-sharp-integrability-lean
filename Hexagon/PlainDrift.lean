module

public import Hexagon.PlainBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 修正场的联合缩放，保留速度、梯度各自的精确系数和有限层之和。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

open scoped NNReal Classical

variable {n N : ℕ} {c C d b l t : ℝ} {w : Fin n → SavedWave}
    {Z : Fin n → Velocity} {V : Velocity}

abbrev correction (Z : Fin n → Velocity) (d : ℝ) (N : ℕ) :=
  Prior.corrections Pace.cubic Z d γ₁ N

theorem GoodCorrection.pull_joint {Y : Velocity} {j : ℕ}
    (h : GoodCorrection (1/L d γ₁ N j) Y) (hd : 0 < d) (hj : j ≤ n)
    (t : ℝ) (x y : Torus) :
    let v := Prior.pullOld Pace.cubic d γ₁ N n j Y t
    let α := Prior.factor Pace.cubic d γ₁ N n j
    let r := L d γ₁ N j / L d γ₁ N n
    let s := scaledTime d N n j t
    ‖v x‖ + ‖spatialGradient (1/L d γ₁ N n) v y‖ =
      α * ‖Y s x‖ + α/r * ‖spatialGradient (1/L d γ₁ N j) (Y s) y‖ ∧
    ‖v x‖ + ‖spatialGradient (1/L d γ₁ N n) v y‖ ≤ α := by
  intro v α r s
  have hn := L_pos hd γ₁ N n
  have h₀ := L_pos hd γ₁ N j
  have ha : 0 < α := div_pos (U_pos (B_pos N j) h₀) (U_pos (B_pos N n) hn)
  have hr : 1 ≤ r := (one_le_div hn).mpr (L_antitone hd γ₁_pos.le N hj)
  have h₁ : ‖v x‖ = α * ‖Y s x‖ := by
    change ‖α • Y s x‖ = _
    rw [norm_smul,Real.norm_of_nonneg ha.le]
  have h₂ : spatialGradient (1/L d γ₁ N n) v y = (α/r) •
      spatialGradient (1/L d γ₁ N j) (Y s) y :=
    Prior.old_gradient Pace.cubic (N := N) (n := n) (j := j) (g := γ₁)
      (Z := Y) (t := t) (h.smooth _) hd y
  rw [h₁,h₂,norm_smul,Real.norm_of_nonneg (div_pos ha (zero_lt_one.trans_le hr)).le]
  refine ⟨rfl,le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_self ha.le hr) (norm_nonneg _))) ?_⟩
  rw [← mul_add]
  exact mul_le_of_le_one_right ha.le (h.bound _ _ _)

theorem History.correction_smooth (h : History w Z d c C N V) (t : ℝ) :
    SmoothSlice (correction Z d N t) :=
  smoothSlice_sum _ fun j _ => ((h.good j).smooth _).smul _

theorem History.correction_joint (h : History w Z d c C N V) (hd : 0 < d)
    (t : ℝ) (x y : Torus) :
    ‖correction Z d N t x‖ + ‖spatialGradient (1/L d γ₁ N n) (correction Z d N t) y‖ ≤
      ∑ j : Fin n, Prior.factor Pace.cubic d γ₁ N n j := by
  have hs (j : Fin n) (_ : j ∈ (Finset.univ : Finset (Fin n))) :
      SmoothSlice (Prior.pullOld Pace.cubic d γ₁ N n j (Z j) t) :=
    ((h.good j).smooth _).smul _
  rw [correction,Prior.corrections,spatialGradient_finset hs,Finset.sum_apply,Finset.sum_apply]
  apply (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => ((h.good j).pull_joint hd j.isLt.le t x y).2

theorem History.correction_tail (h : History w Z d c C N V) (hd : 0 < d)
    (t : ℝ) (x y : Torus) :
    ‖correction Z d N t x‖ + ‖spatialGradient (1/L d γ₁ N n) (correction Z d N t) y‖ ≤
      1 - B N 0/B N n := by
  apply (h.correction_joint hd t x y).trans
  rw [Fin.sum_univ_eq_sum_range (fun j => Prior.factor Pace.cubic d γ₁ N n j)]
  refine (Finset.sum_le_sum (fun j hj => ?_)).trans (earlier_ratio_precise N n)
  have h₀ := earlier_jet (N := N) hd γ₁_pos.le (Finset.mem_range.mp hj).le 0
  have h₁ := h₀.2.1.trans h₀.2.2
  rw [pow_zero,div_one] at h₁
  exact h₁

def drift (w : Fin n → SavedWave) (Z : Fin n → Velocity) (d : ℝ) (N : ℕ) (t : ℝ) :=
  correction Z d N t + broadField w d N t

theorem History.split (h : History w Z d c C N V) (hd : 0 < d) (t : ℝ) :
    rescaledVelocity (B N n) (L d γ₁ N n) V t =
      drift w Z d N t + smallField w d N t := by
  have hu (j : Fin n) :
      rescaledVelocity (B N n) (L d γ₁ N n) (increment d N j (w j) (Z j)) t =
        Prior.pullOld Pace.cubic d γ₁ N n j (Z j) t + Prior.factor Pace.cubic d γ₁ N n j •
          (w j).wave (B N j) (L d γ₁ N j) (scaledTime d N n j t) := by
    have he := Prior.rescale_restore Pace.cubic d γ₁ N n j
      (Z j + (w j).wave (B N j) (L d γ₁ N j))
    exact (congrFun he t).trans (smul_add _ _ _)
  rw [h.sum,drift,add_assoc,← wave_split w hd N t,correction,Prior.corrections,
    ← Finset.sum_add_distrib]
  simp only [rescaledVelocity,Finset.sum_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun j _ => hu j)

theorem History.drift_eq (h : History w Z d c C N V) (hd : 0 < d) :
    drift w Z d N = rescaledVelocity (B N n) (L d γ₁ N n) V - smallField w d N := by
  funext t
  rw [Pi.sub_apply,h.split hd,add_sub_cancel_right]

theorem History.drift_joint (h : History w Z d c C N V) (hd : 0 < d)
    (hc : 0 < c) (hs : Short d C N) (t : ℝ) (x y : Torus) :
    let v := drift w Z d N t
    ‖v x‖ + ‖spatialGradient (1/L d γ₁ N n) v y‖ ≤
      (1-B N 0/B N n) + (wideValue c C * B N n^((19/20:ℝ)) +
        wideGradient c C * B N n^((7/5:ℝ))) := by
  have hw := h.valid.broad hd hc hs t
  dsimp only [drift]
  rw [Pi.add_apply,Prior.grad_add (h.correction_smooth t) hw.1]
  apply (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
  rw [add_add_add_comm]
  exact add_le_add (h.correction_tail hd t x y) (add_le_add (hw.2.2 x).1 (hw.2.2 y).2)

theorem History.drift_good (h : History w Z d c C N V) (hd : 0 < d) (hc : 0 < c)
    (hC : 0 < C) (hs : Short d C N) (hcont : Continuous (Function.uncurry V))
    (hsm : ∀ t, SmoothSlice (V t)) (hdiv : ∀ t, divergenceX (V t) = 0) :
    let v := drift w Z d N
    (∀ p, Continuous (fun t => v t p)) ∧ (∀ t, SmoothSlice (v t) ∧ divergenceX (v t) = 0) ∧
    (∀ t x, ‖v t x‖ ≤ (1 + wideValue c C) * B N n^((19/20:ℝ))) ∧
    (∀ t x, ‖spatialGradient (1/L d γ₁ N n) (v t) x‖ ≤
      (1 + wideGradient c C) * B N n^((7/5:ℝ))) := by
  have h₀ (t : ℝ) (x : Torus) :=
    (h.correction_tail hd t x x).trans (sub_le_self _ (div_pos (B_pos _ _) (B_pos _ _)).le)
  refine ⟨?_,?_,?_,?_⟩
  · intro p
    rw [h.drift_eq hd]
    have hf : Continuous (fun t => V (timeUnit (B N n) (L d γ₁ N n)*t) p) :=
      hcont.comp ((continuous_const.mul continuous_id).prodMk continuous_const)
    exact (hf.const_smul (U (B N n) (L d γ₁ N n))⁻¹).sub
      (h.valid.small_continuous hd hc hC hs p)
  · intro t
    obtain ⟨hw,hw'⟩ := h.valid.narrow hd hc hs t
    rw [h.drift_eq hd,Pi.sub_apply,rescaledVelocity]
    refine ⟨((hsm _).smul _).sub hw,?_⟩
    rw [divergenceX_sub ((hsm _).smul _) hw,divergenceX_smul (hsm _),hdiv,hw']
    simp
    rfl
  · intro t x
    rw [drift,Pi.add_apply,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((le_add_of_nonneg_right (norm_nonneg _)).trans
        ((h₀ t x).trans (Real.one_le_rpow (B_ge_one _ _) (by norm_num))))
      ((h.valid.broad hd hc hs t).2.2 x).1)
  intro t x
  have hw := h.valid.broad hd hc hs t
  rw [drift,Prior.grad_add (h.correction_smooth t) hw.1,add_mul,one_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((le_add_of_nonneg_left (norm_nonneg _)).trans
      ((h₀ t x).trans (Real.one_le_rpow (B_ge_one _ _) (by norm_num))))
    (hw.2.2 x).2)

end Hexagon.Positive.Plain
