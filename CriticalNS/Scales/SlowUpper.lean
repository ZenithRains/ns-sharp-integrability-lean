module

public import CriticalNS.Scales.SlowPrefix
public import CriticalNS.Scales.SlowLower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 命题 4.2 上尾。所有时刻使用同一步，首个阈值同样与 t 无关。
将任意严格高于 3K/√(gK) 的系数保留至最终估计。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Slow

open MeasureTheory Filter
open scoped Real Topology

variable {N : ℕ} {d g K C H : ℝ} {w : ℕ → Velocity}

theorem upper_tail (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K)
    (h : SummableIn 2 w) (hC : 0 < C)
    (hi : ∀ᶠ n in atTop, ∀ t, (eLpNorm (w n t) 2 dx).toReal ≤
      C * √(B K N n * L d g K N n))
    (hw : ∀ n t x, ‖w n t x‖ ≤ C * (B K N n^2 / L d g K N n))
    (hH : 3*K < H*√(g*K)) :
    ∀ᶠ R : ℝ in atTop, ∀ t,
      R^3 * superlevel (limitField w t) R ≤ Real.exp (H * Tail.logWeight R) := by
  let q := ((2:ℝ)^K)^3
  let a := 2*prefixCost q C
  let J := (C+1)^2
  have hq := one_lt_pow₀ (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hK)
    (by decide : (3:ℕ) ≠ 0)
  have ha : 0 < a := mul_pos (by norm_num) (prefixCost_pos hq hC)
  have hj : 0 < J := by unfold J; positivity
  have hh : 0 < H := pos_of_mul_pos_left (lt_trans (by positivity) hH) (Real.sqrt_nonneg _)
  have hr := peak_tendsto hN ha hd hg hK
  have hb := cubic_below_succ hN ha (show 0 < 4*a*J by positivity) hd hg hK hH
  have he := (Real.tendsto_log_atTop.comp hr).eventually (eventually_ge_atTop 1)
  simp only [B_mul_L hN] at hi
  have ht := h.uniform_sq_tail hC.le (show C < C+1 by linarith)
    (Eventually.of_forall (δ_pos hd g K N)) (δ_ratio_zero hN hd hg hK) hi
  have hs := (tendsto_add_atTop_nat 1).eventually ht
  filter_upwards [eventual_between hr (hb.and (he.and hs))] with R hi'
  obtain ⟨n,⟨hn,hl,ht'⟩,h₀,h₁⟩ := hi'
  have hp := peak_pos hN ha hd g K n
  have hle := hn.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (weight_mono hp hl h₀) hh.le))
  intro t
  have hu := h.strong_two t
  refine le_trans ?_ hle
  refine cubic_upper_scale (hp.trans_le h₀) (L_pos hd hN g K (n+1))
    (B_pos hN K (n+1)) hj.le (hu.2.1.sub (hu.1 (n+1))) ?_ ?_ h₁
  · intro x
    exact (peak_prefix hN hd hg.le hK hC.le
      (fun i s y => (hw i s y).trans_eq (mul_div_assoc _ _ _).symm) n t x).trans
      (div_le_div_of_nonneg_right h₀ zero_le_two)
  · rw [B_mul_L hN]
    exact ht' t

theorem upper_sup (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K)
    (h : SummableIn 2 w) (hC : 0 < C)
    (hi : ∀ᶠ n in atTop, ∀ t, (eLpNorm (w n t) 2 dx).toReal ≤
      C * √(B K N n * L d g K N n))
    (hw : ∀ n t x, ‖w n t x‖ ≤ C * (B K N n^2 / L d g K N n))
    (hH : 3*K < H*√(g*K)) :
    ∀ᶠ R : ℝ in atTop,
      (⨆ t : ℝ, R^3 * superlevel (limitField w t) R) ≤ Real.exp (H * Tail.logWeight R) := by
  filter_upwards [upper_tail hN hd hg hK h hC hi hw hH] with R hR
  exact ciSup_le hR

end CriticalNS.Slow
