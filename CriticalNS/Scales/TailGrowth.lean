module

public import CriticalNS.Scales.TailSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 具有共同增长尺度 X 的增量级数。允许任意实幂 k、a，
正则性来自 θ>0 且 log(1/L)/X 的极限为正。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Tail

open Scale Filter
open scoped Real Topology

variable {N : ℕ} {k a θ H : ℝ} {b l X : ℕ → ℝ}

theorem gain_log_limit (hb : ∀ n, 0 < b n) (hl : ∀ n, 0 < l n)
    (h₁ : Tendsto (fun n => Real.log (b n)/X n) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => Real.log (1/l n)/X n) atTop (𝓝 H)) (a θ : ℝ) :
    Tendsto (fun n => Real.log ((b n)^a * (l n)^θ) / X n) atTop (𝓝 (-(θ*H))) := by
  have h := (h₁.const_mul a).sub (h₂.const_mul θ)
  rw [mul_zero,zero_sub] at h
  refine h.congr fun n => ?_
  rw [Real.log_mul (Real.rpow_pos_of_pos (hb n) _).ne' (Real.rpow_pos_of_pos (hl n) _).ne',
    Real.log_rpow (hb n),Real.log_rpow (hl n),one_div,Real.log_inv,neg_div,
    mul_neg,sub_neg_eq_add,← mul_div_assoc,← mul_div_assoc,add_div]

theorem gain_decay (hb : ∀ n, 0 < b n) (hl : ∀ n, 0 < l n)
    (hX : ∀ᶠ n in atTop, 0 < X n)
    (h₀ : Tendsto (fun n => m N n/X n) atTop (𝓝 0))
    (h₁ : Tendsto (fun n => Real.log (b n)/X n) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => Real.log (1/l n)/X n) atTop (𝓝 H))
    (hH : 0 < H) (a : ℝ) (hθ : 0 < θ) (σ : ℝ) :
    ∀ᶠ n in atTop, (b n)^a * (l n)^θ ≤ Real.exp (-σ * m N n) := by
  have hr := h₀.const_mul (-σ)
  rw [mul_zero] at hr
  have ht := (gain_log_limit hb hl h₁ h₂ a θ).eventually_lt hr
    (neg_neg_of_pos (mul_pos hθ hH))
  filter_upwards [ht,hX] with n hn hx
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hx] at hn
  have hbn := hb n
  have hln := hl n
  exact ((Real.log_lt_iff_lt_exp (by positivity)).mp hn).le

theorem growth_summable (hN : 1 ≤ N) (hb : ∀ n, 0 < b n) (hl : ∀ n, 0 < l n)
    (hX : ∀ᶠ n in atTop, 0 < X n)
    (h₀ : Tendsto (fun n => m N n/X n) atTop (𝓝 0))
    (h₁ : Tendsto (fun n => Real.log (b n)/X n) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => Real.log (1/l n)/X n) atTop (𝓝 H))
    (hH : 0 < H) (k a : ℝ) (hθ : 0 < θ) :
    Summable (fun n => m N n ^ k * ((b n)^a * (l n)^θ)) := by
  refine Summable.of_norm_bounded_eventually_nat (polyWeight_summable hN k zero_lt_one) ?_
  filter_upwards [gain_decay hb hl hX h₀ h₁ h₂ hH a hθ 1] with n hn
  have hm := m_nonneg N n
  have hbn := hb n
  have hln := hl n
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

theorem quartic_domain {d : ℝ} (hd : 0 < d) (g : ℝ) (N : ℕ) :
    Tendsto (fun n => Real.log (1/L d g N n)/m N n^4) atTop (𝓝 (g/4)) := by
  have h := (m_tendsto N).inv_tendsto_atTop
  have ht := (h.sub ((h.pow 4).const_mul (Real.log d))).add
    (((((tendsto_const_nhds (x:=(1:ℝ))).sub h).pow 2).div_const 4).sub
      ((h.pow 4).const_mul (P N)) |>.const_mul g)
  have he : (0:ℝ) - Real.log d * 0^4 + g*((1-0)^2/4 - P N*0^4) = g/4 := by ring
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 0)] with n hn
  rw [log_domain hd, Pi.inv_apply]
  unfold P
  field_simp
  ring

theorem quartic_summable {d g : ℝ} (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g)
    (k a : ℝ) (hθ : 0 < θ) :
    Summable (fun n => m N n^k * gain d g a θ N n) := by
  have hm := (m_tendsto N).inv_tendsto_atTop
  refine growth_summable hN (B_pos N) (L_pos hd g N) ?_ ?_ ?_
    (quartic_domain hd g N) (by positivity) k a hθ
  · exact Eventually.of_forall fun n => pow_pos (zero_lt_one.trans_le (m_ge_one hN n)) _
  · have ht := hm.pow 3
    rw [zero_pow (by decide : (3:ℕ) ≠ 0)] at ht
    refine ht.congr fun n => ?_
    have hx := zero_lt_one.trans_le (m_ge_one hN n)
    rw [Pi.inv_apply]
    field_simp
  · refine hm.congr fun n => ?_
    have hx := zero_lt_one.trans_le (m_ge_one hN n)
    rw [B,Real.log_exp,Pi.inv_apply]
    field_simp

end CriticalNS.Tail
