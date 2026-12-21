module

public import Hexagon.Units
public import Hexagon.TailGrowth
public import Hexagon.SlowSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 满幅短轨道的物理尺度。量纲恒等式与实际脉冲剖面的积分估计分开陈述。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Scale

open Filter
open scoped Topology Real

variable {b l d g K : ℝ} {N : ℕ}

theorem physical_window (hb : 0 < b) (hl : 0 < l) :
    τ b * timeUnit b l = l^2/b^2 := by
  rw [time_spacing hb hl,spacing]
  field_simp

theorem full_pulse_scales (hb : 0 < b) (hl : 0 < l) :
    let r := l/b
    let A := U b l * (τ b)⁻¹
    let T := τ b * timeUnit b l
    A = b^2/l ∧ T = l^2/b^2 ∧ A*T = l ∧ A^2*r^3 = b*l ∧
      A*r = b ∧ A/T*r^3 = b ∧ A*r^3 = l^2/b := by
  dsimp only
  rw [U_peak hb,physical_window hb hl]
  exact ⟨rfl,rfl,by field_simp,by field_simp,by field_simp,by field_simp,by field_simp⟩

/-- 对固定物理轨道长度的无量纲振幅、半径和窗长乘子保留具体依赖。 -/
theorem physical_multipliers (hb : 0 < b) (hl : 0 < l) (a r t : ℝ) :
    let R := r*(l/b)
    let A := a*(b^2/l)
    let T := t*(l^2/b^2)
    A*T = a*t*l ∧ A^2*R^3 = a^2*r^3*(b*l) ∧
      A*R = a*r*b ∧ A/T*R^3 = a/t*r^3*b := by
  dsimp only
  refine ⟨by field_simp,by field_simp,by field_simp,?_⟩
  rw [div_mul_eq_div_div]
  field_simp

theorem quartic_n (hd : 0 < d) (g : ℝ) (N : ℕ) :
    Tendsto (fun n : ℕ => Real.log (1/L d g N n)/(n:ℝ)^4) atTop (𝓝 (g/4)) := by
  have h := (Tail.quartic_domain hd g N).mul ((Slow.m_div_n N).pow 4)
  rw [one_pow,mul_one] at h
  refine h.congr' ?_
  filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 0)] with n hn
  rw [div_pow]
  exact div_mul_div_cancel₀ (pow_ne_zero 4 hn.ne')

theorem cubic_log_ratio (hd : 0 < d) (hg : 0 < g) (N : ℕ) :
    Tendsto (fun n => m N n * Real.log (B N n) / Real.log (1/L d g N n))
      atTop (𝓝 (4/g)) := by
  have h := (Tail.quartic_domain hd g N).inv₀ (by positivity)
  rw [inv_div] at h
  refine h.congr fun n => ?_
  rw [B,Real.log_exp,inv_div]
  ring

theorem slow_log_ratio (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K) :
    Tendsto (fun n => m N n * Real.log (Slow.B K N n) / Real.log (1/Slow.L d g K N n))
      atTop (𝓝 (2/g)) := by
  have h := (Slow.log_B_m hN K).div (Slow.log_domain_m hN hd g K) (by positivity)
  rw [show K / (g*K/2) = 2/g by field_simp] at h
  refine h.congr' ?_
  filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 1)] with n hn
  have h₁ := Real.log_pos hn
  have h₂ := zero_lt_one.trans hn
  simp only [Pi.div_apply]
  rw [show Real.log (Slow.B K N n)/(m N n * Real.log (m N n)) =
        m N n * Real.log (Slow.B K N n)/(m N n^2*Real.log (m N n)) by field_simp]
  exact div_div_div_cancel_right₀ (by positivity) _ _

theorem lower_order {u v : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n => m N n * u n / v n) atTop (𝓝 c)) :
    Tendsto (fun n => u n / v n) atTop (𝓝 0) := by
  refine (h.div_atTop (m_tendsto N)).congr' ?_
  filter_upwards [(m_tendsto N).eventually (eventually_gt_atTop 0)] with n hn
  rw [div_right_comm,mul_div_cancel_left₀ _ hn.ne']

theorem little_order {u v : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n => m N n * u n / v n) atTop (𝓝 c)) :
    Asymptotics.IsLittleO atTop u v := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr (lower_order h)
  filter_upwards [h.eventually (lt_mem_nhds hc)] with n hn
  intro hv
  rw [hv,div_zero] at hn
  exact (lt_irrefl _ hn).elim

theorem cubic_order (hd : 0 < d) (hg : 0 < g) (N : ℕ) :
    Asymptotics.IsLittleO atTop (fun n => Real.log (B N n))
      (fun n => Real.log (1/L d g N n)) :=
  little_order (by positivity) (cubic_log_ratio hd hg N)

theorem slow_order (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K) :
    Asymptotics.IsLittleO atTop (fun n => Real.log (Slow.B K N n))
      (fun n => Real.log (1/Slow.L d g K N n)) :=
  little_order (by positivity) (slow_log_ratio hN hd hg hK)

end Hexagon.Scale
