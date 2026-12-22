module

public import CriticalNS.Scales.SlowPeak
public import CriticalNS.Scales.Closure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 仅用 L² 增量得到关于时间一致的误差，并将正能量时刻的峰值转为命题 4.2 的下界。
起始步及子列允许依赖该时刻。 -/
@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Filter
open scoped Real Topology

variable {w : ℕ → Velocity} {C A : ℝ}

theorem SummableIn.uniform_sq_tail {δ : ℕ → ℝ} (h : SummableIn 2 w)
    (hC : 0 ≤ C) (hA : C < A) (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hr : Tendsto (fun n => δ (n+1)/δ n) atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, ∀ t, (eLpNorm (w n t) 2 dx).toReal ≤ C * √(δ n)) :
    ∀ᶠ n in atTop, ∀ t, sqError (limitField w t) (approx w n t) ≤ A^2 * δ n := by
  have ha := hC.trans_lt hA
  have hp := sub_pos.mpr hA
  have hb : ∀ᶠ n in atTop, A * √(δ (n+1)) ≤ (A-C) * √(δ n) := by
    filter_upwards [hδ,hr.eventually (gt_mem_nhds
      (show 0 < ((A-C)/A)^2 by positivity))] with n hn hx
    rw [← le_div_iff₀' ha, ← div_mul_eq_mul_div]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hn.le]
    exact ((div_lt_iff₀ hn).mp hx).le
  filter_upwards [hδ,eventually_forall_ge_atTop.mpr (hb.and hi)] with n hn he
  intro t
  have ht := h.strong_two t
  rw [sqError_eq_dist_sq ht.2.1 (ht.1 n)]
  have hh : dist ((ht.1 n).toLp (approx w n t)) (ht.2.1.toLp (limitField w t)) ≤
      A * √(δ n) := by
    refine dist_le_remaining (n:=n) (w := fun k => A * √(δ k)) ht.tendsto
      (fun k _ => by positivity) ?_
    intro k hk
    rw [approx_dist h k t]
    linarith only [(he k hk).1,(he k hk).2 t]
  exact (pow_le_pow_left₀ dist_nonneg hh 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hn.le])

namespace Slow

variable {N : ℕ} {d g K c t : ℝ}

theorem lower_peak (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K)
    (h : SummableIn 2 w) (hC : 0 ≤ C)
    (hi : ∀ᶠ n in atTop, ∀ t, (eLpNorm (w n t) 2 dx).toReal ≤
      C * √(B K N n * L d g K N n))
    (hp : HasPeaks (B K N) (L d g K N) w t) (hc : c*√(g*K) < 3*K) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      let R := peak a d g K N n
      Real.exp (c * Tail.logWeight R) ≤ R^3 * superlevel (limitField w t) R := by
  obtain ⟨a,b,ha,hb,hpeak⟩ := hp
  refine ⟨a,ha,?_⟩
  simp only [B_mul_L hN] at hi
  have ht := h.relative_tail hC (Eventually.of_forall (δ_pos hd g K N))
    (δ_ratio_zero hN hd hg hK) hi t
  have he := ht.eventually (gt_mem_nhds (show (0:ℝ) < 2*a^2*b by positivity))
  have hf := h.strong_two t
  filter_upwards [he,hpeak,cubic_above hN ha (show 0 < a^3*b/2 by positivity) hd hg hK hc]
    with n hn hp' hl
  obtain ⟨s,hm,hx⟩ := hp'
  refine hl.trans (cubic_lower ha (B_pos hN K n) (L_pos hd hN g K n)
    (hf.2.1.sub (hf.1 (n+1))) hx hm ?_)
  rw [B_mul_L hN]
  exact ((div_lt_iff₀ (δ_pos hd g K N n)).mp hn).le

theorem lower_tail (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K)
    (h : SummableIn 2 w) (hC : 0 ≤ C)
    (hi : ∀ᶠ n in atTop, ∀ t, (eLpNorm (w n t) 2 dx).toReal ≤
      C * √(B K N n * L d g K N n))
    (hp : HasPeaks (B K N) (L d g K N) w t) (hc : c*√(g*K) < 3*K) :
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ j : ℕ, 0 < r j ∧
      Real.exp (c * Tail.logWeight (r j)) ≤ (r j)^3 * superlevel (limitField w t) (r j) := by
  obtain ⟨a,ha,hh⟩ := lower_peak hN hd hg hK h hC hi hp hc
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hh
  exact ⟨fun j => peak a d g K N (j+n₀),
    (peak_tendsto hN ha hd hg hK).comp (tendsto_add_atTop_nat n₀),
    fun j => ⟨peak_pos hN ha hd g K _,hn₀ _ (Nat.le_add_left n₀ j)⟩⟩

end Slow

end CriticalNS
