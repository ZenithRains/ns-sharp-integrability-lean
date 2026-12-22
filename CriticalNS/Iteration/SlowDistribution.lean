module

public import CriticalNS.Iteration.SlowSeries
public import CriticalNS.Scales.SlowUpper
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! 命题 4.2 的分布结论，输入与极限场共用一组实尺度增量。
c、H 可取为 3K/√(gK) 两侧的任意正数。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Slow

open Scale Filter CriticalNS.Scheme
open scoped Real Topology

variable {N : ℕ} {d g K C c H : ℝ} {w : ℕ → Velocity} {E : ℝ → ℝ}

def tailCoefficient (g K : ℝ) := 3*K/√(g*K)

theorem tailCoefficient_pos (hg : 0 < g) (hK : 0 < K) : 0 < tailCoefficient g K := by
  unfold tailCoefficient
  positivity

theorem tails (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K) (hC : 0 < C)
    (h : ∀ n, IncrementBounds C (B K N n) (L d g K N n) (m N n) (w n))
    (hs : ∀ t, 0 < E t → HasPeaks (B K N) (L d g K N) w t)
    (hc : c < tailCoefficient g K) (hH : tailCoefficient g K < H) :
    (∀ᶠ R : ℝ in atTop, ∀ t,
      R^3 * superlevel (limitField w t) R ≤ Real.exp (H * Tail.logWeight R)) ∧
    ∀ t, 0 < E t → ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ j : ℕ, 0 < r j ∧
      Real.exp (c * Tail.logWeight (r j)) ≤ (r j)^3 * superlevel (limitField w t) (r j) := by
  have hh := summable_velocity hN hd hg hK hC h 2 le_rfl (by norm_num)
  have hi := Eventually.of_forall (f:=atTop) (fun n => (h n).two)
  have hp := Real.sqrt_pos.mpr (mul_pos hg hK)
  exact ⟨upper_tail hN hd hg hK hh hC hi (fun n => (h n).top) ((div_lt_iff₀ hp).mp hH),
    fun t ht => lower_tail hN hd hg hK hh hC.le hi (hs t ht) ((lt_div_iff₀ hp).mp hc)⟩

/-- 英文稿原式。两常数在选择时刻以前固定，子列可以依赖时刻。 -/
theorem distribution (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 < g) (hK : 0 < K) (hC : 0 < C)
    (h : ∀ n, IncrementBounds C (B K N n) (L d g K N n) (m N n) (w n))
    (hs : ∀ t, 0 < E t → HasPeaks (B K N) (L d g K N) w t) :
    ∃ c H : ℝ, 0 < c ∧ c < H ∧
      (∀ᶠ R : ℝ in atTop,
        (⨆ t : ℝ, R^3 * superlevel (limitField w t) R) ≤
          Real.exp (H * √(Real.log R * Real.log (Real.log R)))) ∧
      ∀ t, 0 < E t → ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ j : ℕ, 0 < r j ∧
        Real.exp (c * √(Real.log (r j) * Real.log (Real.log (r j)))) ≤
          (r j)^3 * superlevel (limitField w t) (r j) := by
  have hp := tailCoefficient_pos hg hK
  obtain ⟨hu,hl⟩ := tails hN hd hg hK hC h hs (half_lt_self hp)
    (show tailCoefficient g K < 2*tailCoefficient g K by linarith)
  refine ⟨tailCoefficient g K/2, 2*tailCoefficient g K, half_pos hp, by linarith,?_,hl⟩
  filter_upwards [hu] with R hR
  exact ciSup_le hR

end CriticalNS.Slow
