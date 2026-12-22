module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Scales.BandDepth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 比较两种频率的盒长、时间格距和总频带数。四次上界只用于允许该损失的项。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Pace

open Scale Filter
open scoped Real Topology

open CriticalNS.Fourier
variable (pace : Pace) {N n : ℕ} {d g : ℝ} {q : ℝ} {k : ℕ}

theorem log_spacing_lower (hd : 0 < d) (hg : 0 ≤ g) (N n : ℕ) :
    2 * Real.log d - 2*g*(P (m N n)-P N) - 4 * m N n ^ 3 ≤
      Real.log (spacing (pace.B N n) (pace.δ d g N n)) := by
  rw [← Scale.log_spacing hd]
  apply Real.log_le_log (spacing_pos (Scale.B_pos N n) (Scale.δ_pos hd _ _ _))
  exact div_le_div₀ (sq_nonneg _)
    (pow_le_pow_left₀ (Scale.δ_pos hd _ _ _).le (pace.δ_ge hd hg N n) 2)
    (pow_pos (pace.B_pos _ _) 4) (pow_le_pow_left₀ (pace.B_pos _ _).le (pace.B_le N n) 4)

theorem depth_le (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q) (hm : 1 ≤ m N n)
    (hlo : η (pace.B N n) q ≤ (1/pace.L d g N n)/2^k) :
    (k : ℝ) + 1 ≤ depthCost d g q * m N n ^ 4 := by
  apply Scale.depth_le hd hg hq hm
  exact (Real.rpow_le_rpow_of_nonpos (pace.B_pos N n) (pace.B_le N n)
    (neg_nonpos.mpr hq)).trans (hlo.trans
      (div_le_div_of_nonneg_right
        (one_div_le_one_div_of_le (Scale.L_pos hd g N n) (pace.L_ge hd hg N n)) (by positivity)))

theorem eventual_depth (hd : 0 < d) (hg : 0 ≤ g) (hq : 0 ≤ q) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∃ k : ℕ, η (pace.B N n) q ≤ (1/pace.L d g N n)/2^k ∧
      (1/pace.L d g N n)/2^k < 2*η (pace.B N n) q ∧
      (k : ℝ) + 1 ≤ depthCost d g q * m N n ^ 4 := by
  filter_upwards [eventually_m (eventually_ge_atTop (1:ℝ)), pace.eventually_B (eventually_ge_atTop d)]
    with N hm hb
  intro n
  have hl : pace.L d g N n ≤ 1 := (div_le_one (pace.B_pos N n)).mpr ((pace.δ_le_start hd hg N n).trans (hb n))
  have hh := (η_le_one (pace.B_ge_one N n) hq).trans ((one_le_div (pace.L_pos hd g N n)).mpr hl)
  obtain ⟨r, _, k, hk, hk', he⟩ := exists_dyadic_cutoff (η_pos (pace.B_pos N n) q) hh
  have he' : r = (1/pace.L d g N n)/2^k := (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans he)
  subst r
  exact ⟨k,hk,hk',pace.depth_le hd hg hq (hm n) hk⟩

end CriticalNS.Pace
