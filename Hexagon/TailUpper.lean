module

public import Hexagon.TailMoment
public import Hexagon.TailLog
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 从端点附近的 Lᵖ 界到显式分布函数。时间指标任意，取值只依赖阈值。
在 s=3 时使用原陈述的严格超水平集，在 s=3/2 时适用于梯度或旋度。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Tail

open MeasureTheory Filter
open scoped ENNReal Real Topology

variable {X F ι : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
  {μ : Measure X} [IsFiniteMeasure μ] {u : ι → X → F} {A C s κ B : ℝ}

theorem eventual_log_tail (hs : 0 < s) (hA : 0 ≤ A) (hC : 1 ≤ C) (hκ : 0 < κ)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ t,
      MemLp (u t) (ENNReal.ofReal (s-ε)) μ ∧
      (eLpNorm (u t) (ENNReal.ofReal (s-ε)) μ).toReal ≤
        C * Real.exp (A * (Real.log (ε⁻¹) / ε))) :
    ∀ᶠ R : ℝ in atTop, ∀ t,
      R^s * μ.real {x | R < ‖u t x‖} ≤
        C^s * Real.exp ((κ + s*A/(2*κ)) * logWeight R) := by
  have ht := Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (eventually_gt_atTop 1),
    (ht.comp ht).eventually (eventually_ge_atTop (κ⁻¹^2)),
    logGap_small hκ hs,logGap_small hκ zero_lt_one,(logGap_tendsto_right hκ).eventually h]
    with R hr hx hy he he' hh
  intro t
  obtain ⟨hf,hf'⟩ := hh t
  have hp := logGap_price_le hκ hx hy
  have hg := mul_nonneg hA (div_nonneg
    (Real.log_nonneg ((one_le_inv₀ he.1).mpr he'.2.le)) he.1.le)
  refine (level_lp hr he.1.le (sub_pos.mpr he.2) hC hg hf hf').trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (Real.rpow_nonneg (zero_le_one.trans hC) _))
  rw [(logGap_mul κ hx).1]
  exact (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hA) hs.le)
    le_rfl).trans_eq (by ring)

theorem log_tail (hs : 0 < s) (hA : 0 < A) (hC : 1 ≤ C)
    (hB : √(2*(s*A)) < B)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ t,
      MemLp (u t) (ENNReal.ofReal (s-ε)) μ ∧
      (eLpNorm (u t) (ENNReal.ofReal (s-ε)) μ).toReal ≤
        C * Real.exp (A * (Real.log (ε⁻¹) / ε))) :
    ∀ᶠ R : ℝ in atTop, ∀ t,
      R^s * μ.real {x | R < ‖u t x‖} ≤ Real.exp (B * logWeight R) := by
  obtain ⟨hk,he,_⟩ := logGap_optimized (mul_pos hs hA)
  filter_upwards [eventual_log_tail hs hA.le hC hk h,
    eventual_absorb (C := C^s) logWeight_tendsto (he.trans_lt hB)] with R hu hR
  exact fun t => (hu t).trans hR

theorem velocity_tail {v : Velocity} (hA : 0 < A) (hC : 1 ≤ C)
    (hB : √(2*(3*A)) < B)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ t,
      MemLp (v t) (ENNReal.ofReal (3-ε)) dx ∧
      (eLpNorm (v t) (ENNReal.ofReal (3-ε)) dx).toReal ≤
        C * Real.exp (A * (Real.log (ε⁻¹) / ε))) :
    ∀ᶠ R : ℝ in atTop, ∀ t,
      R^3 * superlevel (v t) R ≤ Real.exp (B * √(Real.log R * Real.log (Real.log R))) := by
  simpa only [superlevel,Real.rpow_ofNat,logWeight] using
    (log_tail (by norm_num : (0:ℝ) < 3) hA hC hB h)

end Hexagon.Tail
