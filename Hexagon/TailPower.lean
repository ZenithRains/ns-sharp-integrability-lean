module

public import Hexagon.TailUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 原参数 log B = m³ 对应的分布函数上界。
指数增长代价是 ε⁻³，给出 (log R)^(3/4)，与慢参数的对数乘积区分。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Tail

open MeasureTheory Filter
open scoped ENNReal Real Topology

variable {A s C κ R : ℝ}

def powerWeight (R : ℝ) := Real.log R ^ ((3:ℝ)/4)

def powerGap (κ R : ℝ) := κ / Real.log R ^ ((1:ℝ)/4)

theorem powerWeight_tendsto : Tendsto powerWeight atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).comp Real.tendsto_log_atTop

theorem powerGap_tendsto_right (hκ : 0 < κ) : Tendsto (powerGap κ) atTop (𝓝[>] 0) := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp Real.tendsto_log_atTop
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop h,?_⟩
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with R hR
  exact div_pos hκ hR

theorem powerGap_price (hκ : 0 < κ) (hr : 1 < R) (A : ℝ) :
    A / (powerGap κ R)^3 + powerGap κ R * Real.log R =
      (κ + A/κ^3) * powerWeight R := by
  have hx := Real.log_pos hr
  have he : (Real.log R ^ ((1:ℝ)/4)) ^ 3 = powerWeight R := by
    rw [← Real.rpow_mul_natCast hx.le, powerWeight]
    norm_num
  have hl : Real.log R ^ ((1:ℝ)/4) * powerWeight R = Real.log R := by
    rw [powerWeight,← Real.rpow_add hx]
    norm_num
  rw [powerGap,div_pow,he]
  have hw : 0 < powerWeight R := by unfold powerWeight; positivity
  field_simp
  linear_combination -κ^4 * hl

theorem powerGap_optimized (hA : 0 < A) :
    let k := √(√(3*A))
    0 < k ∧ k+A/k^3 = 4*k/3 ∧ ∀ u : ℝ, 0 < u → 4*k/3 ≤ u+A/u^3 := by
  intro k
  have hk : 0 < k := by unfold k; positivity
  have he : k^4 = 3*A := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    unfold k
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  refine ⟨hk,?_,fun u hu => ?_⟩
  · field_simp
    linarith
  field_simp
  have hnon : 0 ≤ (u-k)^2 * (3*u^2 + 2*u*k + k^2) := by positivity
  linarith

variable {X F ι : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} [IsFiniteMeasure μ] {u : ι → X → F}

theorem eventual_power_tail (hs : 0 < s) (hA : 0 ≤ A) (hC : 1 ≤ C) (hκ : 0 < κ)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ t,
      MemLp (u t) (ENNReal.ofReal (s-ε)) μ ∧
      (eLpNorm (u t) (ENNReal.ofReal (s-ε)) μ).toReal ≤ C * Real.exp (A/ε^3)) :
    ∀ᶠ R : ℝ in atTop, ∀ t,
      R^s * μ.real {x | R < ‖u t x‖} ≤
        C^s * Real.exp ((κ + s*A/κ^3) * powerWeight R) := by
  have ht := powerGap_tendsto_right hκ
  filter_upwards [eventually_gt_atTop (1:ℝ),ht.eventually self_mem_nhdsWithin,
    (tendsto_nhdsWithin_iff.mp ht).1.eventually (gt_mem_nhds hs),ht.eventually h]
    with R hr h₀ he hh
  intro t
  obtain ⟨hf,hf'⟩ := hh t
  have hε : 0 < powerGap κ R := h₀
  refine (level_lp (zero_lt_one.trans hr) hε.le (sub_pos.mpr he) hC
    (div_nonneg hA (pow_nonneg hε.le _)) hf hf').trans_eq ?_
  rw [← mul_div_assoc,powerGap_price hκ hr]

theorem power_tail {B : ℝ} (hs : 0 < s) (hA : 0 < A) (hC : 1 ≤ C)
    (hB : 4 * √(√(3*(s*A)))/3 < B)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ t,
      MemLp (u t) (ENNReal.ofReal (s-ε)) μ ∧
      (eLpNorm (u t) (ENNReal.ofReal (s-ε)) μ).toReal ≤ C * Real.exp (A/ε^3)) :
    ∀ᶠ R : ℝ in atTop, ∀ t,
      R^s * μ.real {x | R < ‖u t x‖} ≤ Real.exp (B * powerWeight R) := by
  obtain ⟨hk,he,_⟩ := powerGap_optimized (mul_pos hs hA)
  filter_upwards [eventual_power_tail hs hA.le hC hk h,
    eventual_absorb (C := C^s) powerWeight_tendsto (he.trans_lt hB)] with R hu hR
  exact fun t => (hu t).trans hR

end Hexagon.Tail
