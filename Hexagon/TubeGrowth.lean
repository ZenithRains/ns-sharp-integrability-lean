module

public import Hexagon.Tube
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 管道的 L² 归一化代价，两侧常数仅依赖 q。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Tube

open MeasureTheory Set Filter
open scoped Real Topology Interval

variable {q ε : ℝ}

def normalized (q ε : ℝ) := cost q ε ^ (1/q) / √(cost 2 ε)

def rate (q ε : ℝ) := ε^(2/q-1) / √(Real.log (1/ε))

theorem normalization_factor (hq : 2 < q) (he : 0 < ε) {C A : ℝ} (hC : 0 ≤ C) (hA : 0 < A) :
    (ε^(2-q)*C)^(1/q) / √(A * Real.log (1/ε)) =
      C^(1/q)/√A * rate q ε := by
  have hq' : 0 < q := by linarith
  rw [Real.mul_rpow (by positivity) hC, ← Real.rpow_mul he.le,
    show (2-q)*(1/q) = 2/q-1 by field_simp,Real.sqrt_mul hA.le]
  unfold rate
  rw [div_mul_div_comm,mul_comm _ (C ^ (1/q))]

theorem normalized_bounds (hq : 2 < q) (he : 0 < ε) (he' : ε ≤ 1)
    (hl : 1 ≤ Real.log (1/ε)) :
    (mass q 1)^(1/q)/√2 * rate q ε ≤ normalized q ε ∧
    normalized q ε ≤ (mass q 1+1/(q-2))^(1/q)/√(1/2) * rate q ε := by
  have hp : 0 < q := by linarith
  have hm := unit_mass_pos hp.le
  have hu : 0 < q-2 := by linarith
  obtain ⟨hs,hb⟩ := cost_two_bounds he
  obtain ⟨hx,hy⟩ := cost_above_two hq he he'
  have h₂ : 0 < cost 2 ε := by linarith
  have h₃ : 0 < cost q ε := lt_of_lt_of_le (by positivity) hx
  have h₄ : 0 < Real.log (1/ε) := by linarith
  rw [← normalization_factor hq he hm.le (by norm_num : (0:ℝ) < 2),
    ← normalization_factor hq he (by positivity : 0 ≤ mass q 1+1/(q-2))
      (by norm_num : (0:ℝ) < 1/2)]
  unfold normalized
  constructor
  · refine div_le_div₀ (by positivity) (Real.rpow_le_rpow (by positivity) hx (by positivity))
      (by positivity) (Real.sqrt_le_sqrt ?_)
    nlinarith [pow_le_one₀ he.le he' (n := 2)]
  · refine div_le_div₀ (by positivity) (Real.rpow_le_rpow h₃.le hy (by positivity))
      (by positivity) (Real.sqrt_le_sqrt ?_)
    linarith

theorem log_inv_tendsto : Tendsto (fun ε : ℝ => Real.log (1/ε)) (𝓝[>] 0) atTop := by
  simpa only [one_div,Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

theorem rate_tendsto (hq : 2 < q) : Tendsto (rate q) (𝓝[>] 0) atTop := by
  have hp : 0 < q := by linarith
  have hr : 2/q-1 < 0 := sub_neg.mpr ((div_lt_one hp).mpr hq)
  have hs : Tendsto (fun ε : ℝ => √(Real.log (1/ε)) / ε^(2/q-1)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h := (tendsto_log_div_rpow_nhdsGT_zero
        (show (2/q-1)*2 < 0 by linarith)).neg.sqrt
      rw [neg_zero,Real.sqrt_zero] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
      simp only [one_div,Real.log_inv,← neg_div,Real.sqrt_div' _ (sq_nonneg _),
        Real.rpow_mul he.le,Real.rpow_two,Real.sqrt_sq (Real.rpow_nonneg he.le _)]
    · filter_upwards [self_mem_nhdsWithin,log_inv_tendsto.eventually (eventually_gt_atTop 0)]
        with ε (he : 0 < ε) hε
      exact div_pos (Real.sqrt_pos.mpr hε) (Real.rpow_pos_of_pos he _)
  unfold rate
  simpa only [Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp hs

theorem normalized_tendsto (hq : 2 < q) : Tendsto (normalized q) (𝓝[>] 0) atTop := by
  have hm := unit_mass_pos (show 0 ≤ q by linarith)
  refine tendsto_atTop_mono' _ ?_ ((rate_tendsto hq).const_mul_atTop
    (show 0 < (mass q 1)^(1/q)/√2 by positivity))
  filter_upwards [self_mem_nhdsWithin, (show Iic (1:ℝ) ∈ 𝓝[>] (0:ℝ) from
    nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)), log_inv_tendsto.eventually (eventually_ge_atTop 1)]
      with ε he he' hl
  exact (normalized_bounds hq he he' hl).1

end Hexagon.Tube
