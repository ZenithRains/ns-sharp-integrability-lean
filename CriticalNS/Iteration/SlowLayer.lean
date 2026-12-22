module

public import CriticalNS.Scales.SlowDepth
public import CriticalNS.Correction.EventualCellMisfit
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 将实际总频带数代入局域化常数。ρ=m⁻²⁰ 保留了
m⁻⁶(1+log m)³ 的修正尺度和 m⁻⁴(1+log m)⁴ 的位置占用上界。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Slow

open Scale Filter CriticalNS.Fourier Radial CriticalNS.Scheme
open scoped Real Topology

variable {A γ R : ℝ} {N n k l : ℕ}

def patchWeight (x : ℝ) := x ^ 14 * logFactor x ^ 3

def patchGain (x : ℝ) := patchWeight x * (x ^ 20)⁻¹

def occupationGain (x : ℝ) := x ^ 16 * logFactor x ^ 4 * (x ^ 20)⁻¹

theorem ρ_pos (hN : 1 ≤ N) (n : ℕ) : 0 < ρ N n := by
  rw [ρ_eq_inv]
  exact inv_pos.mpr (pow_pos (m_pos hN n) 20)

theorem patchWeight_le (hN : 1 ≤ N) {j : ℕ} (hj : j ≤ 14) :
    m N n ^ j ≤ patchWeight (m N n) :=
  (pow_le_pow_right₀ (Tail.m_ge_one hN n) hj).trans
    (le_mul_of_one_le_right (pow_nonneg (m_nonneg N n) _) (one_le_pow₀ (logFactor_ge hN n)))

theorem patchGain_eq (x : ℝ) :
    patchGain x = (logFactor x / x) ^ 3 / x ^ 3 := by
  by_cases hx : x = 0
  · simp [hx, patchGain, patchWeight]
  unfold patchGain patchWeight
  field_simp

theorem occupationGain_eq (x : ℝ) :
    occupationGain x = (logFactor x / x) ^ 4 := by
  by_cases hx : x = 0
  · simp [hx, occupationGain]
  unfold occupationGain
  field_simp

theorem logFactor_div : Tendsto (fun x => logFactor x / x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id
  simpa [logFactor,add_div] using h.add Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero

theorem patchGain_tendsto : Tendsto patchGain atTop (𝓝 0) := by
  simp_rw [show patchGain = _ from funext patchGain_eq]
  exact (logFactor_div.pow 3).div_atTop (tendsto_pow_atTop (by decide : 3 ≠ 0))

theorem occupationGain_tendsto : Tendsto occupationGain atTop (𝓝 0) := by
  rw [funext occupationGain_eq]
  simpa using logFactor_div.pow 4

theorem layerPatchCost_scale (hN : 1 ≤ N) (hR : 1 ≤ R)
    (hk : (k:ℝ)+1 ≤ A * m N n ^ 2 * logFactor (m N n)) :
    layerPatchCost n k R 2 4 ≤ patchScale A * patchWeight (m N n) := by
  have hp := patchPolynomial_nonneg
  have hz := layerFactor_pos n (by norm_num : (2:ℝ) < 4)
  refine (layerPatchCost_polynomial n k hR (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) < 4) (by norm_num)).trans ?_
  calc
    _ ≤ patchPolynomial * (80 * Scale.m N n ^ 2)^4 * (A * m N n ^ 2 * logFactor (m N n))^3 := by
      have hf := layerFactor_cell_le hN n
      gcongr
    _ = _ := by unfold patchScale patchWeight; ring

theorem layerOccupation_scale (hN : 1 ≤ N) (hR : 1 ≤ R) (hγ : 0 < γ)
    (hk : (k:ℝ)+1 ≤ A * m N n ^ 2 * logFactor (m N n)) (hl : l ≤ k) :
    positionBudget γ (layerPatchCost n k R 2 4 * ρ N n) l ≤
      layerOccupationCost A γ * occupationGain (m N n) := by
  have hb := bandCost_nonneg (by norm_num : (0:ℝ) < 2) hγ
  have hm := lowMass_pos.le.trans (le_max_left lowMass bandMoment)
  have hw := layerPatchCost_nonneg n k (zero_lt_one.trans_le hR) (by norm_num : (2:ℝ) < 4)
  have ht := layerPatchCost_scale hN hR hk
  have hρ := ρ_pos hN n
  have hh : (l:ℝ)+1 ≤ A * m N n ^ 2 * logFactor (m N n) :=
    le_trans (add_le_add_left (Nat.cast_le.mpr hl) 1) hk
  have ha : 0 ≤ A * m N n ^ 2 * logFactor (m N n) := (by positivity : 0 ≤ (l:ℝ)+1).trans hh
  unfold positionBudget
  calc
    _ ≤ (A * m N n ^ 2 * logFactor (m N n)) *
        (bandCost 2 γ * (max lowMass bandMoment * (patchScale A * patchWeight (m N n) * ρ N n))) := by
      exact mul_le_mul hh (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hρ.le) hm) hb)
        (by positivity) ha
    _ = _ := by rw [ρ_eq_inv]; unfold layerOccupationCost patchWeight occupationGain; ring

theorem eventual_layer_budget (A : ℝ) (hγ : 0 < γ)
    {εH εP : ℝ} (hH : 0 < εH) (hP : 0 < εP) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, (k:ℝ)+1 ≤ A * m N n ^ 2 * logFactor (m N n) →
      ∀ R : ℝ, 1 ≤ R → layerPatchCost n k R 2 4 * ρ N n < εH ∧
        ∀ l ≤ k, positionBudget γ (layerPatchCost n k R 2 4 * ρ N n) l < εP := by
  have hh : ∀ᶠ x in atTop, patchScale A * patchGain x < εH :=
    (show Tendsto (fun x => patchScale A * patchGain x) atTop (𝓝 0) by
      simpa using patchGain_tendsto.const_mul (patchScale A)).eventually (gt_mem_nhds hH)
  have hp : ∀ᶠ x in atTop, layerOccupationCost A γ * occupationGain x < εP :=
    (show Tendsto (fun x => layerOccupationCost A γ * occupationGain x) atTop (𝓝 0) by
      simpa using occupationGain_tendsto.const_mul (layerOccupationCost A γ)).eventually
        (gt_mem_nhds hP)
  filter_upwards [eventually_ge_atTop (1:ℕ), Scale.eventually_m hh,
    Scale.eventually_m hp] with N hN hn hp'
  intro n k hk R hR
  refine ⟨(mul_le_mul_of_nonneg_right (layerPatchCost_scale hN hR hk)
    (ρ_pos hN n).le).trans_lt ?_,
    fun _ hl => (layerOccupation_scale hN hR hγ hk hl).trans_lt (hp' n)⟩
  simpa [ρ_eq_inv, patchGain, mul_assoc] using hn n

end CriticalNS.Slow
