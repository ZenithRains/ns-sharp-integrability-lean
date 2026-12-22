module

public import CriticalNS.Scales.SlowDepth
public import CriticalNS.Correction.EventualCellMisfit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic Patch and Occupation Layer Decay for Arbitrary `r > 16`

For any residual exponent `r > 16`, both the cell patch gain `m_n^{14} (1 + log m_n)^3 m_n^{-r}`
and the 4D position occupation gain `m_n^{16} (1 + log m_n)^4 m_n^{-r}` decay to zero as `m_n → ∞`.
-/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Slow

open Scale Filter CriticalNS.Fourier Radial CriticalNS.Scheme
open scoped Real Topology

variable {r A γ R : ℝ} {N n k l : ℕ}

def patchWeight (x : ℝ) := x ^ 14 * logFactor x ^ 3

def patchGain (r x : ℝ) := patchWeight x * (x ^ r)⁻¹

def occupationGain (r x : ℝ) := x ^ 16 * logFactor x ^ 4 * (x ^ r)⁻¹

theorem ρ_pos (hN : 1 ≤ N) (r : ℝ) (n : ℕ) : 0 < ρ r N n :=
  Real.rpow_pos_of_pos (m_pos hN n) (-r)

theorem patchWeight_le (hN : 1 ≤ N) {j : ℕ} (hj : j ≤ 14) :
    m N n ^ j ≤ patchWeight (m N n) :=
  (pow_le_pow_right₀ (Tail.m_ge_one hN n) hj).trans
    (le_mul_of_one_le_right (pow_nonneg (m_nonneg N n) _) (one_le_pow₀ (logFactor_ge hN n)))

theorem logFactor_div_rpow {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ => logFactor x / x ^ ε) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun x : ℝ => 1 / x ^ ε) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_rpow_atTop hε)
  have h₂ : Tendsto (fun x : ℝ => Real.log x / x ^ ε) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
  simpa only [logFactor, add_div, zero_add] using h₁.add h₂

theorem occupationGain_tendsto (hr : 16 < r) : Tendsto (occupationGain r) atTop (𝓝 0) := by
  let ε : ℝ := (r - 16) / 4
  have hε : 0 < ε := by unfold ε; linarith
  have ht : Tendsto (fun x : ℝ => (logFactor x / x ^ ε) ^ 4) atTop (𝓝 0) := by
    simpa using (logFactor_div_rpow hε).pow 4
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [div_pow, ← Real.rpow_natCast (x ^ ε) 4, ← Real.rpow_mul hx.le,
    show ε * (↑(4 : ℕ) : ℝ) = r - 16 by unfold ε; push_cast; ring,
    div_eq_mul_inv, ← Real.rpow_neg hx.le, show -(r - 16) = (16 : ℝ) + -r by ring,
    Real.rpow_add hx, show x ^ (16 : ℝ) = x ^ (16 : ℕ) by norm_num, Real.rpow_neg hx.le]
  unfold occupationGain
  ring

theorem patchGain_tendsto (hr : 16 < r) : Tendsto (patchGain r) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (occupationGain_tendsto hr)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hlog : 0 ≤ logFactor x := by
      unfold logFactor
      linarith [Real.log_nonneg hx]
    have hx₀ : 0 ≤ x := zero_le_one.trans hx
    unfold patchGain patchWeight
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hlog : 1 ≤ logFactor x := by
      unfold logFactor
      linarith [Real.log_nonneg hx]
    have hx₀ : 0 ≤ x := zero_le_one.trans hx
    unfold patchGain patchWeight occupationGain
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.rpow_nonneg hx₀ r))
    exact mul_le_mul (pow_le_pow_right₀ hx (by decide : 14 ≤ 16))
      (pow_le_pow_right₀ hlog (by decide : 3 ≤ 4))
      (pow_nonneg (zero_le_one.trans hlog) 3) (pow_nonneg hx₀ 16)

theorem layerPatchCost_scale (hN : 1 ≤ N) (hR : 1 ≤ R)
    (hk : (k : ℝ) + 1 ≤ A * m N n ^ 2 * logFactor (m N n)) :
    layerPatchCost n k R 2 4 ≤ patchScale A * patchWeight (m N n) := by
  have hp := patchPolynomial_nonneg
  have hz := layerFactor_pos n (by norm_num : (2 : ℝ) < 4)
  refine (layerPatchCost_polynomial n k hR (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (2 : ℝ) < 4) (by norm_num)).trans ?_
  calc
    _ ≤ patchPolynomial * (80 * Scale.m N n ^ 2) ^ 4 * (A * m N n ^ 2 * logFactor (m N n)) ^ 3 := by
      have hf := layerFactor_cell_le hN n
      gcongr
    _ = _ := by unfold patchScale patchWeight; ring

theorem layerOccupation_scale (hN : 1 ≤ N) (hR : 1 ≤ R) (hγ : 0 < γ) (r : ℝ)
    (hk : (k : ℝ) + 1 ≤ A * m N n ^ 2 * logFactor (m N n)) (hl : l ≤ k) :
    positionBudget γ (layerPatchCost n k R 2 4 * ρ r N n) l ≤
      layerOccupationCost A γ * occupationGain r (m N n) := by
  have hb := bandCost_nonneg (by norm_num : (0 : ℝ) < 2) hγ
  have hm := lowMass_pos.le.trans (le_max_left lowMass bandMoment)
  have hw := layerPatchCost_nonneg n k (zero_lt_one.trans_le hR) (by norm_num : (2 : ℝ) < 4)
  have ht := layerPatchCost_scale hN hR hk
  have hρ := ρ_pos hN r n
  have hh : (l : ℝ) + 1 ≤ A * m N n ^ 2 * logFactor (m N n) :=
    le_trans (add_le_add_left (Nat.cast_le.mpr hl) 1) hk
  have ha : 0 ≤ A * m N n ^ 2 * logFactor (m N n) := (by positivity : 0 ≤ (l : ℝ) + 1).trans hh
  unfold positionBudget
  calc
    _ ≤ (A * m N n ^ 2 * logFactor (m N n)) *
        (bandCost 2 γ * (max lowMass bandMoment * (patchScale A * patchWeight (m N n) * ρ r N n))) := by
      exact mul_le_mul hh (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hρ.le) hm) hb)
        (by positivity) ha
    _ = _ := by rw [ρ_eq_inv]; unfold layerOccupationCost patchWeight occupationGain; ring

theorem eventual_layer_budget (hr : 16 < r) (A : ℝ) (hγ : 0 < γ)
    {εH εP : ℝ} (hH : 0 < εH) (hP : 0 < εP) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, (k : ℝ) + 1 ≤ A * m N n ^ 2 * logFactor (m N n) →
      ∀ R : ℝ, 1 ≤ R → layerPatchCost n k R 2 4 * ρ r N n < εH ∧
        ∀ l ≤ k, positionBudget γ (layerPatchCost n k R 2 4 * ρ r N n) l < εP := by
  have hh : ∀ᶠ x in atTop, patchScale A * patchGain r x < εH :=
    (show Tendsto (fun x => patchScale A * patchGain r x) atTop (𝓝 0) by
      simpa using (patchGain_tendsto hr).const_mul (patchScale A)).eventually (gt_mem_nhds hH)
  have hp : ∀ᶠ x in atTop, layerOccupationCost A γ * occupationGain r x < εP :=
    (show Tendsto (fun x => layerOccupationCost A γ * occupationGain r x) atTop (𝓝 0) by
      simpa using (occupationGain_tendsto hr).const_mul (layerOccupationCost A γ)).eventually
        (gt_mem_nhds hP)
  filter_upwards [eventually_ge_atTop (1 : ℕ), Scale.eventually_m hh,
    Scale.eventually_m hp] with N hN hn hp'
  intro n k hk R hR
  refine ⟨(mul_le_mul_of_nonneg_right (layerPatchCost_scale hN hR hk)
    (ρ_pos hN r n).le).trans_lt ?_,
    fun _ hl => (layerOccupation_scale hN hR hγ r hk hl).trans_lt (hp' n)⟩
  simpa [ρ_eq_inv, patchGain, mul_assoc] using hn n

end CriticalNS.Slow
