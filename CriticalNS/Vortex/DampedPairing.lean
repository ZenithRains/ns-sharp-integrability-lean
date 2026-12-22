module

public import CriticalNS.Vortex.DampedSplit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 单项阻尼配对

中远分界可为任意正数。它小于粗漂移的最小波长时中段为空，远段估计
仍给出原上界。由此可以对分界取最优尺度，且不改动漂移或包络。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Chart CriticalNS.Fourier CriticalNS.Scheme Set MeasureTheory
open scoped ENNReal

variable {L r r₀ r₁ A U B t : ℝ} {v : Velocity}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Torus → E}

theorem majorant_antitone (hL : 0 < L) (h₀ : 0 < r₀) (h₁ : r₀ ≤ r₁)
    (v : Velocity) (t : ℝ) (x : Torus) : majorant L r₁ v t x ≤ majorant L r₀ v t x := by
  unfold majorant
  rw [split_sumEnvelope _ _ h₀ h₁, Pi.add_apply]
  exact le_add_of_nonneg_left (actual_kernel.sumEnvelope_nonneg hL _ _ _ _)

theorem majorant_split_le (hL : 0 < L) (h₀ : 0 < r₀) (h₁ : 0 < r₁)
    (v : Velocity) (t : ℝ) (x : Torus) :
    majorant L r₀ v t x ≤ sumEnvelope positiveKernel L (middle L r₀ r₁) v t x +
      majorant L r₁ v t x := by
  rcases le_total r₀ r₁ with h | h
  · exact (congrFun (split_sumEnvelope positiveKernel L h₀ h v t) x).le
  · exact (majorant_antitone hL h₁ h v t x).trans
      (le_add_of_nonneg_left (actual_kernel.sumEnvelope_nonneg hL _ _ _ _))

theorem integrable_majorant_smul (hL : 0 < L) (hY : Integrable Y dx)
    (r : ℝ) (v : Velocity) (t : ℝ) :
    Integrable (fun x => majorant L r v t x • Y x) dx :=
  hY.smul_of_top_right ((majorant_smooth hL r v t).memLp ∞)

theorem pairing_bound (hL : 0 < L) (h₀ : 0 < r₀) (h₁ : 0 < r₁)
    (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B)
    (hY : Integrable Y dx) (hU : ∀ᵐ x ∂dx, ‖Y x‖ ≤ U)
    (hA : L ^ 3 * (∫ x, ‖Y x‖ ∂dx) ≤ A) :
    L ^ 3 * (∫ x, ‖majorant L r₀ v t x • Y x‖ ∂dx) ≤
      midConstant * Real.sqrt B * r₁ * U + farConstant * Real.sqrt B * (r₁ ^ 2)⁻¹ * A := by
  let M := sumEnvelope positiveKernel L (middle L r₀ r₁) v t
  let D := farConstant * Real.sqrt B * (r₁ ^ 2)⁻¹
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg farConstant_nonneg (Real.sqrt_nonneg _))
    (inv_nonneg.mpr (sq_nonneg _))
  have hu : 0 ≤ U := by
    obtain ⟨x, hx⟩ := hU.exists
    exact (norm_nonneg _).trans hx
  have hi : Integrable M dx := actual_kernel.sumEnvelope_integrable hL _ _ _
  have hb : ∀ᵐ x ∂dx, ‖majorant L r₀ v t x • Y x‖ ≤ M x * U + D * ‖Y x‖ := by
    filter_upwards [hU] with x hx
    rw [norm_smul, Real.norm_of_nonneg (majorant_nonneg hL _ _ _ _)]
    refine (mul_le_mul_of_nonneg_right (majorant_split_le hL h₀ h₁ v t x)
      (norm_nonneg _)).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx
      (actual_kernel.sumEnvelope_nonneg hL _ _ _ _))
      (mul_le_mul_of_nonneg_right (majorant_bound hL h₁ hv hΔ x) (norm_nonneg _))
  have h := integral_mono_ae (integrable_majorant_smul hL hY r₀ v t).norm
    ((hi.mul_const U).add (hY.norm.const_mul D)) hb
  simp only [Pi.add_apply] at h
  rw [integral_add (hi.mul_const U) (hY.norm.const_mul D), integral_mul_const, integral_const_mul] at h
  refine (mul_le_mul_of_nonneg_left h (pow_pos hL 3).le).trans ?_
  rw [mul_add, ← mul_assoc, mul_left_comm (L ^ 3) D]
  exact add_le_add (mul_le_mul_of_nonneg_right (middle_bound hL h₀ h₁.le hv hΔ) hu)
    (mul_le_mul_of_nonneg_left hA hD)

/-- 两项平衡的自然尺度。 -/
theorem split_balance (hA : 0 < A) (hU : 0 < U) :
    let r := (A / U) ^ (1/3 : ℝ)
    r * U = U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ) ∧ (r ^ 2)⁻¹ * A = r * U := by
  let r := (A / U) ^ (1/3 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hA hU) _
  have hc : r ^ 3 = A / U := by
    unfold r
    rw [← Real.rpow_mul_natCast (div_pos hA hU).le]
    norm_num
  constructor
  · rw [Real.div_rpow hA.le hU.le, div_mul_eq_mul_div,
      div_eq_iff (Real.rpow_pos_of_pos hU _).ne']
    calc
      _ = U * A ^ (1/3 : ℝ) := mul_comm _ _
      _ = (U ^ (2/3 : ℝ) * U ^ (1/3 : ℝ)) * A ^ (1/3 : ℝ) := by
        rw [← Real.rpow_add hU]
        norm_num
      _ = _ := by ring
  · change (r ^ 2)⁻¹ * A = r * U
    rw [← div_eq_inv_mul, div_eq_iff (pow_pos hr _).ne']
    exact (div_eq_iff hU.ne').mp hc.symm |>.trans (by ring)

/-- 平衡后的包络代价。z 为自由正参数，可以额外调节两项的固定常数。
当输入的某一范数为零时，保留精确的零界。 -/
theorem pairing_interpolation {z : ℝ} (hz : 0 < z)
    (hL : 0 < L) (h₀ : 0 < r₀) (hv : SmoothSlice (v t))
    (hΔ : L * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ Real.sqrt B)
    (hY : Integrable Y dx) (hU : ∀ᵐ x ∂dx, ‖Y x‖ ≤ U)
    (hA : L ^ 3 * (∫ x, ‖Y x‖ ∂dx) ≤ A) :
    L ^ 3 * (∫ x, ‖majorant L r₀ v t x • Y x‖ ∂dx) ≤
      (midConstant * z + farConstant * (z ^ 2)⁻¹) * Real.sqrt B *
        (U ^ (2/3 : ℝ) * A ^ (1/3 : ℝ)) := by
  have hu : 0 ≤ U := by
    obtain ⟨x, hx⟩ := hU.exists
    exact (norm_nonneg _).trans hx
  have ha : 0 ≤ A := (mul_nonneg (pow_pos hL 3).le (integral_nonneg
    (fun x => norm_nonneg (Y x)))).trans hA
  by_cases hpos : 0 < U ∧ 0 < A
  · let r := (A / U) ^ (1/3 : ℝ)
    have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hpos.2 hpos.1) _
    obtain ⟨h₁, h₂⟩ := split_balance hpos.2 hpos.1
    refine (pairing_bound hL h₀ (mul_pos hz hr) hv hΔ hY hU hA).trans_eq ?_
    rw [← h₁, mul_pow, mul_inv, mul_assoc _ _ A, mul_assoc _ _ A, h₂]
    ring
  · have hzero : ∀ᵐ x ∂dx, ‖Y x‖ = 0 := by
      rcases hu.eq_or_lt with hu' | hu'
      · exact hU.mono fun x hx => le_antisymm (hx.trans hu'.ge) (norm_nonneg _)
      · have ha' : A = 0 := le_antisymm (not_lt.mp (fun h => hpos ⟨hu', h⟩)) ha
        have hmass : (∫ x, ‖Y x‖ ∂dx) = 0 := by
          refine le_antisymm ?_ (integral_nonneg fun _ => norm_nonneg _)
          apply le_of_mul_le_mul_left _ (pow_pos hL 3)
          rw [mul_zero]
          exact hA.trans ha'.le
        exact (integral_eq_zero_iff_of_nonneg_ae
          (.of_forall fun _ => norm_nonneg _) hY.norm).mp hmass
    have hreplace : (fun x => ‖majorant L r₀ v t x • Y x‖) =ᵐ[dx] (0 : Torus → ℝ) :=
      hzero.mono fun x hx => by simp only [norm_smul, hx, mul_zero, Pi.zero_apply]
    rw [integral_congr_ae hreplace]
    simp only [Pi.zero_apply, integral_zero, mul_zero]
    have hm := midConstant_nonneg
    have hf := farConstant_nonneg
    positivity

end CriticalNS.Damped
