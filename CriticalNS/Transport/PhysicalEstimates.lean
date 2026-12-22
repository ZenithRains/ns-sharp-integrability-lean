module

public import CriticalNS.Transport.PhysicalHeat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
第 2.2 节有限测度源的频带估计。约定 r = d / D，τ = (ν/d²)t。
以下范数按物理体积计算。空间导数保留所取坐标，时间导数允许任意阶。
衰减率在 L¹ 中可取任意 c < 1/4，在 L∞ 中取 1/4。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory
open scoped Real

variable {μ : Measure Torus} {u : Slice} {D d ν t c : ℝ}

theorem bandSymbol_sample (r : ℝ) (k : Axis → ℤ) :
    bandSymbol r k = (1:ℝ) • bandProfile (scaledFrequency r k) :=
  (bandSymbol_eq r k).trans (one_smul _ _).symm

theorem exists_physicalPotential_L1 (hc : c < 1/4) (i : ℕ) (js : List Axis) :
    ∃ C > (0:ℝ), ∀ {D d ν t : ℝ}, 0 < d → 0 < D → 0 ≤ ν*t →
      ∀ {μ : Measure Torus} [SFinite μ] {u : Slice}, Integrable u μ →
        physicalL1 D (physicalMixed D i js (physicalPotential D d ν μ u) t) ≤
          C * d * heatFactor d (ν/d^2) t c i js.length * ∫ y, ‖u y‖ ∂μ := by
  obtain ⟨C, hC, hb⟩ := annularSupport_bandProfile.potential_L1 smooth_bandProfile hc i js
  refine ⟨C, hC, ?_⟩
  intro D d ν t hd hD ht μ _ u hu
  have hr := div_pos hd hD
  have hτ : 0 ≤ ν/d^2*t := by rw [div_mul_eq_mul_div]; exact div_nonneg ht (sq_nonneg _)
  have hK := hb (finite_bandSymbol hr) hr hτ (bandSymbol_sample _)
  have hw := (finite_mixedBandSymbol hd hD ν t i js).integral_potential hu
  rw [physicalMixed_potential hd hD ν t hu, physicalL1_smul]
  refine (mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right hK
    (integral_nonneg fun _ => norm_nonneg _))) (by positivity)).trans_eq ?_
  rw [abs_of_pos (by positivity : 0 < (D^js.length)⁻¹ * (D/D^3)), abs_one, heatFactor_scale]
  field_simp

theorem physicalPotential_LInf (hd : 0 < d) (hD : 0 < D) (ht : 0 ≤ ν*t)
    (hu : Integrable u μ) (i : ℕ) (js : List Axis) (x : Torus) :
    ‖physicalMixed D i js (physicalPotential D d ν μ u) t x‖ ≤
      3 * (3/π)^3 * 2 ^ (js.length + 2*i - 1 + (1 - (js.length + 2*i))) *
        (d / d^3) * heatFactor d (ν/d^2) t (1/4) i js.length * ∫ y, ‖u y‖ ∂μ := by
  have hr := div_pos hd hD
  have hτ : 0 ≤ ν/d^2*t := by rw [div_mul_eq_mul_div]; exact div_nonneg ht (sq_nonneg _)
  have hK := (finite_bandSymbol hr).potential_LInf annularSupport_bandProfile hr hτ
    (bandSymbol_sample _) i js norm_bandProfile_le
  have hw := (finite_mixedBandSymbol hd hD ν t i js).norm_potential_of_kernel hu hK x
  rw [physicalMixed_potential hd hD ν t hu, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans_eq ?_
  rw [abs_of_pos (by positivity : 0 < (D^js.length)⁻¹ * (D/D^3)), abs_one, heatFactor_scale]
  field_simp

theorem exists_physicalProjected_L1 (hc : c < 1/4) (i : ℕ) (js : List Axis) :
    ∃ C > (0:ℝ), ∀ {D d ν t : ℝ}, 0 < d → 0 < D → 0 ≤ ν*t →
      ∀ {μ : Measure Torus} [SFinite μ] {u : Slice}, Integrable u μ →
        physicalL1 D (physicalMixed D i js (physicalProjected D d ν μ u) t) ≤
          C * heatFactor d (ν/d^2) t c i js.length * ∫ y, ‖u y‖ ∂μ := by
  obtain ⟨C, hC, hb⟩ := annularSupport_bandProfile.leray_L1 smooth_bandProfile hc i js
  refine ⟨C, hC, ?_⟩
  intro D d ν t hd hD ht μ _ u hu
  have hr := div_pos hd hD
  have hτ : 0 ≤ ν/d^2*t := by rw [div_mul_eq_mul_div]; exact div_nonneg ht (sq_nonneg _)
  have hK := hb (finite_bandSymbol hr) hr hτ (bandSymbol_sample _)
  have hw := (finite_mixedBandSymbol hd hD ν t i js).integral_leray (mixedBandSymbol_zero _ _ _ _ _ _) hu
  rw [physicalMixed_projected hd hD ν t hu, physicalL1_smul]
  refine (mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right hK
    (integral_nonneg fun _ => norm_nonneg _))) (by positivity)).trans_eq ?_
  rw [abs_of_pos (by positivity : 0 < (D^js.length)⁻¹ * (D^3)⁻¹), abs_one, heatFactor_scale]
  field_simp

theorem physicalProjected_LInf (hd : 0 < d) (hD : 0 < D) (ht : 0 ≤ ν*t)
    (hu : Integrable u μ) (i : ℕ) (js : List Axis) (x : Torus) :
    ‖physicalMixed D i js (physicalProjected D d ν μ u) t x‖ ≤
      10 * (3/π)^3 * 2 ^ (js.length + 2*i) / d^3 *
        heatFactor d (ν/d^2) t (1/4) i js.length * ∫ y, ‖u y‖ ∂μ := by
  have hr := div_pos hd hD
  have hτ : 0 ≤ ν/d^2*t := by rw [div_mul_eq_mul_div]; exact div_nonneg ht (sq_nonneg _)
  have hK := (finite_bandSymbol hr).leray_LInf annularSupport_bandProfile hr hτ
    (bandSymbol_sample _) i js norm_bandProfile_le
  have hw := (finite_mixedBandSymbol hd hD ν t i js).norm_leray_of_kernel
    (mixedBandSymbol_zero _ _ _ _ _ _) hu hK x
  rw [physicalMixed_projected hd hD ν t hu, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans_eq ?_
  rw [abs_of_pos (by positivity : 0 < (D^js.length)⁻¹ * (D^3)⁻¹), abs_one, heatFactor_scale]
  field_simp

theorem exists_physicalBand_L1 (hc : c < 1/4) (i : ℕ) (js : List Axis) :
    ∃ C > (0:ℝ), ∀ {D d ν t : ℝ}, 0 < d → 0 < D → 0 ≤ ν*t →
      ∀ {μ : Measure Torus} [SFinite μ] {u : Slice}, Integrable u μ →
        physicalL1 D (physicalMixed D i js (physicalBand D d ν μ u) t) ≤
          C * heatFactor d (ν/d^2) t c i js.length * ∫ y, ‖u y‖ ∂μ := by
  obtain ⟨C, hC, hb⟩ := annularSupport_bandProfile.kernel_L1 smooth_bandProfile hc i js
  refine ⟨C, hC, ?_⟩
  intro D d ν t hd hD ht μ _ u hu
  have hr := div_pos hd hD
  have hτ : 0 ≤ ν/d^2*t := by rw [div_mul_eq_mul_div]; exact div_nonneg ht (sq_nonneg _)
  have hK := hb (finite_bandSymbol hr) hr hτ (bandSymbol_sample _)
  have hw := (finite_mixedBandSymbol hd hD ν t i js).integral_norm_density hu
  rw [physicalMixed_band hd hD ν t hu, physicalL1_smul]
  refine (mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right hK
    (integral_nonneg fun _ => norm_nonneg _))) (by positivity)).trans_eq ?_
  rw [abs_of_pos (by positivity : 0 < (D^js.length)⁻¹ * (D^3)⁻¹), abs_one, heatFactor_scale]
  field_simp

theorem physicalBand_LInf (hd : 0 < d) (hD : 0 < D) (ht : 0 ≤ ν*t)
    (hu : Integrable u μ) (i : ℕ) (js : List Axis) (x : Torus) :
    ‖physicalMixed D i js (physicalBand D d ν μ u) t x‖ ≤
      (3/π)^3 * 2 ^ (js.length + 2*i) / d^3 *
        heatFactor d (ν/d^2) t (1/4) i js.length * ∫ y, ‖u y‖ ∂μ := by
  have hr := div_pos hd hD
  have hτ : 0 ≤ ν/d^2*t := by rw [div_mul_eq_mul_div]; exact div_nonneg ht (sq_nonneg _)
  have hK := (finite_bandSymbol hr).kernel_LInf annularSupport_bandProfile hr hτ
    (bandSymbol_sample _) i js (annularSupport_bandProfile.derivs_time_bound norm_bandProfile_le i js)
  have hw := norm_density_of_bound hu hK x
  rw [physicalMixed_band hd hD ν t hu, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans_eq ?_
  rw [abs_of_pos (by positivity : 0 < (D^js.length)⁻¹ * (D^3)⁻¹), abs_one, heatFactor_scale]
  field_simp



theorem heatFactor_antitone (hd : 0 < d) {b : ℝ} (ht : 0 ≤ b*t) (i j : ℕ) :
    Antitone (fun c => heatFactor d b t c i j) := by
  intro c₁ c₂ hc
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right hc ht))) (pow_nonneg (abs_nonneg _) _)) (pow_nonneg hd.le _)

theorem exists_uniform_potential_L1 (hc : c < 1/4) (n j : ℕ) :
    ∃ C > (0:ℝ), ∀ i ≤ n, ∀ js : List Axis, js.length = j →
      ∀ {D d ν t : ℝ}, 0 < d → 0 < D → 0 ≤ ν*t →
      ∀ {μ : Measure Torus} [SFinite μ] {u : Slice}, Integrable u μ →
        physicalL1 D (physicalMixed D i js (physicalPotential D d ν μ u) t) ≤
          C * d * heatFactor d (ν/d^2) t c i js.length * ∫ y, ‖u y‖ ∂μ := by
  refine uniform_derivative_constants ?_ (exists_physicalPotential_L1 hc) n j
  intro i js a a' ha h D d ν t hd hD ht μ _ u hu
  exact (h hd hD ht hu).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hd.le)
      (heatFactor_nonneg hd.le _ _ _ _ _)) (integral_nonneg fun _ => norm_nonneg _))

theorem physicalPotential_LInf_uniform (hd : 0 < d) (hD : 0 < D) (ht : 0 ≤ ν*t)
    (hu : Integrable u μ) {i n : ℕ} (hi : i ≤ n) (js : List Axis) (x : Torus) :
    ‖physicalMixed D i js (physicalPotential D d ν μ u) t x‖ ≤
      3 * (3/π)^3 * 2 ^ max 1 (js.length + 2*n - 1) *
        (d / d^3) * heatFactor d (ν/d^2) t (1/4) i js.length * ∫ y, ‖u y‖ ∂μ := by
  refine (physicalPotential_LInf hd hD ht hu i js x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ?_)
        (by positivity)) (by positivity)) (heatFactor_nonneg hd.le _ _ _ _ _))
      (integral_nonneg fun _ => norm_nonneg _))
  omega

/-- 第 2.2 节的两个端点可共用一个常数。令 n = 1 覆盖原稿的两个时间阶。 -/
theorem physicalPotential_estimates (hc : c < 1/4) (n j : ℕ) :
    ∃ C > (0:ℝ), ∀ i ≤ n, ∀ js : List Axis, js.length = j →
      ∀ {D d ν t : ℝ}, 0 < d → 0 < D → 0 ≤ ν*t →
      ∀ {μ : Measure Torus} [SFinite μ] {u : Slice}, Integrable u μ →
        physicalL1 D (physicalMixed D i js (physicalPotential D d ν μ u) t) ≤
          C * d * heatFactor d (ν/d^2) t c i j * (∫ y, ‖u y‖ ∂μ) ∧
        ∀ x, ‖physicalMixed D i js (physicalPotential D d ν μ u) t x‖ ≤
          C * (d / d^3) * heatFactor d (ν/d^2) t c i j * ∫ y, ‖u y‖ ∂μ := by
  obtain ⟨B, hB, h₁⟩ := exists_uniform_potential_L1 hc n j
  let K := 3 * (3/π)^3 * 2 ^ max 1 (j + 2*n - 1)
  refine ⟨max B K, hB.trans_le (le_max_left _ _), ?_⟩
  intro i hi js hj D d ν t hd hD ht μ _ u hu
  have hτ : 0 ≤ ν/d^2*t := by rw [div_mul_eq_mul_div]; exact div_nonneg ht (sq_nonneg _)
  have hmass : 0 ≤ ∫ y, ‖u y‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  constructor
  · have h := h₁ i hi js hj hd hD ht hu
    rw [hj] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left B K) hd.le)
        (heatFactor_nonneg hd.le _ _ _ _ _)) hmass)
  · intro x
    have h := physicalPotential_LInf_uniform hd hD ht hu hi js x
    rw [hj] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right (le_max_right B K) (by positivity))
      (heatFactor_antitone hd hτ i j hc.le) (heatFactor_nonneg hd.le _ _ _ _ _)
      (mul_nonneg (hB.le.trans (le_max_left _ _)) (by positivity))) hmass)

end CriticalNS.Fourier
