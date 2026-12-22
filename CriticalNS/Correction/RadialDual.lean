module

public import CriticalNS.Correction.RadialGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 去除物理半径后的对偶常数。用 M 表示球内函数界，N 表示物理梯度界，
两者分别乘上 M/R 和 N 的代价。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open Set MeasureTheory Rotations
open scoped ENNReal

variable {R D B G H M N : ℝ} {χ : Torus → ℝ} {φ : Slice}

def localGradientCost (W G : ℝ) := 1 + Real.sqrt 3 * (G * (W/3))
def localValueCost (W G H : ℝ) := G + (W/2*H + Real.sqrt 3 * (G/2))

theorem localStressCost_split (B W G H : ℝ) :
    localStressCost B W G H = localGradientCost W G + localValueCost W G H * B := by
  unfold localStressCost localGradientCost localValueCost
  ring

theorem localForceCost_scale (hR : 0 < R) (W G : ℝ) :
    localForceCost (W*R) (G/R) = localForceCost W G := by
  unfold localForceCost
  field_simp

theorem localStressCost_scale (hR : 0 < R) (B W G H : ℝ) :
    localStressCost (B*R) (W*R) (G/R) (H/R^2) = localStressCost B W G H := by
  unfold localStressCost
  field_simp

theorem width_scale (hD : 0 < D) (B R : ℝ) :
    D * (B*R/D + R/D/16) = (B + 1/16)*R := by
  field_simp

theorem scaled_radius (hD : 0 < D) (hR : 0 < R) (hB : 1/16 ≤ B) :
    R/D/16 ≤ B*R/D := by
  rw [div_right_comm,div_eq_inv_mul R 16]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by simpa only [one_div] using hB : (16:ℝ)⁻¹ ≤ B) hR.le) hD.le

theorem scaledTest_bound (hD : 0 < D) (hR : 0 < R) (hB : 1/16 ≤ B)
    (hc : ∀ x, B*R/D < flatDist x 0 → χ x = 0) (hA : ∀ x, |χ x| ≤ 1)
    (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G/R)
    (hM : ∀ z, flatDist z 0 ≤ B*R/D → ‖φ z‖ ≤ M) (x : Torus) :
    ‖unitTest (div_pos hR hD) χ φ x‖ ≤ localForceCost (B+1/16) G * M := by
  have h₀ := scaled_radius hD hR hB
  refine (unitTest_physical hD (div_pos hR hD) h₀ hc hA hG hM x).trans_eq ?_
  rw [width_scale hD]
  unfold localForceCost
  field_simp

theorem scaledTest_gradient (hD : 0 < D) (hR : 0 < R) (hB : 1/16 ≤ B)
    (hb : B*R/D < 1/2) (hχ : SmoothScalar χ) (hc : ∀ x, B*R/D < flatDist x 0 → χ x = 0)
    (hA : ∀ x, |χ x| ≤ 1) (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G/R)
    (hH : ∀ x, ‖D⁻¹ • spatialGradient D (gradientX χ) x‖ ≤ H/R^2) (hφ : SmoothSlice φ)
    (hM : ∀ z, flatDist z 0 ≤ B*R/D → ‖φ z‖ ≤ M)
    (hN : ∀ z, flatDist z 0 ≤ B*R/D → ‖spatialGradient D φ z‖ ≤ N) (x : Torus) :
    ‖spatialGradient D (unitTest (div_pos hR hD) χ φ) x‖ ≤
      localGradientCost (B+1/16) G * N + localValueCost (B+1/16) G H * (M/R) := by
  have h₀ := scaled_radius hD hR hB
  refine (spatialGradient_unitTest hD (div_pos hR hD) h₀ hb hχ hc hφ hA hG hH hM hN x).trans_eq ?_
  rw [width_scale hD]
  unfold localGradientCost localValueCost
  field_simp
  ring

theorem forceNorm_scaled (hD : 0 < D) (hR : 0 < R) (hB : 1/16 ≤ B)
    (hb : B*R/D < 1/2) (hχ : SmoothScalar χ) (hc : ∀ x, B*R/D < flatDist x 0 → χ x = 0)
    (hA : ∀ x, |χ x| ≤ 1) (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G/R)
    (F : Residual) :
    forceNorm (localizeResidual (div_pos hR hD) hb hχ hc F) ≤
      ENNReal.ofReal (localForceCost (B+1/16) G) * forceNorm F := by
  refine (forceNorm_localize hD (div_pos hR hD) (scaled_radius hD hR hB)
    hb hχ hc hA hG F).trans_eq ?_
  rw [width_scale hD,localForceCost_scale hR]

theorem stressNorm_scaled (hD : 0 < D) (hR : 0 < R) (hB : 1/16 ≤ B)
    (hb : B*R/D < 1/2) (hχ : SmoothScalar χ) (hc : ∀ x, B*R/D < flatDist x 0 → χ x = 0)
    (hA : ∀ x, |χ x| ≤ 1) (hG : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ G/R)
    (hH : ∀ x, ‖D⁻¹ • spatialGradient D (gradientX χ) x‖ ≤ H/R^2)
    (hact : ∀ g : Gamma, ∀ x, χ (act g x) = χ x)
    {F : Residual} (hF : EquivariantResidual F) :
    stressNorm D (localizeResidual (div_pos hR hD) hb hχ hc F) ≤
      ENNReal.ofReal (localStressCost B (B+1/16) G H) * stressNorm D F := by
  refine (stressNorm_localize hD (div_pos hR hD) (scaled_radius hD hR hB)
    hb hχ hc hA hG hH hact hF).trans_eq ?_
  rw [width_scale hD,mul_div_cancel₀ _ hD.ne',localStressCost_scale hR]
end CriticalNS.Fourier
