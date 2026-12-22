module

public import CriticalNS.Iteration.InnerDecayScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 第 8 层上，速度差只需三次逆宽，物理梯度另损失一次。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set Metric MeasureTheory Hill Bogovskii Chart Radial HarmonicMean
open scoped ContDiff Real

variable {D R : ℝ} {z : Slice} {x : Torus}

def innerVelocityFactor (J : ℝ) :=
  rayCost (innerSlope 11) weight / 27 + 18*√3 * mass potential * J

def innerGradientFactor (J : ℝ) :=
  ‖meanColumn (rayCost (innerSlope 11))‖ / 81 + 12*√3 * ‖remainderColumn‖ * J

theorem innerVelocityFactor_nonneg {J : ℝ} (hJ : 0 ≤ J) : 0 ≤ innerVelocityFactor J := by
  have hr := rayCost_nonneg weight_smooth weight_tsupport.subset
    (innerSlope_nonneg (by norm_num : (8:ℝ) < 11))
  have hm := mass_nonneg potential
  unfold innerVelocityFactor
  positivity

theorem innerGradientFactor_nonneg {J : ℝ} (hJ : 0 ≤ J) : 0 ≤ innerGradientFactor J := by
  unfold innerGradientFactor
  positivity

theorem innerDecayLeading_eq : innerDecayLeading =
    (1/160)*innerVelocityFactor jetLeading + innerGradientFactor jetLeading := by
  unfold innerDecayLeading innerVelocityFactor innerGradientFactor innerRayLeading innerNearFactor
  ring

theorem innerComponents_scaled (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (hx : D * flatDist x 0 ≤ layer n R 8) :
    let d := leray (innerInput n hR hD z)
    let J := (zeta n)^5 * innerJetCost n 11 2
    (zeta n)^3 * ‖d x‖ ≤ innerVelocityFactor J * (physicalL1 D z / R^3) ∧
    (zeta n)^4 * (R*‖spatialGradient D d x‖) ≤ innerGradientFactor J * (physicalL1 D z / R^3) := by
  have hd : 0 < D := by linarith
  have ha : (8:ℝ) < 11 := by norm_num
  have ha' : (11:ℝ) < 13 := by norm_num
  have hp := zeta_pos n
  have hw := innerWidth_pos n ha
  have hJ := innerJetCost_nonneg n (by norm_num : (0:ℝ) ≤ 11) ha' 2
  have hZ : 0 ≤ physicalL1 D z :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have ht := div_pos (mul_pos hw hR) hd
  have hU := smooth_leray (innerInput_smooth n hR hD hz)
  have hl (y : Torus) (hy : flatDist y x < innerWidth n 11 * R / D) :=
    innerInput_laplacian_bound n hR hD hz (by norm_num) ha'
      (innerWidth_cover n hd hx ((lt_div_iff₀' hd).mp hy))
  have hc := innerInput_mean n hR hD hz ha ha' hx
  dsimp only
  constructor
  · have h := (norm_slice_le_mean hU ht hl).trans (add_le_add
      (hc _ weight_smooth weight_tsupport.subset) le_rfl)
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg hp.le 3)).trans_eq ?_
    rw [innerVelocityFactor,innerWidth_eleven]
    field_simp
    ring
  · have h := gradient_of_means (C := rayCost (innerSlope 11)) hd ht hU
      (by positivity : 0 ≤ physicalL1 D z / (innerWidth n 11 * R)^3)
      (by positivity : 0 ≤ D^2 * (4*√3 * innerJetCost n 11 2 / R^5 * physicalL1 D z))
      hl (fun _ => hc _ (contDiff_dir _ weight_smooth)
        ((tsupport_dir _ _).trans weight_tsupport.subset))
    rw [innerWidth_eleven,mul_div_cancel₀ _ hd.ne'] at h
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ (zeta n)^3/3)).trans_eq ?_)
    · exact le_of_eq (by ring)
    · rw [innerGradientFactor]
      field_simp
      ring

theorem innerComponents (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40) (hz : SmoothSlice z)
    (hp : leray z = z) (hx : D * flatDist x 0 ≤ layer n R 8) :
    let d := leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z) - z
    ‖d x‖ ≤ innerVelocityFactor jetLeading * (zeta n)⁻¹^3 * (physicalL1 D z / R^3) ∧
    R * ‖spatialGradient D d x‖ ≤
      innerGradientFactor jetLeading * (zeta n)⁻¹^4 * (physicalL1 D z / R^3) := by
  have hd : 0 < D := by linarith
  have hs := zeta_pos n
  have hZ : 0 ≤ physicalL1 D z / R^3 :=
    div_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)) (by positivity)
  have h := innerComponents_scaled n hR hD hz hx
  dsimp only at h ⊢
  rw [leray_innerInput n hR hD hz,hp] at h
  constructor
  · rw [inv_pow,← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
    exact h.1.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (innerJet_scaled_le n)
        (mul_nonneg (by positivity) (mass_nonneg _)))) hZ)
  · rw [inv_pow,← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
    exact h.2.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (innerJet_scaled_le n) (by positivity))) hZ)

theorem innerComponents_m {N : ℕ} (hN : 1 ≤ N) (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hz : SmoothSlice z) (hp : leray z = z) (hx : D * flatDist x 0 ≤ layer n R 8)
    {M : ℝ} (hM : physicalL1 D z ≤ M) :
    let d := leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z) - z
    ‖d x‖ ≤ innerVelocityFactor jetLeading * 160^3 * Scale.m N n ^ 6 * (M / R^3) ∧
    R * ‖spatialGradient D d x‖ ≤
      innerGradientFactor jetLeading * 160^4 * Scale.m N n ^ 8 * (M / R^3) := by
  have hd : 0 < D := by linarith
  have hs := zeta_pos n
  have hZ : 0 ≤ physicalL1 D z / R^3 :=
    div_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)) (by positivity)
  have hm := div_le_div_of_nonneg_right hM (by positivity : 0 ≤ R^3)
  have h := innerComponents n hR hD hz hp hx
  have hv := innerVelocityFactor_nonneg jetLeading_nonneg
  have hg := innerGradientFactor_nonneg jetLeading_nonneg
  constructor
  · refine h.1.trans (mul_le_mul ?_ hm hZ (by positivity))
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) (Scale.inv_zeta_le hN n) 3) hv).trans_eq (by ring)
  · refine h.2.trans (mul_le_mul ?_ hm hZ (by positivity))
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) (Scale.inv_zeta_le hN n) 4) hg).trans_eq (by ring)

theorem innerdiff_m {N : ℕ} (hN : 1 ≤ N) (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hz : SmoothSlice z) (hp : leray z = z) (hx : D * flatDist x 0 ≤ layer n R 8)
    {M : ℝ} (hM : physicalL1 D z ≤ M) :
    let d := leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z) - z
    ‖d x‖ + R * ‖spatialGradient D d x‖ ≤
      innerDecayLeading * 160^4 * Scale.m N n ^ 8 * (M / R^3) := by
  have hd : 0 < D := by linarith
  have hZ : 0 ≤ physicalL1 D z / R^3 :=
    div_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)) (by positivity)
  have hl := innerDecayLeading_nonneg
  exact (innerdiff_decay n hR hD hz hp (a:=11) (by norm_num) (by norm_num) hx).trans
    (mul_le_mul (innerDecayCost_le_m hN n)
      (div_le_div_of_nonneg_right hM (by positivity)) hZ (by positivity))
end CriticalNS.Fourier
