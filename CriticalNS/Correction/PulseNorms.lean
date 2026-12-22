module

public import CriticalNS.Correction.PeriodicPulse
public import CriticalNS.Correction.DampedOperators
import CriticalNS.Transport.PhysicalHeat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
第 4 节实际脉冲的速度矩、梯度和黏性项。
周期副本误差调和，取拉普拉斯后完全消失，二阶质量只用中心副本。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Bogovskii Damped HarmonicMean
open scoped Real ContDiff

variable {a l r b A : ℝ} {K : Hill.Kernel} {ξ : Vec}

/-- 中心立方体上一切 Green 修正的拉普拉斯相消。 -/
theorem laplacian_center_eq (ha : 0 < a) (hk : a*(1+K.rOut) ≤ 1/4)
    (hξ : ‖ξ‖ = 1) {x : Vec} (hx : x ∈ cube) :
    laplacianSlice (periodVelocity a K ξ) (wrap x) = ∑ j, centerSecond a K ξ j j x := by
  ext i
  have hi : inside x := fun i => (cube_coord hx i).trans_lt (by norm_num)
  have hh := defect_harmonic ha hk hξ hi i
  have hk' : a*K.rOut < 1/2 := by linarith
  have hd (j : Axis) :
      dir (axis j) (dir (axis j) (defect a K ξ i)) x =
        partialX j (partialX j (fun z => periodVelocity a K ξ z i)) (wrap x) -
          centerSecond a K ξ j j x i := by
    have he := defect_dirs ha hk' ξ i [j,j] x
    have hs : ContDiff ℝ ∞ (fun y => average K (V ξ) y i) :=
      (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).contDiff.comp (smooth_V K ξ)
    rw [funext (component_average K ξ i), scaled_dirs hs, dirs_coord (smooth_V K ξ),
      Pi.smul_apply, scaled] at he
    exact he
  unfold euclideanLaplace at hh
  simp_rw [hd, Finset.sum_sub_distrib] at hh
  rw [laplacianSlice_apply]
  let L := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
  change laplacianX (fun z => periodVelocity a K ξ z i) (wrap x) = L (∑ j, centerSecond a K ξ j j x)
  rw [map_sum]
  exact sub_eq_zero.mp hh

theorem laplacian_center_mass (ha : 0 < a) (hk : a*(1+K.rOut) ≤ 1/4) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖laplacianSlice (periodVelocity a K ξ) x‖ ∂dx) ≤ 3 * hessianConstant * a := by
  have hi (j : Axis) : IntegrableOn (fun x => ‖centerSecond a K ξ j j x‖) cube :=
    (centerSecond_integrable ha hξ K j j).norm.integrableOn
  rw [integral_wrap]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum Finset.univ (fun j _ => hi j))
    ((ae_restrict_mem cube_measurable).mono fun x hx => ?_)).trans ?_
  · dsimp only
    rw [laplacian_center_eq ha hk hξ hx]
    exact norm_sum_le _ _
  rw [integral_finsetSum _ (fun j _ => hi j)]
  refine (Finset.sum_le_sum fun j _ => centerSecond_mass ha hξ K j j).trans_eq ?_
  simp [Axis]
  ring

theorem integral_box_center (hl : 0 < l) (f : Torus → ℝ) (y : Torus) :
    (∫ x, f (x-y) ∂boxVolume l) = ∫ x, f x ∂boxVolume l := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  rw [integral_boxVolume hl, integral_boxVolume hl, integral_sub_right_eq_self]

theorem profile_laplacian (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (y x : Torus) :
    physicalLaplace l⁻¹ (profile l r K ξ y) x =
      l^2 • laplacianSlice (periodVelocity (l*r) K ξ) (x-y) := by
  rw [physicalLaplace, Pi.smul_apply, inv_pow, inv_inv]
  congr 1
  ext i
  simp only [laplacianSlice_apply, profile, sub_eq_add_neg]
  exact congrFun (laplacianX_translate (fun z => periodVelocity (l*r) K ξ z i) (-y)) x

theorem profile_laplacian_mass (hl : 0 < l) (hr : 0 < r)
    (hk : l*r*(1+K.rOut) ≤ 1/4) (hξ : ‖ξ‖ = 1) (y : Torus) :
    (∫ x, ‖physicalLaplace l⁻¹ (profile l r K ξ y) x‖ ∂boxVolume l) ≤
      3 * hessianConstant * r := by
  simp_rw [profile_laplacian, norm_smul, Real.norm_of_nonneg (sq_nonneg l)]
  rw [integral_const_mul, integral_box_center hl
    (fun x => ‖laplacianSlice (periodVelocity (l*r) K ξ) x‖), integral_boxVolume hl,
    ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (laplacian_center_mass (mul_pos hl hr) hk hξ)
    (by positivity : 0 ≤ l^2 * (l^3)⁻¹)).trans_eq (by field_simp)

theorem profile_mass_moment (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) :
    (∫ x, ‖profile l r K ξ y x‖ ∂boxVolume l) +
      (∫ x, flatDist x y/l * ‖spatialGradient l⁻¹ (profile l r K ξ y) x‖ ∂boxVolume l) ≤
      4*π * velocityCost * r^3 * profileLog (l*r) := by
  have ha := mul_pos hl hr
  have he (x : Torus) : flatDist x y/l * ‖spatialGradient l⁻¹ (profile l r K ξ y) x‖ =
      flatDist (x-y) 0 * ‖spatialGradient 1 (periodVelocity (l*r) K ξ) (x-y)‖ := by
    rw [profile_gradient_eq, norm_smul, Real.norm_of_nonneg hl.le, centered_dist]
    field_simp
  simp_rw [he, profile]
  rw [integral_box_center hl (fun t => ‖periodVelocity (l*r) K ξ t‖),
    integral_box_center hl (fun t => flatDist t 0 * ‖spatialGradient 1 (periodVelocity (l*r) K ξ) t‖),
    integral_boxVolume hl, integral_boxVolume hl, ← mul_add]
  refine (mul_le_mul_of_nonneg_left ((green_comparison ha hr' hK hξ).massw_unit ha hr' hK hξ)
    (by positivity)).trans_eq ?_
  unfold velocityCost
  field_simp

def profileSlopeCost := 4*π/3 * gradientTailCost greenCost

theorem profileSlopeCost_pos : 0 < profileSlopeCost :=
  mul_pos (by positivity) gradient_cost_pos

theorem profile_gradient_mass (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) :
    (∫ x, ‖spatialGradient l⁻¹ (profile l r K ξ y) x‖ ∂boxVolume l) ≤
      profileSlopeCost * r^2 * (1/(l*r+1))^3 := by
  have ha := mul_pos hl hr
  simp_rw [profile_gradient_eq, norm_smul, Real.norm_of_nonneg hl.le]
  rw [integral_const_mul, integral_box_center hl
    (fun t => ‖spatialGradient 1 (periodVelocity (l*r) K ξ) t‖), integral_boxVolume hl,
    ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    ((green_comparison ha hr' hK hξ).gradient_mass_unit ha hr' hK hξ)
    (by positivity)).trans_eq ?_
  unfold profileSlopeCost
  field_simp

theorem spatialGradient_smul {u : Slice} (hu : SmoothSlice u) (D A : ℝ) (x : Torus) :
    spatialGradient D (A • u) x = A • spatialGradient D u x := by
  ext i : 1
  rw [PiLp.smul_apply, spatialGradient_apply, spatialGradient_apply, partialSlice_smul hu,
    Pi.smul_apply, smul_comm]

theorem wave_mass_moment (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) :
    let u := A • profile l r K ξ y
    (∫ x, ‖u x‖ ∂boxVolume l) +
      (∫ x, flatDist x y/l * ‖spatialGradient l⁻¹ u x‖ ∂boxVolume l) ≤
      4*π * velocityCost * (|A| * r^3) * profileLog (l*r) := by
  have ha := mul_pos hl hr
  have hs := smooth_profile hl hr (by nlinarith : l*r*K.rOut < 1/2) ξ y
  dsimp only
  simp_rw [spatialGradient_smul hs, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    mul_left_comm (flatDist _ _/l) |A|, integral_const_mul]
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left (profile_mass_moment hl hr hr' hK hξ y)
    (abs_nonneg A)).trans_eq (by ring)

theorem wave_gradient_mass (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) :
    (∫ x, ‖spatialGradient l⁻¹ (A • profile l r K ξ y) x‖ ∂boxVolume l) ≤
      profileSlopeCost * (|A| * r^2) * (1/(l*r+1))^3 := by
  have ha := mul_pos hl hr
  have hs := smooth_profile hl hr (by nlinarith : l*r*K.rOut < 1/2) ξ y
  simp_rw [spatialGradient_smul hs, norm_smul, Real.norm_eq_abs, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (profile_gradient_mass hl hr hr' hK hξ y)
    (abs_nonneg A)).trans_eq (by ring)

theorem wave_laplacian_mass (hl : 0 < l) (hr : 0 < r)
    (hk : l*r*(1+K.rOut) ≤ 1/4) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) :
    (∫ x, ‖physicalLaplace l⁻¹ (A • profile l r K ξ y) x‖ ∂boxVolume l) ≤
      3 * hessianConstant * (|A| * r) := by
  have ha := mul_pos hl hr
  have hs := smooth_profile hl hr (by linarith : l*r*K.rOut < 1/2) ξ y
  have he : physicalLaplace l⁻¹ (A • profile l r K ξ y) =
      A • physicalLaplace l⁻¹ (profile l r K ξ y) := by
    rw [physicalLaplace, physicalLaplace, laplacianSlice_smul hs, smul_comm]
  rw [he]
  simp_rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (profile_laplacian_mass hl hr hk hξ y)
    (abs_nonneg A)).trans_eq (by ring)

theorem wave_top (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) (x : Torus) :
    let u := A • profile l r K ξ y
    ‖u x‖ ≤ valueTailCost greenCost * |A| ∧
      ‖spatialGradient l⁻¹ u x‖ ≤ gradientTailCost greenCost * (|A| / r) := by
  have ha := mul_pos hl hr
  have hs := smooth_profile hl hr (by nlinarith : l*r*K.rOut < 1/2) ξ y
  dsimp only
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, spatialGradient_smul hs, norm_smul,
    Real.norm_eq_abs]
  exact ⟨(mul_le_mul_of_nonneg_left (profile_top hl hr hr' hK hξ y x)
    (abs_nonneg A)).trans_eq (by ring), (mul_le_mul_of_nonneg_left
      (profile_gradient_top hl hr hr' hK hξ y x) (abs_nonneg A)).trans_eq (by ring)⟩

theorem wave_older (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) {M : ℝ} (hA : |A| * r ≤ M) (y x : Torus) :
    let u := A • profile l r K ξ y
    let ρ := flatDist x y/l
    ‖u x‖ + (r+ρ) * ‖spatialGradient l⁻¹ u x‖ ≤
      velocityCost * (M/r) * (1+ρ/r)⁻¹ ^ 3 := by
  have ha := mul_pos hl hr
  have hs := smooth_profile hl hr (by nlinarith : l*r*K.rOut < 1/2) ξ y
  have hd := div_nonneg (flatDist_nonneg x y) hl.le
  have hρ := add_pos_of_pos_of_nonneg hr hd
  have hu := velocityCost_pos
  dsimp only
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, spatialGradient_smul hs, norm_smul,
    Real.norm_eq_abs, mul_left_comm (r+_) |A|, ← mul_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add (profile_tail hl hr hr' hK hξ y x)
    (mul_le_mul_of_nonneg_left (profile_gradient_tail hl hr hr' hK hξ y x) hρ.le))
    (abs_nonneg A)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mpr hA) hu.le) (by positivity))
  rw [show 1 + flatDist x y/l/r = (r+flatDist x y/l)/r by field_simp, inv_div]
  unfold velocityCost
  field_simp

end CriticalNS.Pulse
