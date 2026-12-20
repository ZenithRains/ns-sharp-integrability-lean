module

public import Hexagon.HillDerivative
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 周期投影修正的固定外场。只在非零点使用方向导数公式。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

def dipole (ξ x : Vec) : ℝ := ⟪x,ξ⟫/(2*‖x‖^3)

private theorem hasFDerivAt_div_real {f g : Vec → ℝ} {f' g' : Vec →L[ℝ] ℝ} {x : Vec}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y) (f x • ((-(g x ^ 2)⁻¹) • g') + (g x)⁻¹ • f') x := by
  have hinv : HasFDerivAt (fun y => (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt x hg
  have hmul : HasFDerivAt (fun y => f y * (g y)⁻¹)
      (f x • ((-(g x ^ 2)⁻¹) • g') + (g x)⁻¹ • f') x := hf.mul hinv
  have hdiv : (fun y => f y * (g y)⁻¹) = (fun y => f y / g y) := by
    ext y
    exact (div_eq_mul_inv (f y) (g y)).symm
  rwa [hdiv] at hmul

private theorem hasFDerivAt_radius {x : Vec} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Vec => ‖y‖) ((‖x‖⁻¹) • innerSL ℝ x) x := by
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hsq : HasFDerivAt (fun y : Vec => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsqrt := hsq.sqrt (pow_ne_zero 2 hx0)
  have heq : (fun y : Vec => √(‖y‖ ^ 2)) = (fun y : Vec => ‖y‖) := by
    ext y
    exact Real.sqrt_sq (norm_nonneg y)
  rw [heq, Real.sqrt_sq (norm_nonneg x)] at hsqrt
  have hclm : (1 / (2 * ‖x‖)) • (2 : ℕ) • innerSL ℝ x = (‖x‖⁻¹) • innerSL ℝ x := by
    ext v
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    field_simp
  rwa [hclm] at hsqrt

private theorem hasFDerivAt_inner_const (v x : Vec) :
    HasFDerivAt (fun y : Vec => ⟪y, v⟫) (innerSL ℝ v) x := by
  have heq : (fun y : Vec => ⟪y, v⟫) = innerSL ℝ v := by
    ext y
    rw [innerSL_apply_apply, real_inner_comm]
  rw [heq]
  exact (innerSL ℝ v).hasFDerivAt

theorem exterior_dipole {x : Vec} (hx : x ≠ 0) (h ξ : Vec) :
    fderiv ℝ (dipole ξ) x h =
      ⟪ξ,h⟫/(2*‖x‖^3) - 3*⟪x,ξ⟫*⟪x,h⟫/(2*‖x‖^5) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hg0 : 2 * ‖x‖ ^ 3 ≠ 0 := by positivity
  have hnum : HasFDerivAt (fun y : Vec => ⟪y, ξ⟫) (innerSL ℝ ξ) x :=
    hasFDerivAt_inner_const ξ x
  have hden : HasFDerivAt (fun y : Vec => 2 * ‖y‖ ^ 3)
      ((2 : ℝ) • ((3 • ‖x‖ ^ (3 - 1)) • ((‖x‖⁻¹) • innerSL ℝ x))) x :=
    ((hasFDerivAt_radius hx).pow 3).const_mul 2
  have hdip : HasFDerivAt (dipole ξ) _ x :=
    hasFDerivAt_div_real hnum hden hg0
  rw [hdip.fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem exterior_dipole_twice {x : Vec} (hx : x ≠ 0) (h ξ : Vec) :
    fderiv ℝ (fun y => fderiv ℝ (dipole ξ) y h) x h =
      15*⟪x,ξ⟫*⟪x,h⟫^2/(2*‖x‖^7) -
      (6*⟪ξ,h⟫*⟪x,h⟫ + 3*⟪x,ξ⟫*‖h‖^2)/(2*‖x‖^5) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hg3 : 2 * ‖x‖ ^ 3 ≠ 0 := by positivity
  have hg5 : 2 * ‖x‖ ^ 5 ≠ 0 := by positivity
  have hden3 : HasFDerivAt (fun y : Vec => 2 * ‖y‖ ^ 3)
      ((2 : ℝ) • ((3 • ‖x‖ ^ (3 - 1)) • ((‖x‖⁻¹) • innerSL ℝ x))) x :=
    ((hasFDerivAt_radius hx).pow 3).const_mul 2
  have hden5 : HasFDerivAt (fun y : Vec => 2 * ‖y‖ ^ 5)
      ((2 : ℝ) • ((5 • ‖x‖ ^ (5 - 1)) • ((‖x‖⁻¹) • innerSL ℝ x))) x :=
    ((hasFDerivAt_radius hx).pow 5).const_mul 2
  have hterm1 : HasFDerivAt (fun y : Vec => ⟪ξ, h⟫ / (2 * ‖y‖ ^ 3)) _ x :=
    hasFDerivAt_div_real (hasFDerivAt_const ⟪ξ, h⟫ x) hden3 hg3
  have hnum2 : HasFDerivAt (fun y : Vec => 3 * ⟪y, ξ⟫ * ⟪y, h⟫) _ x :=
    ((hasFDerivAt_inner_const ξ x).const_mul 3).mul (hasFDerivAt_inner_const h x)
  have hterm2 : HasFDerivAt (fun y : Vec => 3 * ⟪y, ξ⟫ * ⟪y, h⟫ / (2 * ‖y‖ ^ 5)) _ x :=
    hasFDerivAt_div_real hnum2 hden5 hg5
  have hsub : HasFDerivAt
      (fun y : Vec => ⟪ξ, h⟫ / (2 * ‖y‖ ^ 3) - 3 * ⟪y, ξ⟫ * ⟪y, h⟫ / (2 * ‖y‖ ^ 5)) _ x :=
    hterm1.sub hterm2
  have hev : (fun y : Vec => fderiv ℝ (dipole ξ) y h) =ᶠ[nhds x]
      (fun y : Vec => ⟪ξ, h⟫ / (2 * ‖y‖ ^ 3) - 3 * ⟪y, ξ⟫ * ⟪y, h⟫ / (2 * ‖y‖ ^ 5)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact exterior_dipole hy h ξ
  have hfd : HasFDerivAt (fun y : Vec => fderiv ℝ (dipole ξ) y h) _ x :=
    hsub.congr_of_eventuallyEq hev
  rw [hfd.fderiv]
  simp only [add_apply, sub_apply, zero_apply, smul_apply, innerSL_apply_apply,
    nsmul_eq_mul, smul_eq_mul, real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem dipole_harmonic {x : Vec} (hx : x ≠ 0) (ξ : Vec) :
    ∑ i, fderiv ℝ (fun y => fderiv ℝ (dipole ξ) y (axis i)) x (axis i) = 0 := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [exterior_dipole_twice hx, inner_axis, axis_norm, one_pow, mul_one,
    Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
  simp_rw [mul_assoc (6:ℝ)]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, ← inner_sum,
    real_inner_comm ξ x, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num [Axis]
  field_simp
  ring

theorem dipole_smooth {x : Vec} (hx : x ≠ 0) (ξ : Vec) :
    ContDiffAt ℝ ∞ (dipole ξ) x := by
  have h : 0 < ‖x‖ := norm_pos_iff.mpr hx
  exact (contDiffAt_id.inner ℝ contDiffAt_const).div
    (contDiffAt_const.mul ((contDiffAt_norm ℝ hx).pow 3)) (by positivity)


end Hexagon.Hill
