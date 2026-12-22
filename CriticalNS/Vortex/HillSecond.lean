module

public import CriticalNS.Vortex.HillShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 梯度平移的 L¹ 线性模。内部用仿射公式，外部用四阶齐次性，越界只损失一个壳层。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open scoped Real NNReal

theorem radial_direction_dist {x y : Vec} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖‖y‖⁻¹ • y - ‖x‖⁻¹ • x‖ ≤ 2 * ‖y - x‖ / ‖x‖ := by
  rw [le_div_iff₀ hx]
  have hx0 : ‖x‖ ≠ 0 := hx.ne'
  have hy0 : ‖y‖ ≠ 0 := hy.ne'
  have hmul : ‖‖y‖⁻¹ • y - ‖x‖⁻¹ • x‖ * ‖x‖ = ‖‖x‖ • (‖y‖⁻¹ • y - ‖x‖⁻¹ • x)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hx.le, mul_comm]
  have hsplit : ‖x‖ • (‖y‖⁻¹ • y - ‖x‖⁻¹ • x) = (y - x) + (‖x‖ - ‖y‖) • (‖y‖⁻¹ • y) := by
    have h1 : ‖x‖ * ‖y‖⁻¹ = 1 + (‖x‖ - ‖y‖) * ‖y‖⁻¹ := by
      field_simp
      ring
    rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hx0, one_smul, smul_smul, h1,
      add_smul, one_smul]
    abel
  rw [hmul, hsplit]
  have hunit : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hy.le, inv_mul_cancel₀ hy0]
  have htri : ‖(y - x) + (‖x‖ - ‖y‖) • (‖y‖⁻¹ • y)‖ ≤ ‖y - x‖ + |‖x‖ - ‖y‖| := by
    calc
      ‖(y - x) + (‖x‖ - ‖y‖) • (‖y‖⁻¹ • y)‖
          ≤ ‖y - x‖ + ‖(‖x‖ - ‖y‖) • (‖y‖⁻¹ • y)‖ := norm_add_le _ _
      _ = ‖y - x‖ + |‖x‖ - ‖y‖| := by
          rw [norm_smul, Real.norm_eq_abs, hunit, mul_one]
  have hrev : |‖x‖ - ‖y‖| ≤ ‖y - x‖ := by
    simpa [norm_sub_rev] using abs_norm_sub_norm_le x y
  linarith

theorem radial_power_dist {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r ≤ 2*s) :
    |(s^4)⁻¹ - (r^4)⁻¹| ≤ 30 * |s-r| / r^5 := by
  have hu : 0 ≤ 2 * s - r := by linarith
  have hfac : (s^4)⁻¹ - (r^4)⁻¹ = -(s - r) * (s^3 + s^2 * r + s * r^2 + r^3) / (s^4 * r^4) := by
    field_simp
    ring
  have hpos_sum : 0 ≤ s^3 + s^2 * r + s * r^2 + r^3 := by positivity
  have hpos_den : 0 < s^4 * r^4 := by positivity
  have habs : |(s^4)⁻¹ - (r^4)⁻¹| = |s - r| * (s^3 + s^2 * r + s * r^2 + r^3) / (s^4 * r^4) := by
    rw [hfac, abs_div, abs_mul, abs_neg, abs_of_nonneg hpos_sum, abs_of_pos hpos_den]
  rw [habs, div_le_div_iff₀ hpos_den (by positivity)]
  have hpoly : 0 ≤ 30 * s^4 - (s^3 + s^2 * r + s * r^2 + r^3) * r := by
    have hid : 30 * s^4 - (s^3 + s^2 * r + s * r^2 + r^3) * r =
        s^3 * (2 * s - r) + s^2 * (2 * s - r) * (2 * s + r) +
        s * (2 * s - r) * (4 * s^2 + 2 * s * r + r^2) +
        (2 * s - r) * (2 * s + r) * (4 * s^2 + r^2) := by ring
    rw [hid]
    positivity
  have hdiff : 0 ≤ 30 * |s - r| * (s^4 * r^4) -
      |s - r| * (s^3 + s^2 * r + s * r^2 + r^3) * r^5 := by
    have hid2 : 30 * |s - r| * (s^4 * r^4) -
        |s - r| * (s^3 + s^2 * r + s * r^2 + r^3) * r^5 =
        |s - r| * r^4 * (30 * s^4 - (s^3 + s^2 * r + s * r^2 + r^3) * r) := by ring
    rw [hid2]
    positivity
  linarith

variable {x y ξ h : Vec}

theorem dV_inside_bound (hξ : ‖ξ‖ = 1) (hh : ‖h‖ = 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖dV ξ y h - dV ξ x h‖ ≤ 9 * ‖y-x‖ := by
  rw [dV_inside_diff hx hy]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, hξ, hh, mul_one,
    abs_of_pos (by norm_num : (0:ℝ) < 6), abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
  have hs : |⟪h, ξ⟫| ≤ 1 := (z_bound hξ h).trans hh.le
  have ht := mul_le_mul_of_nonneg_right hs (norm_nonneg (y-x))
  have hp : |⟪y-x,h⟫| ≤ ‖y-x‖ := z_bound hh (y-x)
  linarith [z_bound hξ (y-x)]

theorem angular_bound (hξ : ‖ξ‖ = 1) (hh : ‖h‖ = 1) (hx : 1 < ‖x‖) :
    ‖angular ξ h (‖x‖⁻¹ • x)‖ ≤ 22 := by
  have hp : 0 < ‖x‖ := by linarith
  have hz := dV_decay hξ x hh
  rw [dV_angular _ _ hx, norm_smul, Real.norm_of_nonneg (by positivity), R_outside hx.le,
    inv_mul_eq_div, div_le_div_iff_of_pos_right (by positivity)] at hz
  exact hz


/-- 不越过界面的平移。径向因子的差商损失为 30，角向部分另有 2K。 -/
theorem exists_dV_no_crossing :
    ∃ C : ℝ, 0 < C ∧ ∀ {ξ h x y : Vec}, ‖ξ‖ = 1 → ‖h‖ = 1 → ‖y-x‖ ≤ 1 →
      x ∉ crossing ‖y-x‖ → ‖dV ξ y h - dV ξ x h‖ ≤ C * ‖y-x‖ / R x ^ 5 := by
  obtain ⟨K, hk⟩ := angular_lip
  refine ⟨30*22 + 2*K, by positivity, ?_⟩
  intro ξ h x y hξ hh hd hnc
  rcases no_crossing le_rfl hnc with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [R_inside hx, one_pow, div_one]
    exact (dV_inside_bound hξ hh hx hy).trans (mul_le_mul_of_nonneg_right
      (by linarith [K.coe_nonneg]) (norm_nonneg _))
  have hx' : 0 < ‖x‖ := by linarith
  have hy' : 0 < ‖y‖ := by linarith
  have hxy := R_shift x (y-x) hd
  rw [add_sub_cancel, R_outside hx.le, R_outside hy.le] at hxy
  have hunit (u : Vec) (hu : 0 < ‖u‖) : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hu.ne']
  let w (u : Vec) := angular ξ h (‖u‖⁻¹ • u)
  have hl : ‖w y - w x‖ ≤ K * (2 * ‖y-x‖ / ‖x‖) :=
    (hk _ _ _ _ hξ hh (hunit _ hx') (hunit _ hy')).trans
      (mul_le_mul_of_nonneg_left (radial_direction_dist hx' hy') K.coe_nonneg)
  have hp : |(‖y‖^4)⁻¹ - (‖x‖^4)⁻¹| ≤ 30 * ‖y-x‖ / ‖x‖^5 :=
    (radial_power_dist hx' hy' hxy).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le y x) (by norm_num)) (by positivity))
  rw [dV_angular _ _ hy, dV_angular _ _ hx, R_outside hx.le]
  change ‖(‖y‖^4)⁻¹ • w y - (‖x‖^4)⁻¹ • w x‖ ≤ _
  rw [show (‖y‖^4)⁻¹ • w y - (‖x‖^4)⁻¹ • w x =
      ((‖y‖^4)⁻¹ - (‖x‖^4)⁻¹) • w y + (‖x‖^4)⁻¹ • (w y - w x) by
        rw [sub_smul, smul_sub, sub_add_sub_cancel]]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine (add_le_add (mul_le_mul hp (angular_bound hξ hh hy) (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left hl (by positivity))).trans_eq ?_
  field_simp


end CriticalNS.Hill
