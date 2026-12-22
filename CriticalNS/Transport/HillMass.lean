module

public import CriticalNS.Transport.HillDistribution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Hill 涡的输入质量和径向矩。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Real

theorem ball_volume : volume.real (Metric.ball (0 : Vec) 1) = π * 4 / 3 := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity)]

theorem radial_integral (f : ℝ → ℝ) :
    (∫ x : Vec, f ‖x‖) = 4 * π * (∫ r in Ioi (0 : ℝ), r ^ 2 * f r) := by
  rw [integral_fun_norm_addHaar volume f, ball_volume, show Module.finrank ℝ Vec = 3 by
    simp [Vec, Axis]]
  norm_num [smul_eq_mul]
  ring

theorem cut_power_integral (n : ℕ) (hn : n ≠ 0) :
    (∫ x, cut x ^ n) = 4 * π * ∫ r in (0 : ℝ)..1, r ^ 2 * (1 - r ^ 2) ^ n := by
  unfold cut
  rw [radial_integral (fun r => max 0 (1 - r ^ 2) ^ n),
    intervalIntegral.integral_of_le zero_le_one, ← Ioi_inter_Iic,
    ← setIntegral_indicator measurableSet_Iic]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  change r ^ 2 * max 0 (1 - r ^ 2) ^ n = _
  by_cases h : r ≤ 1
  · rw [indicator_of_mem (show r ∈ Iic (1 : ℝ) from h), max_eq_right (by nlinarith)]
  · rw [indicator_of_notMem (show r ∉ Iic (1 : ℝ) from h),
      max_eq_left (by nlinarith), zero_pow hn, mul_zero]

theorem integral_cut : (∫ x, cut x) = 8 * π / 15 := by
  have he := cut_power_integral 1 one_ne_zero
  simp only [pow_one] at he
  rw [he]
  simp_rw [show ∀ r : ℝ, r ^ 2 * (1 - r ^ 2) = r ^ 2 - r ^ 4 from fun r => by ring]
  have h1 : IntervalIntegrable (fun r : ℝ => r ^ 2) volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun r : ℝ => r ^ 4) volume 0 1 :=
    (continuous_id.pow 4).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2, integral_pow, integral_pow]
  norm_num
  ring

theorem integral_cut_sq : (∫ x, cut x ^ 2) = 32 * π / 105 := by
  rw [cut_power_integral 2 (by decide)]
  simp_rw [show ∀ r : ℝ, r ^ 2 * (1 - r ^ 2) ^ 2 = r ^ 2 - 2 * r ^ 4 + r ^ 6
    from fun r => by ring]
  have h1 : IntervalIntegrable (fun r : ℝ => r ^ 2) volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun r : ℝ => 2 * r ^ 4) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 4)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun r : ℝ => r ^ 6) volume 0 1 :=
    (continuous_id.pow 6).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num
  ring

theorem integral_k : (∫ x, k x) = 2 * π := by
  unfold k
  rw [integral_const_mul, integral_cut]
  ring

theorem integral_input (ξ : Vec) : (∫ x, input ξ x) = (2 * π) • ξ := by
  unfold input
  rw [integral_smul_const, integral_k]

theorem cut_compact : HasCompactSupport cut := by
  refine (isCompact_closedBall (0 : Vec) 1).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal ?_ Metric.isClosed_closedBall)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  exact hx (cut_outside h.le)

theorem cut_sq_integrable : Integrable (fun x => cut x ^ 2) :=
  (cut_continuous.pow 2).integrable_of_hasCompactSupport (by
    simp_rw [pow_two]
    exact HasCompactSupport.mul_left (f := cut) cut_compact)

theorem k_integrable : Integrable k :=
  (cut_continuous.integrable_of_hasCompactSupport cut_compact).const_mul _

/-- 散度等于 2 cut² − 4 s cut 的紧支撑向量场。 -/
def transverse (ξ : Vec) (j : Axis) (x : Vec) :=
  (x j - z ξ x * ξ j) * cut x ^ 2

def transverseD (ξ : Vec) (j : Axis) (x : Vec) :=
  (1 - ξ j ^ 2) * cut x ^ 2 - (x j - z ξ x * ξ j) * (4 * cut x * x j)

theorem cut_sq_deriv {u : ℝ → Vec} {h : Vec} {t : ℝ}
    (hu : HasDerivAt u h t) (hx : ‖u t‖ ≠ 1) :
    HasDerivAt (fun r => cut (u r) ^ 2) (-4 * cut (u t) * ⟪u t, h⟫) t := by
  rcases hx.lt_or_gt with hi | ho
  · have hd := (hu.norm_sq.const_sub 1).pow 2
    convert hd.congr_of_eventuallyEq (f₁ := fun r => cut (u r) ^ 2) ?_ using 1
    · rw [cut_inside hi.le]
      norm_num
      ring
    filter_upwards [hu.continuousAt.norm.eventually (gt_mem_nhds hi)] with r hr
    rw [cut_inside (le_of_lt hr)]
    rfl
  · rw [cut_outside ho.le, mul_zero, zero_mul]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hu.continuousAt.norm.eventually (lt_mem_nhds ho)] with r hr
    rw [cut_outside (le_of_lt hr)]
    norm_num

theorem transverse_deriv (ξ : Vec) (j : Axis) {u : ℝ → Vec} {t : ℝ}
    (hu : HasDerivAt u (axis j) t) (hx : ‖u t‖ ≠ 1) :
    HasDerivAt (fun r => transverse ξ j (u r)) (transverseD ξ j (u t)) t := by
  convert ((deriv_coord hu j).sub ((deriv_z hu ξ).mul_const (ξ j))).mul
    (cut_sq_deriv hu hx) using 1
  · rfl
  simp [transverseD]
  ring

theorem transverseD_integrable (ξ : Vec) (j : Axis) :
    Continuous (transverseD ξ j) ∧ Integrable (transverseD ξ j) := by
  have hp : Continuous (fun x : Vec => x j) := (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).continuous
  have hc : Continuous (transverseD ξ j) :=
    (continuous_const.mul (cut_continuous.pow 2)).sub
      ((hp.sub ((z_continuous ξ).mul continuous_const)).mul
        ((continuous_const.mul cut_continuous).mul hp))
  refine ⟨hc, hc.integrable_of_hasCompactSupport (cut_compact.mono' ?_)⟩
  intro x hx
  by_contra hn
  exact hx (by simp [transverseD, image_eq_zero_of_notMem_tsupport hn])

theorem integral_transverseD (ξ : Vec) (j : Axis) :
    (∫ x, transverseD ξ j x) = 0 := by
  have hp : Continuous (fun x : Vec => x j) := (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).continuous
  have hc : Continuous (transverse ξ j) :=
    (hp.sub ((z_continuous ξ).mul continuous_const)).mul (cut_continuous.pow 2)
  have ht : HasCompactSupport (transverse ξ j) := by
    refine cut_compact.mono' ?_
    intro x hx
    by_contra hn
    exact hx (by simp [transverse, image_eq_zero_of_notMem_tsupport hn])
  obtain ⟨hd, hi⟩ := transverseD_integrable ξ j
  exact integral_axis_zero j hc (hc.integrable_of_hasCompactSupport ht) hi hd.measurable
    (fun _ _ hu hx => transverse_deriv ξ j hu hx)

theorem sum_transverseD {ξ : Vec} (hξ : ‖ξ‖ = 1) (x : Vec) :
    ∑ j, transverseD ξ j x = 2 * cut x ^ 2 - 4 * cut x * s ξ x := by
  calc
    _ = ∑ j, ((1 - ξ j ^ 2) * cut x ^ 2 -
        4 * cut x * (x j ^ 2 - z ξ x * (x j * ξ j))) := by
      exact Finset.sum_congr rfl fun j _ => by unfold transverseD; ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_sum,
        ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, hξ]
      simp [s, z, Axis]
      ring

theorem cut_s_integrable (ξ : Vec) : Integrable (fun x => cut x * s ξ x) :=
  (cut_continuous.mul (s_continuous ξ)).integrable_of_hasCompactSupport cut_compact.mul_right

theorem integral_cut_s {ξ : Vec} (hξ : ‖ξ‖ = 1) :
    (∫ x, cut x * s ξ x) = 16 * π / 105 := by
  have he : (∫ x, ∑ j, transverseD ξ j x) = 0 := by
    rw [integral_finsetSum _ (fun j _ => (transverseD_integrable ξ j).2)]
    simp [integral_transverseD]
  simp_rw [sum_transverseD hξ, mul_assoc (4 : ℝ)] at he
  rw [integral_sub (cut_sq_integrable.const_mul 2) ((cut_s_integrable ξ).const_mul 4),
    integral_const_mul, integral_const_mul, integral_cut_sq] at he
  linarith


variable {ξ : Vec}

theorem q_from_energy (hξ : ‖ξ‖ = 1) :
    (∫ x, q ξ x) = (∫ x, ‖V ξ x‖ ^ 2) / 2 - 8 * π / 7 := by
  have he (x : Vec) : q ξ x =
      ‖V ξ x‖ ^ 2 / 2 - k x + 45 / 8 * (cut x * s ξ x) := by
    rw [q, k]
    ring
  simp_rw [he]
  rw [integral_add (((V_sq_integrable hξ).div_const 2).sub' k_integrable)
    ((cut_s_integrable ξ).const_mul (45 / 8)),
    integral_sub ((V_sq_integrable hξ).div_const 2) k_integrable, integral_div,
    integral_k, integral_const_mul, integral_cut_s hξ]
  ring

theorem flux_trace (hξ : ‖ξ‖ = 1) (x : Vec) :
    ∑ i, flux ξ i i x = ‖V ξ x‖ ^ 2 - k x - 3 * q ξ x := by
  have he (i : Axis) : flux ξ i i x = V ξ x i ^ 2 - k x * ξ i ^ 2 - q ξ x := by
    simp [flux, input]
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, hξ]
  simp [Axis]

theorem energy_from_q (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖V ξ x‖ ^ 2) = 2 * π + 3 * (∫ x, q ξ x) := by
  have he : (∫ x, ∑ i, flux ξ i i x) = 0 := by
    rw [integral_finsetSum _ (fun i _ => flux_integrable hξ i i)]
    simp [integral_flux hξ]
  simp_rw [flux_trace hξ] at he
  rw [integral_sub ((V_sq_integrable hξ).sub' k_integrable) ((q_integrable hξ).const_mul 3),
    integral_sub (V_sq_integrable hξ) k_integrable, integral_k, integral_const_mul] at he
  linarith

theorem integral_q (hξ : ‖ξ‖ = 1) : (∫ x, q ξ x) = 2 * π / 7 := by
  linarith [energy_from_q hξ, q_from_energy hξ]

theorem kinetic_energy (hξ : ‖ξ‖ = 1) : (∫ x, ‖V ξ x‖ ^ 2) = 20 * π / 7 := by
  rw [energy_from_q hξ, integral_q hξ]
  ring

theorem tensor_integrable (hξ : ‖ξ‖ = 1) (i j : Axis) :
    Integrable (fun x => V ξ x i * V ξ x j) := by
  have hc (l : Axis) : Continuous (fun x => V ξ x l) :=
    (EuclideanSpace.proj l : Vec →L[ℝ] ℝ).continuous.comp (V_continuous ξ)
  refine (V_sq_integrable hξ).mono' ((hc i).mul (hc j)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul (coord_le _ _) (coord_le _ _) (abs_nonneg _) (norm_nonneg _)

theorem integral_tensor (hξ : ‖ξ‖ = 1) (i j : Axis) :
    (∫ x, V ξ x i * V ξ x j) = 2 * π * ξ i * ξ j + (2 * π / 7) * axis i j := by
  have he := integral_flux hξ i j
  have ha : Integrable (fun x => input ξ x i * ξ j) :=
    (k_integrable.mul_const (ξ i)).mul_const (ξ j)
  unfold flux at he
  rw [integral_sub ((tensor_integrable hξ i j).sub' ha) ((q_integrable hξ).mul_const _),
    integral_sub (tensor_integrable hξ i j) ha, integral_mul_const, integral_mul_const,
    integral_q hξ] at he
  have hi : (∫ x, input ξ x i) = 2 * π * ξ i :=
    (integral_mul_const (ξ i) k).trans (by rw [integral_k])
  rw [hi] at he
  linarith

/-- 引理 2.3。标量 q 为明确函数，通量的对角元含有 −q。 -/
theorem traveling_vortex (hξ : ‖ξ‖ = 1) :
    Integrable (q ξ) ∧
    (∀ i : Axis, ∀ ψ : Vec → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∑ j, ∫ x, flux ξ i j x * fderiv ℝ ψ x (axis j)) = 0) ∧
    (∫ x, input ξ x) = (2 * π) • ξ ∧
    (∀ i j : Axis, (∫ x, V ξ x i * V ξ x j) = 2 * π * ξ i * ξ j + (2 * π / 7) * axis i j) ∧
    (∫ x, ‖V ξ x‖ ^ 2) = 20 * π / 7 :=
  ⟨q_integrable hξ, fun i _ => traveling hξ i, integral_input ξ, integral_tensor hξ,
    kinetic_energy hξ⟩


theorem pot_weak_gradient (ξ : Vec) (j : Axis) {ψ : Vec → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    (∫ x, pot ξ x * fderiv ℝ ψ x (axis j)) =
      -(∫ x, (input ξ x j - V ξ x j) * ψ x) := by
  have hc := pot_continuous ξ
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj j
  have hi : Continuous (fun x => input ξ x j - V ξ x j) :=
    (L.continuous.comp (input_continuous ξ)).sub (L.continuous.comp (V_continuous ξ))
  have h1 : Integrable (fun x => pot ξ x * ψ x) :=
    (hc.mul hψ.continuous).integrable_of_hasCompactSupport hs.mul_left
  have h2 : Continuous (fun x => (input ξ x j - V ξ x j) * ψ x) := hi.mul hψ.continuous
  have h3 : Continuous (fun x => pot ξ x * fderiv ℝ ψ x (axis j)) := hc.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := axis j)))
  have h2i := h2.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.mul_left
    (f := fun x => input ξ x j - V ξ x j) hs)
  have h3i := h3.integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.mul_left (f := pot ξ) (hs.fderiv_apply ℝ (axis j)))
  have h4 := integral_axis_zero j (hc.mul hψ.continuous) h1 (h2i.add h3i)
    ((h2.add h3).measurable) (fun u t hu hx => by
      have he := deriv_pot hu hx ξ
      rw [inner_axis, PiLp.sub_apply] at he
      exact he.mul (((hψ.differentiable one_ne_zero) (u t)).hasFDerivAt.comp_hasDerivAt t hu))
  simp only [Pi.add_apply, integral_add h2i h3i] at h4
  exact eq_neg_of_add_eq_zero_right h4

theorem pot_decay (hξ : ‖ξ‖ = 1) (x : Vec) : |pot ξ x| ≤ 8 / R x ^ 2 := by
  have hp := R_pos x
  rw [pot, abs_mul]
  refine (mul_le_mul ((abs_sub _ _).trans (add_le_add (k_decay x 3) (a_decay x)))
    (z_le_R hξ x) (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp; ring)

theorem pot_memLp_two (hξ : ‖ξ‖ = 1) : MemLp (pot ξ) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (pot_continuous ξ).aestronglyMeasurable]
  refine integrable_decay (n := 4) (C := 64) (by decide) (by norm_num)
    ((pot_continuous ξ).norm.pow 2).aestronglyMeasurable (fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (pot_decay hξ x) 2).trans ?_
  rw [div_pow, ← pow_mul]
  norm_num


end CriticalNS.Hill
