module

public import CriticalNS.Correction.GreenExterior
public import CriticalNS.Vortex.QuadraticCovariance
public import CriticalNS.Correction.PeriodicEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
用紧支撑输入计算 Hill 周期速度的能量。投影自伴使长尾的对数消失，
卷积交换子再给出平滑宽度的二次余量。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill
open MeasureTheory Chart CriticalNS.Fourier Pulse
open scoped Real RealInnerProductSpace ContDiff

variable {a r D : ℝ} {K : Kernel} {ξ : Vec} {H : ℕ → ℝ}

theorem cut_sub_le (x y : Vec) : cut x - cut y ≤ 2 * dist x y := by
  have hd := norm_sub_norm_le y x
  rw [← dist_eq_norm, dist_comm] at hd
  by_cases hx : ‖x‖ ≤ 1
  · rw [cut_inside hx]
    by_cases hy : ‖y‖ ≤ 1
    · rw [cut_inside hy]
      have h := mul_le_mul_of_nonneg_right hd (add_nonneg (norm_nonneg y) (norm_nonneg x))
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add hy hx) (dist_nonneg (x := x) (y := y))]
    rw [cut_outside (le_of_not_ge hy)]
    nlinarith [sq_nonneg (1 - ‖x‖)]
  rw [cut_outside (le_of_not_ge hx)]
  linarith [show 0 ≤ cut y from le_max_left _ _, dist_nonneg (x := x) (y := y)]

theorem k_lipschitz : LipschitzWith (15/2) k := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, k, k, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 15/4)]
  have h : |cut x - cut y| ≤ 2 * dist x y := by
    rw [abs_le]
    have h' := cut_sub_le y x
    rw [dist_comm] at h'
    exact ⟨by linarith, cut_sub_le x y⟩
  norm_num
  linarith

theorem k_oscillation (x y : Vec) (hy : ‖y‖ < K.rOut) :
    |average K k x - k (x-y)| ≤ 15 * K.rOut := by
  have hk := K.rOut_pos
  rw [← Real.dist_eq]
  refine dist_convolution_le (by positivity) K.support_normed_eq.subset
    K.nonneg_normed K.integral_normed k_continuous.aestronglyMeasurable ?_
  intro z hz
  rw [Metric.mem_ball] at hz
  refine (k_lipschitz.dist_le_mul z (x-y)).trans ?_
  have hd := dist_triangle z x (x-y)
  rw [dist_eq_norm x (x-y), sub_sub_cancel] at hd
  push_cast
  linarith

def axialV (ξ x : Vec) := ⟪ξ, V ξ x⟫

theorem axialV_continuous (ξ : Vec) : Continuous (axialV ξ) :=
  continuous_const.inner (V_continuous ξ)

theorem axialV_identity (hξ : ‖ξ‖ = 1) (x : Vec) :
    k x * axialV ξ x = k x + 45/8 * cut x^2 - 45/8 * (cut x * s ξ x) := by
  rcases le_total ‖x‖ 1 with hx | hx
  · rw [axialV, real_inner_comm, inner_V_ξ hξ, a_inside hx, b_inside hx, k, cut_inside hx, s]
    ring
  rw [k, cut_outside hx]
  ring

theorem integral_k_axialV (hξ : ‖ξ‖ = 1) :
    Integrable (fun x => k x * axialV ξ x) ∧ (∫ x, k x * axialV ξ x) = CV := by
  simp_rw [axialV_identity hξ]
  have hi := cut_sq_integrable.const_mul (45/8)
  have hj := (cut_s_integrable ξ).const_mul (45/8)
  refine ⟨(k_integrable.add hi).sub hj, ?_⟩
  have hm : Integrable (fun x => k x + (45/8) * cut x^2) := k_integrable.add hi
  rw [integral_sub hm hj, integral_add k_integrable hi, integral_const_mul,
    integral_const_mul, integral_k, integral_cut_sq, integral_cut_s hξ, CV]
  ring

def smoothingEnergyCost := 15 * (22 * decayMass 4)

theorem smoothingEnergyCost_nonneg : 0 ≤ smoothingEnergyCost := by
  have h : 0 ≤ decayMass 4 := integral_nonneg (fun x => by
    have := R_pos x
    positivity)
  unfold smoothingEnergyCost
  positivity

theorem covariance_energy (hξ : ‖ξ‖ = 1) (K : Kernel) :
    Integrable (covariance K k (axialV ξ)) ∧
      (∫ x, ‖covariance K k (axialV ξ) x‖) ≤ smoothingEnergyCost * K.rOut^2 := by
  have hk := K.rOut_pos
  have hD : 0 ≤ decayMass 4 := integral_nonneg (fun x => by
    have := R_pos x
    positivity)
  have he : smoothingEnergyCost * K.rOut^2 =
      (15 * K.rOut) * (22 * decayMass 4 * K.rOut) := by unfold smoothingEnergyCost; ring
  rw [he]
  refine covariance_integral_increment k_continuous (axialV_continuous ξ).locallyIntegrable
    (axialV_continuous ξ).measurable (by positivity) k_oscillation ?_
  intro y hy
  obtain ⟨hi, hb⟩ := V_translation_L1 hξ y
  have hi' : Integrable (fun x => axialV ξ (x-y) - axialV ξ x) := by
    simp only [axialV, ← inner_sub_right]
    exact (innerSL ℝ ξ : Vec →L[ℝ] ℝ).integrable_comp hi
  refine ⟨hi', (integral_mono hi'.abs hi.norm fun x => ?_).trans
    (hb.trans (mul_le_mul_of_nonneg_left hy.le (by positivity)))⟩
  rw [axialV, axialV, ← inner_sub_right]
  simpa only [hξ, one_mul] using abs_real_inner_le_norm ξ (V ξ (x-y)-V ξ x)

def averagedPair (K : Kernel) (ξ x : Vec) : ℝ :=
  ⟪average K (input ξ) x, average K (V ξ) x⟫

theorem averagedPair_eq (K : Kernel) (ξ x : Vec) :
    averagedPair K ξ x = covariance K k (axialV ξ) x +
      average K (fun y => k y * axialV ξ y) x := by
  have he : average K (input ξ) x = average K k x • ξ := by
    rw [average_eq, average_eq, ← integral_smul_const]
    exact integral_congr_ae <| ae_of_all _ fun y => (smul_assoc _ _ _).symm
  have hi := average_integrable K (V_continuous ξ).locallyIntegrable x
  have hm : ⟪ξ, average K (V ξ) x⟫ = average K (axialV ξ) x := by
    rw [average_eq, ← integral_inner hi]
    exact integral_congr_ae (ae_of_all _ fun y => real_inner_smul_right _ _ _)
  rw [averagedPair, he, real_inner_smul_left, hm, covariance, sub_add_cancel]

theorem averagedPair_integral (hξ : ‖ξ‖ = 1) (K : Kernel) :
    Integrable (averagedPair K ξ) ∧
      |(∫ x, averagedPair K ξ x) - CV| ≤ smoothingEnergyCost * K.rOut^2 := by
  have hc := covariance_energy hξ K
  have hp := integral_k_axialV hξ
  have hi := average_isIntegrable K hp.1
  have he : averagedPair K ξ = fun x => covariance K k (axialV ξ) x +
      average K (fun y => k y * axialV ξ y) x := funext (averagedPair_eq K ξ)
  rw [he]
  refine ⟨hc.1.add hi, ?_⟩
  rw [integral_add hc.1 hi, integral_average K hp.1, hp.2, add_sub_cancel_right, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans hc.2

theorem averagedPair_center (ha : 0 < a) (hk : a*(1+K.rOut) ≤ 1/2) (ξ : Vec) :
    (∫ x, ⟪periodInput a K ξ x, average K (V ξ) (a⁻¹ • rep x)⟫ ∂dx) =
      a^3 * (∫ y, averagedPair K ξ y) := by
  rw [integral_wrap]
  refine (setIntegral_congr_fun (g := scaled a (averagedPair K ξ)) cube_measurable
    (fun x hx => ?_)).trans ?_
  · rw [rep_wrap hx, periodInput_on_cube ha hk ξ hx]
    rfl
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).trans
    (integral_scaled ha _)
  have h : 1/2 ≤ ‖x‖ := le_of_not_gt (fun h => hx (cube_of_norm_lt h))
  rw [scaled, averagedPair, average_input_support ξ K, inner_zero_left]
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, le_inv_mul_iff₀ ha]
  exact hk.trans h

theorem centeredPair_integrable (ha : 0 < a) (hk : a*(1+K.rOut) ≤ 1/2) (hξ : ‖ξ‖ = 1) :
    Integrable (fun x => ⟪periodInput a K ξ x, average K (V ξ) (a⁻¹ • rep x)⟫) dx := by
  have hi : Integrable (scaled a (averagedPair K ξ)) :=
    (averagedPair_integral hξ K).1.comp_smul (inv_ne_zero ha.ne')
  refine (integrable_rep.mpr hi.integrableOn).congr (ae_of_all _ fun x => ?_)
  have he := periodInput_on_cube ha hk ξ (rep_mem x)
  rw [wrap_rep] at he
  dsimp only
  rw [he]
  rfl

theorem energy_pairing (ha : 0 < a) (hk : a*K.rOut < 1/2) (ξ : Vec) :
    (∫ x, ‖periodVelocity a K ξ x‖^2 ∂dx) =
      ∫ x, ⟪periodInput a K ξ x, periodVelocity a K ξ x⟫ ∂dx := by
  have h := integral_inner_leray_eq (smooth_periodInput ha hk ξ) (smooth_periodVelocity ha hk ξ)
    (integral_periodVelocity ha hk ξ) (periodVelocity_div ha hk ξ)
  unfold periodVelocity at h ⊢
  simpa only [real_inner_self_eq_norm_sq] using h

def periodicEnergyCost (H : ℕ → ℝ) := 2 * π * √3 * H 0

theorem GreenComparison.energy_defect (h : GreenComparison a K ξ H)
    (ha : 0 < a) (hk : a*(1+K.rOut) < 1/2) (hξ : ‖ξ‖ = 1) :
    |(∫ x, ‖periodVelocity a K ξ x‖^2 ∂dx) - a^3 * (∫ y, averagedPair K ξ y)| ≤
      periodicEnergyCost H * a^6 := by
  have hk' : a*K.rOut < 1/2 := by linarith
  have hu := smooth_periodInput ha hk' ξ
  have hi := integrable_inner_slice hu (smooth_periodVelocity ha hk' ξ)
  have hj := centeredPair_integrable ha hk.le hξ
  rw [energy_pairing ha hk' ξ, ← averagedPair_center ha hk.le ξ, ← integral_sub hi hj]
  refine abs_integral_le_integral_abs.trans ?_
  have hf : Integrable (fun x => ⟪periodInput a K ξ x, periodVelocity a K ξ x⟫ -
      ⟪periodInput a K ξ x, average K (V ξ) (a⁻¹ • rep x)⟫) dx := hi.sub hj
  refine (integral_mono hf.abs (hu.integrable.norm.mul_const (√3 * (H 0 * a^3))) ?_).trans_eq ?_
  · intro x
    have h₀ := h.vector [] (rep_mem x)
    simp only [partialsSlice_nil, wrap_rep, List.length_nil, pow_zero, inv_one, one_smul,
      List.map_nil, Bogovskii.dirs_nil] at h₀
    dsimp only
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _))
  rw [integral_mul_const, integral_norm_periodInput ha hk hξ, periodicEnergyCost]
  ring

theorem GreenComparison.energyw_unit (h : GreenComparison a K ξ H)
    (ha : 0 < a) (hk : a*(1+K.rOut) < 1/2) (hξ : ‖ξ‖ = 1) :
    |(∫ x, ‖periodVelocity a K ξ x‖^2 ∂dx) - a^3 * CV| ≤
      a^3 * (smoothingEnergyCost * K.rOut^2 + periodicEnergyCost H * a^3) := by
  have hs : |a^3 * (∫ y, averagedPair K ξ y) - a^3 * CV| ≤
      a^3 * (smoothingEnergyCost * K.rOut^2) := by
    rw [← mul_sub, abs_mul, abs_of_pos (pow_pos ha _)]
    exact mul_le_mul_of_nonneg_left (averagedPair_integral hξ K).2 (by positivity)
  refine (abs_sub_le _ _ _).trans ((add_le_add (h.energy_defect ha hk hξ) hs).trans_eq ?_)
  ring

theorem GreenComparison.energyw (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hk : (r/D)*(1+K.rOut) < 1/2) (hξ : ‖ξ‖ = 1) :
    |(∫ x, ‖periodVelocity (r/D) K ξ x‖^2 ∂boxVolume D⁻¹) - CV * r^3| ≤
      r^3 * (smoothingEnergyCost * K.rOut^2 + periodicEnergyCost H * (r/D)^3) := by
  have ha := div_pos hr hD
  rw [integral_boxVolume (inv_pos.mpr hD), inv_pow, inv_inv,
    show CV * r^3 = D^3 * ((r/D)^3 * CV) by field_simp, ← mul_sub, abs_mul,
    abs_of_pos (pow_pos hD _)]
  exact (mul_le_mul_of_nonneg_left (h.energyw_unit ha hk hξ) (pow_pos hD _).le).trans_eq
    (by field_simp)

theorem GreenComparison.periodic_energy_nonneg (h : GreenComparison a K ξ H) (ha : 0 < a) :
    0 ≤ periodicEnergyCost H := by
  have h₀ := h.nonneg ha 0
  unfold periodicEnergyCost
  positivity

theorem GreenComparison.energyw_linear (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    |(∫ x, ‖periodVelocity (r/D) K ξ x‖^2 ∂boxVolume D⁻¹) - CV * r^3| ≤
      r^3 * (smoothingEnergyCost * K.rOut + periodicEnergyCost H * (r/D)^3) := by
  have ha := div_pos hr hD
  have ha' : r/D ≤ 1/100 := (div_le_iff₀ hD).mpr (by linarith)
  have hk : r/D * (1+K.rOut) < 1/2 := by nlinarith
  exact (h.energyw hD hr hk hξ).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (sq_le K.rOut_pos.le hK)
      smoothingEnergyCost_nonneg) le_rfl) (by positivity))

/-- 尺度 l、幅值 b、平移中心 c 均保留。乘子 A 可任取实数。 -/
theorem GreenComparison.energyw_amplitude {l b : ℝ} (h : GreenComparison (l*r) K ξ H)
    (hl : 0 < l) (hb : 0 < b) (hr : 0 < r) (hk : (l*r)*(1+K.rOut) < 1/2) (hξ : ‖ξ‖ = 1)
    (c : Torus) (A : ℝ) :
    |(∫ x, ‖(Scale.U b l * A) • periodVelocity (l*r) K ξ (x-c)‖^2 ∂dx) -
      b*l*(CV*r^3*A^2)| ≤
      b*l*(r^3*A^2) * (smoothingEnergyCost * K.rOut^2 + periodicEnergyCost H * (l*r)^3) := by
  have he : b*l*(CV*r^3*A^2) = (Scale.U b l*A)^2*((l*r)^3*CV) := by
    rw [← Scale.U_energy hb hl]
    ring
  rw [translated_energy_eq, he, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (h.energyw_unit (mul_pos hl hr) hk hξ)
    (sq_nonneg (Scale.U b l*A))).trans_eq ?_
  rw [← Scale.U_energy hb hl]
  ring

end CriticalNS.Hill
