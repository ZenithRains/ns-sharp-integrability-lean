module

public import CriticalNS.Vortex.PeriodicErrorEntries
public import CriticalNS.Vortex.CompactEntries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
将中心项和外副本估计化成统一的半径函数。
L 可取 1 + log(D/r)，上界仍分别列出平滑项与周期项的系数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill
open MeasureTheory Chart CriticalNS.Fourier
open scoped Real

variable {a r D L : ℝ} {K : Kernel} {ξ : Vec} {H : ℕ → ℝ}

def periodValueCost (H : ℕ → ℝ) : ℝ :=
  H 0 * (2 * (6 * 3^3 * (4*π)) + H 0) + 24576 * π

def periodFirstCost (H : ℕ → ℝ) : ℝ :=
  2 * ((1/100) * H 1 * (6 * 3^3 * (4*π) + H 0) + H 0 * (22 * 3^4 * (4*π/3))) +
    540672 * π / 100

theorem physical_profile_log (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) :
    1 ≤ 1 + Real.log (D/r) ∧ profileLog (r/D) ≤ 1 + Real.log (D/r) := by
  have h := profileLog_le (div_pos hr hD) ((div_le_iff₀ hD).mpr (by linarith))
  rw [one_div, inv_div] at h
  exact ⟨le_add_of_nonneg_right (Real.log_nonneg ((le_div_iff₀ hr).mpr (by linarith))), h⟩

theorem centerValueCost_le (hK : K.rOut ≤ 1) (hL : 1 ≤ L) (hl : profileLog a ≤ L) :
    centerValueCost a K ≤ 6 * 3^3 * (4*π) * L := by
  have hk := K.rOut_pos
  unfold centerValueCost
  rw [mul_assoc _ (4*π) L]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 4*π)) (by positivity : 0 ≤ 6 * (2+K.rOut)^3)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 2 + K.rOut ≤ 3) 3) (by norm_num))
    (mul_nonneg (by positivity) (by linarith))

theorem centerFirstCost_le (ha : 0 < a) (hK : K.rOut ≤ 1) :
    centerFirstCost a K ≤ 22 * 3^4 * (4*π/3) := by
  have hk := K.rOut_pos
  unfold centerFirstCost
  refine mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 2 + K.rOut ≤ 3) 4) (by norm_num))
    (mul_le_of_le_one_right (by positivity) ?_) (by positivity) (by positivity)
  exact pow_le_one₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))

theorem GreenComparison.value_scale_le (h : GreenComparison a K ξ H)
    (ha : 0 < a) (hK : K.rOut ≤ 1) (hL : 1 ≤ L) (hl : profileLog a ≤ L) :
    errorValueScale a K H ≤
      a^3 * (covarianceValueCost * K.rOut^2 + periodValueCost H * a^3 * L) := by
  have h₀ := h.nonneg ha 0
  have he := centerValueCost_le hK hL hl
  have hh := le_mul_of_one_le_right h₀ hL
  have hs : squareGap a K H ≤ H 0 * (2 * (6 * 3^3 * (4*π) * L) + H 0 * L) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left he
      (by norm_num : (0:ℝ) ≤ 2)) hh) h₀
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ a^6)) (le_refl (a^3 * (covarianceValueCost * K.rOut^2))))
    (le_mul_of_one_le_right (by positivity : 0 ≤ 24576 * π * a^6) hL)).trans_eq ?_
  unfold periodValueCost
  ring

theorem GreenComparison.first_scale_le (h : GreenComparison a K ξ H)
    (ha : 0 < a) (ha' : a ≤ 1/100) (hK : K.rOut ≤ 1)
    (hL : 1 ≤ L) (hl : profileLog a ≤ L) :
    errorFirstScale a K H ≤
      a^3 * (covarianceFirstCost * K.rOut^2 + periodFirstCost H * a^3 * L) := by
  have h₀ := h.nonneg ha 0
  have h₁ := h.nonneg ha 1
  have hLp : 0 < L := by linarith
  have he := centerValueCost_le hK hL hl
  have hh := le_mul_of_one_le_right h₀ hL
  have hs : squareFirstGap a K H ≤
      2 * ((1/100) * H 1 * (6 * 3^3 * (4*π) * L + H 0 * L) +
        H 0 * (22 * 3^4 * (4*π/3) * L)) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
    · refine (mul_le_mul_of_nonneg_left (add_le_add he hh)
        (by positivity : 0 ≤ a * H 1)).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha' h₁) (by positivity)
    · exact mul_le_mul_of_nonneg_left
        ((centerFirstCost_le ha hK).trans (le_mul_of_one_le_right (by positivity) hL)) h₀
  have hz : 540672 * π * a^7 ≤ 540672 * π * a^6 * (1/100) * L := by
    rw [pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ 540672 * π * a^6)).trans
      (le_mul_of_one_le_right (by positivity) hL)
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ a^6)) (le_refl (a^3 * (covarianceFirstCost * K.rOut^2))))
    hz).trans_eq ?_
  unfold periodFirstCost
  ring

theorem GreenComparison.period_value_nonneg (h : GreenComparison a K ξ H) (ha : 0 < a) :
    0 ≤ periodValueCost H := by
  have h₀ := h.nonneg ha 0
  unfold periodValueCost
  positivity

theorem GreenComparison.period_first_nonneg (h : GreenComparison a K ξ H) (ha : 0 < a) :
    0 ≤ periodFirstCost H := by
  have h₀ := h.nonneg ha 0
  have h₁ := h.nonneg ha 1
  unfold periodFirstCost
  positivity

theorem GreenComparison.error_tensor (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hk : (r/D)*K.rOut < 1/2) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    tensorMass (boxVolume D⁻¹) (periodError (r/D) K ξ) ≤
      9 * D^3 * errorValueScale (r/D) K H := by
  have ha := div_pos hr hD
  refine tensorMass_of_entries hD (smooth_periodError ha hk hξ) fun i j => ?_
  simpa only [partialMass, partials_nil, Real.norm_eq_abs] using h.error_value ha hk hK hξ i j

theorem GreenComparison.error_tensor_gradient (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hk : (r/D)*K.rOut < 1/2) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    r * tensorGradientMass D (periodError (r/D) K ξ) ≤
      27 * D^3 * errorFirstScale (r/D) K H := by
  have ha := div_pos hr hD
  have hc (l i j : Axis) :
      partialMass [l] (periodError (r/D) K ξ i j) ≤ errorFirstScale (r/D) K H / (r/D) := by
    have hb := h.error_first ha hk hK hξ i j l
    simp_rw [abs_mul, abs_of_pos ha, integral_const_mul] at hb
    rw [le_div_iff₀ ha, mul_comm]
    simpa only [partialMass, partials_cons, partials_nil, Real.norm_eq_abs] using hb
  refine (mul_le_mul_of_nonneg_left
    (tensorGradientMass_of_entries hD (smooth_periodError ha hk hξ) hc) hr.le).trans_eq ?_
  field_simp

def smoothingErrorCost := 9 * covarianceValueCost + 27 * covarianceFirstCost
def periodicErrorCost (H : ℕ → ℝ) := 9 * periodValueCost H + 27 * periodFirstCost H

theorem smoothingErrorCost_pos : 0 < smoothingErrorCost := by
  have h₀ := covarianceValueCost_nonneg
  have h₁ := covarianceFirstCost_pos
  unfold smoothingErrorCost
  positivity

theorem GreenComparison.periodic_error_nonneg (h : GreenComparison a K ξ H) (ha : 0 < a) :
    0 ≤ periodicErrorCost H := by
  have h₀ := h.period_value_nonneg ha
  have h₁ := h.period_first_nonneg ha
  unfold periodicErrorCost
  positivity

theorem GreenComparison.errorw_sharp (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hk : (r/D)*K.rOut < 1/2) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    tensorMass (boxVolume D⁻¹) (periodError (r/D) K ξ) +
      r * tensorGradientMass D (periodError (r/D) K ξ) ≤
      D^3 * (9 * errorValueScale (r/D) K H + 27 * errorFirstScale (r/D) K H) :=
  (add_le_add (h.error_tensor hD hr hk hK hξ)
    (h.error_tensor_gradient hD hr hk hK hξ)).trans_eq (by ring)

theorem GreenComparison.errorw (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    tensorMass (boxVolume D⁻¹) (periodError (r/D) K ξ) +
      r * tensorGradientMass D (periodError (r/D) K ξ) ≤
      r^3 * (smoothingErrorCost * K.rOut^2 +
        periodicErrorCost H * (r/D)^3 * (1 + Real.log (D/r))) := by
  have ha := div_pos hr hD
  have ha' : r/D ≤ 1/100 := (div_le_iff₀ hD).mpr (by linarith)
  have hk : (r/D)*K.rOut < 1/2 := by nlinarith
  obtain ⟨hL, hl⟩ := physical_profile_log hD hr hr'
  refine (h.errorw_sharp hD hr hk hK hξ).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (h.value_scale_le ha hK hL hl)
      (by norm_num : (0:ℝ) ≤ 9)) (mul_le_mul_of_nonneg_left
        (h.first_scale_le ha ha' hK hL hl) (by norm_num : (0:ℝ) ≤ 27)))
    (by positivity : 0 ≤ D^3)).trans_eq ?_)
  unfold smoothingErrorCost periodicErrorCost
  field_simp
  ring

theorem GreenComparison.errorw_linear (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    tensorMass (boxVolume D⁻¹) (periodError (r/D) K ξ) +
      r * tensorGradientMass D (periodError (r/D) K ξ) ≤
      r^3 * (smoothingErrorCost * K.rOut +
        periodicErrorCost H * (r/D)^3 * (1 + Real.log (D/r))) :=
  (h.errorw hD hr hr' hK hξ).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (sq_le K.rOut_pos.le hK)
      smoothingErrorCost_pos.le) le_rfl) (by positivity))

end CriticalNS.Hill
