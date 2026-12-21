module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 固定外径和长度的对数管道。先换元，再把 q = 2 与 q > 2 的积分分别估计。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Tube

open MeasureTheory Set Filter
open scoped Real Topology Interval

variable {q ε x X : ℝ}

def cost (q ε : ℝ) := ∫ r in (0:ℝ)..1, (r/(r^2+ε^2))^q * r

def profile (q x : ℝ) := x^(q+1)/(1+x^2)^q

def mass (q X : ℝ) := ∫ x in (0:ℝ)..X, profile q x

theorem rescale (hq : 0 < q) (he : 0 < ε) :
    cost q ε = ε^(2-q) * mass q (1/ε) := by
  let f (r : ℝ) := (r/(r^2+ε^2))^q * r
  have h := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1/ε) (f := f) ε
  rw [mul_zero, mul_one_div_cancel he.ne'] at h
  unfold cost mass
  change (∫ r in (0:ℝ)..1, f r) = _
  rw [← h,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (one_div_pos.mpr he).le] at hs
  have hs' := hs.1
  dsimp [f,profile]
  rw [show ε*s / ((ε*s)^2+ε^2) = s/ε/(1+s^2) by field_simp; ring,
    Real.div_rpow (by positivity) (by positivity),Real.div_rpow hs' he.le,
    Real.rpow_sub he,Real.rpow_two,Real.rpow_add' hs' (show q+1 ≠ 0 by linarith),Real.rpow_one]
  ring

theorem continuous_profile (hq : 0 ≤ q) : Continuous (profile q) :=
  (continuous_id.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ q+1))).div
    ((continuous_const.add (continuous_id.pow 2)).rpow_const (fun _ => Or.inr hq))
    (fun s => (Real.rpow_pos_of_pos (by positivity) _).ne')

theorem profile_nonneg (q : ℝ) (hx : 0 ≤ x) : 0 ≤ profile q x := by
  unfold profile
  positivity

theorem unit_mass_pos (hq : 0 ≤ q) : 0 < mass q 1 := by
  refine intervalIntegral.integral_pos zero_lt_one (continuous_profile hq).continuousOn
    (fun _ hs => profile_nonneg _ hs.1.le) ⟨1,right_mem_Icc.mpr zero_le_one,?_⟩
  unfold profile
  positivity

theorem mass_split (hq : 0 ≤ q) (X : ℝ) :
    mass q X = mass q 1 + ∫ x in (1:ℝ)..X, profile q x := by
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((continuous_profile hq).intervalIntegrable _ _) ((continuous_profile hq).intervalIntegrable _ _)).symm

theorem profile_tail (hq : 0 ≤ q) (hx : 1 ≤ x) : profile q x ≤ x^(1-q) := by
  have hx' := zero_lt_one.trans_le hx
  refine (div_le_div_of_nonneg_left (Real.rpow_nonneg hx'.le (q+1))
    (Real.rpow_pos_of_pos (pow_pos hx' 2) q)
    (Real.rpow_le_rpow (sq_nonneg x) (le_add_of_nonneg_left zero_le_one) hq)).trans_eq ?_
  rw [← Real.rpow_two,← Real.rpow_mul hx'.le,← Real.rpow_sub hx']
  ring_nf

theorem mass_above_two (hq : 2 < q) (hX : 1 ≤ X) :
    mass q 1 ≤ mass q X ∧ mass q X ≤ mass q 1 + 1/(q-2) := by
  have hq' : 0 ≤ q := by linarith
  have hn : (0:ℝ) ∉ [[1,X]] := notMem_uIcc_of_lt zero_lt_one (zero_lt_one.trans_le hX)
  have hc : ContinuousOn (fun x : ℝ => x^(1-q)) [[1,X]] :=
    continuousOn_id.rpow_const (fun _ hx => Or.inl (ne_of_mem_of_not_mem hx hn))
  rw [mass_split hq' X]
  refine ⟨le_add_of_nonneg_right (intervalIntegral.integral_nonneg hX
    (fun _ hs => profile_nonneg _ (zero_le_one.trans hs.1))), add_le_add le_rfl ?_⟩
  refine (intervalIntegral.integral_mono_on hX ((continuous_profile hq').intervalIntegrable _ _)
    hc.intervalIntegrable (fun _ hs => profile_tail hq' hs.1)).trans ?_
  rw [integral_rpow (Or.inr ⟨by linarith,hn⟩), Real.one_rpow,
    show 1-q+1 = -(q-2) by ring,div_neg,← neg_div,neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (zero_le_one.trans hX) _))
    (sub_nonneg.mpr hq.le)

theorem mass_two (X : ℝ) :
    mass 2 X = (Real.log (1+X^2) + (1+X^2)⁻¹ - 1)/2 := by
  let F (x : ℝ) := (Real.log (1+x^2) + (1+x^2)⁻¹)/2
  have hF (x : ℝ) : HasDerivAt F (profile 2 x) x := by
    have hd := ((hasDerivAt_id' x).pow 2).const_add 1
    have hn : 1+x^2 ≠ 0 := by positivity
    refine (((hd.log hn).add (hd.inv hn)).div_const 2).congr_deriv ?_
    simp only [Pi.pow_apply,profile,show (2:ℝ)+1 = 3 by norm_num,Real.rpow_ofNat]
    field_simp
    ring
  unfold mass
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    ((continuous_profile (by norm_num : (0:ℝ) ≤ 2)).intervalIntegrable _ _)]
  simp [F]
  ring

theorem cost_two (he : 0 < ε) :
    cost 2 ε = Real.log (1/ε) - 1/2 +
      (Real.log (1+ε^2) + ε^2/(1+ε^2))/2 := by
  rw [rescale (by norm_num : (0:ℝ) < 2) he,sub_self,Real.rpow_zero,one_mul,mass_two,
    show 1+(1/ε)^2 = (1+ε^2)*(1/ε)^2 by field_simp; ring,
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  have h : ((1+ε^2)*(1/ε)^2)⁻¹ = ε^2/(1+ε^2) := by field_simp
  rw [h]
  ring

theorem cost_two_bounds (he : 0 < ε) :
    Real.log (1/ε) - 1/2 ≤ cost 2 ε ∧ cost 2 ε ≤ Real.log (1/ε) - 1/2 + ε^2 := by
  rw [cost_two he]
  have hl := Real.log_nonneg (show 1 ≤ 1+ε^2 from le_add_of_nonneg_right (sq_nonneg ε))
  have hu := Real.log_le_sub_one_of_pos (show 0 < 1+ε^2 by positivity)
  have hr := div_le_self (sq_nonneg ε) (show 1 ≤ 1+ε^2 from le_add_of_nonneg_right (sq_nonneg ε))
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

theorem cost_above_two (hq : 2 < q) (he : 0 < ε) (he' : ε ≤ 1) :
    ε^(2-q) * mass q 1 ≤ cost q ε ∧ cost q ε ≤ ε^(2-q) * (mass q 1 + 1/(q-2)) := by
  rw [rescale (by linarith : 0 < q) he]
  have hs := mass_above_two hq ((one_le_div he).mpr he')
  exact ⟨mul_le_mul_of_nonneg_left hs.1 (by positivity),mul_le_mul_of_nonneg_left hs.2 (by positivity)⟩

end Hexagon.Tube
