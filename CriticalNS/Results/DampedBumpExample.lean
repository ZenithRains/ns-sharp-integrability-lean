module

public import CriticalNS.Foundation.Profile
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 公开版定理 1.1 后的指定能量示例。零集取闭端点，时间支撑是非零集的闭包。 -/

@[expose] public section
noncomputable section
namespace CriticalNS

open MeasureTheory Set
open scoped ContDiff

def exampleEnergy (T t : ℝ) := expNegInvGlue (1-(4*t/T-2)^2)

theorem exampleEnergy_formula (T t : ℝ) :
    exampleEnergy T t = if |4*t/T-2| < 1 then Real.exp (-1/(1-(4*t/T-2)^2)) else 0 := by
  simp only [exampleEnergy,expNegInvGlue,← sq_lt_one_iff_abs_lt_one]
  by_cases h : (4*t/T-2)^2 < 1
  · rw [ite_eq_right (by linarith),ite_eq_left h,neg_div,one_div]
  rw [ite_eq_left (by linarith),ite_eq_right h]

theorem exampleEnergy_nonneg (T t : ℝ) : 0 ≤ exampleEnergy T t := expNegInvGlue.nonneg _

theorem exampleEnergy_smooth (T : ℝ) : ContDiff ℝ ∞ (exampleEnergy T) := by
  refine (expNegInvGlue.contDiff (n := ⊤)).comp (f := fun t : ℝ => 1-(4*t/T-2)^2) ?_
  exact contDiff_const.sub ((((contDiff_const.mul contDiff_id).div_const T).sub contDiff_const).pow 2)

variable {T : ℝ}

theorem exampleEnergy_support (hT : 0 < T) :
    Function.support (exampleEnergy T) = Ioo (T/4) (3*T/4) := by
  ext t
  simp only [Function.mem_support,exampleEnergy,ne_eq,expNegInvGlue.zero_iff_nonpos,not_le,
    sub_pos,sq_lt_one_iff_abs_lt_one,abs_lt,mem_Ioo]
  rw [lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hT,div_lt_iff₀ hT]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem exampleEnergy_tsupport (hT : 0 < T) :
    tsupport (exampleEnergy T) = Icc (T/4) (3*T/4) := by
  rw [tsupport,exampleEnergy_support hT,closure_Ioo (by linarith : T/4 ≠ 3*T/4)]

theorem exampleEnergy_midpoint (hT : 0 < T) : exampleEnergy T (T/2) = Real.exp (-1) := by
  rw [exampleEnergy,show 4*(T/2)/T-2 = 0 by field_simp; ring]
  norm_num [expNegInvGlue]

theorem bump_example
    (h : ∀ E : ℝ → ℝ, (∀ t, 0 ≤ E t) → ContDiff ℝ ∞ E → HasCompactSupport E →
      ∃ u : Velocity, Profile E u)
    (hT : 0 < T) :
    ∃ u : Velocity, Profile (exampleEnergy T) u ∧ AtRest (u 0) ∧
      energy u (T/2) = Real.exp (-1) ∧ timeSupport u = Icc (T/4) (3*T/4) ∧
      IsCompact (timeSupport u) ∧ timeSupport u ⊆ Ioo 0 T := by
  have hK : HasCompactSupport (exampleEnergy T) := by
    rw [HasCompactSupport,exampleEnergy_tsupport hT]
    exact isCompact_Icc
  obtain ⟨u,hu⟩ := h _ (exampleEnergy_nonneg T) (exampleEnergy_smooth T) hK
  have hs := hu.timeSupport_eq.trans (exampleEnergy_tsupport hT)
  refine ⟨u,hu,(hu.rest_iff 0).mpr ?_,(hu.energy_eq _).trans (exampleEnergy_midpoint hT),hs,?_⟩
  · apply Function.notMem_support.mp
    rw [exampleEnergy_support hT]
    exact fun h => (show 0 ≤ T/4 by linarith).not_gt h.1
  rw [hs]
  exact ⟨isCompact_Icc,(Icc_subset_Ioo_iff (by linarith : T/4 ≤ 3*T/4)).mpr
    ⟨by linarith,by linarith⟩⟩

end CriticalNS
