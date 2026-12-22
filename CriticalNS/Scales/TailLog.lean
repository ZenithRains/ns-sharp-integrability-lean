module

public import CriticalNS.Scales.Interpolation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 靠近临界指数的取值。保留对数修正与可调常数 κ，先算精确恒等式再取上界。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Tail

open Filter
open scoped Real Topology

variable {κ x R : ℝ}

abbrev logWeight (R : ℝ) : ℝ := CriticalNS.logWeight R

def logGap (κ R : ℝ) := κ * √(Real.log (Real.log R) / Real.log R)

theorem logGap_tendsto (κ : ℝ) : Tendsto (logGap κ) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  unfold logGap
  simpa [Function.comp_def] using (h.sqrt.const_mul κ)

theorem logWeight_tendsto : Tendsto logWeight atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.atTop_mul_atTop₀
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))

theorem logGap_pos (hκ : 0 < κ) (hx : 1 < Real.log R) : 0 < logGap κ R :=
  mul_pos hκ (Real.sqrt_pos.mpr (div_pos (Real.log_pos hx) (zero_lt_one.trans hx)))

theorem logGap_small (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R in atTop, 0 < logGap κ R ∧ logGap κ R < η := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    (logGap_tendsto κ).eventually (gt_mem_nhds hη)] with R hR h
  exact ⟨logGap_pos hκ hR,h⟩

theorem logGap_mul (κ : ℝ) (hx : 1 < Real.log R) :
    logGap κ R * Real.log R = κ * logWeight R ∧
    logGap κ R * logWeight R = κ * Real.log (Real.log R) := by
  have hx₀ := zero_lt_one.trans hx
  have hy := Real.log_pos hx
  have hs := Real.sqrt_pos.mpr hx₀
  rw [logGap,logWeight,CriticalNS.logWeight,Real.sqrt_div hy.le, Real.sqrt_mul hx₀.le]
  constructor
  · field_simp
    rw [Real.sq_sqrt hx₀.le]
  · field_simp
    rw [Real.sq_sqrt hy.le]

theorem logGap_price (hκ : 0 < κ) (hx : 1 < Real.log R) :
    let y := Real.log (Real.log R)
    Real.log ((logGap κ R)⁻¹) / logGap κ R =
      (1/(2*κ) - Real.log (κ*√y)/(κ*y)) * logWeight R := by
  intro y
  have hx₀ := zero_lt_one.trans hx
  have hy : 0 < y := Real.log_pos hx
  have he := logGap_pos hκ hx
  have hl : Real.log ((logGap κ R)⁻¹) = y/2 - Real.log (κ*√y) := by
    rw [logGap,Real.sqrt_div hy.le,mul_div_assoc',inv_div,
      Real.log_div (by positivity) (by positivity),Real.log_sqrt hx₀.le]
  rw [hl,div_eq_iff he.ne',mul_assoc,mul_comm (logWeight R),(logGap_mul κ hx).2]
  change _ = _ * (κ*y)
  field_simp

theorem logGap_price_le (hκ : 0 < κ) (hx : 1 < Real.log R)
    (hy : κ⁻¹ ^ 2 ≤ Real.log (Real.log R)) :
    Real.log ((logGap κ R)⁻¹) / logGap κ R ≤ 1/(2*κ) * logWeight R := by
  have h₀ := Real.log_pos hx
  have hk : 1 ≤ κ * √(Real.log (Real.log R)) := by
    rw [mul_comm, ← div_le_iff₀ hκ,one_div]
    exact Real.le_sqrt_of_sq_le hy
  rw [logGap_price hκ hx]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (div_nonneg (Real.log_nonneg hk)
    (mul_pos hκ h₀).le)) (Real.sqrt_nonneg _)

theorem logGap_optimized {A : ℝ} (hA : 0 < A) :
    let k := √(A/2)
    0 < k ∧ k+A/(2*k) = √(2*A) ∧ ∀ u : ℝ, 0 < u → √(2*A) ≤ u+A/(2*u) := by
  intro k
  have hk : 0 < k := by unfold k; positivity
  have he : k^2 = A/2 := Real.sq_sqrt (by positivity)
  have hs : √(2*A) = 2*k := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    nlinarith
  rw [hs]
  refine ⟨hk,?_,fun u hu => ?_⟩
  · field_simp
    nlinarith
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (u-k)]

theorem eventual_absorb {C a b : ℝ} {W : ℝ → ℝ}
    (hW : Tendsto W atTop atTop) (hab : a < b) :
    ∀ᶠ R in atTop, C * Real.exp (a * W R) ≤ Real.exp (b * W R) := by
  have h := (hW.const_mul_atTop (sub_pos.mpr hab)).eventually
    (eventually_ge_atTop C)
  filter_upwards [h] with R hR
  have h₀ : C ≤ Real.exp ((b-a)*W R) :=
    (le_trans hR (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)
  exact (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos (a * W R)).le).trans_eq
    (by rw [← Real.exp_add,sub_mul,sub_add_cancel])

theorem logGap_tendsto_right (hκ : 0 < κ) : Tendsto (logGap κ) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨logGap_tendsto κ,(logGap_small hκ zero_lt_one).mono
    fun _ h => h.1⟩

end CriticalNS.Tail
