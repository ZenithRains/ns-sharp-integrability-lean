module

public import CriticalNS.Iteration.GridResidual
public import CriticalNS.Iteration.GridSourceScale
public import CriticalNS.Iteration.DampedLinearScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 迭代中的网格预算。实际对数先由四次多项式控制，之后利用剖面误差和交叉项各自的指数余量。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill
open scoped Real Topology ENNReal

variable {N n : ℕ} {d g Q U M b a ℓ l A₀ A₁ S₀ S₁ : ℝ}

def gridProfileLogBase (d g Q : ℝ) :=
  3 + |Real.log d| + |Real.log (gridRadiusLower Q)| + g

theorem gridProfileLogBase_pos (d Q : ℝ) (hg : 0 ≤ g) :
    0 < gridProfileLogBase d g Q := by unfold gridProfileLogBase; positivity

theorem gridProfileLog_scale (hd : 0 < d) (hg : 0 ≤ g) (hm : 1 ≤ m N n) (Q : ℝ) :
    gridProfileLog (L d g N n) (B N n) Q ≤ gridProfileLogBase d g Q * m N n ^ 4 := by
  have hb := B_pos N n
  have hl := L_pos hd g N n
  have hc := gridRadiusLower_pos Q
  have h1 := one_le_pow₀ hm (n := 4)
  have h3 : m N n ^ 3 ≤ m N n ^ 4 := pow_le_pow_right₀ hm (by decide)
  have hp : P (m N n) - P N ≤ m N n ^ 4 :=
    (sub_le_self _ (sq_nonneg _)).trans (P_bound hm)
  have hlog := log_domain hd g N n
  rw [one_div,Real.log_inv] at hlog
  have hd' := mul_le_mul_of_nonneg_left h1 (abs_nonneg (Real.log d))
  have hc' := mul_le_mul_of_nonneg_left h1 (abs_nonneg (Real.log (gridRadiusLower Q)))
  rw [gridProfileLog,Real.log_div hb.ne' (mul_pos hl hc).ne',
    Real.log_mul hl.ne' hc.ne',show Real.log (B N n) = m N n ^ 3 from Real.log_exp _]
  unfold gridProfileLogBase
  rw [add_max]
  apply max_le
  · exact (add_zero _).trans_le ((le_mul_of_one_le_right
      (show (0:ℝ) ≤ 1 by norm_num) h1).trans
      (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (Real.log d),abs_nonneg (Real.log (gridRadiusLower Q))]) (by positivity)))
  · linarith [neg_le_abs (Real.log d),neg_le_abs (Real.log (gridRadiusLower Q)),
      mul_le_mul_of_nonneg_left hp hg]

def gridDefectBase (d Q : ℝ) :=
  defectPrice (10/CV) d (gridRadiusUpper Q) (gridProfileLogBase d γ₁ Q)

theorem gridDefectBase_nonneg (hd : 0 < d) (Q : ℝ) :
    0 ≤ gridDefectBase d Q := by
  have hp := defectPeriodicCost_pos
  have hs := defectSmoothingCost_pos
  have hr := gridRadiusUpper_pos Q
  have hc := CV_pos
  have hL := gridProfileLogBase_pos d Q γ₁_pos.le
  unfold gridDefectBase defectPrice
  positivity

theorem gridDefect_scale (hd : 0 < d) (hm : 1 ≤ m N n) (hM : M ≤ 10) (Q : ℝ) :
    defectPrice (M/CV) (δ d γ₁ N n) (gridRadiusUpper Q)
      (gridProfileLog (L d γ₁ N n) (B N n) Q) ≤ gridDefectBase d Q * m N n ^ 4 := by
  have h₁ := one_le_pow₀ hm (n := 4)
  have hp := defectPeriodicCost_pos
  have hs := defectSmoothingCost_pos
  have hr := gridRadiusUpper_pos Q
  have hc := CV_pos
  have hδ := δ_pos hd γ₁ N n
  have hL := zero_lt_one.trans_le (gridProfileLog_ge (L d γ₁ N n) (B N n) Q)
  unfold gridDefectBase defectPrice
  rw [mul_assoc (10/CV),add_mul]
  refine mul_le_mul (div_le_div_of_nonneg_right hM hc.le) (add_le_add
    (le_mul_of_one_le_right hs.le h₁) ?_) (by positivity) (by positivity)
  rw [mul_assoc _ (gridProfileLogBase d γ₁ Q)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos hδ hr).le (mul_le_mul_of_nonneg_right
      (δ_le_start hd γ₁_pos.le N n) hr.le) _) hp.le) (gridProfileLog_scale hd γ₁_pos.le hm Q)
    hL.le (by positivity)

theorem eventual_grid_defect (hd : 0 < d) (Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ M : ℝ, M ≤ 10 →
      let b := B N n
      let c := defectPrice (M/CV) (δ d γ₁ N n) (gridRadiusUpper Q)
        (gridProfileLog (L d γ₁ N n) b Q)
      c / gridRadiusLower Q * b ^ (-selfForceDecay) ≤ 1 ∧
      c * b ^ (-selfStressDecay) ≤ η b γ₂ := by
  have hc := gridDefectBase_nonneg hd Q
  have hr := gridRadiusLower_pos Q
  filter_upwards [eventually_ge_atTop 2,
    eventually_polynomial_decay Pace.cubic selfForceDecay_pos
      (div_nonneg hc hr.le) zero_lt_one 4,
    eventually_polynomial_decay Pace.cubic γ₂_lt_selfStressDecay hc zero_lt_one 4]
    with N hN h₀ h₁
  intro n M hM b c
  have hb := B_pos N n
  have h := gridDefect_scale hd (adv_m_ge_one hN n) hM Q
  constructor
  · refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h hr.le)
      (Real.rpow_pos_of_pos hb _).le).trans ?_
    rw [mul_div_right_comm]
    simpa [Pace.B, Pace.slow] using (h₀ n).le
  · exact (mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hb _).le).trans
      (by simpa [Pace.B, Pace.slow, η] using (h₁ n).le)

def gridStepForce (Q U : ℝ) :=
  switchForceBase U + 1 + (1 + (1+lowMass)*switchBudget U + 48*gridLaplaceCost Q + 1)

def gridStepStress (Q U : ℝ) :=
  switchStressBase U + 1 + (1 + 2*((5/2+lowMoment)*switchBudget U) + 48*gridGradientCost Q + 1)

theorem gridStepForce_nonneg (Q : ℝ) (hU : 0 ≤ U) : 0 ≤ gridStepForce Q U := by
  have hm := lowMass_pos
  have hv := gridLaplaceCost_pos Q
  have hw := switchBudget_nonneg hU
  have hs := switchForceBase_nonneg hU
  unfold gridStepForce
  positivity

theorem gridStepStress_nonneg (Q : ℝ) (hU : 0 ≤ U) : 0 ≤ gridStepStress Q U := by
  have hm := lowMoment_pos
  have hv := gridGradientCost_pos Q
  have hw := switchBudget_nonneg hU
  have hs := switchStressBase_nonneg hU
  unfold gridStepStress
  positivity

theorem gridForcePrice_scale {x : ℝ} (hx : 1 ≤ x) (hU : 0 ≤ U)
    (h₀ : A₀ ≤ (switchForceBase U+1)*x^2) (h₁ : A₁ ≤ 1)
    (hd : defectPrice (M/CV) a (gridRadiusUpper Q) (gridProfileLog l b Q) /
      gridRadiusLower Q * b ^ (-selfForceDecay) ≤ 1) :
    gridForcePrice Q l b a M U A₀ A₁ ≤ gridStepForce Q U * x^2 := by
  have hm := lowMass_pos
  have hv := gridLaplaceCost_pos Q
  have hw := switchBudget_nonneg hU
  have h := le_mul_of_one_le_right
    (by positivity : 0 ≤ 1 + (1+lowMass)*switchBudget U + 48*gridLaplaceCost Q + 1)
    (one_le_pow₀ hx (n := 2))
  unfold gridForcePrice gridStepForce
  linarith

theorem gridStressPrice_scale {x : ℝ} (hx : 1 ≤ x) (hU : 0 ≤ U) (hb : 1 ≤ b)
    (hℓ : ℓ ≤ 2*η b γ₂)
    (h₀ : S₀ ≤ (switchStressBase U+1)*x^4*η b γ₂) (h₁ : S₁ ≤ η b γ₂)
    (hd : defectPrice (M/CV) a (gridRadiusUpper Q) (gridProfileLog l b Q) *
      b ^ (-selfStressDecay) ≤ η b γ₂) :
    gridStressPrice Q l b a M U ℓ S₀ S₁ ≤ gridStepStress Q U * x^4 * η b γ₂ := by
  have hm := lowMoment_pos
  have hv := gridGradientCost_pos Q
  have hw := switchBudget_nonneg hU
  have he := η_pos (zero_lt_one.trans_le hb) γ₂
  have h := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (by positivity : 0 ≤ 1 + 2*((5/2+lowMoment)*switchBudget U) + 48*gridGradientCost Q + 1)
    (one_le_pow₀ hx (n := 4))) he.le
  have hi : b⁻¹ ≤ η b γ₂ := by
    rw [← Real.rpow_neg_one b]
    exact Real.rpow_le_rpow_of_exponent_le hb (by linarith [γ₂_lt_one_twentieth])
  have hi' := mul_le_mul_of_nonneg_left hi hv.le
  have hℓ' := mul_le_mul_of_nonneg_left hℓ (by positivity : 0 ≤ (5/2+lowMoment)*switchBudget U)
  unfold gridStressPrice gridStepStress
  linarith

theorem eventual_grid_residual_scale (hd : 0 < d) (Q : ℝ) (hU : 0 ≤ U) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ M ℓ A₀ S₀ A₁ S₁ : ℝ,
      let b := B N n
      let l := L d γ₁ N n
      let a := δ d γ₁ N n
      let x := m N n
      M ≤ 10 → ℓ ≤ 2*η b γ₂ →
      A₀ ≤ (switchForceBase U+1)*x^2 → S₀ ≤ (switchStressBase U+1)*x^4*η b γ₂ →
      A₁ ≤ 1 → S₁ ≤ η b γ₂ →
      gridForcePrice Q l b a M U A₀ A₁ ≤ gridStepForce Q U*x^2 ∧
      gridStressPrice Q l b a M U ℓ S₀ S₁ ≤ gridStepStress Q U*x^4*η b γ₂ := by
  filter_upwards [eventually_ge_atTop 2,eventual_grid_defect hd Q] with N hN h
  intro n M ℓ A₀ S₀ A₁ S₁ b l a x hM hℓ hA₀ hS₀ hA₁ hS₁
  have hx := adv_m_ge_one hN n
  obtain ⟨hf,hs⟩ := h n M hM
  exact ⟨gridForcePrice_scale hx hU hA₀ hA₁ hf,
    gridStressPrice_scale hx hU (B_ge_one N n) hℓ hS₀ hS₁ hs⟩

theorem eventual_grid_price_restore (hd : 0 < d) (Q : ℝ) (hU : 0 ≤ U) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ M ℓ A₀ S₀ A₁ S₁ : ℝ, ∀ F : Residual,
      let b := B N n
      let l := L d γ₁ N n
      let a := δ d γ₁ N n
      let x := m N n
      M ≤ 10 → ℓ ≤ 2*η b γ₂ →
      A₀ ≤ (switchForceBase U+1)*x^2 → S₀ ≤ (switchStressBase U+1)*x^4*η b γ₂ →
      A₁ ≤ 1 → S₁ ≤ η b γ₂ →
      DualPrice l⁻¹ F (gridForcePrice Q l b a M U A₀ A₁) (gridStressPrice Q l b a M U ℓ S₀ S₁) →
      residualBudget (B N (n+1)) (δ d γ₁ N (n+1)) (b • F) ≤ ENNReal.ofReal (ρ N (n+1)) := by
  filter_upwards [eventual_grid_residual_scale hd Q hU,
    eventual_price_restore (S := gridStepStress Q U) hd γ₁_lt_γ₂ (gridStepForce_nonneg Q hU) 2 4]
    with N hs h
  intro n M ℓ A₀ S₀ A₁ S₁ F b l a x hM hℓ hA₀ hS₀ hA₁ hS₁ hF
  obtain ⟨hf,hσ⟩ := hs n M ℓ A₀ S₀ A₁ S₁ hM hℓ hA₀ hS₀ hA₁ hS₁
  apply h n F
  rw [one_div]
  exact hF.mono hf hσ

end CriticalNS.Scheme
