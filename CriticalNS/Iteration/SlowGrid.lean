module

public import CriticalNS.Iteration.SlowBudget
public import CriticalNS.Scales.SlowDepth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 比较标准和慢参数的振幅与区域尺度。由此原有网格剖面的对数损失可直接复用。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Slow

open Scale Filter Damped CriticalNS.Fourier CriticalNS.Scheme Pulse Hill
open scoped Real ENNReal Topology

variable {N n : ℕ} {d g K M U : ℝ}

theorem B_le (hN : 1 ≤ N) (hK : 0 ≤ K) (hKN : K ≤ N) (n : ℕ) :
    B K N n ≤ Scale.B N n := by
  apply (Real.log_le_log_iff (B_pos hN _ _) (Scale.B_pos _ _)).mp
  simpa only [Scale.B,Real.log_exp] using log_B_le hN hK hKN n

theorem domain_le (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 ≤ g)
    (hK : 0 ≤ K) (hKN : K ≤ N) (n : ℕ) :
    1/L d g K N n ≤ 1/Scale.L d g N n :=
  (Real.log_le_log_iff (one_div_pos.mpr (L_pos hd hN _ _ _))
    (one_div_pos.mpr (Scale.L_pos hd _ _ _))).mp (log_domain_le hN hd hg hK hKN n)

theorem L_ge (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 ≤ g)
    (hK : 0 ≤ K) (hKN : K ≤ N) (n : ℕ) :
    Scale.L d g N n ≤ L d g K N n := by
  have h := (div_le_div_iff₀ (L_pos hd hN _ _ _) (Scale.L_pos hd _ _ _)).mp
    (domain_le hN hd hg hK hKN n)
  simpa only [one_mul] using h

theorem δ_le_start (hd : 0 < d) (hg : 0 ≤ g) (hK : 0 ≤ K) (hN : 1 ≤ N) (n : ℕ) :
    δ d g K N n ≤ d :=
  mul_le_of_le_one_right hd.le (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg hg hK)) (S_nonneg hN n)))

theorem gridProfileLog_scale (hN : 1 ≤ N) (hd : 0 < d) (hg : 0 ≤ g)
    (hK : 0 ≤ K) (hKN : K ≤ N) (n : ℕ) (Q : ℝ) :
    gridProfileLog (L d g K N n) (B K N n) Q ≤ gridProfileLogBase d g Q * m N n^4 := by
  have hl := Scale.L_pos hd g N n
  have hb := B_pos hN K n
  have hc := gridRadiusLower_pos Q
  have ht := L_ge hN hd hg hK hKN n
  have hl' := hl.trans_le ht
  refine le_trans ?_ (CriticalNS.Scheme.gridProfileLog_scale hd hg (Tail.m_ge_one hN n) Q)
  exact add_le_add le_rfl (max_le_max le_rfl (Real.log_le_log (by positivity)
    ((div_le_div_of_nonneg_right (B_le hN hK hKN n) (mul_pos hl' hc).le).trans
      (div_le_div_of_nonneg_left (Scale.B_pos _ _).le (mul_pos hl hc)
        (mul_le_mul_of_nonneg_right ht hc.le)))))

theorem eventually_polynomial_decay {θ ε C p : ℝ} (hK : 0 < K) (hθ : θ < p)
    (hC : 0 ≤ C) (hε : 0 < ε) (j : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n ^ j * B K N n^(-p) < ε * B K N n^(-θ) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),polynomial_rpow_lt hK (sub_pos.mpr hθ) hC (j : ℝ) hε] with N hN h
  intro n
  have hb := B_pos hN K n
  have hh := h n K le_rfl
  rw [Real.rpow_natCast] at hh
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right hh (Real.rpow_pos_of_pos hb (-θ)))
  rw [mul_assoc _ (B K N n ^ (-(p-θ))),← Real.rpow_add hb,show -(p-θ) + -θ = -p by ring]

theorem gridDefect_scale (hd : 0 < d) (hK : 0 ≤ K) (hN : 1 ≤ N) (hKN : K ≤ N) (hM : M ≤ 10) (Q : ℝ) :
    defectPrice (M/CV) (δ d γ₁ K N n) (gridRadiusUpper Q)
      (gridProfileLog (L d γ₁ K N n) (B K N n) Q) ≤ gridDefectBase d Q * m N n ^ 4 := by
  have h₁ := one_le_pow₀ (Tail.m_ge_one hN n) (n := 4)
  have hp := defectPeriodicCost_pos
  have hs := defectSmoothingCost_pos
  have hr := gridRadiusUpper_pos Q
  have hc := CV_pos
  have hδ := δ_pos hd γ₁ K N n
  have hL := zero_lt_one.trans_le (gridProfileLog_ge (L d γ₁ K N n) (B K N n) Q)
  unfold gridDefectBase defectPrice
  rw [mul_assoc (10/CV),add_mul]
  refine mul_le_mul (div_le_div_of_nonneg_right hM hc.le) (add_le_add
    (le_mul_of_one_le_right hs.le h₁) ?_) (by positivity) (by positivity)
  rw [mul_assoc _ (gridProfileLogBase d γ₁ Q)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos hδ hr).le (mul_le_mul_of_nonneg_right
      (δ_le_start hd γ₁_pos.le hK hN n) hr.le) _) hp.le) (gridProfileLog_scale hN hd γ₁_pos.le hK hKN n Q)
    hL.le (by positivity)

theorem eventual_grid_defect (hK : 0 < K) (hd : 0 < d) (Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ M : ℝ, M ≤ 10 →
      let b := B K N n
      let c := defectPrice (M/CV) (δ d γ₁ K N n) (gridRadiusUpper Q)
        (gridProfileLog (L d γ₁ K N n) b Q)
      c / gridRadiusLower Q * b ^ (-selfForceDecay) ≤ 1 ∧
      c * b ^ (-selfStressDecay) ≤ η b γ₂ := by
  have hc := gridDefectBase_nonneg hd Q
  have hr := gridRadiusLower_pos Q
  filter_upwards [eventually_ge_atTop (1 : ℕ), tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K),
    eventually_polynomial_decay hK selfForceDecay_pos
      (div_nonneg hc hr.le) zero_lt_one 4,
    eventually_polynomial_decay hK γ₂_lt_selfStressDecay hc zero_lt_one 4]
    with N hN hKN h₀ h₁
  intro n M hM b c
  have hb := B_pos hN K n
  have h := gridDefect_scale (n:=n) hd hK.le hN hKN hM Q
  constructor
  · refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h hr.le)
      (Real.rpow_pos_of_pos hb _).le).trans ?_
    rw [mul_div_right_comm]
    simpa using (h₀ n).le
  · exact (mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hb _).le).trans
      ((h₁ n).le.trans_eq (one_mul _))

theorem eventual_grid_residual_scale (hK : 0 < K) (hd : 0 < d) (Q : ℝ) (hU : 0 ≤ U) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ M ℓ A₀ S₀ A₁ S₁ : ℝ,
      let b := B K N n
      let l := L d γ₁ K N n
      let a := δ d γ₁ K N n
      let x := m N n
      M ≤ 10 → ℓ ≤ 2*η b γ₂ →
      A₀ ≤ (switchForceBase U+1)*x^2 → S₀ ≤ (switchStressBase U+1)*x^4*η b γ₂ →
      A₁ ≤ 1 → S₁ ≤ η b γ₂ →
      gridForcePrice Q l b a M U A₀ A₁ ≤ gridStepForce Q U*x^2 ∧
      gridStressPrice Q l b a M U ℓ S₀ S₁ ≤ gridStepStress Q U*x^4*η b γ₂ := by
  filter_upwards [eventually_ge_atTop 2,eventual_grid_defect hK hd Q] with N hN h
  intro n M ℓ A₀ S₀ A₁ S₁ b l a x hM hℓ hA₀ hS₀ hA₁ hS₁
  have hx := adv_m_ge_one hN n
  obtain ⟨hf,hs⟩ := h n M hM
  exact ⟨gridForcePrice_scale hx hU hA₀ hA₁ hf,
    gridStressPrice_scale hx hU (B_ge_one (by omega) hK.le n) hℓ hS₀ hS₁ hs⟩

theorem eventual_grid_price_restore {r : ℝ} (hr : 0 ≤ r) (hK : r + 2 < K)
    (hd : 0 < d) (Q : ℝ) (hU : 0 ≤ U) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ M ℓ A₀ S₀ A₁ S₁ : ℝ, ∀ F : Residual,
      let b := B K N n
      let l := L d γ₁ K N n
      let a := δ d γ₁ K N n
      let x := m N n
      M ≤ 10 → ℓ ≤ 2*η b γ₂ →
      A₀ ≤ (switchForceBase U+1)*x^2 → S₀ ≤ (switchStressBase U+1)*x^4*η b γ₂ →
      A₁ ≤ 1 → S₁ ≤ η b γ₂ →
      DualPrice l⁻¹ F (gridForcePrice Q l b a M U A₀ A₁) (gridStressPrice Q l b a M U ℓ S₀ S₁) →
      residualBudget (B K N (n+1)) (δ d γ₁ K N (n+1)) (b • F) ≤ ENNReal.ofReal (ρ r N (n+1)) := by
  filter_upwards [eventual_grid_residual_scale (by linarith : 0 < K) hd Q hU,
    eventual_price_restore (K := K) hr hd γ₁_lt_γ₂ (gridStepForce_nonneg Q hU)
      (gridStepStress_nonneg Q hU) 2 4 (by push_cast; linarith)]
    with N hs h
  intro n M ℓ A₀ S₀ A₁ S₁ F b l a x hM hℓ hA₀ hS₀ hA₁ hS₁ hF
  obtain ⟨hf,hσ⟩ := hs n M ℓ A₀ S₀ A₁ S₁ hM hℓ hA₀ hS₀ hA₁ hS₁
  apply h n F
  rw [one_div]
  exact hF.mono hf hσ


end CriticalNS.Slow
