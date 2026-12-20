module

public import Hexagon.SlowBudget
public import Hexagon.SlowDepth
public import Hexagon.DampedDerivativeGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 固定 K 时，二阶频带计数只损失 Km log m。截断的三阶空间代价为 m⁶。
高峰部分单独保留 τ/R²，吸收时允许任意固定的多项式次幂。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Slow

open Scale Damped Hexagon.Fourier Hexagon.Positive Filter
open scoped Real Topology

variable {K D R ℓ P Q X Y ε C : ℝ} {N n : ℕ}

def laplaceMain (K Y : ℝ) := 9 * massJetBase * (Y * (3+γ₂*K/Real.log 2))

theorem laplaceMain_nonneg (hK : 0 ≤ K) (hY : 0 ≤ Y) : 0 ≤ laplaceMain K Y := by
  have hg := γ₁_pos.trans γ₁_lt_γ₂
  have ht := massJetBase_nonneg
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold laplaceMain
  positivity

theorem laplace_count_eq (hN : 1 ≤ N) (K : ℝ) (n : ℕ) :
    3 + Real.log (1/η (B K N n) γ₂) / Real.log 2 =
      3 + γ₂*K/Real.log 2 * (m N n * Real.log (m N n)) := by
  rw [one_div, Real.log_inv, η, Real.log_rpow (B_pos hN _ _), log_B hN]
  ring

theorem laplace_count (hN : 1 ≤ N) (hK : 0 ≤ K) (n : ℕ) :
    3 + Real.log (1/η (B K N n) γ₂) / Real.log 2 ≤
      (3+γ₂*K/Real.log 2) * m N n * logFactor (m N n) := by
  have hg := γ₁_pos.trans γ₁_lt_γ₂
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hm := Tail.m_ge_one hN n
  have h := one_le_mul_of_one_le_of_one_le hm (logFactor_ge hN n)
  rw [laplace_count_eq hN, mul_assoc, add_mul]
  exact add_le_add (le_mul_of_one_le_right (by norm_num) h)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (m_nonneg N n)) (by positivity))

theorem laplace_scale (hN : 2 ≤ N) (hK : 0 ≤ K) (hD : 0 < D) (hR : 1 ≤ R)
    (hℓ : η (B K N n) γ₂ ≤ ℓ) (hℓR : ℓ ≤ R)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (p : ℝ) (hX : P ≤ X*m N n^p) (hY : Q ≤ Y) :
    let b := B K N n
    9 * activeJet n * clipSeries D ℓ b R P Q 2 ≤
      laplaceMain K Y * m N n^7 * logFactor (m N n) * √b +
      laplaceTail X * m N n^(p+6) * τ b / R^2 := by
  intro b
  have hN' : 1 ≤ N := by omega
  have hm := m_pos hN' n
  have hb := B_pos hN' K n
  have hmin := η_pos hb γ₂
  have hmin₁ := η_le_one (B_ge_one hN' hK n) (γ₁_pos.trans γ₁_lt_γ₂).le
  have hy := hq.trans hY
  have ht := τ_pos hb
  have hl := Real.log_nonneg ((one_le_div hmin).mpr hmin₁)
  have hs := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
  have h₀ := clipSeries_nonneg hD hb (zero_lt_one.trans_le hR) hp hq ℓ 2
  have h₁ := massJetBase_nonneg
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (activeJet_scale hN n)
    (by norm_num : (0:ℝ)≤9)) (clipSeries_two hD hℓR hb hmin hmin₁ hℓ hp hq)
      h₀ (by positivity)).trans ?_
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_right hY (Real.sqrt_nonneg b))
    (laplace_count hN' hK n) (by positivity) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hX (by positivity : (0:ℝ) ≤ π*4/3))
      (by norm_num : (0:ℝ) ≤ 8/7)) ht.le
  refine (mul_le_mul_of_nonneg_left (add_le_add h₂ (div_le_div_of_nonneg_right h₃
    (sq_nonneg R))) (by positivity)).trans_eq ?_
  rw [Real.rpow_add hm, Real.rpow_ofNat]
  unfold laplaceMain laplaceTail volumeTail b
  ring


theorem eventual_tail_sqrt (hK : 0 < K) (hC : 0 ≤ C) (hε : 0 < ε) (p : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n^p * τ (B K N n) ≤ ε * √(B K N n) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),polynomial_rpow_lt hK
    (by norm_num : (0:ℝ) < 2) hC p hε] with N hN h
  intro n
  have hb := B_pos hN K n
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (h n K le_rfl).le (Real.sqrt_nonneg _))
  rw [mul_assoc _ (B K N n ^ (-(2:ℝ))),Real.sqrt_eq_rpow,← Real.rpow_add hb,τ_rpow hb]
  norm_num

theorem eventual_laplace_scale (hK : 0 < K) (hX : 0 ≤ X) (Y p : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ D R ℓ P Q : ℝ, 0 < D → 1 ≤ R →
      η (B K N n) γ₂ ≤ ℓ → ℓ ≤ R →
      0 ≤ P → 0 ≤ Q → P ≤ X*m N n^p → Q ≤ Y →
      let b := B K N n
      9 * activeJet n * clipSeries D ℓ b R P Q 2 ≤
        (laplaceMain K Y * m N n^7 * logFactor (m N n) + ε) * √b := by
  have ht : 0 ≤ laplaceTail X := mul_nonneg
    (mul_nonneg (by norm_num) massJetBase_nonneg) (volumeTail_nonneg hX)
  filter_upwards [eventually_ge_atTop (2:ℕ),eventual_tail_sqrt hK ht hε (p+6)] with N hN hs
  intro n D R ℓ P Q hD hR hℓ hℓR hp hq hP hQ b
  refine (laplace_scale hN hK.le hD hR hℓ hℓR hp hq p hP hQ).trans ?_
  rw [add_mul]
  refine add_le_add le_rfl ?_
  exact (div_le_div_of_nonneg_right (hs n) (sq_nonneg _)).trans
    (div_le_self (by positivity) (one_le_pow₀ hR))

theorem laplace_ratio (hK : 7 < K) :
    Tendsto (fun x : ℝ => logFactor x / x^(K-7)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 1/x^(K-7)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (sub_pos.mpr hK))
  simpa [logFactor,add_div] using
    h.add (isLittleO_log_rpow_atTop (sub_pos.mpr hK)).tendsto_div_nhds_zero

theorem eventual_laplace_log (hK : 7 < K) (hC : 0 ≤ C) (hX : 0 ≤ X) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      (C + X*m N n^7 * logFactor (m N n)) * B K N n ≤ B K N (n+1) := by
  have ht : Tendsto (fun x : ℝ => (C+X)*(logFactor x/x^(K-7))) atTop (𝓝 0) := by
    simpa using (laplace_ratio hK).const_mul (C+X)
  have hk : 0 ≤ K := by linarith
  filter_upwards [eventually_ge_atTop (1:ℕ), eventually_m
    (ht.eventually (gt_mem_nhds zero_lt_one))] with N hN hn
  intro n
  have hm := m_pos hN n
  have h₁ := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (n:=7) (Tail.m_ge_one hN n)) (logFactor_ge hN n)
  have h₂ : C + X*m N n^7 * logFactor (m N n) ≤ (C+X)*(m N n^7 * logFactor (m N n)) := by
    rw [add_mul,mul_assoc X]
    exact add_le_add (le_mul_of_one_le_right hC h₁) le_rfl
  refine (mul_le_mul_of_nonneg_right h₂ (B_pos hN _ _).le).trans ?_
  rw [← div_le_one (B_pos hN K (n+1)),mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (ratio_le hN hk n)
    (mul_nonneg (add_nonneg hC hX) (zero_le_one.trans h₁))).trans ?_
  refine le_trans ?_ (hn n).le
  rw [Real.rpow_sub hm,Real.rpow_ofNat,Real.rpow_neg hm.le,div_div_eq_mul_div]
  exact le_of_eq (by ring)


/-- h₁ 可直接取 projected_derivatives_exact 或 TimeCorrection.projected_derivatives 的第二分量。
脉冲项可取 C=48*gridLaplaceCost Q₀。 -/
theorem eventual_laplace_restore (hK : 7 < K) (hC : 0 ≤ C) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (p : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ D R ℓ P Q : ℝ, 0 < D → 1 ≤ R →
      η (B K N n) γ₂ ≤ ℓ → ℓ ≤ R →
      0 ≤ P → 0 ≤ Q → P ≤ X*m N n^p → Q ≤ Y →
      let b := B K N n
      ∀ u v w : Slice, SmoothSlice u → SmoothSlice v → SmoothSlice w →
        physicalL1 D (physicalLaplace D u) ≤ √b →
        physicalL1 D (physicalLaplace D v) ≤ 9 * activeJet n * clipSeries D ℓ b R P Q 2 →
        physicalL1 D (physicalLaplace D w) ≤ C * √b →
        √b * physicalL1 D (physicalLaplace D (u+v+w)) ≤ B K N (n+1) := by
  have hk : 0 < K := by linarith
  filter_upwards [eventually_ge_atTop (1:ℕ),eventual_laplace_scale hk hX Y p zero_lt_one,
    eventual_laplace_log hK (show 0 ≤ 2+C by positivity) (laplaceMain_nonneg hk.le hY)]
    with N hN hx hz
  intro n D R ℓ P Q hD hR hℓ hℓR hp hq hP hQ b u v w hu hv hw h₀ h₁ h₂
  have hh := h₁.trans (hx n D R ℓ P Q hD hR hℓ hℓR hp hq hP hQ)
  refine (laplace_restore_sum hD (B_pos hN _ _) hu hv hw h₀ hh h₂).trans ?_
  refine le_trans ?_ (hz n)
  exact le_of_eq (by ring)

end Hexagon.Slow
