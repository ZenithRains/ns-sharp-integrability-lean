module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.DampedDerivativeScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 真实步上的导数质量

任意固定正余量足以吸收体积项。对每步的所有时间共同成立，
不损失额外的波长个数。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Damped CriticalNS.Fourier CriticalNS.Scheme Chart Radial MeasureTheory Set Filter
open scoped Real

variable {N n : ℕ} {E : ℝ → ℝ} {d g T U p c κ A C R b x ε : ℝ}

theorem step_domain (d g : ℝ) (N n : ℕ) :
    1/pace.L d g N n = pace.B N n / pace.δ d g N n := by
  rw [Pace.L,one_div,inv_div]

theorem extendedRadius_box (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) (N n : ℕ) (t : ℝ) :
    let d := 1+supEnergy E
    let b := pace.B N n
    let a := pace.δ d γ₁ N n
    let D := 1/pace.L d γ₁ N n
    let R := extendedRadius E c b a (η b γ₁) t
    0 < R ∧ R ≤ D/40 ∧ R ≤ D := by
  intro d b a D R
  obtain ⟨h₀,h₁⟩ := extendedRadius_step (pace := pace) hE hc hsmall γ₁_pos.le N n
  obtain ⟨h₂,h₃,h₄⟩ := h₁ t
  have hr : R ≤ D/40 := (h₃.trans h₄.le).trans_eq (by rw [show D = b/a from step_domain (pace := pace) d _ _ _])
  exact ⟨h₀.trans_le h₂,hr,hr.trans (div_le_self (one_div_pos.mpr
    (pace.L_pos (start_pos hE) γ₁ N n)).le (by norm_num))⟩

theorem eventual_tail_sqrt (hC : 0 ≤ C) (hε : 0 < ε) (j : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, C * m N n^j * τ (pace.B N n) ≤ ε * √(pace.B N n) := by
  filter_upwards [eventually_polynomial_decay (pace := pace) (by norm_num : (0:ℝ) < 2) hC hε j] with N h
  intro n
  have hb := pace.B_pos N n
  have hh := h n
  rw [neg_zero,Real.rpow_zero,mul_one] at hh
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh.le (Real.sqrt_nonneg _))
  rw [mul_assoc _ (pace.B N n ^ (-(2:ℝ))),Real.sqrt_eq_rpow,← Real.rpow_add hb,τ_rpow hb]
  norm_num

theorem derivative_absorb {B F : ℝ} {i : ℕ} (hx : 1 ≤ x) (hb : 0 < b) (hR : 1 ≤ R)
    (hε : 0 ≤ ε) (hB : B ≤ ε * √b) (hF : F ≤ A*x^i*√b + B/R) :
    F ≤ (A+ε)*x^i*√b := by
  have h := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hε (one_le_pow₀ hx (n := i)))
    (Real.sqrt_nonneg b)
  rw [add_mul,add_mul]
  refine hF.trans (add_le_add le_rfl ?_)
  exact ((div_le_div_of_nonneg_right hB (zero_le_one.trans hR)).trans
    (div_le_self (by positivity) hR)).trans h

theorem eventual_projected_derivatives (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hU : 0 ≤ U) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ α β : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let D := 1/pace.L d γ₁ N n
      let hD := one_div_pos.mpr (pace.L_pos (start_pos hE) γ₁ N n)
      let ℓ := wavelength D k
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      let R := gridEnd b (T/spacing b a)
      let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
      let A := depthCost d γ₁ γ₂
      let Y₀ := oneScale (timeInputCost U 2) hκ
      η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ → Icc (-R) R ⊆ Icc α β →
      ∀ {ρ J : ℝ} {v : Velocity} {F G : ℝ → Residual} {V X Y : Bands D ℓ → Velocity},
        TimeCorrection hD k b ρ P₀ Q₀ J α β v F G V X Y →
        let u := M.projected (totalVelocity D V)
        ∀ t, (∫ x, ‖spatialGradient D (u t) x‖ ∂boxVolume D⁻¹) ≤
            (gradientMain A Y₀+ε) * m N n^14 * √b ∧
          physicalL1 D (physicalLaplace D (u t)) ≤ (laplaceMain Y₀+ε) * m N n^9 * √b := by
  let d := 1+supEnergy E
  let A := depthCost d γ₁ γ₂
  let Z := topScale T d γ₁ (timeInputCost U 2) p hκ
  have hd := start_pos hE
  have hγ := (γ₁_pos.trans γ₁_lt_γ₂).le
  have hA : 0 ≤ A := (depthCost_pos d γ₁_pos.le hγ).le
  have hZ : 0 ≤ Z := mul_nonneg (mul_nonneg (topFactor_nonneg p hκ)
    (timeInputCost_nonneg hU zero_le_two)) (pow_nonneg (selectionScale_pos T d γ₁_pos.le).le 11)
  have hg : 0 ≤ gradientTail A Z :=
    mul_nonneg (mul_nonneg (mul_nonneg loczMassBase_nonneg hA) (by norm_num)) (volumeTail_nonneg hZ)
  have hl : 0 ≤ laplaceTail Z :=
    mul_nonneg (mul_nonneg (by norm_num) massJetBase_nonneg) (volumeTail_nonneg hZ)
  filter_upwards [eventual_projected_prices (pace := pace) hT hd hU hp hκ₀ hκ,eventual_remainder_geometry (pace := pace) hE hc,
    eventually_ge_atTop (2:ℕ),eventual_tail_sqrt (pace := pace) hg hε 54,eventual_tail_sqrt (pace := pace) hl hε 50]
    with N hpr hgeo hN hg' hl'
  intro n k α β _ b a D hD ℓ P₀ Q₀ R M _ Y₀ hℓ hℓ' hwin ρ J v F G V X Y h u t
  obtain ⟨hP,hQ,hX,hY,_⟩ := hpr n k hℓ
  have hm := adv_m_ge_one hN n
  have hb := pace.B_pos N n
  obtain ⟨_,hδ,hR,hℓR,_⟩ := hgeo n
  have hr := (extendedRadius_box (pace := pace) hE hc hsmall N n t).2.2
  have hdepth := lerayDepth_eta (pace := pace) hd γ₁_pos.le hγ hm
  obtain ⟨h₁,h₂⟩ := h.projected_derivatives n hE hc hsmall hb (pace.δ_pos hd γ₁ N n)
    (η_pos hb γ₁) hδ (step_domain (pace := pace) d γ₁ N n) hbound hwin hP hQ t (hℓR ℓ hℓ' t)
  obtain ⟨h₃,h₄⟩ := projected_derivatives_scale (pace := pace) hN (hR t) hr hℓ (hℓR ℓ hℓ' t)
    hdepth hA hP hQ hX hY
  exact ⟨derivative_absorb hm hb (hR t) hε.le (hg' n) (h₁.trans h₃),
    derivative_absorb hm hb (one_le_pow₀ (hR t)) hε.le (hl' n) (h₂.trans h₄)⟩

end CriticalNS.Scale
