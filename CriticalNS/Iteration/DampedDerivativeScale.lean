module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.DampedLocalDerivative
public import CriticalNS.Iteration.DampedKeep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 两种物理导数的质量价格

梯度主项付出六次截断、四次投影深度和四次长波计数。
Laplacian 主项付出六次截断和三次短波计数。
两个大波长尾项保留额外的逆半径。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Damped CriticalNS.Fourier Chart Radial Bogovskii Filter
open scoped Real

variable {N n : ℕ} {D ℓ R P Q A X Y : ℝ}

def massJetBase := rawJetMax Radial.cost curlMassFactor * 20^3

theorem massJetBase_nonneg : 0 ≤ massJetBase :=
  mul_nonneg (rawJetMax_nonneg cost_nonneg curlMassFactor_nonneg) (by norm_num)

theorem activeJet_scale (hN : 2 ≤ N) (n : ℕ) :
    activeJet n ≤ massJetBase * m N n^6 := by
  have h := rawJetMax_layer n (by norm_num : (0:ℝ) ≤ 13) (by norm_num : (13:ℝ) < 17)
    (by norm_num) curlMassFactor_nonneg
  refine (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (layerFactor_pos n (by norm_num : (13:ℝ) < 17)).le (layerFactor_ref_scale hN n) 3)
    (rawJetMax_nonneg cost_nonneg curlMassFactor_nonneg))).trans_eq ?_
  rw [massJetBase]
  ring

theorem activeJet_depth (hN : 2 ≤ N) (hℓ : 0 < ℓ) (hD : ℓ ≤ D)
    (ha : lerayDepth D ℓ ≤ A * m N n ^ 4) :
    rawMassCost D ℓ * activeJet n ≤ loczMassBase * A * 20^3 * m N n^10 := by
  simpa only [loczMassCost,mul_zero,max_eq_left zero_le_one,mul_one,activeJet]
    using loczMassCost_scale hN hℓ hD ha 0 zero_le_one

theorem gradient_count (hm : 1 ≤ m N n) (hR : 0 < R) (hr : R ≤ D)
    (ha : lerayDepth D (η (pace.B N n) γ₂) ≤ A * m N n^4) :
    3 + Real.log R / Real.log 2 ≤ (2 + A) * m N n^4 := by
  have hγ := (γ₁_pos.trans γ₁_lt_γ₂).le
  have h₁ := η_le_one (pace.B_ge_one N n) hγ
  have h₂ := η_pos (pace.B_pos N n) γ₂
  have h₃ : R ≤ D / η (pace.B N n) γ₂ := (le_div_iff₀ h₂).mpr
    ((mul_le_of_le_one_right hR.le h₁).trans hr)
  have h₄ := div_le_div_of_nonneg_right (Real.log_le_log hR h₃)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rw [lerayDepth] at ha
  rw [add_mul]
  linarith only [ha,h₄,one_le_pow₀ hm (n := 4)]

theorem laplace_count (hm : 1 ≤ m N n) :
    3 + Real.log (1/η (pace.B N n) γ₂) / Real.log 2 ≤ (3 + γ₂/Real.log 2) * m N n^3 := by
  rw [one_div,Real.log_inv,η,Real.log_rpow (pace.B_pos N n),add_mul]
  refine add_le_add (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hm)) ?_
  rw [neg_mul,neg_neg,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pace.log_B_le N n) (γ₁_pos.trans γ₁_lt_γ₂).le)
    (Real.log_nonneg (by norm_num))

def volumeTail (X : ℝ) := 8/7 * (π*4/3*X)

theorem volumeTail_nonneg (hx : 0 ≤ X) : 0 ≤ volumeTail X := by unfold volumeTail; positivity

theorem clipSeries_scale (hm : 1 ≤ m N n)
    (hR : 1 ≤ R) (hr : R ≤ D) (hℓ : η (pace.B N n) γ₂ ≤ ℓ) (hℓR : ℓ ≤ R)
    (ha : lerayDepth D (η (pace.B N n) γ₂) ≤ A * m N n^4)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hX : P ≤ X*m N n^44) (hY : Q ≤ Y) :
    let b := pace.B N n
    clipSeries D ℓ b R P Q 1 ≤
      Y * (2+A) * m N n^4 * √b + volumeTail X * m N n^44 * τ b / R ∧
    clipSeries D ℓ b R P Q 2 ≤
      Y * (3+γ₂/Real.log 2) * m N n^3 * √b + volumeTail X * m N n^44 * τ b / R^2 := by
  intro b
  have hD := (zero_lt_one.trans_le hR).trans_le hr
  have hb := pace.B_pos N n
  have hmin := η_pos hb γ₂
  have hmin₁ := η_le_one (pace.B_ge_one N n) (γ₁_pos.trans γ₁_lt_γ₂).le
  have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hy := hq.trans hY
  have ht := τ_pos hb
  have hv : 8/7 * (π*4/3*P) * τ b ≤ volumeTail X * m N n^44 * τ b := by
    apply mul_le_mul_of_nonneg_right _ ht.le
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX
      (by positivity : (0:ℝ) ≤ π*4/3)) (by norm_num : (0:ℝ) ≤ 8/7)).trans_eq ?_
    unfold volumeTail
    ring
  have hg := mul_le_mul_of_nonneg_right hY (Real.sqrt_nonneg b)
  constructor
  · have hl := Real.log_nonneg hR
    refine (clipSeries_one hD (hmin.trans_le hℓ) hℓR hb hR hp hq).trans
      (add_le_add ?_ (div_le_div_of_nonneg_right hv (zero_le_one.trans hR)))
    exact (mul_le_mul hg (gradient_count (pace := pace) hm (zero_lt_one.trans_le hR) hr ha)
      (by positivity) (by positivity)).trans_eq (by ring)
  have hl := Real.log_nonneg ((one_le_div hmin).mpr hmin₁)
  refine (clipSeries_two hD hℓR hb hmin hmin₁ hℓ hp hq).trans
    (add_le_add ?_ (div_le_div_of_nonneg_right hv (sq_nonneg _)))
  exact (mul_le_mul hg (laplace_count (pace := pace) hm) (by positivity) (by positivity)).trans_eq (by ring)

def gradientMain (A Y : ℝ) := loczMassBase * A * 20^3 * (Y * (2+A))
def gradientTail (A X : ℝ) := loczMassBase * A * 20^3 * volumeTail X
def laplaceMain (Y : ℝ) := 9 * massJetBase * (Y * (3+γ₂/Real.log 2))
def laplaceTail (X : ℝ) := 9 * massJetBase * volumeTail X

theorem projected_derivatives_scale (hN : 2 ≤ N)
    (hR : 1 ≤ R) (hr : R ≤ D) (hℓ : η (pace.B N n) γ₂ ≤ ℓ) (hℓR : ℓ ≤ R)
    (ha : lerayDepth D (η (pace.B N n) γ₂) ≤ A * m N n^4)
    (hA : 0 ≤ A) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hX : P ≤ X*m N n^44) (hY : Q ≤ Y) :
    let b := pace.B N n
    rawMassCost D ℓ * activeJet n * clipSeries D ℓ b R P Q 1 ≤
      gradientMain A Y * m N n^14 * √b + gradientTail A X * m N n^54 * τ b / R ∧
    9 * activeJet n * clipSeries D ℓ b R P Q 2 ≤
      laplaceMain Y * m N n^9 * √b + laplaceTail X * m N n^50 * τ b / R^2 := by
  intro b
  have hm := adv_m_ge_one hN n
  have hx := zero_le_one.trans hm
  have hR' := zero_lt_one.trans_le hR
  have hD := hR'.trans_le hr
  have hb := pace.B_pos N n
  have hmin := η_pos hb γ₂
  have h₀ := clipSeries_nonneg hD hb hR' hp hq ℓ
  have hd := (lerayDepth_antitone hD hmin hℓ).trans ha
  have hv := activeJet_depth hN (hmin.trans_le hℓ) (hℓR.trans hr) hd
  have hj := activeJet_scale hN n
  have hg := loczMassBase_nonneg
  have hl := massJetBase_nonneg
  obtain ⟨h₁,h₂⟩ := clipSeries_scale (pace := pace) hm hR hr hℓ hℓR ha hp hq hX hY
  constructor
  · refine (mul_le_mul hv h₁ (h₀ 1) (by positivity)).trans_eq ?_
    unfold gradientMain gradientTail
    ring
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 9))
    h₂ (h₀ 2) (by positivity)).trans_eq ?_
  unfold laplaceMain laplaceTail
  ring

end CriticalNS.Scale
