module

public import CriticalNS.Iteration.DampedDefect
public import CriticalNS.Iteration.DampedPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 两种投影误差的独立余量

原平方消去后，未局域化部分只剩逐带应力。
力的最坏幂 −2/25 来自补漂移与修正梯度，应力不付这份导数，保留 −9/100。
末波长以上的带数以一次对数计入线性价格。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier Chart Radial Rotations Set MeasureTheory
open scoped Real

variable {D R b ℓ g ρ P Q J : ℝ}

theorem squarePrices_nonneg (hb : 0 < b) (hℓ : 0 < ℓ) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    0 ≤ squareForce b ℓ P Q ∧ 0 ≤ squareMass b ℓ P Q := by
  have h₀ := sqrtBandFactor_pos 0
  have h₁ := sqrtBandFactor_pos 1
  unfold squareForce squareMass
  constructor <;> positivity

theorem bandPrices_nonneg (hb : 0 < b) (hρ : 0 ≤ ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J) :
    0 ≤ bandForcePrice b ρ P Q J ∧ 0 ≤ bandStressPrice b ρ P Q J ∧ 0 ≤ bandPairPrice b ρ P Q := by
  have hc := curlPrice_nonneg hρ hp hq
  have hv := fineValue_nonneg
  have hs := fineSlope_nonneg
  unfold bandForcePrice bandStressPrice bandPairPrice fineDivPrice fineMassPrice
  exact ⟨by positivity,by positivity,by positivity⟩

theorem bandForce_margin (hb : 1 ≤ b) (hρ : 0 ≤ ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J) :
    bandForcePrice b ρ P Q J ≤ publicBandConstant ρ P Q J * b ^ (-Scale.forceDecay) := by
  obtain ⟨_, hs, ha⟩ := bandPrices_nonneg (zero_lt_one.trans_le hb) hρ hp hq hj
  exact (le_add_of_nonneg_right hs).trans ((le_add_of_nonneg_right ha).trans
    (bandPrice_public hb hρ hp hq hj))

theorem bandStress_margin (hb : 1 ≤ b) (hρ : 0 ≤ ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J) :
    bandStressPrice b ρ P Q J ≤ publicBandConstant ρ P Q J * b ^ (-Scale.stressDecay) := by
  have h₀ := zero_lt_one.trans_le hb
  have hc := curlPrice_nonneg hρ hp hq
  have hv := fineValue_nonneg
  have hs := fineSlope_nonneg
  have he : b ^ (-Scale.commutatorDecay) ≤ b ^ (-Scale.stressDecay) :=
    Real.rpow_le_rpow_of_exponent_le hb (neg_le_neg Scale.stressDecay_lt_commutatorDecay.le)
  have h : √2 * J + 2 * curlPrice ρ P Q + 2 * fineValue * P ≤ publicBandConstant ρ P Q J := by
    have heq : publicBandConstant ρ P Q J = (√2 * J + 2 * curlPrice ρ P Q + 2 * fineValue * P) +
        (J + (2+√2) * curlPrice ρ P Q + (2 * fineValue + fineSlope)*P) := by
      unfold publicBandConstant
      ring
    rw [heq]
    exact le_add_of_nonneg_right (by positivity)
  unfold bandStressPrice fineMassPrice
  refine (add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h (by positivity))

def defectForce (D ℓ b ρ P Q J : ℝ) (n : ℕ) :=
  layerForceCost n 13 17 * (Fintype.card (Bands D ℓ) * bandForcePrice b ρ P Q J) +
    squareForce b ℓ (loczPeakCost D ℓ P (layerCutCost n 13 17))
      (loczMassCost D ℓ P Q (layerCutCost n 13 17))

def defectStress (D ℓ b ρ P Q J : ℝ) (n : ℕ) :=
  layerStressCost n 13 17 * (Fintype.card (Bands D ℓ) * bandStressPrice b ρ P Q J) +
    squareMass b ℓ (loczPeakCost D ℓ P (layerCutCost n 13 17))
      (loczMassCost D ℓ P Q (layerCutCost n 13 17))

theorem TimeCorrection.local_defect_bound {v : Velocity} {w : Slice}
    {α β t : ℝ} {k : ℕ} {hD : 0 < D} {F G : ℝ → Residual}
    {U X Y : Bands D (wavelength D k) → Velocity}
    (h : TimeCorrection hD k b ρ P Q J α β v F G U X Y)
    (ht : t ∈ Icc α β) (n : ℕ) (hb : 1 ≤ b) (hℓ : b^(-Scale.γ₂) ≤ wavelength D k)
    (hR : 1 ≤ R) (hr : R ≤ D/40) (hℓR : wavelength D k ≤ R)
    (hρ : 0 < ρ) (hp : 0 ≤ P) (hq : 0 ≤ Q) (hj : 0 ≤ J)
    (hv : SmoothSlice (v t)) (hm : (∫ x, v t x ∂dx) = 0) (hd : divergenceX (v t) = 0)
    (hΔ : D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b)
    (he : EquivariantResidual (h.residual t)) (hz : Equivariant (totalVelocity D U t))
    (hw : SmoothSlice w)
    (hw' : w = g • leray (unitLocal (div_pos (zero_lt_one.trans_le hR) hD)
      (layerCut n D R 13 17) (totalVelocity D U t))) (hg : |g| ≤ 1) :
    DualPrice D (localDefect n (zero_lt_one.trans_le hR) hr g (h.residual t) (h.total t ht).smooth hw)
      (defectForce D (wavelength D k) b ρ P Q J n)
      (defectStress D (wavelength D k) b ρ P Q J n) := by
  have ha := h.local_defect_cancel ht n hb hℓ hR hr hℓR hρ hp hq hj hv hm hd hΔ he hz hw hw'
  have hb₀ := zero_lt_one.trans_le hb
  have h₀ := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have h₁ := wavelength_pos hD k
  obtain ⟨hf,hs,_⟩ := bandPrices_nonneg hb₀ hρ.le hp hq hj
  obtain ⟨hwf,hws⟩ := squarePrices_nonneg hb₀ h₁
    (loczPeakCost_nonneg h₁ (wavelength_le hD.le k) hp h₀)
    (loczMassCost_nonneg D _ P hq h₀)
  have hg' : g^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hg 2
  have hF := activeForce_pos n
  have hS := activeStress_pos n
  exact ha.mono
    (add_le_add (mul_le_of_le_one_left (by positivity) hg) (mul_le_of_le_one_left hwf hg'))
    (add_le_add (mul_le_of_le_one_left (by positivity) hg) (mul_le_of_le_one_left hws hg'))

variable {S A U W H K M N x p c : ℝ} {k r : ℕ}

theorem band_count_polynomial {L : ℝ} (hℓ : 0 < ℓ) (hr : L / ℓ ≤ D^2) (hD : 4 ≤ D)
    (hx : 1 ≤ x) (hb : 1 ≤ b) (hρ : 0 ≤ ρ)
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hp : 0 < p) (hc₀ : 0 < c) (hc : c < 1/4) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hlog : Real.log D ≤ S * x^4) (hWU : A+U ≤ W * x^k)
    (hM : M ≤ H*A) (hN : N ≤ K * x^r * A * Real.log D ^ 11) (T : Option ℝ) :
    let P := potentialTop D A p hc T U
    let Q := potentialOne b Scale.γ₂ A hc U
    let J := errorConstant U M N (longConstant b D A p hc T ρ)
    Fintype.card (Bands L ℓ) * publicBandConstant ρ P Q J ≤
      linearFactor S W p hc ρ H K * x^(r+k+48) := by
  have hx₀ := zero_le_one.trans hx
  have hl := zero_le_one.trans (log_ge_one hD)
  have he := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hf := bandFactor_nonneg hp hc₀ hc hρ hH K
  have hf' := bandFactor_nonneg hp hc₀ hc hρ hH (K*x^r)
  have h₀ := publicBandConstant_log hD hb hρ hA hU hp hc₀ hc hH
    (by positivity : 0 ≤ K*x^r) hM hN T
  have h₁ := mul_le_mul_of_nonneg_right (log_band_count hℓ hr hD)
    (by positivity : 0 ≤ bandFactor p hc ρ H (K*x^r) * (A+U) * Real.log D ^ 11)
  have h₂ := bandFactor_grow hp hc₀ hc hρ hH (one_le_pow₀ (n := r) hx) (le_refl (K*x^r))
  refine ((mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg _)).trans h₁).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4/Real.log 2)) hWU
    (by positivity) (by positivity)) (pow_le_pow_left₀ hl hlog 12)
    (by positivity) (by positivity)).trans_eq ?_)
  · ring
  unfold linearFactor
  rw [mul_pow,← pow_mul]
  ring

end CriticalNS.Damped
