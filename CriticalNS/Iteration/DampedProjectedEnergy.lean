module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.DampedDerivativeGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 真实局域速度与梯度的平方积分

频带平方和先逐项插值，再按波长求和。速度只用一份逆末波长，
梯度用三份，不需要局域化后保留频带支撑。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Damped CriticalNS.Fourier CriticalNS.Scheme Chart Radial Set Filter
open scoped Real

variable {N n k : ℕ} {E : ℝ → ℝ} {d T U c p κ b ℓ D R X P Q : ℝ}

theorem inverse_energy_power (hb : 0 < b) (hℓ : η b γ₂ ≤ ℓ) (j : ℕ) :
    1/(b*ℓ^j) ≤ b^(-(1:ℝ)+γ₂*j) := by
  have hl := (η_pos hb _).trans_le hℓ
  rw [one_div,mul_inv,← inv_pow]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_pos.mpr hl).le (inv_le_of_cutoff hb hℓ) j) (inv_pos.mpr hb).le).trans_eq ?_
  rw [← Real.rpow_neg_one b,← Real.rpow_mul_natCast hb.le,← Real.rpow_add hb]

theorem projected_energy_polynomial {W : Bands D ℓ → Slice} {u : Slice}
    (hD : 0 < D) (hb : 1 ≤ b) (hℓ : η b γ₂ ≤ ℓ) (hr : 1 ≤ R) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hc : P * Q ≤ X * m N n ^ 108) (he : u = ∑ i, W i)
    (h : ∀ i : Bands D ℓ, LocalizedBand D R b (wavelength D i) P Q (W i)) :
    physicalEnergy D u ≤ X * (sqrtBandFactor 0) ^ 2 * m N n ^ 108 * b ^ (-squareMassDecay) ∧
    physicalEnergy D (spatialGradient D u) ≤
      X * (sqrtBandFactor 1) ^ 2 * m N n ^ 108 * b ^ (-gradEnergyDecay) := by
  subst u
  have hb' := zero_lt_one.trans_le hb
  have h₀ := (η_pos hb' _).trans_le hℓ
  have h₁ := inverse_energy_power hb' hℓ 1
  rw [pow_one, show -(1 : ℝ) + γ₂ * ↑(1 : ℕ) = -squareMassDecay by
    unfold squareMassDecay; push_cast; ring] at h₁
  have h₃ := inverse_energy_power hb' hℓ 3
  rw [show -(1 : ℝ) + γ₂ * ↑(3 : ℕ) = -gradEnergyDecay by
    unfold gradEnergyDecay; push_cast; ring] at h₃
  have hx := (mul_nonneg hp hq).trans hc
  obtain ⟨hf,hg⟩ := local_energy_sum hD h₀ hb hr hp hq h
  constructor
  · refine hf.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) h₁
      (by positivity) (mul_nonneg hx (sq_nonneg _))).trans_eq ?_)
    ring
  refine hg.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) h₃
    (by positivity) (mul_nonneg hx (sq_nonneg _))).trans_eq ?_)
  ring

def projectedEnergyScale (T d U p : ℝ) (hκ : κ < 1/4) :=
  let W := timeInputCost U 2
  let A := depthCost d γ₁ γ₂
  let X := topScale T d γ₁ W p hκ
  let Y := gridPairScale T d γ₁ W p hκ
  projectedPeakScale A X * projectedMassScale A Y

theorem projectedEnergyScale_nonneg (T d : ℝ) (hU : 0 ≤ U) (p : ℝ) (hκ : κ < 1/4) :
    0 ≤ projectedEnergyScale T d U p hκ := by
  have hA := (depthCost_pos d γ₁_pos.le (γ₁_pos.trans γ₁_lt_γ₂).le).le
  have hW := timeInputCost_nonneg hU zero_le_two
  have hX := mul_nonneg (mul_nonneg (topFactor_nonneg p hκ) hW)
    (pow_nonneg (selectionScale_pos T d γ₁_pos.le).le 11)
  exact mul_nonneg (projectedPeakScale_nonneg hA hX)
    (projectedMassScale_nonneg hA (gridPairScale_nonneg T d γ₁ hW p hκ))

theorem eventual_projected_energy (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hU : 0 ≤ U) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) :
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
      let A := projectedEnergyScale T d U p hκ
      η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ → Icc (-R) R ⊆ Icc α β →
      ∀ {ρ J : ℝ} {v : Velocity} {F G : ℝ → Residual} {V X Y : Bands D ℓ → Velocity},
        TimeCorrection hD k b ρ P₀ Q₀ J α β v F G V X Y →
        let u := M.projected (totalVelocity D V)
        ∀ t, physicalEnergy D (u t) ≤ A * (sqrtBandFactor 0) ^ 2 * m N n ^ 108 * b ^ (-squareMassDecay) ∧
          physicalEnergy D (spatialGradient D (u t)) ≤
            A * (sqrtBandFactor 1) ^ 2 * m N n ^ 108 * b ^ (-gradEnergyDecay) := by
  have hd := start_pos hE
  filter_upwards [eventual_projected_prices (pace := pace) hT hd hU hp hκ₀ hκ,
    eventual_remainder_geometry (pace := pace) hE hc] with N hpr hgeo
  intro n k α β d b a D hD ℓ P₀ Q₀ R M A hℓ hℓ' hwin ρ J v F G V X Y h u t
  obtain ⟨hP,hQ,_,_,_,hc₀,hc₁⟩ := hpr n k hℓ
  obtain ⟨_,_,hR,hℓR,_⟩ := hgeo n
  obtain ⟨he,hW⟩ := h.projected_bands_step pace hE hc hsmall rfl hbound hwin hP hQ t (hℓR ℓ hℓ' t)
  have hK := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hP' := loczPeakCost_nonneg (wavelength_pos hD k) (wavelength_le hD.le k) hP hK
  have hQ' := loczMassCost_nonneg D ℓ P₀ hQ hK
  refine projected_energy_polynomial hD (pace.B_ge_one N n) hℓ (hR t) hP' hQ' ?_ he hW
  refine (mul_le_mul hc₀ hc₁ hQ' (hP'.trans hc₀)).trans_eq ?_
  unfold A projectedEnergyScale
  dsimp only
  ring

end CriticalNS.Scale
