module

public import Hexagon.DampedIncrementGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 修正梯度的附加余量

L¹ 和 L² 插值的修正指数在 p > 1 时严格小于 1/(2p)。
给出真实输入下的两个独立常数，保留 p = 1 和 p = 2 两个端点。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

variable (pace : Pace)

open Hexagon.Fourier Damped Chart Pulse Radial Scale MeasureTheory Filter Set
open scoped Real ENNReal

variable {E : ℝ → ℝ} {Q T U c p κ A H b l x : ℝ}

theorem correction_exponent_exact (p : ℝ) :
    correctionExponent p γ₂ = 1/(2*p) - (147/100)*(1-1/p) := by
  have h := correction_margin p γ₂
  rw [show (3/2:ℝ)-3*γ₂ = 147/100 by norm_num [γ₂]] at h
  linarith

theorem correction_gradient_sharp {F : Type*} [NormedAddCommGroup F] {f : Torus → F}
    (hf : Continuous f) (hb : 0 < b) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hp : 1 ≤ p) (hp' : p ≤ 2)
    (h₁ : (∫ y, ‖f y‖ ∂boxVolume l) ≤ A * x^14 * √b)
    (h₂ : physicalEnergy l⁻¹ f ≤ H * x^108 * b^(-(97/100:ℝ))) :
    let r := 2/p-1
    (eLpNorm f (ENNReal.ofReal p) (boxVolume l)).toReal ≤
      (A*x^14)^r * (√H*x^54)^(1-r) * b^(1/(2*p) - 147/100*(1-1/p)) := by
  intro r
  rw [← correction_exponent_exact]
  refine correction_gradient_energy hf hb (mul_nonneg hA (by positivity))
    (show 0 ≤ √H*x^54 by positivity) hp hp' h₁ ?_
  rw [mul_pow,Real.sq_sqrt hH,← pow_mul,show (3:ℝ)*γ₂-1 = -(97/100) by norm_num [γ₂]]
  exact h₂

theorem gridGradientPrice_nonneg (d : ℝ) (hU : 0 ≤ U) (hκ : κ < 1/4) :
    0 ≤ gridGradientPrice d U hκ := by
  have hY : 0 ≤ oneScale (timeInputCost U 2) hκ :=
    mul_nonneg (oneFactor_nonneg hκ) (timeInputCost_nonneg hU zero_le_two)
  have hA := (depthCost_pos d γ₁_pos.le (γ₁_pos.trans γ₁_lt_γ₂).le).le
  have hm := loczMassBase_nonneg
  unfold gridGradientPrice gradientMain
  positivity

theorem eventual_correction_gradient_sharp (hE : LipEnergy E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hU : 0 ≤ U) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) :
    ∀ᶠ N in atTop, ∀ n k : ℕ, ∀ α β : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let l := pace.L d γ₁ N n
      let D := 1/l
      let hD := one_div_pos.mpr (pace.L_pos (start_pos hE) γ₁ N n)
      let ℓ := wavelength D k
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      let R := gridEnd b (T/spacing b a)
      let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
      let A := gridGradientPrice d U hκ
      let H := projectedEnergyScale T d U p hκ * (sqrtBandFactor 1)^2
      η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ → Icc (-R) R ⊆ Icc α β →
      ∀ {ρ J : ℝ} {v : Velocity} {F G : ℝ → Residual} {V X Y : Bands D ℓ → Velocity},
        TimeCorrection hD k b ρ P₀ Q₀ J α β v F G V X Y →
        let y := M.projected (totalVelocity D V)
        ∀ t q : ℝ, 1 ≤ q → q ≤ 2 →
        let r := 2/q-1
        (eLpNorm (spatialGradient D (y t)) (ENNReal.ofReal q) (boxVolume l)).toReal ≤
          (A*m N n^14)^r * (√H*m N n^54)^(1-r) *
            b^(1/(2*q) - 147/100*(1-1/q)) := by
  filter_upwards [eventual_projected_derivatives (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ zero_lt_one,
    eventual_projected_energy (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ,
    eventual_projected_prices (pace := pace) hT (start_pos hE) hU hp hκ₀ hκ,eventual_remainder_geometry (pace := pace) hE hc]
    with N hder henergy hpr hgeo
  intro n k α β d b a l D hD ℓ P₀ Q₀ R M A H hℓ hℓ' hwin ρ J v F G V X Y Z y t q hq hq'
  obtain ⟨hP,hQ,_⟩ := hpr n k hℓ
  obtain ⟨he,hW⟩ := Z.projected_bands_step pace hE hc hsmall rfl hbound hwin hP hQ t
    ((hgeo n).2.2.2.1 ℓ hℓ' t)
  have hs : SmoothSlice (y t) := by
    unfold y
    rw [he]
    exact smoothSlice_sum _ fun j _ => (hW j).smooth
  have hi : (∫ x, ‖spatialGradient D (y t) x‖ ∂boxVolume D⁻¹) ≤ A * m N n^14 * √b :=
    (hder n k α β hℓ hℓ' hwin Z t).1
  have hj : physicalEnergy D (spatialGradient D (y t)) ≤ H * m N n^108 * b^(-(97/100:ℝ)) :=
    (henergy n k α β hℓ hℓ' hwin Z t).2
  have hh : 0 ≤ H := mul_nonneg (projectedEnergyScale_nonneg T d hU p hκ) (sq_nonneg _)
  have hs' := continuous_spatialGradient D hs
  have hd : D = l⁻¹ := one_div _
  have hbox : D⁻¹ = l := by rw [hd,inv_inv]
  rw [hbox] at hi
  refine correction_gradient_sharp hs' (pace.B_pos _ _) (gridGradientPrice_nonneg d hU hκ) hh hq hq' hi ?_
  exact (congrArg (fun D' => physicalEnergy D' (spatialGradient D (y t))) hd.symm).le.trans hj

end Hexagon.Positive
