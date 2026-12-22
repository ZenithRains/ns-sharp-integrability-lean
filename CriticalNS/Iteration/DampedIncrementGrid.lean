module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.DampedIncrement
public import CriticalNS.Iteration.DampedProjectedEnergy
public import CriticalNS.Iteration.DampedKeep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 双时间修正和实际网格波的增量

所需输入为已构造的修正、两个时间原函数以及保存的同一条脉冲。
增量常数不依赖迭代步、频带深度、时窗、取样结果和插值指数。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open CriticalNS.Fourier Damped Chart Pulse Radial Scale MeasureTheory Filter Set
open scoped Real ENNReal

variable {E : ℝ → ℝ} {Q T U c p κ : ℝ}

def gridGradientPrice (d U : ℝ) (hκ : κ < 1/4) :=
  gradientMain (depthCost d γ₁ γ₂) (oneScale (timeInputCost U 2) hκ) + 1

def gridIncrementCost (Q d U : ℝ) (hκ : κ < 1/4) := incrementCost Q (gridGradientPrice d U hκ)

theorem gridIncrementCost_pos (Q d U : ℝ) (hκ : κ < 1/4) : 0 < gridIncrementCost Q d U hκ :=
  incrementCost_pos _ _

theorem eventual_grid_increment (hE : LipEnergy E) (hc : 0 < c)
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
      η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ → Icc (-R) R ⊆ Icc α β →
      ∀ {ρ J : ℝ} {v : Velocity} {F G : ℝ → Residual} {V X Y : Bands D ℓ → Velocity},
        TimeCorrection hD k b ρ P₀ Q₀ J α β v F G V X Y →
        let y := M.localInput (totalVelocity D V)
        ∀ {Q : ℝ} {w : SavedWave} {W W' y' : Velocity},
          w.Valid Q b l → projectVelocity W = w.wave Q b l →
          GlobalTrace W W' → GlobalTrace y y' →
          IncrementBounds (gridIncrementCost Q d U hκ) b l (m N n)
            (restoreVelocity b l (projectVelocity y + projectVelocity W)) := by
  have hC := mul_nonneg (projectedEnergyScale_nonneg T (1+supEnergy E) hU p hκ)
    (sq_nonneg (sqrtBandFactor 0))
  filter_upwards [eventual_projected_top (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ,
    eventual_projected_derivatives (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ zero_lt_one,
    eventual_projected_energy (pace := pace) hE hc hsmall hT hbound hU hp hκ₀ hκ,
    eventually_polynomial_decay (pace := pace) squareMassDecay_pos hC zero_lt_one 108,
    eventually_ge_atTop (2:ℕ)] with N htop hder henergy hsmallE hN
  intro n k α β d b a l D hD ℓ P₀ Q₀ R M hℓ hℓ' hwin ρ J v F G V X Y Z y Q w W W' y'
    hw hproj hW hy
  have ht := htop n k α β hℓ hℓ' hwin Z
  have hg := hder n k α β hℓ hℓ' hwin Z
  have he := henergy n k α β hℓ hℓ' hwin Z
  have htrace : GlobalTrace (projectVelocity y + w.wave Q b l) (projectVelocity y' + projectVelocity W') :=
    by rw [← hproj]; exact hy.leray.add hW.leray
  rw [hproj]
  refine hw.increment (pace.B_ge_one N n) (pace.L_pos (start_pos hE) γ₁ N n) (adv_m_ge_one hN n)
    htrace hy.leray.smooth ?_ ?_ ?_
  · intro t
    have hh := hsmallE n
    rw [neg_zero,Real.rpow_zero,mul_one] at hh
    rw [← one_div]
    exact (he t).1.trans hh.le
  · intro t
    have h₁ : (∫ x, ‖spatialGradient D (projectVelocity y t) x‖ ∂boxVolume D⁻¹) ≤
        gridGradientPrice d U hκ * m N n^14 * √b := (hg t).1
    rw [show D = l⁻¹ from one_div _,inv_inv] at h₁
    exact h₁
  intro t x
  rw [← one_div]
  exact (ht t x x).2.2

end CriticalNS.Scheme
