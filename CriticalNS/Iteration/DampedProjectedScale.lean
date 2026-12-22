module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.DampedProjectedBands
public import CriticalNS.Iteration.DampedRemainderGrid
public import CriticalNS.Iteration.GridPair
public import CriticalNS.Iteration.UniformCellLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 修正速度的两个端点与投影后的峰值

真实网格的两个输入系数分别只付出 44 次和零次。
逐带投影另付十次，速度与物理梯度保留各自的末波长幂。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scale

variable (pace : Pace)

open Damped CriticalNS.Fourier CriticalNS.Scheme Chart Radial Filter
open scoped Real

variable {N n k : ℕ} {T d U p κ ℓ b P A X Y : ℝ}

def gridTopInput (T d U p : ℝ) (hκ : κ < 1/4) (N n k : ℕ) :=
  let ℓ := wavelength (1/pace.L d γ₁ N n) k
  potentialTop (gridSelection pace T d γ₁ N n ℓ) (2*orbitBudget U) p hκ none
    (pace.ρ N n + pace.cellPrice d N n + rawBudget U)

def gridMassInput (d U : ℝ) (hκ : κ < 1/4) (N n : ℕ) :=
  potentialOne (pace.B N n) γ₂ (2*orbitBudget U) hκ
    (pace.ρ N n + pace.cellPrice d N n + rawBudget U)

def projectedPeakScale (A X : ℝ) := loczPeakBase*A*20^3*X
def projectedMassScale (A Y : ℝ) := loczMassBase*A*20^3*Y

theorem projectedPeakScale_nonneg (ha : 0 ≤ A) (hx : 0 ≤ X) : 0 ≤ projectedPeakScale A X := by
  have h := loczPeakBase_nonneg
  unfold projectedPeakScale
  positivity

theorem projectedMassScale_nonneg (ha : 0 ≤ A) (hy : 0 ≤ Y) : 0 ≤ projectedMassScale A Y := by
  have h := loczMassBase_nonneg
  unfold projectedMassScale
  positivity

theorem eventual_projected_prices (hT : 0 ≤ T) (hd : 0 < d) (hU : 0 ≤ U)
    (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) :
    ∀ᶠ N in atTop, ∀ n k : ℕ,
      let b := pace.B N n
      let D := 1/pace.L d γ₁ N n
      let ℓ := wavelength D k
      let W := timeInputCost U 2
      let A := depthCost d γ₁ γ₂
      let X := topScale T d γ₁ W p hκ
      let Y := gridPairScale T d γ₁ W p hκ
      let P₀ := gridTopInput pace T d U p hκ N n k
      let Q₀ := gridMassInput pace d U hκ N n
      let K := layerCutCost n 13 17
      η b γ₂ ≤ ℓ →
      0 ≤ P₀ ∧ 0 ≤ Q₀ ∧ P₀ ≤ X * m N n^44 ∧ Q₀ ≤ oneScale W hκ ∧
      max Q₀ (π*4/3*P₀) ≤ Y * m N n^44 ∧
      loczPeakCost D ℓ P₀ K ≤ projectedPeakScale A X * m N n^54 ∧
      loczMassCost D ℓ P₀ Q₀ K ≤ projectedMassScale A Y * m N n^54 := by
  filter_upwards [eventual_grid_pair (pace := pace) hT hd γ₁_pos.le hU zero_le_two hp hκ₀ hκ 0 0,
    pace.eventually_cellPrice_small d zero_lt_one,eventually_ge_atTop (2:ℕ)] with N h hc hN
  intro n k b D ℓ W A X Y P₀ Q₀ K hℓ
  have hD := one_div_pos.mpr (pace.L_pos hd γ₁ N n)
  have h₀ := wavelength_pos hD k
  have h₁ := wavelength_le hD.le k
  have hM := add_nonneg (pace.ρ_pos N n).le (pace.cellPrice_nonneg d N n)
  have hm : pace.ρ N n + pace.cellPrice d N n ≤ 2 := by linarith [pace.ρ_le_one N n,hc n]
  have hi := h n ℓ U (pace.ρ N n + pace.cellPrice d N n) none hℓ hU hM (by simp)
    (by simpa only [pow_zero,mul_one] using hm)
  have hγ := (γ₁_pos.trans γ₁_lt_γ₂).le
  have ha := depthCost_pos d γ₁_pos.le hγ
  have hdepth := lerayDepth_step (pace := pace) hd γ₁_pos.le hγ (adv_m_ge_one hN n) hℓ
  obtain ⟨hp₀,hq₀,hY,hX,hQ,_⟩ := hi
  have hf := loczPeakBase_nonneg
  have hg := loczMassBase_nonneg
  refine ⟨hp₀,hq₀,hX,by simp only [Nat.max_self,pow_zero,mul_one] at hQ; exact hQ,hY,?_,?_⟩
  · refine ((loczPeakCost_scale hN h₀ h₁ hdepth hp₀).trans
      (mul_le_mul_of_nonneg_left hX (by positivity))).trans_eq ?_
    unfold projectedPeakScale X A W
    norm_num
    ring
  refine ((loczMassCost_scale hN h₀ h₁ hdepth P₀ hq₀).trans
    (mul_le_mul_of_nonneg_left hY (by positivity))).trans_eq ?_
  unfold projectedMassScale Y A W
  norm_num
  ring

theorem projected_peak_power (hb : 0 < b) (hℓ : η b γ₂ ≤ ℓ)
    (hp : 0 ≤ P) (hc : P ≤ X) (j : ℕ) :
    P * τ b * (inverseBandFactor 3 * (ℓ^j)⁻¹) ≤
      X * inverseBandFactor 3 * b^(-(3/2:ℝ)+γ₂*j) := by
  have hf := inverseBandFactor_pos (by decide : 0 < 3)
  have ht := τ_pos hb
  have hl := (η_pos hb _).trans_le hℓ
  have hX := hp.trans hc
  have hh := pow_le_pow_left₀ (inv_pos.mpr hl).le (inv_le_of_cutoff hb hℓ) j
  rw [← inv_pow]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hc ht.le)
    (mul_le_mul_of_nonneg_left hh hf.le) (by positivity) (by positivity)).trans_eq ?_
  rw [τ_rpow hb,← Real.rpow_mul_natCast hb.le,Real.rpow_add hb]
  ring

theorem projected_top_polynomial {D R Q : ℝ} {Z : Bands D ℓ → Slice} {u : Slice}
    (hD : 0 < D) (hb : 0 < b) (hℓ : η b γ₂ ≤ ℓ) (hr : ℓ ≤ R) (hp : 0 ≤ P)
    (hc : P ≤ X * m N n ^ 54) (he : u = ∑ i, Z i)
    (h : ∀ i : Bands D ℓ, LocalizedBand D R b (wavelength D i) P Q (Z i)) (x y : Torus) :
    let C := X * (8/7)
    ‖u x‖ ≤ C * m N n ^ 54 * b ^ (-peakTopDecay) ∧
    ‖spatialGradient D u y‖ ≤ C * m N n ^ 54 * b ^ (-peakGradDecay) := by
  obtain ⟨hf, hg⟩ := projected_top hD ((η_pos hb _).trans_le hℓ) hb hr hp he h x y
  constructor
  · refine (hf.trans (projected_peak_power hb hℓ hp hc 3)).trans_eq ?_
    rw [show -(3 / 2 : ℝ) + γ₂ * (↑(3 : ℕ)) = -peakTopDecay by
        unfold peakTopDecay; push_cast; ring,
      show inverseBandFactor 3 = 8 / 7 by norm_num [inverseBandFactor]]
    ring
  refine (hg.trans (projected_peak_power hb hℓ hp hc 4)).trans_eq ?_
  rw [show -(3 / 2 : ℝ) + γ₂ * (↑(4 : ℕ)) = -peakGradDecay by
      unfold peakGradDecay; push_cast; ring,
    show inverseBandFactor 3 = 8 / 7 by norm_num [inverseBandFactor]]
  ring

end CriticalNS.Scale
