module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.DampedProjectedScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# 修正场与物理梯度在全时间内的逐点控制

速度和梯度可以在两个不同空间点取值。先保留波长几何和及实际多项式，
随后在同一起始阈值上把两项之和压至一。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

variable (pace : Pace)

open Damped CriticalNS.Fourier CriticalNS.Scheme Chart Radial Rotations Scale MeasureTheory Set Filter
open scoped Real

variable {E : ℝ → ℝ} {T d c U p κ : ℝ}

namespace Scale

def keepScale (T d U p : ℝ) (hκ : κ < 1/4) :=
  projectedPeakScale (depthCost d γ₁ γ₂) (topScale T d γ₁ (timeInputCost U 2) p hκ) * (8/7)

theorem keepScale_nonneg (T d : ℝ) (hU : 0 ≤ U) (p : ℝ) (hκ : κ < 1/4) :
    0 ≤ keepScale T d U p hκ := by
  have h₀ := (depthCost_pos d γ₁_pos.le (γ₁_pos.trans γ₁_lt_γ₂).le).le
  have h₁ := mul_nonneg (mul_nonneg (topFactor_nonneg p hκ)
    (timeInputCost_nonneg hU zero_le_two)) (pow_nonneg (selectionScale_pos T d γ₁_pos.le).le 11)
  exact mul_nonneg (projectedPeakScale_nonneg h₀ h₁) (by norm_num)

theorem eventual_projected_top (hE : LipEnergy E) (hc : 0 < c)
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
      let A := keepScale T d U p hκ
      η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ → Icc (-R) R ⊆ Icc α β →
      ∀ {ρ J : ℝ} {v : Velocity} {F G : ℝ → Residual} {V X Y : Bands D ℓ → Velocity},
        TimeCorrection hD k b ρ P₀ Q₀ J α β v F G V X Y →
        let u := M.projected (totalVelocity D V)
        ∀ t x y,
          ‖u t x‖ ≤ A * m N n ^ 54 * b ^ (-peakTopDecay) ∧
          ‖spatialGradient D (u t) y‖ ≤ A * m N n ^ 54 * b ^ (-peakGradDecay) ∧
          ‖u t x‖ + ‖spatialGradient D (u t) y‖ ≤ 1 := by
  have hd := start_pos hE
  have hA := keepScale_nonneg T (1 + supEnergy E) hU p hκ
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  filter_upwards [eventual_projected_prices (pace := pace) hT hd hU hp hκ₀ hκ,
    eventual_remainder_geometry (pace := pace) hE hc,
    eventually_polynomial_decay (pace := pace) peakTopDecay_pos hA hε 54,
    eventually_polynomial_decay (pace := pace) peakGradDecay_pos hA hε 54] with N hpr hgeo h₁ h₂
  intro n k α β d b a D hD ℓ P₀ Q₀ R M A hℓ hℓ' hwin ρ J v F G V X Y h u t x y
  obtain ⟨hP,hQ,_,_,_,hc₀,_⟩ := hpr n k hℓ
  have hb := pace.B_pos N n
  have hR := (hgeo n).2.2.2.1 ℓ hℓ' t
  obtain ⟨he,hW⟩ := h.projected_bands_step pace hE hc hsmall rfl hbound hwin hP hQ t hR
  have hP' := loczPeakCost_nonneg (wavelength_pos hD k) (wavelength_le hD.le k)
    hP (layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17))
  obtain ⟨hf,hg⟩ := projected_top_polynomial hD hb hℓ hR hP' hc₀ he hW x y
  have h₃ := add_lt_add (h₁ n) (h₂ n)
  rw [neg_zero,Real.rpow_zero,mul_one,add_halves] at h₃
  exact ⟨hf,hg,((add_le_add hf hg).trans_lt h₃).le⟩

end Scale

namespace Damped.TimeCorrection

variable {N n k : ℕ} {ρ J P Q D α β : ℝ} {hD : 0 < D} {v : Velocity}
  {F G : ℝ → Residual} {V X Y : Bands D (wavelength D k) → Velocity}

theorem projected_structure (h : TimeCorrection hD k (pace.B N n) ρ P Q J α β v F G V X Y)
    (hE : LipEnergy E) (hc : 0 < c) (hsmall : c * √(1+supEnergy E) < 1/40)
    (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hwin : let b := pace.B N n
      let a := pace.δ (1+supEnergy E) γ₁ N n
      let u := gridEnd b (T/spacing b a)
      Icc (-u) u ⊆ Icc α β)
    (he : ∀ t ∈ Icc α β, Equivariant (totalVelocity D V t)) (t : ℝ) :
    let d := 1+supEnergy E
    let b := pace.B N n
    let a := pace.δ d γ₁ N n
    let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
    let u := M.projected (totalVelocity D V) t
    SmoothSlice u ∧ Equivariant u ∧ divergenceX u = 0 ∧ (∫ x, u x ∂dx) = 0 ∧
      (energyTime E b a t ≤ 2*η b γ₁ → u = 0) := by
  intro d b a M u
  have hb := pace.B_pos N n
  have ha := pace.δ_pos (start_pos hE) γ₁ N n
  have hq := η_pos hb γ₁
  obtain ⟨h₀,h₁⟩ := extendedRadius_step (pace := pace) hE hc hsmall γ₁_pos.le N n
  obtain ⟨h₂,h₃,h₄⟩ := h₁ t
  have hzero (ht : energyTime E b a t ≤ 2*η b γ₁) : M.localInput (totalVelocity D V) t = 0 :=
    localInput_quiet M hq (h₀.trans_le h₂) (h₃.trans h₄.le) (totalVelocity D V) ht
  have hm : SmoothSlice (M.localInput (totalVelocity D V) t) ∧
      Equivariant (M.localInput (totalVelocity D V) t) := by
    by_cases ht : t ∈ Icc α β
    · exact ⟨M.smooth_input ht (h.total t ht).smooth,localInput_equivariant M ht (he t ht)⟩
    rw [hzero ((energyTime_external hb ha hbound hwin (fun t' => ht (Ioo_subset_Icc_self t'))).trans_le
      (by positivity))]
    exact ⟨fun _ => contDiff_const,equivariant_null⟩
  exact ⟨smooth_leray hm.1,equivariant_leray hm.1 hm.2,divergenceX_leray hm.1,
    integral_leray hm.1,fun ht => (congrArg leray (hzero ht)).trans leray_null⟩

end Damped.TimeCorrection
end CriticalNS
