module

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.DampedCorrectedStep
public import CriticalNS.Iteration.DampedGridSources
public import CriticalNS.Iteration.DampedSourceBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# 真实网格上加入脉冲前的动量方程

沿用同时选取返回的任意一组轨道、校正势及时间代表。取统一起点后，
结论对每步、每个容许的末波长和任意包含全部活动窗的积分区间成立。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open Damped CriticalNS.Fourier Chart Radial Pulse Rotations Scale MeasureTheory Set Filter ChoiceSpace
open scoped Real NNReal ENNReal

variable {E : ℝ → ℝ} {K : ℝ≥0} {c T C p κ ρ₀ : ℝ}

theorem eventual_corrected_step (hE : LipEnergy E) (hK : LipschitzWith K E) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hC : 0 ≤ C) (hp : 0 < p) (hκ₀ : 0 < κ) (hκ : κ < 1/4) (hρ : 0 < ρ₀) :
    ∀ᶠ N in atTop, ∀ n k j : ℕ, ∀ d₀ α β : ℝ,
      let d := 1+supEnergy E
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let l := pace.L d γ₁ N n
      let D := 1/l
      let hD := one_div_pos.mpr (pace.L_pos (start_pos hE) γ₁ N n)
      let ℓ := wavelength D k
      let hh := div_pos (wavelength_pos hD k) hD
      let I := timeCells (T/spacing b a)
      let S := selectionP I.card b D ℓ
      let U := amplitudePrice C
      let r := pace.ρ N n
      let P := pace.cellPrice d N n
      let A₀ := 2*orbitBudget U
      let R₀ := r+P+rawBudget U
      let P₀ := potentialTop S A₀ p hκ none R₀
      let Q₀ := potentialOne b γ₂ A₀ hκ R₀
      let J := errorConstant R₀ 0 0 (longConstant b S A₀ p hκ none ρ₀)
      let M := moving_cut_step (pace := pace) hE hc hsmall N n α β
      η b γ₂ ≤ ℓ → ℓ < 2*η b γ₂ → 0 < d₀ → α ≤ β →
      ∀ {W H : Velocity} {A F : ℝ → Residual} {z : ↥I → OptionSpace (Fin (j+1))},
        let v := rescaledVelocity b l (projectVelocity W)
        let v' := rescaledSlope b l (projectVelocity H)
        let F₀ := rescaledResidual b l A
        let e := energyAt E b a
        let gap₀ := gapAt E (projectVelocity W) b a
        let μ := impulseSum (fun i : ↥I => rawCell D b 2 (η b γ₁) (gridBand d₀ j) e gap₀ i) z
        LocatedInput n E c a W H →
        PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) A →
        (∀ t x, ‖projectVelocity W t x‖ ≤ C * pace.peakLevel d γ₁ N n) →
        SupportedOptions e z →
        (∀ i, D * flatDist (anchor (z i).1) 0 ≤ layer n (shellRadius E c b a (midpoint b i)) 7) →
        (∀ᵐ t, EquivariantResidual (F t)) →
        (∀ᵐ t, forceNorm (F₀ t - F t) ≤ ENNReal.ofReal P) →
        (∀ᵐ t, stressNorm D (F₀ t - F t) ≤ ENNReal.ofReal (P*ℓ)) →
        ∀ {V X Y : Bands D ℓ → Velocity}
          (Z : TimeCorrection hD k b ρ₀ P₀ Q₀ J α β v F μ V X Y),
          (∀ i, BoundedPartialsOn (X i) α β) →
          (∀ t ∈ Icc α β, ∀ i, Equivariant (physicalCurl D (V i t))) →
          (∀ t, EquivariantResidual (Z.residual t)) →
          let u := totalVelocity D V
          let u' := totalVelocity D X
          ∀ᵐ t ∂volume.restrict (Icc α β),
            CorrectedStep D (√b)⁻¹ hh (v t) (M.projected u t) (v' t + M.projectedSlope u u' t)
              (μ t) ((switchForceBase U+1)*m N n ^ 2) ((switchStressBase U+1)*m N n ^ 4*η b γ₂) := by
  have hd := start_pos hE
  filter_upwards [eventual_step_prices (pace := pace) hE hc K.coe_nonneg hT hC hp hκ₀ hκ hρ,
    eventual_remainder_geometry (pace := pace) hE hc,pace.eventually_η_small γ₁_pos,
    pace.eventually_scaled_lip hK hd γ₁_pos.le (by linarith [γ₁_lt_one_thirtieth]),
    travelBudget_eventual (pace := pace) hE.nonneg K hc hd 2] with N hpr hgeo hη he hw
  intro n k j d₀ α β d b a l D hD ℓ hh I S U r P A₀ R₀ P₀ Q₀ J M hℓ hℓ' hd₀ hab
    W H A F z v v' F₀ e gap₀ μ h g htop hz hbase heF hf hs V X Y Z hX heV heT u u'
  have hb := pace.B_pos N n
  have ha := pace.δ_pos hd γ₁ N n
  have hl := pace.L_pos hd γ₁ N n
  have heq := pace.B_mul_L d γ₁ N n
  have hU := amplitudePrice_nonneg hC
  have hr := (pace.ρ_pos N n).le
  have hP := pace.cellPrice_nonneg d N n
  have hm := add_nonneg (add_nonneg hr hP) (rawBudget_nonneg hU)
  have hA := mul_nonneg zero_le_two (orbitBudget_nonneg hU)
  have hP₀ := potentialTop_nonneg S hA hp hκ none hm
  have hQ₀ := potentialOne_nonneg hb γ₂ hA hκ₀ hκ hm
  have hJ := errorConstant_nonneg hm (le_refl 0)
    (longConstant_nonneg (pace.B_ge_one N n) hA hp hκ₀ hκ hρ S none) 0
  obtain ⟨hq,hδ,hR,hℓR,hx⟩ := hgeo n
  have hfilter := h.filtered_price g hz hE.nonneg hK hbound hc hb ha hl heq (wavelength_pos hD k)
    (hη n) hr (pace.ρ_le_one N n) hP hC (hw n).1 (gridBand_pos hd₀ j) (he n) htop hbase (hw n).2 heF hf hs
  have hres := h.corrected_price g hE hK hc hsmall (pace.B_ge_one N n) hl heq ha (η_pos hb γ₁)
    hq hδ hℓ hR (hℓR _ hℓ'.le) hx hρ hP₀ hQ₀ hJ Z hX hab heV heT hfilter
  filter_upwards [hres] with t ht
  obtain ⟨h₀,h₁⟩ := hpr n k t hℓ hℓ'
  exact ht.mono h₀ h₁

end CriticalNS.Scheme
