module

public import CriticalNS.Scales.Interpolation

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.LocalGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 同一起始阈值适用所有迭代步。直接从旧场的速度、拉普拉斯和两个残差范数推出时间格选项与等变修正，无须给定补偿振幅的正则常数。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Scale
open scoped NNReal ENNReal
variable {E : ℝ → ℝ} {u v H : Velocity} {F : ℝ → Residual}
    {d c T p κ ρ₀ C a b l : ℝ}

theorem rescaled_top (hb : 0 < b) (hl : 0 < l)
    (hu : ∀ t x, ‖u t x‖ ≤ C * (b^2/l)) (t : ℝ) (x : Torus) :
    ‖rescaledVelocity b l u t x‖ ≤ C / τ b := by
  have hp := U_pos hb hl
  rw [rescaledVelocity,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le]
  refine (mul_le_mul_of_nonneg_left (hu _ _) (inv_pos.mpr hp).le).trans_eq ?_
  rw [← U_peak hb l]
  field_simp

theorem prior_gap_rate (hb : 0 < b) (hl : 0 < l) (hC : 0 ≤ C)
    (hs : η b γ₁ ≤ 1/16) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : ∀ s t, |energyAt E b (b*l) s - energyAt E b (b*l) t| ≤ √(η b γ₁) * |s-t|)
    (hU : ∀ t x, ‖u t x‖ ≤ C * (b^2/l))
    (hv : v = rescaledVelocity b l u)
    (hu : ∀ t, SmoothSlice (v t)) (hd : ∀ t, divergenceX (v t) = 0)
    (hm : ∀ t, (∫ x, v t x ∂dx) = 0) (ht : ∀ s t, TimeLipschitzOn v s t)
    (hΔ : ∀ t, (1/l) * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b)
    (hf : ∀ᵐ t, forceNorm (F t) ≤ ENNReal.ofReal r)
    (hh : ∀ᵐ t, SmoothSlice (H t) ∧
      (∀ᵐ x ∂boxVolume (1/l)⁻¹, HasDerivAt (fun s => v s x) (H t x) t) ∧
      StepEquation (1/l) (√b)⁻¹ (v t) (H t) (F t)) (s t : ℝ) :
    |gapAt E u b (b*l) s - gapAt E u b (b*l) t| ≤ (1/4+4*C) * |s-t| := by
  subst v
  exact gapAt_uniform hb hl hC hs hr' he
    (physicalEnergy_rate (one_div_pos.mpr hl) hb hu hd hm
      (div_nonneg hC (τ_pos hb).le) (rescaled_top hb hl hU) ht hΔ hr hf hh) s t

theorem eventual_local_grid (hE : LipEnergy E) (hd : 0 < d) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40)
    (hT : 0 ≤ T) (hbound : ∀ t, E t ≠ 0 → |t| ≤ T-1)
    (hC : 0 ≤ C) (hp : 0 < p) (hκ : 2*p ≤ κ) (hκ' : κ < 1/4) (hρ₀ : 0 < ρ₀) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let l := pace.L d γ₁ N n
      let D := 1/l
      let hD := one_div_pos.mpr (pace.L_pos hd γ₁ N n)
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let R := gridEnd b (T/spacing b a)
      ∃ k j : ℕ, j ≤ k ∧ (k:ℝ)+1 ≤ depthCost d γ₁ γ₂ * m N n ^ 4 ∧
        η b γ₂ ≤ wavelength D k ∧ wavelength D k < 2*η b γ₂ ∧
        1 ≤ wavelength D j ∧ wavelength D j < 2 ∧
        wavelength (wavelength D j) (k-j) = wavelength D k ∧
        ∀ {u H : Velocity} {F : ℝ → Residual},
        let v := rescaledVelocity b l u
        (∀ t, gap (E t) a (energy u t)) →
        (∀ t x, ‖u t x‖ ≤ C * pace.peakLevel d γ₁ N n) →
        (∀ t, SmoothSlice (v t)) → (∀ t, divergenceX (v t) = 0) →
        (∀ t, (∫ x, v t x ∂dx) = 0) → (∀ t, Equivariant (v t)) →
        (∀ s t, TimeLipschitzOn v s t) →
        (∀ t, D * (∫ x, ‖laplacianSlice (v t) x‖ ∂dx) ≤ √b) →
        LocalSource n E c b a D (pace.ρ N n) F →
        (∀ᵐ t, SmoothSlice (H t) ∧
          (∀ᵐ x ∂boxVolume D⁻¹, HasDerivAt (fun s => v s x) (H t x) t) ∧
          StepEquation D (√b)⁻¹ (v t) (H t) (F t)) →
        ∀ α β, Icc (-R) R ⊆ Icc α β →
        HasLocalGrid n (k-j) E (gapAt E u b a) c b a D (wavelength D j) (pace.ρ N n)
          (pace.cellPrice d N n) (pace.cellPrice d N n * wavelength D k) hD k T
          (amplitudePrice C) p hκ' ρ₀ α β v F := by
  obtain ⟨K,hK⟩ := hE.lipschitz
  filter_upwards [eventual_actual_cells (pace := pace) hE hd hc hsmall,pace.eventually_η_small γ₁_pos,
    pace.eventually_scaled_lip hK hd γ₁_pos.le (by linarith [γ₁_lt_one_fifteenth])] with N hall hs he
  intro n l D hD b a R
  obtain ⟨k,j,hjk,hk,hℓ,hℓ',h₀,h₂,hj,hlaw⟩ := hall n
  refine ⟨k,j,hjk,hk,hℓ,hℓ',h₀,h₂,hj,?_⟩
  intro u H F v hg hU hu hdiv hm heq ht hΔ hF hH α β hab
  have hb := pace.B_pos N n
  have ha := pace.δ_pos hd γ₁ N n
  have hr := (pace.ρ_pos N n).le
  have hP := pace.cellPrice_nonneg d N n
  have h₀' : 0 < wavelength D j := zero_lt_one.trans_le h₀
  have hgap : ∀ s t, |gapAt E u b a s - gapAt E u b a t| ≤ (1/4+4*C) * |s-t| := by
    have he' := he n
    have hb' : b*l = a := pace.B_mul_L d γ₁ N n
    intro s t
    rw [← hb']
    exact prior_gap_rate hb (pace.L_pos hd γ₁ N n) hC (hs n) hr (pace.ρ_le_one N n)
      (by rw [hb']; exact he') hU (v := v) rfl hu hdiv hm ht hΔ hF.force hH s t
  exact hF.grid hr (pace.B_ge_one N n) ha hD h₀' hℓ hP
    (mul_nonneg hP (wavelength_pos hD k).le) (hlaw hF) hT hbound
    (amplitudePrice_nonneg hC) (fun s => (gapAt_mem ha hg s).2.1)
    (cellAmp_uniform (gridBand_pos h₀' _) hb ha (hs n) hg (he n) hgap 2)
    hp hκ hκ' hρ₀ hab ((ht α β).transport (fun t _ => hu t) (fun t _ => hdiv t))
    (fun t _ => hm t) (fun t _ => hΔ t) (fun t _ => heq t)


end CriticalNS.Scheme
