module

public import Hexagon.UniformCellLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 引理 5.2 对实际活动格的结论。两种步长共用张量构造，保留所有层宽和频带深度的损失。 -/
@[expose] public section
noncomputable section
namespace Hexagon

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped
open Scale Pulse Radial ChoiceSpace
open scoped Real Topology ENNReal NNReal

namespace Pace
variable (pace : Pace) {N n k : ℕ} {R d : ℝ}

def layerPrice (d : ℝ) (N n : ℕ) :=
  if pace.slow N then
    patchScale (Slow.depthScale d γ₁ γ₂ 28) * Slow.patchGain (m N n)
  else patchScale (depthCost d γ₁ γ₂) * m N n ^ 20 * Scale.ρ N n

theorem layerPatchCost_le_price (hN : 1 ≤ N) (hd : 0 < d) (hR : 1 ≤ R)
    (hl : η (pace.B N n) γ₂ ≤ wavelength (1/pace.L d γ₁ N n) k) :
    layerPatchCost n k R 2 4 * pace.ρ N n ≤ pace.layerPrice d N n := by
  have hq := (γ₁_pos.trans γ₁_lt_γ₂).le
  by_cases hs : pace.slow N
  · rw [pace.L_slow hs,Pace.B,ite_eq_left hs] at hl
    have hk := Slow.depth_le hN hd γ₁_pos.le hq (by norm_num : (0:ℝ) ≤ 28) hl
    rw [layerPrice,ite_eq_left hs,Pace.ρ,ite_eq_left hs,Slow.patchGain,← mul_assoc,← Slow.ρ_eq_inv]
    exact mul_le_mul_of_nonneg_right (Slow.layerPatchCost_scale hN hR hk) (Slow.ρ_pos hN n).le
  · have hk := pace.depth_le hd γ₁_pos.le hq (Tail.m_ge_one hN n) hl
    rw [layerPrice,ite_eq_right hs,Pace.ρ,ite_eq_right hs]
    exact mul_le_mul_of_nonneg_right (layerPatchCost_scale hN hR hk) (Scale.ρ_pos _ _).le

theorem eventually_layerPrice_small (d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n, pace.layerPrice d N n < ε := by
  have h : Tendsto (fun x => patchScale (Slow.depthScale d γ₁ γ₂ 28) * Slow.patchGain x)
      atTop (𝓝 0) := by
    simpa using Slow.patchGain_tendsto.const_mul (patchScale (Slow.depthScale d γ₁ γ₂ 28))
  filter_upwards [Scale.eventually_m (h.eventually (gt_mem_nhds hε)),
    polynomial_ρ_small (patchScale (depthCost d γ₁ γ₂)) 20 hε] with N hs hc
  intro n
  unfold layerPrice
  split
  · exact hs n
  · exact hc n

end Pace

namespace Positive

variable (pace : Pace) {E : ℝ → ℝ} {d c : ℝ}

theorem eventual_actual_layerStress (hE : LipEnergy E) (hd : 0 < d) (hc : 0 < c)
    (hsmall : c * √(1+supEnergy E) < 1/40) :
    ∀ᶠ N in atTop, ∀ n k : ℕ,
      let D := 1 / pace.L d γ₁ N n
      let b := pace.B N n
      let a := pace.δ d γ₁ N n
      let hD := one_div_pos.mpr (pace.L_pos hd γ₁ N n)
      η b γ₂ ≤ wavelength D k →
      ∀ {F : ℝ → Residual} (hF : LocalSource n E c b a D (pace.ρ N n) F)
        (i : ℤ), activeCell (energyAt E b a) i →
      let G := cellMean (hF.integrable (pace.ρ_pos N n).le i)
      let R := shellRadius E c b a (midpoint b i)
      ∃ (hR : 1 ≤ R) (hr : R ≤ D/40) (H : TensorField) (hH : SmoothTensor H),
        let C := layerLocalize n (zero_lt_one.trans_le hR) hr (by norm_num : (0:ℝ) ≤ 2)
          (by norm_num : (2:ℝ) < 4) (by norm_num)
        b^(19/20:ℝ) ≤ R ∧ EquivariantTensor H ∧ (∀ x j l, H j l x = H l j x) ∧
        tsupport (tensorValue H) ⊆ {x | D * flatDist x 0 ≤ (beta n + 4*zeta n)*R} ∧
        C G = G ∧
        stressResidual D hH = -C (lowResidual (div_pos (wavelength_pos hD k) hD) G) ∧
        tensorW11 D H ≤ layerPatchCost n k R 2 4 * pace.ρ N n ∧
        layerPatchCost n k R 2 4 * pace.ρ N n ≤ pace.layerPrice d N n := by
  obtain ⟨K,hK⟩ := hE.2.2
  filter_upwards [eventually_ge_atTop 1,
    eventually_window_rate (pace := pace) K hd γ₁_pos.le (by norm_num [γ₁]),
    pace.eventually_η_small γ₁_pos,eventually_radius_min (pace := pace) hE.1 hc hd]
    with N hN hw hη hr
  intro n k D b a hD hl F hF i hi G R
  have hb : 0 < b := pace.B_pos N n
  have ha : 0 < a := pace.δ_pos hd γ₁ N n
  have hρ := (pace.ρ_pos N n).le
  have hI := hF.integrable hρ i
  have hη' : 6*η b γ₁ ≤ 2 := by unfold b; linarith [hη n]
  obtain ⟨hp,hs⟩ := mean_support hE.1 hK hc hb ha hD hη' (hw n) hI hF.localAt hi
  have hR' : b^(19/20:ℝ) ≤ R := hr n _ hp.le
  have hR : 1 ≤ R := (Real.one_le_rpow (pace.B_ge_one N n) (by norm_num)).trans hR'
  have hu : R ≤ D/40 := by
    rw [show D = b/a by unfold D Pace.L b a; rw [one_div,inv_div]]
    exact (shellRadius_upper hE hc hsmall hb ha _).le
  have h₂ : (0:ℝ) ≤ 2 := by norm_num
  have h₄ : (2:ℝ) < 4 := by norm_num
  have h₂₀ : (4:ℝ) ≤ 20 := by norm_num
  obtain ⟨H,hH,he,hsym,hout,hJ,hm⟩ := exists_layerStress n k hR hu h₂ h₄ h₂₀
    (cellMean_equivariant hI (ae_restrict_of_ae hF.equiv)) hρ
    (cellMean_dual (τ_pos hb) hI hρ (ae_restrict_of_ae hF.force))
    (cellMean_dual (τ_pos hb) hI hρ (ae_restrict_of_ae hF.stress))
  refine ⟨hR,hu,H,hH,hR',he,hsym,?_,layerLocalize_eq_of_agree n (zero_lt_one.trans_le hR) hu
    h₂ h₄ h₂₀ hs,hJ,hm,pace.layerPatchCost_le_price hN hd hR hl⟩
  refine closure_minimal ?_ (isClosed_le (continuous_const.mul (continuous_flatDist 0))
    continuous_const)
  intro x hx
  have hx' : flatDist x 0 ≤ layer n R 4 / D := le_of_not_gt fun h => hx (hout x h)
  exact (mul_comm D _).le.trans ((le_div_iff₀ hD).mp hx')

end Positive

end Hexagon
