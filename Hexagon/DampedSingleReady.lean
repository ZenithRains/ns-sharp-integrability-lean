module

public import Hexagon.DampedSingleBounds
public import Hexagon.DampedSinglePrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# 在选取真实中心之前完成时间修正

公开命题的每步共享同一选择和同一组对偶预算。修正使用无限制的历史窗口和
一个纯时间门。先选格的深度，再对任意给定的旧解选取主脉冲、补偿脉冲与修正。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open Damped Hexagon.Fourier Scale Pulse Chart MeasureTheory Set ChoiceSpace Filter
open scoped Real ENNReal NNReal

variable {E : ℝ → ℝ} {C d T p κ ρ₀ : ℝ}

def Ready (E : ℝ → ℝ) (b l a W T : ℝ) (k : ℕ) (hl : 0 < l)
    (v H : Velocity) : Prop :=
  let D := 1/l
  let q := η b γ₁
  let I := timeCells (T / spacing b a)
  let R := gridEnd b (T / spacing b a)
  let u := rescaledVelocity b l v
  let u' := rescaledSlope b l H
  let hh := div_pos (wavelength_pos (one_div_pos.mpr hl) k) (one_div_pos.mpr hl)
  let V := fun i : ↥I => singleRaw D b 2 q (gridBand D k) (energyAt E b a) (gapAt E v b a) i
  ∃ z : ↥I → OptionSpace (Fin (k+1)), SupportedOptions (energyAt E b a) z ∧
    ∃ y y' : Velocity,
      GlobalTrace y y' ∧
      (∀ t, energyTime E b a t ≤ 2*q → y t = 0) ∧
      (∀ t, (∫ x, y t x ∂dx) = 0) ∧ (∀ t, divergenceX (y t) = 0) ∧
      (∀ t x x', ‖y t x‖ + ‖spatialGradient D (y t) x'‖ ≤ 1) ∧
      (∀ t, (∫ x, ‖spatialGradient D (y t) x‖ ∂boxVolume D⁻¹) +
        physicalL1 D (physicalLaplace D (y t)) ≤ W * √b) ∧
      (∀ t, 2*|energyPair l (u t) (y t)| + physicalEnergy D (y t) ≤ 2*b^(-(7/100:ℝ))) ∧
      ∀ᵐ t ∂volume.restrict (Icc (-R) R),
        CorrectedStep D (√b)⁻¹ hh (u t) (y t) (u' t + y' t) (impulseSum V z t) 1 (η b γ₂)

theorem eventual_ready (hE : LipEnergy E) (hs : ContDiff ℝ 2 E)
    (hd : 0 < d) (hT : 0 ≤ T) (hbound : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hC : 0 ≤ C) (hp : 0 < p) (hκ₀ : 2*p ≤ κ) (hκ : κ < 1/4) (hρ : 0 < ρ₀) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let b := B N n
      let l := L d γ₁ N n
      let a := δ d γ₁ N n
      let D := 1/l
      let W := correctionSlopeCost d (amplitudePrice C) hκ * m N n^4
      ∃ k : ℕ, (k:ℝ)+1 ≤ depthCost d γ₁ γ₂ * m N n^4 ∧
        η b γ₂ ≤ wavelength D k ∧ wavelength D k < 2*η b γ₂ ∧
        ∀ {v H : Velocity} {F : ℝ → Residual},
          Input E a v H → PhysicalBounds E b a (ρ N n) v H F →
          (∀ t x, ‖v t x‖ ≤ C * peakLevel d γ₁ N n) →
          Ready E b l a W T k (L_pos hd γ₁ N n) v H := by
  obtain ⟨K,hK,hK'⟩ := glaeser_constant hE.1 hs hE.2.1
  obtain ⟨L₀,hL₀⟩ := hE.2.2
  have hU := amplitudePrice_nonneg hC
  have hκ' := (mul_pos zero_lt_two hp).trans_le hκ₀
  filter_upwards [eventual_single_cells hd,eventually_η_small γ₁_pos,
    eventually_η_small (γ₁_pos.trans γ₁_lt_γ₂),eventually_scaled_lip hL₀ hd γ₁_pos.le
      (by norm_num [γ₁]),eventual_single_prices hd hT hU hp hκ' hκ hρ K]
    with N hc hq hℓ₀ he hcost
  intro n b l a D W
  obtain ⟨k,hk,hℓ,hℓ',ho⟩ := hc n
  refine ⟨k,hk,hℓ,hℓ',?_⟩
  intro v H F h g htop
  have hb : 0 < b := B_pos N n
  have hl : 0 < l := L_pos hd γ₁ N n
  have ha : 0 < a := δ_pos hd γ₁ N n
  have hd' : 0 < D := one_div_pos.mpr hl
  have hscale : b*l = a := B_mul_L d γ₁ N n
  have hD : D = b/a := by unfold D; rw [← hscale]; field_simp
  have hη := η_pos hb γ₁
  let R := gridEnd b (T / spacing b a)
  have hR : -R ≤ R := by
    have ht := div_nonneg hT (spacing_pos hb ha).le
    have hr := τ_pos hb
    have hh : 0 ≤ R := by unfold R gridEnd; positivity
    linarith
  have hwin : Icc (-R) R ⊆ Icc (-R) R := Subset.refl _
  obtain ⟨z,hz,F',hf,V,X,Y,H₀,hX⟩ := h.grid g (B_ge_one N n) hl ha hscale hℓ
    (ρ_pos N n).le (ρ_le_one N n) hC hp hκ₀ hκ hρ hT hbound (hq n) (he n) htop ho hwin
  obtain ⟨hp₀,hq₀,hj,hkeep,hgrad,hpair,hforce,hstress⟩ := hcost n k hℓ hℓ' hk
  let θ := gateTime E b a (η b γ₁)
  let y := timeProduct θ (totalVelocity D V)
  let y' := extendZero (-R) R (timeProductSlope θ (totalVelocity D V) (totalVelocity D X))
  obtain ⟨htrace,hy₀,hym,hyd⟩ := H₀.single_trace hX hb ha hη hR hE hbound hwin
  have hg (s) : θ s ∈ Icc (0:ℝ) 1 := switch_mem _ _ _
  have hext (s) (ht : s ∉ Icc (-R) R) : θ s = 0 :=
    (gateTime_off hη ((energyTime_external hb ha hbound hwin
      (fun hh => ht (Ioo_subset_Icc_self hh))).trans_le (by positivity))).1
  have hℓ₁ : wavelength D k ≤ 1 := hℓ'.le.trans (by linarith [hℓ₀ n])
  have hW : 0 ≤ W :=
    mul_nonneg (correctionSlopeCost_nonneg d hU hκ) (pow_nonneg (m_nonneg N n) _)
  have hh := H₀.product_bounds hb hℓ₁ hp₀
    (fun t => (abs_of_nonneg (hg t).1).trans_le (hg t).2) hext
    zero_le_one hW (by positivity : 0 ≤ 2*b^(-(7/100:ℝ))) hkeep hgrad hpair
  refine ⟨z,hz,y,y',htrace,hy₀,hym,hyd,fun t => (hh t).1,fun t => (hh t).2.1,?_,?_⟩
  · intro t
    have h' := (hh t).2.2
    rw [show (1/l)⁻¹ = l by simp] at h'
    exact h'
  have hu := h.trace.rescale hb hl
  have he' (s t : ℝ) := (he n s t).trans (mul_le_mul_of_nonneg_right
    (small_sqrt (hq n)) (abs_nonneg _))
  have hder (t) : √(D^3) * |deriv θ t| ≤ gateConstant K / (b * √(η b γ₁)) := by
    rw [hD]
    exact gateTime_volume_bound (hs.differentiable (by norm_num)) hK.le hK' hb ha hη t
  have hstep := H₀.single_step hX hb hρ.le hp₀ hq₀ hj (fun t _ => hu.smooth t)
    (ae_restrict_of_ae hu.slope) (ae_restrict_of_ae (h.rescaled_eqn g hb hl))
    (fun t _ => hg t) (by
      filter_upwards [ae_restrict_of_ae (h.quiet_source g hb hl hscale)] with t ht
      rcases le_total (5*η b γ₁) (energyTime E b a t) with ha' | ha'
      · exact Or.inl (switch_one hη ha')
      exact Or.inr ⟨ht (by linarith [hq n]),hz.single_quiet hd' hb ha (gridBand_pos hd' k)
        hbound (hq n) he' g.energy_gap (by linarith) 2⟩)
    (ae_of_all _ hder) (ae_restrict_of_ae hf)
  filter_upwards [hstep,ae_restrict_mem measurableSet_Icc] with t ht hm
  change CorrectedStep _ _ _ _ _ (_ + extendZero (-R) R _ t) _ _ _
  rw [extendZero_on hm]
  exact ht.mono hforce hstress

end Hexagon.Positive.Plain
