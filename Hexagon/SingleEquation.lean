module

public import Hexagon.SinglePrice
public import Hexagon.PlainGridMix
public import Hexagon.DampedCorrectedStep
public import Hexagon.NextTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! 全环面原始单步在同一个时刻的方程与恢复单位后的剩余预算。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal NNReal

variable {d c C U F H Q : ℝ}

theorem eventual_single_geometry (d Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      100*(d * (radiusMultiplier*gridRadiusUpper Q)) ≤ B N n^(2-γ₂/3) ∧
      4*(radiusMultiplier*gridRadiusUpper Q) ≤ B N n^(9/10-γ₂/3) := by
  have h : ∀ᶠ b : ℝ in atTop,
      100*(d * (radiusMultiplier*gridRadiusUpper Q)) ≤ b^(2-γ₂/3) ∧
      4*(radiusMultiplier*gridRadiusUpper Q) ≤ b^(9/10-γ₂/3) :=
    ((tendsto_rpow_atTop (by norm_num [γ₂] : 0 < 2-γ₂/3)).eventually
      (eventually_ge_atTop _)).and
      ((tendsto_rpow_atTop (by norm_num [γ₂] : 0 < 9/10-γ₂/3)).eventually
        (eventually_ge_atTop _))
  exact eventually_B h

theorem single_radius_uniform {N n : ℕ} {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {w : ι → ℝ} (hd : 0 < d) (hw : ∀ k, η (B N n) γ₂ ≤ w k)
    (hs : 100*(d * (radiusMultiplier*gridRadiusUpper Q)) ≤ B N n^(2-γ₂/3)) (i : GridIndex J)
    (hi : i ∈ selectedOrbits z) :
    L d γ₁ N n * singleRadius Q w (B N n) z i ≤ 1/100 :=
  singleRadius_small (B_ge_one N n) (L_pos hd γ₁ N n)
    (div_le_div_of_nonneg_right (δ_le_start hd γ₁_pos.le N n) (B_pos N n).le)
    (by norm_num [γ₂] : 0 ≤ γ₂) hw hs hi

theorem eventual_single_equation_price (hd : 0 < d) (hc : 0 < c) (C Q : ℝ)
    (hU : 0 ≤ U) (hF : 0 ≤ F) (hH : 0 ≤ H) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ {ι : Type} {u y W : Slice} {V : Velocity} {J : Finset ℤ}
      {z : ↥J → OptionSpace ι} {w : ι → ℝ} {M t ℓ : ℝ} {e G : ℝ → ℝ}
      {k : Hill.Kernel} {X : GridIndex J → ℝ → Vec},
      let l := L d γ₁ N n
      let a := δ d γ₁ N n
      let b := B N n
      let D := 1/l
      let μ := impulseSum (fun j : ↥J => singleRaw D b Q M w e G j) z t
      let Z := singleWaveInput l Q w b M e G z k X
      let Z' := singleWaveRate l Q w b M e G z k X V
      OldSeparatedAt d c C N n z X t u (V t) →
      (∀ i, η b γ₂ ≤ w i) → 0 < M → (∀ s, G s ≤ 10) → k.rOut ≤ 1/b^4 →
      ∀ hℓ : η b γ₂ ≤ ℓ, ℓ ≤ 2*η b γ₂ →
      GridSeparated l b z X t →
      (∀ i ∈ openOrbits b z t,
        dist (gridCenter D Q w b M e G z i t) (X i t) ≤ ℓ + separation b) →
      (∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
        (cellAmp Q w (τ b) M e G j (kind (z j).1))) →
      (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q w b z i)
        (gridAmplitude Q w b M e G z i t)) ≤ 10 →
      SmoothSlice (V t) → divergenceX (V t) = 0 →
      (∀ x, ‖V t x‖ ≤ F * b^((19/20:ℝ))) →
      (∀ x, ‖spatialGradient D (V t) x‖ ≤ H * b^((7/5:ℝ))) →
      (∀ x, ‖y x‖ ≤ 1) → (∀ x, ‖spatialGradient D y x‖ ≤ 1) →
      CorrectedStep D (√b)⁻¹
        (div_pos ((η_pos (B_pos N n) γ₂).trans_le hℓ) (one_div_pos.mpr (L_pos hd γ₁ N n)))
        u y W μ 1 (η b γ₂) →
      ∃ R, StepEquation D (√b)⁻¹ (u+y+projectVelocity Z t) (W+projectVelocity Z' t) R ∧
        DualPrice D R (singleStepForce Q U) (singleStepStress Q U * η b γ₂) ∧
        residualBudget (B N (n+1)) (a*η b γ₁) (b • R) ≤ ENNReal.ofReal (ρ N (n+1)) := by
  filter_upwards [eventual_single_geometry d Q, eventual_singleMixStress hd hc C Q hF hH,
    eventual_single_price_restore hd Q hU,eventual_single_price hd Q hU] with N hgeo hmix hres hbound
  intro n ι u y W V J z w M t ℓ e G k X l a b D μ Z Z'
    hold hw hM hG hk hℓ hℓ' hsep hmove hL hn hu hu₀ h₀ h₁ hy₀ hy₁ hstep
  obtain ⟨κ,I,level,r,A,K,ξ,Y,ho,he,hxy⟩ := hold
  have hb := B_pos N n
  have hb' := B_ge_one N n
  have hl := L_pos hd γ₁ N n
  have hw' (i) := (η_pos hb γ₂).trans_le (hw i)
  have hk' := kernel_radius_le_one hb' hk
  obtain ⟨hs,hgap⟩ := hgeo n
  have hr := single_radius_uniform (z := z) hd hw hs
  have hs' := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (δ_le_start hd γ₁_pos.le N n) (mul_pos radiusMultiplier_pos (gridRadiusUpper_pos Q)).le)
      (by norm_num : (0:ℝ) ≤ 100)).trans hs
  have hp (i) (hi : i ∈ selectedOrbits z) :
      l * singleRadius Q w b z i * k.rOut < 1/2 :=
    (mul_le_of_le_one_right (mul_pos hl (singleRadius_pos hb hw' Q hi)).le hk').trans_lt
      ((hr i hi).trans_lt (by norm_num))
  have hproj : projectVelocity Z t = singleWave l Q w b M e G z k X t :=
    singleWaveInput_project hb hl hw' hp
  rw [he,hproj]
  rw [he] at hstep
  dsimp only [D,μ] at hstep hmove h₁ hy₁ ⊢
  simp only [one_div] at hstep hmove h₁ hy₁ ⊢
  obtain ⟨_,hy,hW,H₀,hEq,hprice⟩ := hstep
  have hm := hmix n (e := e) ho hw' hM hG hk'
    (fun i hi => hr i (selected_of_active hi))
    hsep hxy hu hu₀ h₀ h₁ hy hy₀ hy₁
  obtain ⟨R,hR,hp⟩ := singleWave_step (a := a) hb' hl (le_refl l) hw hk hs' hgap hℓ
    (div_pos ((η_pos hb γ₂).trans_le hℓ) (inv_pos.mpr hl)) hM hG hU hL hmove hn
    hu (ho.smooth hd Y) hy hW hEq hprice hm
  obtain ⟨hf,hs⟩ := hbound n ℓ hℓ'
  refine ⟨R,hR,hp.mono hf hs,?_⟩
  have hh := hres n ℓ R hℓ' hp
  rw [δ_succ] at hh
  exact hh

theorem eventual_single_equation (hd : 0 < d) (hc : 0 < c) (C Q : ℝ)
    (hU : 0 ≤ U) (hF : 0 ≤ F) (hH : 0 ≤ H) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ {ι : Type} {u y W : Slice} {V : Velocity} {J : Finset ℤ}
      {z : ↥J → OptionSpace ι} {w : ι → ℝ} {M t ℓ : ℝ} {e G : ℝ → ℝ}
      {k : Hill.Kernel} {X : GridIndex J → ℝ → Vec},
      let l := L d γ₁ N n
      let a := δ d γ₁ N n
      let b := B N n
      let D := 1/l
      let μ := impulseSum (fun j : ↥J => singleRaw D b Q M w e G j) z t
      let Z := singleWaveInput l Q w b M e G z k X
      let Z' := singleWaveRate l Q w b M e G z k X V
      OldSeparatedAt d c C N n z X t u (V t) →
      (∀ i, η b γ₂ ≤ w i) → 0 < M → (∀ s, G s ≤ 10) → k.rOut ≤ 1/b^4 →
      ∀ hℓ : η b γ₂ ≤ ℓ, ℓ ≤ 2*η b γ₂ →
      GridSeparated l b z X t →
      (∀ i ∈ openOrbits b z t,
        dist (gridCenter D Q w b M e G z i t) (X i t) ≤ ℓ + separation b) →
      (∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
        (cellAmp Q w (τ b) M e G j (kind (z j).1))) →
      (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q w b z i)
        (gridAmplitude Q w b M e G z i t)) ≤ 10 →
      SmoothSlice (V t) → divergenceX (V t) = 0 →
      (∀ x, ‖V t x‖ ≤ F * b^((19/20:ℝ))) →
      (∀ x, ‖spatialGradient D (V t) x‖ ≤ H * b^((7/5:ℝ))) →
      (∀ x, ‖y x‖ ≤ 1) → (∀ x, ‖spatialGradient D y x‖ ≤ 1) →
      CorrectedStep D (√b)⁻¹
        (div_pos ((η_pos (B_pos N n) γ₂).trans_le hℓ) (one_div_pos.mpr (L_pos hd γ₁ N n)))
        u y W μ 1 (η b γ₂) →
      ∃ R, StepEquation D (√b)⁻¹ (u+y+projectVelocity Z t) (W+projectVelocity Z' t) R ∧
        residualBudget (B N (n+1)) (a*η b γ₁) (b • R) ≤ ENNReal.ofReal (ρ N (n+1)) := by
  filter_upwards [eventual_single_equation_price hd hc C Q hU hF hH] with N h
  intro n ι u y W V J z w M t ℓ e G k X l a b D μ Z Z'
    hold hw hM hG hk hℓ hℓ' hsep hmove hL hn hu hu₀ h₀ h₁ hy₀ hy₁ hstep
  obtain ⟨R,hR,_,hr⟩ := h n (V := V) (e := e) hold hw hM hG hk hℓ hℓ'
    hsep hmove hL hn hu hu₀ h₀ h₁ hy₀ hy₁ hstep
  exact ⟨R,hR,hr⟩

end Hexagon.Positive.Plain
