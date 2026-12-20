module

public import Hexagon.PlainMixCoefficient
public import Hexagon.SingleMixStress
import Mathlib.Tactic.Positivity

/-! 非局域化步骤的混合应力。每个中心只用一个脉冲，允许任意合格的旧核族。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

variable {N n : ℕ} {d c C F H R : ℝ} {κ : Type} {I : Finset κ}
    {level : κ → Fin n} {A r : κ → ℝ} {K : κ → Hill.Kernel} {ξ : κ → Vec}
    {Y : κ → Torus} {u y : Slice} {ι : Type} {J : Finset ℤ}
    {z : ↥J → OptionSpace ι} {t : ℝ} {X : GridIndex J → ℝ → Vec}


theorem eventual_singleMixStress (hd : 0 < d) (hc : 0 < c)
    (C Q : ℝ) (hF : 0 ≤ F) (hH : 0 ≤ H) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ {κ ι : Type} {I : Finset κ} {level : κ → Fin n}
      {A r : κ → ℝ} {K : κ → Hill.Kernel} {ξ : κ → Vec} {Y : κ → Torus}
      {u y : Slice} {J : Finset ℤ} {z : ↥J → OptionSpace ι} {w : ι → ℝ} {M t : ℝ}
      {e G : ℝ → ℝ} {k : Hill.Kernel} {X : GridIndex J → ℝ → Vec},
      let l := L d γ₁ N n
      let b := B N n
      let v := ∑ j ∈ I, A j • profile l (r j) (K j) (ξ j) (Y j)
      OldSmallAt d c C N n I level r A K ξ →
      (∀ i, 0 < w i) → 0 < M → (∀ s, G s ≤ 10) → k.rOut ≤ 1 →
      (∀ i ∈ activeOrbits Q w b M e G z t, l*singleRadius Q w b z i ≤ 1/100) →
      GridSeparated l b z X t →
      (∀ p ∈ openOrbits b z t, ∀ j ∈ I,
        l * separation b ≤ flatDist (scaledWrap l (X p t)) (Y j)) →
      SmoothSlice u → divergenceX u = 0 →
      (∀ x, ‖u x‖ ≤ F * b^((19/20:ℝ))) →
      (∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ H * b^((7/5:ℝ))) →
      SmoothSlice y → (∀ x, ‖y x‖ ≤ 1) → (∀ x, ‖spatialGradient l⁻¹ y x‖ ≤ 1) →
      StressPrice l⁻¹ (singleMixStress l Q w b M e G z k X t u v y) (η b γ₂) 1 := by
  have hP : 0 ≤ 24*gridMass := mul_nonneg (by norm_num) gridMass_pos.le
  have hV := div_nonneg hP (mul_pos radiusMultiplier_pos (gridRadiusLower_pos Q)).le
  filter_upwards [eventual_mix hd hc C 2 Q hP hV hF hH] with N hm
  intro n κ ι I level A r K ξ Y u y J z w M t e G k X l b v
    h hw hM hG hk hr hsep hxy hu hu₀ h₀ h₁ hy hy₀ hy₁
  obtain ⟨hf,ht⟩ := hm n h
  have hs := singleMixStress_actual (L_pos hd γ₁ N n) (B_ge_one N n)
    hw hM hG hk hr hsep h.radius h.kernel h.direction h.amplitude
    (fun j hj => ⟨zero_le_one.trans (oldLog_ge _ _ _),h.log j hj⟩)
    (fun i hi => hxy i (activeOrbits_subset hi))
    hu hu₀ h₀ h₁ hy hy₀ hy₁
  exact ⟨hs.smooth,hs.mass.trans ht,hs.div.trans hf⟩

end Hexagon.Positive.Plain
