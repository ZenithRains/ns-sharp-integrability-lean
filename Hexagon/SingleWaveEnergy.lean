module

public import Hexagon.SingleMixStress
public import Hexagon.GridEnergyBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! 单份脉冲的名义能量、实际动能误差与局部旧场配对。交叉项只累计非零振幅。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Chart Rotations Hexagon.Fourier Damped Pulse Scale Directions ChoiceSpace Hill
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {i : GridIndex J} {l γ a : ℝ} {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

variable {u : Slice} {F H R C : ℝ}

theorem singleWave_active (hb : 0 < b) :
    singleWave l Q d b m e G z K X t =
      ∑ i ∈ activeOrbits Q d b m e G z t, singleItem l Q d b m e G z K X t i := by
  rw [singleWave_open hb]
  exact (sum_activeOrbits (Q := Q) (d := d) (m := m) (e := e) (G := G)
    (f := singleItem l Q d b m e G z K X t)
    (fun i hi ha => by simp [singleItem,ha])).symm

theorem singleNominal_active :
    (∑ i ∈ activeOrbits Q d b m e G z t, CV * singleRadius Q d b z i ^ 3 *
      gridAmplitude Q d b m e G z i t ^ 2) =
    ∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i t) := by
  simp_rw [single_nominal]
  exact sum_activeOrbits fun i _ ha => by simp [ha,nominal]

theorem singleWave_energy (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hK : K.rOut ≤ 1/b^4) (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hs : 100*(D*(radiusMultiplier*gridRadiusUpper Q)) ≤ b^(2-γ/3))
    (hgap : 4*(radiusMultiplier*gridRadiusUpper Q) ≤ b^(9/10-γ/3))
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hsep : GridSeparated l b z X t)
    (hu : SmoothSlice u) (hum : (∫ x, u x ∂dx) = 0) (hud : divergenceX u = 0)
    (hF : ∀ i ∈ activeOrbits Q d b m e G z t, ∀ x,
      flatDist x (scaledWrap l (X i t)) < l*singleRadius Q d b z i*(1+K.rOut) → ‖u x‖ ≤ F) :
    let w := singleWave l Q d b m e G z K X t
    |energyPair l u w| +
      |(∫ x, ‖w x‖^2 ∂boxVolume l) - ∑ i ∈ openOrbits b z t, nominal orbitCount CV
        (gridRadius Q d b z i) (gridAmplitude Q d b m e G z i t)| ≤
      familyEnergyCost (activeOrbits Q d b m e G z t).card b (24*gridMass) F
        (selfEnergyCost b γ (radiusMultiplier*gridRadiusUpper Q) D (24*gridEnergy Q)) := by
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  dsimp only
  rw [singleWave_active hb',← singleNominal_active]
  exact family_energy_cross (A := fun i => gridAmplitude Q d b m e G z i t)
    (r := singleRadius Q d b z) (ξ := gridDir z) (X := fun i => scaledWrap l (X i t)) hl hb hl' hK
    (fun _ hi => singleRadius_pos hb' hd' Q (selected_of_active hi))
    (fun _ hi => singleRadius_upper hb hg hd (selected_of_active hi))
    (fun _ hi => singleRadius_small hb hl hl' hg hd hs (selected_of_active hi))
    (fun _ hi => singleRadius_core hb (kernel_radius_le_one hb hK) hg hd hgap (selected_of_active hi))
    (fun i _ => gridDir_norm z i)
    (fun _ hi => singleAmplitude_mass hb' hd' hm hG (selected_of_active hi))
    (fun _ hi => singleAmplitude_energy hb' hd' hm hG (selected_of_active hi))
    (fun i hi j hj => hsep i (activeOrbits_subset hi) j (activeOrbits_subset hj)) hu hum hud hF

def singleEnergyConstant (Q D F H R : ℝ) :=
  familyConstant 2 (24*gridMass) F H R (radiusMultiplier*gridRadiusUpper Q) D (24*gridEnergy Q)

theorem singleEnergyConstant_bound (hD : 0 ≤ D) (hF : 0 ≤ F) (hH : 0 ≤ H) (hR : 0 ≤ R)
    {n : ℕ} (hn : n ≤ 2) (Q : ℝ) :
    familyConstant n (24*gridMass) F H R (radiusMultiplier*gridRadiusUpper Q) D (24*gridEnergy Q) ≤
      singleEnergyConstant Q D F H R := by
  have hc := crossValueCost_pos
  have hp : 0 ≤ periodicEnergyCost greenCost := by
    have h := greenCost_nonneg 0
    unfold periodicEnergyCost
    positivity
  have hs := smoothingEnergyCost_nonneg
  have hm := gridMass_pos
  have hr := gridRadiusUpper_pos Q
  have hr' := radiusMultiplier_pos
  have he := gridEnergy_pos Q
  unfold singleEnergyConstant familyConstant
  gcongr

theorem singleEnergyConstant_nonneg (Q : ℝ) (hD : 0 ≤ D)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hR : 0 ≤ R) : 0 ≤ singleEnergyConstant Q D F H R := by
  simpa [familyConstant] using singleEnergyConstant_bound hD hF hH hR (Nat.zero_le 2) Q

theorem singleWave_energy_rate (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hK : K.rOut ≤ 1/b^4) (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hs : 100*(D*(radiusMultiplier*gridRadiusUpper Q)) ≤ b^(2-γ/3))
    (hgap : 4*(radiusMultiplier*gridRadiusUpper Q) ≤ b^(9/10-γ/3))
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hsep : GridSeparated l b z X t)
    (hu : SmoothSlice u) (hum : (∫ x, u x ∂dx) = 0) (hud : divergenceX u = 0)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hf : ∀ i ∈ openOrbits b z t, ∀ x, flatDist x (scaledWrap l (X i t)) ≤
      l*separation b/2 → ‖u x‖ ≤ F * b^((19/20:ℝ)) + H * b^(-(1/10:ℝ)) + R)
    (hγ : 11/20 ≤ 6-γ) :
    let w := singleWave l Q d b m e G z K X t
    |energyPair l u w| +
      |(∫ x, ‖w x‖^2 ∂boxVolume l) - ∑ i ∈ openOrbits b z t, nominal orbitCount CV
        (gridRadius Q d b z i) (gridAmplitude Q d b m e G z i t)| ≤
      singleEnergyConstant Q D F H R * b^(-(11/20:ℝ)) := by
  have hb' := zero_lt_one.trans_le hb
  have hD : 0 < D := (mul_pos hl hb').trans_le ((le_div_iff₀ hb').mp hl')
  have hP := mul_nonneg (by norm_num : (0:ℝ) ≤ 24) gridMass_pos.le
  have hM := mul_nonneg (by norm_num : (0:ℝ) ≤ 24) (gridEnergy_pos Q).le
  have hC := mul_pos radiusMultiplier_pos (gridRadiusUpper_pos Q)
  have hh := familyEnergyCost_le (F := F) hb hP hH hR hM (mul_pos hD hC).le hγ
    (activeOrbits Q d b m e G z t).card
  refine (singleWave_energy hb hl hl' hK hg hd hs hgap hm hG hsep hu hum hud ?_).trans
    (hh.trans (mul_le_mul_of_nonneg_right
      (singleEnergyConstant_bound hD.le hF hH hR (activeOrbits_card hb') Q)
      (Real.rpow_pos_of_pos hb' _).le))
  intro i hi x hx
  apply hf i (activeOrbits_subset hi) x
  have hg' := singleRadius_core hb (kernel_radius_le_one hb hK) hg hd hgap (selected_of_active hi)
  linarith [mul_le_mul_of_nonneg_left hg' hl.le]

open Filter

theorem eventual_single_gap_budget {θ : ℝ} (Q : ℝ) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hC : 0 ≤ C) (hθ : γ₁ < θ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      C * B N n^(-θ) + 2*(singleEnergyConstant Q D F H R * B N n^(-(11/20:ℝ))) ≤
        η (B N n) γ₁ / 10 := by
  have hc := singleEnergyConstant_nonneg Q hD hF hH hR
  simpa [Pace.B,Pace.cubic,Pace.slow] using eventual_grid_energy_budget Pace.cubic hC hc hθ (by norm_num [γ₁] : γ₁ < 11/20) 0 0

end Hexagon.Positive.Plain
