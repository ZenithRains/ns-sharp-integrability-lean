module

public import Hexagon.SingleWaveEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 全环面单份脉冲的速度、梯度、Laplacian 质量及黏性项。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Chart Rotations Hexagon.Fourier Damped Pulse Scale Directions ChoiceSpace Hill
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {i : GridIndex J} {l γ a : ℝ} {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

variable {C : ℝ}

def singleGradientCost (Q : ℝ) :=
  profileSlopeCost * (24*gridMass / (radiusMultiplier*gridRadiusLower Q))

def singleLaplaceCost (Q : ℝ) :=
  3 * hessianConstant * (24*gridMass / (radiusMultiplier*gridRadiusLower Q)^2)

theorem singleGradientCost_pos (Q : ℝ) : 0 < singleGradientCost Q :=
  mul_pos profileSlopeCost_pos (div_pos (mul_pos (by norm_num) gridMass_pos)
    (mul_pos radiusMultiplier_pos (gridRadiusLower_pos Q)))

theorem singleLaplaceCost_pos (Q : ℝ) : 0 < singleLaplaceCost Q :=
  mul_pos (mul_pos (by norm_num) hessianConstant_pos)
    (div_pos (mul_pos (by norm_num) gridMass_pos)
      (pow_pos (mul_pos radiusMultiplier_pos (gridRadiusLower_pos Q)) 2))

theorem singleWave_active_sum (hb : 0 < b) :
    singleWave l Q d b m e G z K X t =
      ∑ i : ↥(activeOrbits Q d b m e G z t), singleItem l Q d b m e G z K X t i.val := by
  rw [singleWave_active hb]
  exact ((activeOrbits Q d b m e G z t).sum_attach
    (singleItem l Q d b m e G z K X t)).symm

theorem single_sum_le {f : ↥(activeOrbits Q d b m e G z t) → ℝ}
    (hb : 0 < b) (hc : 0 ≤ C) (hf : ∀ i, f i ≤ C) :
    ∑ i, f i ≤ 2 * C := by
  refine (Finset.sum_le_sum fun i _ => hf i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast activeOrbits_card hb) hc

theorem single_integral {W : Type*} [NormedAddCommGroup W]
    {f : ↥(activeOrbits Q d b m e G z t) → Torus → W}
    (hb : 0 < b) (hc : 0 ≤ C) (hf : ∀ i, Continuous (f i))
    (h : ∀ i, (∫ x, ‖f i x‖ ∂boxVolume l) ≤ C) :
    (∫ x, ‖(∑ i, f i) x‖ ∂boxVolume l) ≤ 2*C := by
  simp only [Finset.sum_apply]
  exact (integral_norm_sum_le hf _).trans (single_sum_le hb hc h)

theorem single_pointwise {W : Type*} [NormedAddCommGroup W]
    {f : ↥(activeOrbits Q d b m e G z t) → Torus → W}
    (hb : 0 < b) (hc : 0 ≤ C) {x : Torus} (h : ∀ i, ‖f i x‖ ≤ C) :
    ‖(∑ i, f i) x‖ ≤ 2*C := by
  rw [Finset.sum_apply]
  exact (norm_sum_le _ _).trans (single_sum_le hb hc h)

theorem singleWave_derivatives (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hK : K.rOut ≤ 1)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l*singleRadius Q d b z i ≤ 1/100)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) :
    let w := singleWave l Q d b m e G z K X t
    (∫ x, ‖spatialGradient l⁻¹ w x‖ ∂boxVolume l) ≤ 2 * (singleGradientCost Q * b^(-(1/2:ℝ))) ∧
    (∫ x, ‖physicalLaplace l⁻¹ w x‖ ∂boxVolume l) ≤ 2 * (singleLaplaceCost Q * √b) := by
  have hu (p : ↥(activeOrbits Q d b m e G z t)) :=
    singleItem_active_smooth (X := X) hb hl hd hK p.property (hr _ p.property)
  have hc := mul_pos radiusMultiplier_pos (gridRadiusLower_pos Q)
  dsimp only
  rw [singleWave_active_sum hb,spatialGradient_sum hu,physicalLaplace_sum hu]
  constructor
  · refine single_integral hb (mul_nonneg (singleGradientCost_pos _).le (by positivity))
      (fun i => continuous_spatialGradient _ (hu i)) ?_
    intro p
    have hi := selected_of_active p.property
    exact wave_gradient_scale hl (singleRadius_pos hb hd Q hi) (hr _ p.property)
      hK (gridDir_norm _ _) hb hc (singleRadius_lower hb hd hi)
      (singleAmplitude_mass hb hd hm hG hi) _
  · refine single_integral hb (mul_nonneg (singleLaplaceCost_pos _).le (by positivity))
      (fun i => (smooth_physicalLaplace (hu i) _).continuous) ?_
    intro p
    have hi := selected_of_active p.property
    have hp := singleRadius_pos hb hd Q hi
    have hk : l*singleRadius Q d b z p.val*(1+K.rOut) ≤ 1/4 := by
      nlinarith [hr _ p.property,mul_pos hl hp]
    exact wave_laplacian_scale hl hp hk (gridDir_norm _ _) hb hc
      (singleRadius_lower hb hd hi) (singleAmplitude_mass hb hd hm hG hi) _

theorem singleWave_viscosity (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hK : K.rOut ≤ 1)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l*singleRadius Q d b z i ≤ 1/100)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hw : SmoothSlice (singleWave l Q d b m e G z K X t)) :
    DualPrice l⁻¹ ((√b)⁻¹ • sliceResidual l⁻¹ (smooth_physicalLaplace hw l⁻¹))
      (2 * singleLaplaceCost Q) (2 * singleGradientCost Q * b⁻¹) := by
  have h := singleWave_derivatives (X := X) hb hl hd hK hr hm hG
  have hs := Real.sqrt_pos.mpr hb
  refine viscosity_price (inv_pos.mpr hl) hw (inv_pos.mpr hs).le ?_ ?_
  · rw [inv_inv]
    refine (mul_le_mul_of_nonneg_left h.2 (inv_pos.mpr hs).le).trans_eq ?_
    field_simp
  · rw [inv_inv]
    refine (mul_le_mul_of_nonneg_left h.1 (inv_pos.mpr hs).le).trans_eq ?_
    rw [Real.rpow_neg hb.le,← Real.sqrt_eq_rpow,← Real.sq_sqrt hb.le]
    rw [Real.sqrt_sq hs.le]
    ring

theorem singleWave_mass (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hK : K.rOut ≤ 1)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l*singleRadius Q d b z i ≤ 1/100)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) :
    (∫ x, ‖singleWave l Q d b m e G z K X t x‖ ∂boxVolume l) ≤
      2 * (waveMassCost (24*gridMass) (gridProfileLog l b Q) * τ b) := by
  have hv := velocityCost_pos
  have hw := gridMass_pos
  have ht := τ_pos hb
  have hL := zero_lt_one.trans_le (gridProfileLog_ge l b Q)
  rw [singleWave_active_sum hb]
  refine single_integral hb (by unfold waveMassCost; positivity) (fun p =>
    (singleItem_active_smooth hb hl hd hK p.property (hr _ p.property)).continuous) ?_
  intro p
  have hi := selected_of_active p.property
  have hs := hr _ p.property
  have h := wave_mass_bound hl (singleRadius_pos hb hd Q hi) hs hK (gridDir_norm z p.val)
    (singleAmplitude_mass (t := t) (e := e) hb hd hm hG hi) hL.le
    (singleLog_bound hb hl hd hi hs) (scaledWrap l (X p.val t))
  exact (le_add_of_nonneg_right (integral_nonneg fun x =>
    mul_nonneg (div_nonneg (flatDist_nonneg _ _) hl.le) (norm_nonneg _))).trans h

theorem singleAmplitude_over_radius (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hi : i ∈ selectedOrbits z) :
    |gridAmplitude Q d b m e G z i t| / singleRadius Q d b z i ≤
      gridHeight Q / (radiusMultiplier*gridRadiusLower Q) * b^(5/2:ℝ) := by
  rw [singleRadius,mul_comm radiusMultiplier,mul_comm radiusMultiplier,← div_div,
    ← div_div]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (gridAmplitude_over_radius hb hd hm hG hi)
    radiusMultiplier_pos.le

theorem singleWave_top (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hK : K.rOut ≤ 1)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l*singleRadius Q d b z i ≤ 1/100)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (x : Torus) :
    let w := singleWave l Q d b m e G z K X t
    ‖w x‖ ≤ 2 * (valueTailCost greenCost * (gridHeight Q * b^(3/2:ℝ))) ∧
      ‖spatialGradient l⁻¹ w x‖ ≤ 2 * (gradientTailCost greenCost *
        (gridHeight Q / (radiusMultiplier*gridRadiusLower Q) * b^(5/2:ℝ))) := by
  have hu (p : ↥(activeOrbits Q d b m e G z t)) :=
    singleItem_active_smooth (X := X) hb hl hd hK p.property (hr _ p.property)
  have h := gridHeight_pos Q
  have hc := mul_pos radiusMultiplier_pos (gridRadiusLower_pos Q)
  have h₀ := value_cost_pos
  have h₁ := gradient_cost_pos
  have H (p : ↥(activeOrbits Q d b m e G z t)) :=
    wave_top hl (singleRadius_pos hb hd Q (selected_of_active p.property))
      (hr _ p.property) hK (gridDir_norm z p.val) (scaledWrap l (X p.val t))
      (gridAmplitude Q d b m e G z p.val t) x
  dsimp only
  rw [singleWave_active_sum hb,spatialGradient_sum hu]
  constructor
  · exact single_pointwise hb (by positivity) fun p =>
      (H p).1.trans (mul_le_mul_of_nonneg_left (gridAmplitude_height_rpow hb hd hm hG) h₀.le)
  · exact single_pointwise hb (by positivity) fun p =>
      (H p).2.trans (mul_le_mul_of_nonneg_left
        (singleAmplitude_over_radius hb hd hm hG (selected_of_active p.property)) h₁.le)

end Hexagon.Positive.Plain
