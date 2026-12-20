module

public import Hexagon.SingleWaveInput
public import Hexagon.PlainGrid
public import Hexagon.GridMixStress
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 无旋转时只需计算至多两枚同时非零的脉冲。各自携带原整条轨道的质量。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Chart Rotations Hexagon.Fourier Damped Pulse Scale Directions ChoiceSpace Hill
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {i : GridIndex J} {l γ a : ℝ} {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

variable {κ : Type*} {I : Finset κ} {u v y : Slice}
    {K' : κ → Hill.Kernel} {ξ : κ → Vec} {Y : κ → Torus} {r A S L' : κ → ℝ}
    {F H : ℝ}

theorem radiusMultiplier_one : 1 ≤ radiusMultiplier :=
  Real.one_le_rpow (by norm_num) (by norm_num)

theorem singleLog_bound (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hi : i ∈ selectedOrbits z) (hr : l*singleRadius Q d b z i ≤ 1/100) :
    profileLog (l*singleRadius Q d b z i) ≤ gridProfileLog l b Q := by
  have h := mul_pos hl (singleRadius_pos hb hd Q hi)
  refine (profileLog_le h (by linarith)).trans
    (add_le_add le_rfl ((Real.log_le_log (one_div_pos.mpr h) ?_).trans (le_max_right _ _)))
  rw [div_le_div_iff₀ h (mul_pos hl (gridRadiusLower_pos Q)),one_mul,mul_left_comm b]
  exact mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_left (gridRadiusLower_pos Q).le radiusMultiplier_one).trans
      (singleRadius_lower hb hd hi)) hl.le

theorem selected_of_active (hi : i ∈ activeOrbits Q d b m e G z t) : i ∈ selectedOrbits z :=
  (mem_openOrbits.mp (activeOrbits_subset hi)).1

theorem singleItem_active_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hK : K.rOut ≤ 1) (hi : i ∈ activeOrbits Q d b m e G z t)
    (hr : l*singleRadius Q d b z i ≤ 1/100) :
    SmoothSlice (singleItem l Q d b m e G z K X t i) := by
  have hp := singleRadius_pos hb hd Q (selected_of_active hi)
  have hh := (mul_le_of_le_one_right (mul_pos hl hp).le hK).trans_lt
    (hr.trans_lt (by norm_num : (1:ℝ)/100 < 1/2))
  exact (smooth_profile hl hp hh _ _).smul _

theorem singleMixStress_active :
    singleMixStress l Q d b m e G z K X t u v y =
    mixStress (activeOrbits Q d b m e G z t) u v y (fun i => scaledWrap l (X i t))
      (singleItem l Q d b m e G z K X t) := by
  let W := singleItem l Q d b m e G z K X t
  have hz (i : GridIndex J) (_ : i ∈ openOrbits b z t)
      (ha : gridAmplitude Q d b m e G z i t = 0) : W i = 0 := by
    simp [W,singleItem,ha]
  have hc := sum_activeOrbits hz
  have hm := sum_activeOrbits (Q := Q) (d := d) (m := m) (e := e) (G := G) (z := z) (t := t)
    (f := fun i => outerTensor (W i) (W i)) (fun i hi ha => by
      rw [hz i hi ha]
      ext p q x
      simp [outerTensor])
  have hd := sum_activeOrbits (Q := Q) (d := d) (m := m) (e := e) (G := G) (z := z) (t := t)
    (f := fun i => backgroundStress u v y (scaledWrap l (X i t)) (W i)) (fun i hi ha => by
      rw [hz i hi ha]
      ext p q x
      simp [backgroundStress,advectiveStress,driftStress,outerTensor])
  unfold singleMixStress mixStress crossStress
  unfold W at hd hc hm
  rw [hd,hc,hm]

theorem single_second_moment (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hi : i ∈ selectedOrbits z) :
    |gridAmplitude Q d b m e G z i t| * singleRadius Q d b z i ^ 2 ≤
      (24*gridMass) / (radiusMultiplier*gridRadiusLower Q) * b^(-(1/2:ℝ)) :=
  new_second_moment hb (mul_pos radiusMultiplier_pos (gridRadiusLower_pos Q))
    (singleRadius_lower hb hd hi) (singleAmplitude_mass hb hd hm hG hi)

theorem singleMixStress_actual (hl : 0 < l) (hb : 1 ≤ b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hK : K.rOut ≤ 1)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l*singleRadius Q d b z i ≤ 1/100)
    (hsep : GridSeparated l b z X t)
    (ht : ∀ j ∈ I, 0 < r j ∧ l*r j ≤ 1/100 ∧ r j ≤ b^(-(9/20:ℝ)))
    (hK' : ∀ j ∈ I, (K' j).rOut ≤ 1) (hξ : ∀ j ∈ I, ‖ξ j‖ = 1)
    (hA : ∀ j ∈ I, |A j| * r j ≤ S j * √b)
    (hL' : ∀ j ∈ I, 0 ≤ L' j ∧ profileLog (l*r j) ≤ L' j)
    (hxy : ∀ i ∈ activeOrbits Q d b m e G z t, ∀ j ∈ I,
      l * separation b ≤ flatDist (scaledWrap l (X i t)) (Y j))
    (hu : SmoothSlice u) (hu₀ : divergenceX u = 0)
    (hF : ∀ x, ‖u x‖ ≤ F * b^((19/20:ℝ))) (hH : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ H * b^((7/5:ℝ)))
    (hy : SmoothSlice y) (hy₀ : ∀ x, ‖y x‖ ≤ 1) (hy₁ : ∀ x, ‖spatialGradient l⁻¹ y x‖ ≤ 1) :
    let v := ∑ j ∈ I, A j • profile l (r j) (K' j) (ξ j) (Y j)
    let P := 24*gridMass
    let C := P / (radiusMultiplier*gridRadiusLower Q)
    let L := gridProfileLog l b Q
    let T := ∑ j ∈ I, oldPairCoefficient (S j) (L' j) P C L
    StressPrice l⁻¹ (singleMixStress l Q d b m e G z K X t u v y)
      (mixCoefficient 2 P C L T (3*F) * b^(-(1/2:ℝ)))
      (mixCoefficient 2 P C L T H * b^(-(1/10:ℝ))) := by
  intro v P C L T
  have hb' := zero_lt_one.trans_le hb
  have hS (j) (hj : j ∈ I) : 0 ≤ S j := nonneg_of_mul_nonneg_left
    ((mul_nonneg (abs_nonneg _) (ht _ hj).1.le).trans (hA _ hj)) (Real.sqrt_pos.mpr hb')
  have hF' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hF 0)) (Real.rpow_pos_of_pos hb' _)
  have hH' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hH 0)) (Real.rpow_pos_of_pos hb' _)
  have hP : 0 ≤ P := mul_nonneg (by norm_num) gridMass_pos.le
  have hC : 0 ≤ C := div_nonneg hP (mul_pos radiusMultiplier_pos (gridRadiusLower_pos Q)).le
  have hL : 0 ≤ L := zero_le_one.trans (gridProfileLog_ge _ _ _)
  have hT : 0 ≤ T := Finset.sum_nonneg fun j hj =>
    oldPairCoefficient_nonneg hP hC hL (hS _ hj) (hL' _ hj).1
  rw [singleMixStress_active]
  refine mixStress_price hb hP hC hL hT
    (old_budget_sum hb hS (fun j hj => (hL' _ hj).1) hP hL C) hF' hH'
    (activeOrbits_card (Q := Q) (d := d) (m := m) (e := e) (G := G) (z := z) (t := t) hb') ?_ ?_
  · have hv : SmoothSlice v := smoothSlice_sum I (smooth_wave_family (a := A) hl
      (fun j hj => (ht j hj).1) (fun j hj => (ht j hj).2.1) hK' ξ Y)
    exact smooth_mixStress hu hv hy _ fun i hi => singleItem_active_smooth hb' hl hd hK hi (hr i hi)
  exact actual_mix_price (K := fun _ => K) (ξ := gridDir z) (X := fun i => scaledWrap l (X i t))
    (r := singleRadius Q d b z) (A := fun i => gridAmplitude Q d b m e G z i t)
    hl hb (fun _ hi => singleRadius_pos hb' hd Q (selected_of_active hi))
    hr (fun _ _ => hK) (fun i _ => gridDir_norm z i)
    (fun _ hi => singleAmplitude_mass hb' hd hm hG (selected_of_active hi))
    (fun _ hi => single_second_moment hb' hd hm hG (selected_of_active hi))
    hL (fun _ hi => singleLog_bound hb' hl hd (selected_of_active hi) (hr _ hi))
    (fun i hi j hj hne => hsep i (activeOrbits_subset hi) j (activeOrbits_subset hj) hne)
    ht hK' hξ hA hL' hxy hu hu₀ hF hH hy hy₀ hy₁

end Hexagon.Positive.Plain
