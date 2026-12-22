module

public import CriticalNS.Iteration.GridWaveEnergy
public import CriticalNS.Iteration.GridViscosity
public import CriticalNS.Iteration.PulseMixScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 当前网格的混合应力。只对非零副本计算空间代价，保留每个旧小核各自的半径尺度与对数。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Scale Directions ChoiceSpace
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}

    {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

open Hill

variable {κ : Type*} {I : Finset κ} {u v y : Slice}
    {K' : κ → Hill.Kernel} {ξ : κ → Vec} {Y : κ → Torus} {r A S L' : κ → ℝ}
    {P C L F H O B₀ : ℝ}

theorem gridMixStress_active :
    gridMixStress l Q d b m e G z K X t u v y =
    mixStress (copies (activeOrbits Q d b m e G z t)) u v y (gridCopyPos l X t)
      (gridCopyWave l Q d b m e G z K X t) := by
  let W := gridCopyWave l Q d b m e G z K X t
  have hz (p : GridCopy J) (_ : p ∈ copies (openOrbits b z t))
      (ha : gridAmplitude Q d b m e G z p.1 t = 0) : W p = 0 := by
    simp [W,gridCopyWave,ha]
  have hc := sum_activeCopies hz
  have hm := sum_activeCopies (Q := Q) (d := d) (m := m) (e := e) (G := G) (z := z) (t := t)
    (f := fun p => outerTensor (W p) (W p)) (fun p hp ha => by
      rw [hz p hp ha]
      ext i j x
      simp [outerTensor])
  have hd := sum_activeCopies (Q := Q) (d := d) (m := m) (e := e) (G := G) (z := z) (t := t)
    (f := fun p => backgroundStress u v y (gridCopyPos l X t p) (W p)) (fun p hp ha => by
      rw [hz p hp ha]
      ext i j x
      simp [backgroundStress,advectiveStress,driftStress,outerTensor])
  unfold gridMixStress mixStress crossStress
  unfold W at hd hc hm
  rw [hd,hc,hm]

theorem gridCopy_second_moment (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hi : i ∈ selectedOrbits z) :
    |gridAmplitude Q d b m e G z i t| * gridRadius Q d b z i ^ 2 ≤
      gridMass / gridRadiusLower Q * b^(-(1/2:ℝ)) :=
  new_second_moment hb (gridRadiusLower_pos Q) (gridRadius_lower hb hd hi)
    (gridAmplitude_mass hb hd hm hG hi)

theorem gridMixStress_weight (hl : 0 < l) (hb : 1 ≤ b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hK : K.rOut ≤ 1)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l*gridRadius Q d b z i ≤ 1/100)
    (hsep : GridSeparated l b z X t)
    (ht : ∀ j ∈ I, 0 < r j ∧ l*r j ≤ 1/100 ∧ r j ≤ b^(-(9/20:ℝ)))
    (hK' : ∀ j ∈ I, (K' j).rOut ≤ 1) (hξ : ∀ j ∈ I, ‖ξ j‖ = 1)
    (hA : ∀ j ∈ I, |A j| * r j ≤ S j * √b)
    (hL' : ∀ j ∈ I, 0 ≤ L' j ∧ profileLog (l*r j) ≤ L' j)
    (hxy : ∀ p ∈ copies (activeOrbits Q d b m e G z t), ∀ j ∈ I,
      l * separation b ≤ flatDist (gridCopyPos l X t p) (Y j))
    (hu : SmoothSlice u) (hu₀ : divergenceX u = 0)
    (hF : ∀ x, ‖u x‖ ≤ F * b^((19/20:ℝ))) (hH : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ H * b^((7/5:ℝ)))
    (hy : SmoothSlice y) (hy₀ : ∀ x, ‖y x‖ ≤ 1) (hy₁ : ∀ x, ‖spatialGradient l⁻¹ y x‖ ≤ 1) :
    let v := ∑ j ∈ I, A j • profile l (r j) (K' j) (ξ j) (Y j)
    let P := gridMass
    let C := gridMass / gridRadiusLower Q
    let L := gridProfileLog l b Q
    let O := ∑ j ∈ I, priorPairScale b (S j) (L' j) P C L
    let n := (copies (activeOrbits Q d b m e G z t)).card
    ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ Set.Icc (0:ℝ) 1,
      stressWeight l a c (gridMixStress l Q d b m e G z K X t u v y) ≤
        mixPulsePrice n b P C L F H O a c := by
  intro v P C L O n
  have hb' := zero_lt_one.trans_le hb
  rw [gridMixStress_active]
  have ho (p : GridCopy J) (hp : p ∈ copies (activeOrbits Q d b m e G z t)) :
      p ∈ copies (openOrbits b z t) := copies_mem.mpr (activeOrbits_subset (copies_mem.mp hp))
  exact actual_mix_price (K := fun _ => K) (ξ := gridCopyDir z) (X := gridCopyPos l X t)
    (r := fun p : GridCopy J => gridRadius Q d b z p.1)
    (A := fun p : GridCopy J => gridAmplitude Q d b m e G z p.1 t)
    hl hb (fun _ hp => gridRadius_pos hb' hd Q (gridCopy_active_mem hp))
    (fun _ hp => hr _ (copies_mem.mp hp)) (fun _ _ => hK) (fun p _ => gridCopyDir_norm z p)
    (fun _ hp => gridAmplitude_mass hb' hd hm hG (gridCopy_active_mem hp))
    (fun _ hp => gridCopy_second_moment hb' hd hm hG (gridCopy_active_mem hp))
    (zero_le_one.trans (gridProfileLog_ge l b Q)) (fun _ hp =>
      gridProfileLog_bound hb' hl hd (gridCopy_active_mem hp) (hr _ (copies_mem.mp hp)))
    (fun p hp q hq hne => hsep p (ho p hp) q (ho q hq) hne)
    ht hK' hξ hA hL' hxy hu hu₀ hF hH hy hy₀ hy₁

theorem priorPairCoefficient_nonneg (hP : 0 ≤ P) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hS : 0 ≤ O) (hJ : 0 ≤ H) : 0 ≤ priorPairCoefficient O H P C L := by
  have hm := entryMassCost_pos
  have hn := entrySlopeCost_pos
  have hf := farValueCost_pos
  have hg := farFirstCost_pos
  unfold priorPairCoefficient
  positivity

theorem priorPairCoefficient_sum (I : Finset κ) (S J : κ → ℝ) (P C L : ℝ) :
    (∑ j ∈ I, priorPairCoefficient (S j) (J j) P C L) =
      priorPairCoefficient (∑ j ∈ I, S j) 0 P C L +
      (farValueCost+farFirstCost)*P*entryMassCost*(∑ j ∈ I, S j * J j) := by
  suffices (∑ j ∈ I, priorPairCoefficient (S j) (J j) P C L) =
      (∑ j ∈ I, S j) * priorPairCoefficient 1 0 P C L +
      (farValueCost+farFirstCost)*P*entryMassCost*(∑ j ∈ I, S j * J j) by
    rw [this]
    unfold priorPairCoefficient
    ring
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by unfold priorPairCoefficient; ring

theorem mixCoefficient_mono (hP : 0 ≤ P) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hT : 0 ≤ B₀) (hF : 0 ≤ F) {n N : ℕ} (hn : n ≤ N) :
    mixCoefficient n P C L B₀ F ≤ mixCoefficient N P C L B₀ F := by
  have hm := entryMassCost_pos
  have hh := entrySlopeCost_pos
  have hf := farValueCost_pos
  have hg := farFirstCost_pos
  have hw := velocityCost_pos
  have hx : 0 ≤ waveMassCost P L := by unfold waveMassCost; positivity
  have hy : 0 ≤ newPairCoefficient P C L := by unfold newPairCoefficient; positivity
  unfold mixCoefficient
  gcongr

theorem mixStress_price {M : TensorField} {n N : ℕ}
    (hb : 1 ≤ b) (hP : 0 ≤ P) (hC : 0 ≤ C) (hL : 0 ≤ L) (hT : 0 ≤ B₀)
    (hO : O ≤ B₀ * b^(-(3/5:ℝ))) (hF : 0 ≤ F) (hH : 0 ≤ H) (hn : n ≤ N)
    (hM : SmoothTensor M)
    (h : ∀ a ∈ Icc (0:ℝ) 1, ∀ c ∈ Icc (0:ℝ) 1,
      stressWeight l a c M ≤ mixPulsePrice n b P C L F H O a c) :
    StressPrice l⁻¹ M (mixCoefficient N P C L B₀ (3*F) * b^(-(1/2:ℝ)))
      (mixCoefficient N P C L B₀ H * b^(-(1/10:ℝ))) := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨hm,hd⟩ := mixPulsePrice_bounds n hb hP hC hL hT hO hF H
  refine ⟨hM,?_,?_⟩
  · rw [inv_inv]
    have hh := (h 1 h₁ 0 h₀).trans hm
    rw [stressWeight,one_mul,zero_mul,add_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mixCoefficient_mono hP hC hL hT (by positivity) hn) (Real.rpow_pos_of_pos hb' _).le)
  · have hh := (h 0 h₀ 1 h₁).trans hd
    rw [stressWeight,zero_mul,one_mul,zero_add] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mixCoefficient_mono hP hC hL hT hH hn) (Real.rpow_pos_of_pos hb' _).le)

theorem gridMixStress_price {M : TensorField} {n : ℕ} (hb : 1 ≤ b)
    (hS : ∀ j ∈ I, 0 ≤ S j) (hL' : ∀ j ∈ I, 0 ≤ L' j)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hn : n ≤ 48) (hM : SmoothTensor M)
    (h : let P := gridMass
         let C := gridMass / gridRadiusLower Q
         let L := gridProfileLog l b Q
         let O := ∑ j ∈ I, priorPairScale b (S j) (L' j) P C L
         ∀ a ∈ Icc (0:ℝ) 1, ∀ c ∈ Icc (0:ℝ) 1,
           stressWeight l a c M ≤ mixPulsePrice n b P C L F H O a c) :
    let P := gridMass
    let C := gridMass / gridRadiusLower Q
    let L := gridProfileLog l b Q
    let T := ∑ j ∈ I, priorPairCoefficient (S j) (L' j) P C L
    StressPrice l⁻¹ M (mixCoefficient 48 P C L T (3*F) * b^(-(1/2:ℝ)))
      (mixCoefficient 48 P C L T H * b^(-(1/10:ℝ))) := by
  intro P C L T
  have hP : 0 ≤ P := gridMass_pos.le
  have hC : 0 ≤ C := div_nonneg hP (gridRadiusLower_pos Q).le
  have hL : 0 ≤ L := zero_le_one.trans (gridProfileLog_ge _ _ _)
  have hT : 0 ≤ T := Finset.sum_nonneg fun j hj =>
    priorPairCoefficient_nonneg hP hC hL (hS _ hj) (hL' _ hj)
  exact mixStress_price hb hP hC hL hT (prior_budget_sum hb hS hL' hP hL C) hF hH hn hM h

theorem gridMixStress_actual (hl : 0 < l) (hb : 1 ≤ b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hK : K.rOut ≤ 1)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l*gridRadius Q d b z i ≤ 1/100)
    (hsep : GridSeparated l b z X t)
    (ht : ∀ j ∈ I, 0 < r j ∧ l*r j ≤ 1/100 ∧ r j ≤ b^(-(9/20:ℝ)))
    (hK' : ∀ j ∈ I, (K' j).rOut ≤ 1) (hξ : ∀ j ∈ I, ‖ξ j‖ = 1)
    (hA : ∀ j ∈ I, |A j| * r j ≤ S j * √b)
    (hL' : ∀ j ∈ I, 0 ≤ L' j ∧ profileLog (l*r j) ≤ L' j)
    (hxy : ∀ p ∈ copies (activeOrbits Q d b m e G z t), ∀ j ∈ I,
      l * separation b ≤ flatDist (gridCopyPos l X t p) (Y j))
    (hu : SmoothSlice u) (hu₀ : divergenceX u = 0)
    (hF : ∀ x, ‖u x‖ ≤ F * b^((19/20:ℝ))) (hH : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ H * b^((7/5:ℝ)))
    (hy : SmoothSlice y) (hy₀ : ∀ x, ‖y x‖ ≤ 1) (hy₁ : ∀ x, ‖spatialGradient l⁻¹ y x‖ ≤ 1) :
    let v := ∑ j ∈ I, A j • profile l (r j) (K' j) (ξ j) (Y j)
    let P := gridMass
    let C := gridMass / gridRadiusLower Q
    let L := gridProfileLog l b Q
    let T := ∑ j ∈ I, priorPairCoefficient (S j) (L' j) P C L
    StressPrice l⁻¹ (gridMixStress l Q d b m e G z K X t u v y)
      (mixCoefficient 48 P C L T (3*F) * b^(-(1/2:ℝ)))
      (mixCoefficient 48 P C L T H * b^(-(1/10:ℝ))) := by
  intro v P C L T
  have hb' := zero_lt_one.trans_le hb
  have hS (j) (hj : j ∈ I) : 0 ≤ S j := nonneg_of_mul_nonneg_left
    ((mul_nonneg (abs_nonneg _) (ht _ hj).1.le).trans (hA _ hj)) (Real.sqrt_pos.mpr hb')
  have hF' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hF 0)) (Real.rpow_pos_of_pos hb' _)
  have hH' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hH 0)) (Real.rpow_pos_of_pos hb' _)
  have hw := gridMixStress_weight hl hb hd hm hG hK hr hsep ht hK' hξ hA hL' hxy hu hu₀ hF hH hy hy₀ hy₁
  refine gridMixStress_price hb hS (fun j hj => (hL' j hj).1) hF' hH'
    (activeCopies_card hb') ?_ hw
  have hv : SmoothSlice v := smoothSlice_sum I (smooth_wave_family (a := A) hl
    (fun j hj => (ht j hj).1) (fun j hj => (ht j hj).2.1) hK' ξ Y)
  rw [gridMixStress_active]
  exact smooth_mixStress hu hv hy _ (fun p hp => gridCopy_active_smooth hb' hl hd hK hr ⟨p,hp⟩)

end CriticalNS.Scheme
