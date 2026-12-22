module

public import CriticalNS.Correction.DampedEvolution
public import CriticalNS.Iteration.AdvectionPrices
public import CriticalNS.Iteration.DefectBudgets
public import CriticalNS.Iteration.GlobalTraces
public import CriticalNS.Iteration.GridOrbits
public import CriticalNS.Iteration.WaveEquations
public import CriticalNS.Scales.Regimes
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grid Viscosity Bounds, Self and Cross Stresses, Peak Cores, and Grid Laplacians

Monograph chapter `CriticalNS.Iteration.GridViscosity` consolidating 17 topological layer sections.
-/

public section
noncomputable section

open MeasureTheory Set CriticalNS.Fourier Filter
open scoped Real NNReal FourierTransform Topology ContDiff ENNReal

namespace CriticalNS.Scheme

open Chart Rotations Damped Pulse Scale Directions ChoiceSpace Hill Radial

/-!
## Grid Viscosity

Viscous force estimated via the velocity Laplacian mass; the (−1)-norm uses the full Frobenius gradient tensor with constant 1.
-/

section

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

section

variable {u : Slice}

def velocityTensor (D : ℝ) (u : Slice) : TensorField :=
  fun i j x => physicalDiff D j u x i

theorem velocityTensor_smooth (D : ℝ) (hu : SmoothSlice u) : SmoothTensor (velocityTensor D u) :=
  fun i j => smooth_physicalDiff hu D j i

theorem gridWave_active_sum (hb : 0 < b) :
    gridWave l Q d b m e G z K X t =
      ∑ p : ↥(copies (activeOrbits Q d b m e G z t)), gridCopyWave l Q d b m e G z K X t p.val := by
  rw [gridWave_active hb]
  exact ((copies (activeOrbits Q d b m e G z t)).sum_attach
    (gridCopyWave l Q d b m e G z K X t)).symm

theorem gridCopy_active_mem {p : GridCopy J}
    (hp : p ∈ copies (activeOrbits Q d b m e G z t)) :
    p.1 ∈ selectedOrbits z :=
  (mem_openOrbits.mp (activeOrbits_subset (copies_mem.mp hp))).1

theorem gridCopy_active_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hK : K.rOut ≤ 1)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l * gridRadius Q d b z i ≤ 1 / 100)
    (p : ↥(copies (activeOrbits Q d b m e G z t))) :
    SmoothSlice (gridCopyWave l Q d b m e G z K X t p.val) := by
  have h := gridRadius_pos hb hd Q (gridCopy_active_mem p.property)
  have hh : l * gridRadius Q d b z p.val.1 * K.rOut < 1 / 2 := by
    have := hr _ (copies_mem.mp p.property)
    nlinarith [mul_pos hl h]
  exact (smooth_profile hl h hh _ _).smul _

@[expose] def gridGradientCost (Q : ℝ) := profileSlopeCost * (gridMass / gridRadiusLower Q)
@[expose] def gridLaplaceCost (Q : ℝ) := 3 * hessianConstant * (gridMass / gridRadiusLower Q ^ 2)

theorem gridGradientCost_pos (Q : ℝ) : 0 < gridGradientCost Q := by
  unfold gridGradientCost; positivity

theorem gridLaplaceCost_pos (Q : ℝ) : 0 < gridLaplaceCost Q := by
  unfold gridLaplaceCost; have := hessianConstant_pos; positivity

private theorem active_sum_card {C : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    {g : ↥(copies (activeOrbits Q d b m e G z t)) → ℝ} (hg : ∀ j, g j ≤ C) :
    (∑ j, g j) ≤ 48 * C := by
  refine (Finset.sum_le_sum fun j _ => hg j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe]
  have hcard : ((copies (activeOrbits Q d b m e G z t)).card : ℝ) ≤ 48 := by
    exact_mod_cast activeCopies_card hb
  gcongr

theorem gridWave_derivatives (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hK : K.rOut ≤ 1)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l * gridRadius Q d b z i ≤ 1 / 100)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) :
    let w := gridWave l Q d b m e G z K X t
    (∫ x, ‖spatialGradient l⁻¹ w x‖ ∂boxVolume l) ≤ 48 * (gridGradientCost Q * b ^ (-(1 / 2 : ℝ))) ∧
    (∫ x, ‖physicalLaplace l⁻¹ w x‖ ∂boxVolume l) ≤ 48 * (gridLaplaceCost Q * √b) := by
  have hu := gridCopy_active_smooth (X := X) hb hl hd hK hr
  dsimp only
  rw [gridWave_active_sum hb, spatialGradient_sum hu, physicalLaplace_sum hu]
  simp only [Finset.sum_apply]
  constructor
  · refine (integral_norm_sum_le (fun p => continuous_spatialGradient _ (hu p)) _).trans
      (active_sum_card hb (by have := gridGradientCost_pos Q; positivity) fun p => ?_)
    have hi := gridCopy_active_mem p.property
    exact wave_gradient_scale hl (gridRadius_pos hb hd Q hi) (hr _ (copies_mem.mp p.property))
      hK (gridCopyDir_norm _ _) hb (gridRadiusLower_pos Q) (gridRadius_lower hb hd hi)
      (gridAmplitude_mass hb hd hm hG hi) _
  · refine (integral_norm_sum_le (fun p => (smooth_physicalLaplace (hu p) _).continuous) _).trans
      (active_sum_card hb (by have := gridLaplaceCost_pos Q; positivity) fun p => ?_)
    have hi := gridCopy_active_mem p.property
    have hp := gridRadius_pos hb hd Q hi
    have hk : l * gridRadius Q d b z p.val.1 * (1 + K.rOut) ≤ 1 / 4 := by
      nlinarith [hr _ (copies_mem.mp p.property), mul_pos hl hp]
    exact wave_laplacian_scale hl hp hk (gridCopyDir_norm _ _) hb (gridRadiusLower_pos Q)
      (gridRadius_lower hb hd hi) (gridAmplitude_mass hb hd hm hG hi) _

private theorem gridWave_viscosity (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hK : K.rOut ≤ 1)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l * gridRadius Q d b z i ≤ 1 / 100)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hw : SmoothSlice (gridWave l Q d b m e G z K X t)) :
    DualPrice l⁻¹ ((√b)⁻¹ • sliceResidual l⁻¹ (smooth_physicalLaplace hw l⁻¹))
      (48 * gridLaplaceCost Q) (48 * gridGradientCost Q * b⁻¹) := by
  have hdiv : physicalDiv l⁻¹ (velocityTensor l⁻¹ (gridWave l Q d b m e G z K X t)) =
      physicalLaplace l⁻¹ (gridWave l Q d b m e G z K X t) := by
    rw [physicalDiv, tensorDiv, Finset.smul_sum, physicalLaplace_eq hw]; rfl
  have hT : StressPrice l⁻¹ (velocityTensor l⁻¹ (gridWave l Q d b m e G z K X t))
      (∫ x, ‖spatialGradient l⁻¹ (gridWave l Q d b m e G z K X t) x‖ ∂boxVolume l)
      (∫ x, ‖physicalLaplace l⁻¹ (gridWave l Q d b m e G z K X t) x‖ ∂boxVolume l) := by
    refine ⟨velocityTensor_smooth _ hw, by rw [inv_inv]; exact le_rfl, ?_⟩
    rw [hdiv, physicalL1_boxVolume (inv_pos.mpr hl), inv_inv]
  have hstress : sliceResidual l⁻¹ (smooth_physicalLaplace hw l⁻¹) =
      stressResidual l⁻¹ (velocityTensor_smooth l⁻¹ hw) := by
    ext φ; rw [sliceResidual_apply, ← boxPair_Div, hdiv]
  have hderiv := gridWave_derivatives (X := X) hb hl hd hK hr hm hG
  have h := (DualPrice.of_stress (inv_pos.mpr hl) hT).smul (√b)⁻¹
  rw [abs_of_nonneg (by positivity)] at h
  rw [hstress]
  refine h.mono ?_ ?_
  · calc (√b)⁻¹ * _ ≤ (√b)⁻¹ * (48 * (gridLaplaceCost Q * √b)) := by gcongr; exact hderiv.2
      _ = 48 * gridLaplaceCost Q := by field_simp
  · calc (√b)⁻¹ * _ ≤ (√b)⁻¹ * (48 * (gridGradientCost Q * b ^ (-(1 / 2 : ℝ)))) := by
          gcongr; exact hderiv.1
      _ = 48 * gridGradientCost Q * b⁻¹ := by
          rw [Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow]
          field_simp
          rw [Real.sq_sqrt hb.le]
          ring

@[expose] def gridProfileLog (l b Q : ℝ) :=
  1 + max 0 (Real.log (b / (l * gridRadiusLower Q)))

theorem gridProfileLog_ge (l b Q : ℝ) : 1 ≤ gridProfileLog l b Q :=
  le_add_of_nonneg_right (le_max_left _ _)

private theorem gridProfileLog_bound (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hi : i ∈ selectedOrbits z) (hr : l * gridRadius Q d b z i ≤ 1 / 100) :
    profileLog (l * gridRadius Q d b z i) ≤ gridProfileLog l b Q := by
  have h := mul_pos hl (gridRadius_pos hb hd Q hi)
  refine (profileLog_le h (by linarith)).trans ?_
  unfold gridProfileLog
  gcongr
  refine (Real.log_le_log (by positivity) ?_).trans (le_max_right _ _)
  rw [div_le_div_iff₀ h (by positivity), one_mul, mul_left_comm b]
  have := gridRadius_lower (Q := Q) hb hd hi
  gcongr

theorem gridWave_top (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hK : K.rOut ≤ 1)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l * gridRadius Q d b z i ≤ 1 / 100)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (x : Torus) :
    let w := gridWave l Q d b m e G z K X t
    ‖w x‖ ≤ 48 * (valueTailCost greenCost * (gridHeight Q * b ^ (3 / 2 : ℝ))) ∧
      ‖spatialGradient l⁻¹ w x‖ ≤ 48 * (gradientTailCost greenCost *
        (gridHeight Q / gridRadiusLower Q * b ^ (5 / 2 : ℝ))) := by
  have hu := gridCopy_active_smooth (X := X) hb hl hd hK hr
  have h₀ := value_cost_pos
  have h₁ := gradient_cost_pos
  have H (p : ↥(copies (activeOrbits Q d b m e G z t))) :=
    wave_top hl (gridRadius_pos hb hd Q (gridCopy_active_mem p.property))
      (hr _ (copies_mem.mp p.property)) hK (gridCopyDir_norm z p.val) (gridCopyPos l X t p.val)
      (gridAmplitude Q d b m e G z p.val.1 t) x
  dsimp only
  rw [gridWave_active_sum hb, spatialGradient_sum hu, Finset.sum_apply, Finset.sum_apply]
  constructor
  · refine (norm_sum_le _ _).trans (active_sum_card hb (by positivity) fun p => ?_)
    exact (H p).1.trans (by gcongr; exact gridAmplitude_height_rpow hb hd hm hG)
  · refine (norm_sum_le _ _).trans (active_sum_card hb (by positivity) fun p => ?_)
    have hi := gridCopy_active_mem p.property
    calc ‖_‖ ≤ _ := (H p).2
      _ ≤ gradientTailCost greenCost * ((gridHeight Q * b ^ (3 / 2 : ℝ)) / (gridRadiusLower Q / b)) := by
          gcongr
          · exact gridAmplitude_height_rpow hb hd hm hG
          · exact (div_le_iff₀' hb).mpr (gridRadius_lower hb hd hi)
      _ = _ := by
          rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add hb, Real.rpow_one]
          field_simp

end

/-!
## Grid Mix Stress

Mixed stress on the current grid. Spatial costs are computed only over nonzero copies, retaining the individual radius scale and logarithm of each prior small kernel.
-/

section

variable {κ : Type*} {I : Finset κ} {u v y : Slice}
    {K' : κ → Hill.Kernel} {ξ : κ → Vec} {Y : κ → Torus} {r A S L' : κ → ℝ}
    {P C L F H O B₀ : ℝ}

private theorem gridMixStress_active :
    gridMixStress l Q d b m e G z K X t u v y =
    mixStress (copies (activeOrbits Q d b m e G z t)) u v y (gridCopyPos l X t)
      (gridCopyWave l Q d b m e G z K X t) := by
  have hz (p : GridCopy J) (_ : p ∈ copies (openOrbits b z t))
      (ha : gridAmplitude Q d b m e G z p.1 t = 0) :
      gridCopyWave l Q d b m e G z K X t p = 0 := by simp [gridCopyWave, ha]
  unfold gridMixStress mixStress crossStress
  rw [sum_activeCopies (f := fun p => backgroundStress u v y (gridCopyPos l X t p)
        (gridCopyWave l Q d b m e G z K X t p)) (fun p hp ha => by
          rw [hz p hp ha]; ext i j x; simp [backgroundStress, advectiveStress, driftStress, outerTensor]),
      sum_activeCopies hz,
      sum_activeCopies (f := fun p => outerTensor (gridCopyWave l Q d b m e G z K X t p)
        (gridCopyWave l Q d b m e G z K X t p)) (fun p hp ha => by
          rw [hz p hp ha]; ext i j x; simp [outerTensor])]

theorem priorPairCoefficient_nonneg (hP : 0 ≤ P) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hS : 0 ≤ O) (hJ : 0 ≤ H) : 0 ≤ priorPairCoefficient O H P C L := by
  unfold priorPairCoefficient; positivity

theorem priorPairCoefficient_sum (I : Finset κ) (S J : κ → ℝ) (P C L : ℝ) :
    (∑ j ∈ I, priorPairCoefficient (S j) (J j) P C L) =
      priorPairCoefficient (∑ j ∈ I, S j) 0 P C L +
      (farValueCost + farFirstCost) * P * entryMassCost * (∑ j ∈ I, S j * J j) := by
  simp only [priorPairCoefficient, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

variable [CriticalNS.Scale.Exponents]

theorem gridMixStress_actual (hl : 0 < l) (hb : 1 ≤ b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hK : K.rOut ≤ 1)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l * gridRadius Q d b z i ≤ 1 / 100)
    (hsep : GridSeparated l b z X t)
    (ht : ∀ j ∈ I, 0 < r j ∧ l * r j ≤ 1 / 100 ∧ r j ≤ b ^ (-ρ_s))
    (hK' : ∀ j ∈ I, (K' j).rOut ≤ 1) (hξ : ∀ j ∈ I, ‖ξ j‖ = 1)
    (hA : ∀ j ∈ I, |A j| * r j ≤ S j * √b)
    (hL' : ∀ j ∈ I, 0 ≤ L' j ∧ profileLog (l * r j) ≤ L' j)
    (hxy : ∀ p ∈ copies (activeOrbits Q d b m e G z t), ∀ j ∈ I,
      l * separation b ≤ flatDist (gridCopyPos l X t p) (Y j))
    (hu : SmoothSlice u) (hu₀ : divergenceX u = 0)
    (hF : ∀ x, ‖u x‖ ≤ F * b ^ driftVelExp) (hH : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ H * b ^ driftGradExp)
    (hy : SmoothSlice y) (hy₀ : ∀ x, ‖y x‖ ≤ 1) (hy₁ : ∀ x, ‖spatialGradient l⁻¹ y x‖ ≤ 1) :
    let v := ∑ j ∈ I, A j • profile l (r j) (K' j) (ξ j) (Y j)
    let P := gridMass
    let C := gridMass / gridRadiusLower Q
    let L := gridProfileLog l b Q
    let T := ∑ j ∈ I, priorPairCoefficient (S j) (L' j) P C L
    StressPrice l⁻¹ (gridMixStress l Q d b m e G z K X t u v y)
      (mixCoefficient 48 P C L T (3 * F) * b ^ (-mixStressDecay))
      (mixCoefficient 48 P C L T H * b ^ (-mixForceDecay)) := by
  intro v P C L T
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hL : 0 ≤ L := zero_le_one.trans (gridProfileLog_ge _ _ _)
  have hS (j) (hj : j ∈ I) : 0 ≤ S j := by
    have := (ht _ hj).1
    exact nonneg_of_mul_nonneg_left ((show 0 ≤ |A j| * r j by positivity).trans (hA _ hj)) (by positivity)
  have hF' : 0 ≤ F := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hF 0)) (by positivity)
  have hH' : 0 ≤ H := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hH 0)) (by positivity)
  have hT : 0 ≤ T := Finset.sum_nonneg fun j hj =>
    priorPairCoefficient_nonneg (by positivity) (by positivity) hL (hS _ hj) (hL' _ hj).1
  have ho (p : GridCopy J) (hp : p ∈ copies (activeOrbits Q d b m e G z t)) :
      p ∈ copies (openOrbits b z t) := copies_mem.mpr (activeOrbits_subset (copies_mem.mp hp))
  have hwt := actual_mix_price (K := fun _ => K) (ξ := gridCopyDir z) (X := gridCopyPos l X t)
    (r := fun p : GridCopy J => gridRadius Q d b z p.1)
    (A := fun p : GridCopy J => gridAmplitude Q d b m e G z p.1 t)
    hl hb (fun _ hp => gridRadius_pos hb' hd Q (gridCopy_active_mem hp))
    (fun _ hp => hr _ (copies_mem.mp hp)) (fun _ _ => hK) (fun p _ => gridCopyDir_norm z p)
    (fun _ hp => gridAmplitude_mass hb' hd hm hG (gridCopy_active_mem hp))
    (fun _ hp => new_second_moment hb' (gridRadiusLower_pos Q)
      (gridRadius_lower hb' hd (gridCopy_active_mem hp))
      (gridAmplitude_mass hb' hd hm hG (gridCopy_active_mem hp)))
    hL (fun _ hp => gridProfileLog_bound hb' hl hd (gridCopy_active_mem hp) (hr _ (copies_mem.mp hp)))
    (fun p hp q hq hne => hsep p (ho p hp) q (ho q hq) hne)
    ht hK' hξ hA hL' hxy hu hu₀ hF hH hy hy₀ hy₁
  have hcard : (copies (activeOrbits Q d b m e G z t)).card ≤ 48 := activeCopies_card hb'
  have hP : 0 ≤ P := by positivity
  have hC : 0 ≤ C := by positivity
  obtain ⟨hsm, hsf⟩ := mixPulsePrice_bounds (copies (activeOrbits Q d b m e G z t)).card hb hP hC hL hT
    (prior_budget_sum hb hS (fun j hj => (hL' j hj).1) hP hL C) hF' hH'
  have hmono {X : ℝ} (hX : 0 ≤ X) :
      mixCoefficient (copies (activeOrbits Q d b m e G z t)).card P C L T X ≤
        mixCoefficient 48 P C L T X := by
    unfold mixCoefficient waveMassCost newPairCoefficient; gcongr
  have hv : SmoothSlice v := smoothSlice_sum I (smooth_wave_family (a := A) hl
    (fun j hj => (ht j hj).1) (fun j hj => (ht j hj).2.1) hK' ξ Y)
  rw [gridMixStress_active]
  refine ⟨smooth_mixStress hu hv hy _ (fun p hp => gridCopy_active_smooth hb' hl hd hK hr ⟨p, hp⟩), ?_, ?_⟩
  · rw [inv_inv]
    have hh := (hwt 1 (right_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one)).trans hsm
    rw [stressWeight, one_mul, zero_mul, add_zero] at hh
    exact hh.trans (by gcongr; exact hmono (by positivity))
  · have hh := (hwt 0 (left_mem_Icc.mpr zero_le_one) 1 (right_mem_Icc.mpr zero_le_one)).trans hsf
    rw [stressWeight, zero_mul, one_mul, zero_add] at hh
    exact hh.trans (by gcongr; exact hmono hH')

end

/-!
## Grid Self Stress

Profile errors priced by the nominal energy of each orbit. Total mass and divergence share a budget while keeping distinct exponents for smooth terms and periodic copies.
-/

private theorem gridSelfStress_price {M σ : ℝ} (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D / b)
    (hK : K.rOut ≤ 1 / b ^ 4) (hg : 0 ≤ γ) (hd : ∀ k, b ^ (-γ) ≤ d k)
    (hs : 100 * (D * gridRadiusUpper Q) ≤ b ^ (2 - γ / 3))
    (hn : (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i t)) ≤ M)
    (hσ : σ ≤ 8) (hγ : σ ≤ 6 - γ) :
    let T := gridSelfStress l Q d b m e G z K X t
    let C := defectPrice (M / CV) D (gridRadiusUpper Q) (gridProfileLog l b Q)
    StressPrice l⁻¹ T (C * b ^ (-σ)) (C / gridRadiusLower Q * b ^ (1 - σ)) := by
  intro T C
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (by positivity : (0 : ℝ) < b ^ (-γ)).trans_le (hd k)
  have hsmall (i) (hi : i ∈ openOrbits b z t) : l * gridRadius Q d b z i ≤ 1 / 100 :=
    gridRadius_small hb hl hl' hg hd hs (mem_openOrbits.mp hi).1
  have hT : SmoothTensor T := gridSelfStress_smooth hb' hl hd' fun i hi =>
    (mul_le_of_le_one_right (mul_pos hl (gridRadius_pos hb' hd' Q (mem_openOrbits.mp hi).1)).le
      (kernel_radius_le_one hb hK)).trans_lt ((hsmall i hi).trans_lt (by norm_num))
  have hD : 0 < D := (mul_pos hl hb').trans_le ((le_div_iff₀ hb').mp hl')
  have hL : 0 < gridProfileLog l b Q := zero_lt_one.trans_le (gridProfileLog_ge l b Q)
  have hp := defectSmoothingCost_pos
  have hq := defectPeriodicCost_pos
  have hM : 0 ≤ M := (Finset.sum_nonneg fun i hi => by
    have := gridRadius_pos hb' hd' Q (mem_openOrbits.mp hi).1; unfold nominal; positivity).trans hn
  have horbit : (∑ p ∈ copies (openOrbits b z t),
      gridAmplitude Q d b m e G z p.1 t ^ 2 * gridRadius Q d b z p.1 ^ 3) =
      (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q d b z i)
        (gridAmplitude Q d b m e G z i t)) / CV := by
    rw [orbit_sum_nominal, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by field_simp
  have hwt : stressWeight l 1 (gridRadiusLower Q / b) T ≤ C * b ^ (-σ) := by
    let F := defectSmoothingCost * b ^ (-(8 : ℝ)) +
      defectPeriodicCost * ((D * gridRadiusUpper Q) ^ 3 * b ^ (-6 + γ)) * gridProfileLog l b Q
    calc stressWeight l 1 (gridRadiusLower Q / b) T
      _ ≤ ∑ p ∈ copies (openOrbits b z t), stressWeight l 1 (gridRadiusLower Q / b)
            (shiftedError l (gridRadius Q d b z p.1) K (gridCopyDir z p)
              (gridCopyPos l X t p) (gridAmplitude Q d b m e G z p.1 t)) :=
          stressWeight_sum hl zero_le_one (by positivity) fun p hp => by
            have hi := (mem_openOrbits.mp (copies_mem.mp hp)).1
            have hr := gridRadius_pos hb' hd' Q hi
            exact smooth_shiftedError hl hr
              ((mul_le_of_le_one_right (mul_pos hl hr).le (kernel_radius_le_one hb hK)).trans_lt
                ((hsmall p.1 (copies_mem.mp hp)).trans_lt (by norm_num)))
              (gridCopyDir_norm _ _) _ _
      _ ≤ ∑ p ∈ copies (openOrbits b z t),
            gridAmplitude Q d b m e G z p.1 t ^ 2 * gridRadius Q d b z p.1 ^ 3 * F := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hi := (mem_openOrbits.mp (copies_mem.mp hp)).1
          let W := shiftedError l (gridRadius Q d b z p.1) K (gridCopyDir z p)
            (gridCopyPos l X t p) (gridAmplitude Q d b m e G z p.1 t)
          have hrate := shifted_error_rate (A := gridAmplitude Q d b m e G z p.1 t) hl
            (gridRadius_pos hb' hd' Q hi) hb (hsmall p.1 (copies_mem.mp hp)) hl'
            (gridRadius_upper hb hg hd hi) hK (gridCopyDir_norm z p) le_rfl (gridProfileLog_ge l b Q)
            (gridProfileLog_bound hb' hl hd' hi (hsmall p.1 (copies_mem.mp hp))) (gridCopyPos l X t p)
          rw [stressWeight, one_mul]
          refine le_trans ?_ hrate
          have hdiv := physicalL1_nonneg (inv_pos.mpr hl) (physicalDiv l⁻¹ W)
          have hrad : gridRadiusLower Q / b ≤ gridRadius Q d b z p.1 :=
            (div_le_iff₀' hb').mpr (gridRadius_lower hb' hd' hi)
          gcongr
      _ = (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q d b z i)
            (gridAmplitude Q d b m e G z i t)) / CV * F := by rw [← Finset.sum_mul, horbit]
      _ ≤ M / CV * ((defectSmoothingCost + defectPeriodicCost * (D * gridRadiusUpper Q) ^ 3 *
            gridProfileLog l b Q) * b ^ (-σ)) := by
          gcongr
          exact defect_rate_le hb hp.le hq.le (by positivity) hL.le hσ hγ
      _ = C * b ^ (-σ) := by unfold C defectPrice; ring
  rw [stressWeight, one_mul] at hwt
  have hdiv := physicalL1_nonneg (inv_pos.mpr hl) (physicalDiv l⁻¹ T)
  refine ⟨hT, ?_, ?_⟩
  · rw [inv_inv]
    exact (le_add_of_nonneg_right (by positivity)).trans hwt
  · have hx : gridRadiusLower Q / b * physicalL1 l⁻¹ (physicalDiv l⁻¹ T) ≤ C * b ^ (-σ) :=
      (le_add_of_nonneg_left (tensorMass_nonneg _ _)).trans hwt
    refine ((le_div_iff₀' (by positivity)).mpr hx).trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add hb', Real.rpow_one]
    field_simp

/-!
## Grid Travel

From the cell anchor of the realized time grid to the ideal pulse path, retaining the product of full-window length 4τ/3 and the amplitude upper bound.
-/

private theorem physical_center_le (hD : 0 < D) (x : Vec) :
    D * flatDist (scaledWrap D⁻¹ x) 0 ≤ ‖x‖ := by
  have h := flatDist_scaledWrap_le (inv_pos.mpr hD) x 0
  have h₀ : scaledWrap D⁻¹ 0 = 0 := by rw [scaledWrap, smul_zero, wrap_zero]
  rw [h₀, dist_zero_right] at h
  calc D * flatDist (scaledWrap D⁻¹ x) 0
    _ ≤ D * (D⁻¹ * ‖x‖) := by gcongr
    _ = ‖x‖ := mul_inv_cancel_left₀ hD.ne' _

theorem gridCenter_norm (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k) (hm : 0 < m)
    (hG : ∀ s, G s ≤ 10)
    (hA : ContinuousOn (gridAmplitude Q d b m e G z i) (gridWindow b i))
    (ht : t ∈ gridWindow b i) :
    ‖gridCenter D Q d b m e G z i t‖ ≤
      D * flatDist (anchor (z i.1).1) 0 + 4 * gridHeight Q / 3 := by
  have hs : gridStart b i ∈ wide b i.1 := left_mem_Icc.mpr (gridEdge_order hb i)
  have htrav : dist (gridCenter D Q d b m e G z i t)
      (gridCenter D Q d b m e G z i (gridStart b i)) ≤ 4 * gridHeight Q / 3 := by
    have hu := (gridCenter_motion hA D).speed_bound (U := gridHeight Q / τ b)
      (fun s _ => by rw [gridDir_norm, mul_one]; exact gridAmplitude_height hb hd hm hG) t ht _ hs
    calc dist _ _ ≤ gridHeight Q / τ b * (4 * τ b / 3) :=
          hu.trans (by gcongr; exact wide_diam _ t ht _ hs)
      _ = 4 * gridHeight Q / 3 := by field_simp
  have hstart : ‖gridCenter D Q d b m e G z i (gridStart b i)‖ ≤ D * flatDist (anchor (z i.1).1) 0 := by
    have hbase : flatDist (gridBase z i) 0 ≤ flatDist (anchor (z i.1).1) 0 := by
      unfold gridBase; split
      · rw [flatDist_self]; positivity
      · exact le_rfl
    rw [gridCenter, gridPath_initial hb, add_zero, norm_smul, Real.norm_of_nonneg hD.le,
      show ‖rep (gridBase z i)‖ = flatDist (gridBase z i) 0 by rw [← rep_dist, sub_zero]]
    gcongr
  rw [dist_eq_norm] at htrav
  linarith [norm_sub_norm_le (gridCenter D Q d b m e G z i t)
    (gridCenter D Q d b m e G z i (gridStart b i))]

end

/-!
## Grid Peak Core

Selection and interference of compensating kernels. Sum only over copies with nonzero amplitude; removing the main kernel leaves at most 47 copies.
Since the kernels under consideration have radius at most one quarter of the separation distance, all remaining centers are separated by at least three quarters of that distance.
-/

section

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m l t s γ r a : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {p : GridCopy J} {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {x : Torus}

@[expose] def gridOtherCost := (4 / 3 : ℝ) ^ 3 * valueTailCost greenCost * gridMass

variable [CriticalNS.Scale.Exponents]

theorem grid_peak_copy {u : Slice}
    (hb : 1 ≤ b) (hl : 0 < l) (hd : ∀ k, 0 < d k) (hG : ∀ s, G s ≤ 10)
    (hK : K.rOut ≤ 1 / 4) (hr : ∀ i ∈ selectedOrbits z, l * gridRadius Q d b z i ≤ 1 / 100)
    (hf : √3 * greenCost 0 * (l / b) ^ 3 ≤ 1 / 4) (hη : η b γ ≤ 1 / 16)
    (he : 1 ≤ e s) (hg : min (e s) 1 ≤ G s) (hj : adjacent s ⊆ J)
    (hsep : GridSeparated l b z X (τ b * s)) (hu : ∀ x, ‖u x‖ ≤ 1)
    (hsize : 2 * (47 * gridOtherCost + 1) / coreFactor ≤ b) :
    let w := gridWave l Q d b (η b γ) e G z K X (τ b * s)
    ∃ j : ↥J, (j, true) ∈ activeOrbits Q d b (η b γ) e G z (τ b * s) ∧
      coreFactor * (τ b)⁻¹ ≤ gridAmplitude Q d b (η b γ) e G z (j, true) (τ b * s) ∧
      ∀ x, flatDist x (scaledWrap l (X (j, true) (τ b * s))) ≤ l / b / 4 →
        coreFactor * (b ^ 2 / l) ≤ ‖(U b l • (u + w)) x‖ := by
  classical
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hp_sm := primary_small (J := J) (w := fun j => cellWeight Q d e j (selectedKind z j))
    (fun j _ => cellWeight_small Q hd e _ _) s
  obtain ⟨j₀, hj₀, hA₀⟩ := comp_large orbitCount_pos CV_pos (τ_pos hb') window_nonneg
    (fun _ => window_pair) (η_pos hb' γ) hη hg he hp_sm.2 hj
  let j : ↥J := ⟨j₀, hj₀⟩
  have hA : coreFactor * (τ b)⁻¹ ≤ gridAmplitude Q d b (η b γ) e G z (j, true) (τ b * s) := by
    rw [gridAmplitude_compensation hb']; exact hA₀
  have hne : gridAmplitude Q d b (η b γ) e G z (j, true) (τ b * s) ≠ 0 :=
    (lt_of_lt_of_le (by positivity) hA).ne'
  have hj_act : (j, true) ∈ activeOrbits Q d b (η b γ) e G z (τ b * s) :=
    mem_activeOrbits.mpr ⟨by_contra fun ho => hne (gridAmplitude_off hb' ho), hne⟩
  let I := copies (activeOrbits Q d b (η b γ) e G z (τ b * s))
  let p : GridCopy J := ((j, true), 1)
  have hp : p ∈ I := copies_mem.mpr hj_act
  have hv_pos := value_cost_pos
  have hother_pos : 0 < gridOtherCost := by unfold gridOtherCost; positivity
  have hfine : 47 * gridOtherCost * b ^ (-farDecay) ≤ 47 * gridOtherCost :=
    mul_le_of_le_one_right (by positivity) (by scale_rpow_le hb)
  have hc := (div_le_iff₀' coreFactor_pos).mp (hsize.trans (inverse_τ_ge hb))
  intro w
  refine ⟨j, hj_act, hA, fun x hx => ?_⟩
  have hx' : flatDist x (gridCopyPos l X (τ b * s) p) ≤ l / b / 4 := by
    simpa only [p, gridCopyPos, act_one] using hx
  have hcore : 3 / 2 * |gridAmplitude Q d b (η b γ) e G z (j, true) (τ b * s)| ≤
      ‖gridCopyWave l Q d b (η b γ) e G z K X (τ b * s) p x‖ := by
    have hrb : l * b⁻¹ ≤ 1 / 100 := hr (j, true) (mem_openOrbits.mp (activeOrbits_subset hj_act)).1
    rw [div_eq_mul_inv l b] at hf hx'
    rw [gridCopyWave, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_comm]
    gcongr
    exact profile_core hl (inv_pos.mpr hb') hrb hK (gridCopyDir_norm z p) hf hx'
  have hinterf : ‖w x - gridCopyWave l Q d b (η b γ) e G z K X (τ b * s) p x‖ ≤
      47 * gridOtherCost * b ^ (-farDecay) := by
    have hmem {q} (hq : q ∈ I) : q ∈ copies (openOrbits b z (τ b * s)) :=
      copies_mem.mpr (activeOrbits_subset (copies_mem.mp hq))
    have hsub : w x - gridCopyWave l Q d b (η b γ) e G z K X (τ b * s) p x =
        ∑ q ∈ I.erase p, gridCopyWave l Q d b (η b γ) e G z K X (τ b * s) q x := by
      have hw_eq : w x = ∑ q ∈ I, gridCopyWave l Q d b (η b γ) e G z K X (τ b * s) q x := by
        dsimp only [w]; rw [gridWave_active hb', Finset.sum_apply]; rfl
      rw [hw_eq, ← Finset.sum_erase_eq_sub hp]
    rw [hsub]
    have hcard : ((I.erase p).card : ℝ) ≤ 47 := by
      exact_mod_cast (Finset.card_erase_of_mem hp).symm ▸ Nat.sub_le_sub_right (activeCopies_card hb') 1
    calc ‖∑ q ∈ I.erase p, _‖
      _ ≤ ∑ q ∈ I.erase p, ‖gridCopyWave l Q d b (η b γ) e G z K X (τ b * s) q x‖ := norm_sum_le _ _
      _ ≤ ∑ _q ∈ I.erase p, (gridOtherCost * b ^ (-farDecay)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨hne_q, hq⟩ := Finset.mem_erase.mp hq
          have hi := gridCopy_active_mem hq
          have hrad := gridRadius_pos hb' hd Q hi
          have hδ := separation_pos hb'
          have hfar : 3 / 4 * separation b ≤ flatDist x (gridCopyPos l X (τ b * s) q) / l := by
            have htri := flatDist_triangle (gridCopyPos l X (τ b * s) p) x (gridCopyPos l X (τ b * s) q)
            rw [flatDist_comm _ x] at htri
            rw [div_eq_mul_inv l b] at hx'
            rw [le_div_iff₀ hl]
            have hsep_pq : l * separation b ≤
                flatDist (gridCopyPos l X (τ b * s) p) (gridCopyPos l X (τ b * s) q) :=
              hsep p (hmem hp) q (hmem hq) hne_q
            nlinarith [radius_small hb]
          calc ‖gridCopyWave l Q d b (η b γ) e G z K X (τ b * s) q x‖
            _ = |gridAmplitude Q d b (η b γ) e G z q.1 (τ b * s)| *
                  ‖profile l (gridRadius Q d b z q.1) K (gridCopyDir z q) (gridCopyPos l X (τ b * s) q) x‖ := by
                rw [gridCopyWave, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
            _ ≤ |gridAmplitude Q d b (η b γ) e G z q.1 (τ b * s)| *
                  (valueTailCost greenCost * gridRadius Q d b z q.1 ^ 3 /
                    (gridRadius Q d b z q.1 + flatDist x (gridCopyPos l X (τ b * s) q) / l) ^ 3) := by
                gcongr
                exact profile_tail hl hrad (hr q.1 hi) (by linarith) (gridCopyDir_norm z q) _ _
            _ = valueTailCost greenCost *
                  (|gridAmplitude Q d b (η b γ) e G z q.1 (τ b * s)| * gridRadius Q d b z q.1 ^ 3) /
                  (gridRadius Q d b z q.1 + flatDist x (gridCopyPos l X (τ b * s) q) / l) ^ 3 := by ring
            _ ≤ valueTailCost greenCost * (gridMass * τ b) / (3 / 4 * separation b) ^ 3 := by
                have hmass := gridAmplitude_mass (t := τ b * s) (e := e) (Q := Q) hb' hd (η_pos hb' γ) hG hi
                gcongr
                exact hfar.trans (le_add_of_nonneg_left hrad.le)
            _ = gridOtherCost * b ^ (-farDecay) := by rw [← far_exponent hb', gridOtherCost]; ring
      _ = ((I.erase p).card : ℝ) * (gridOtherCost * b ^ (-farDecay)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 47 * gridOtherCost * b ^ (-farDecay) := by rw [mul_assoc (47 : ℝ)]; gcongr
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity), ← U_peak hb', mul_left_comm]
  gcongr
  have h₁ : ‖gridCopyWave l Q d b (η b γ) e G z K X (τ b * s) p x‖ ≤
      ‖w x‖ + ‖w x - gridCopyWave l Q d b (η b γ) e G z K X (τ b * s) p x‖ := by
    simpa using norm_sub_le (w x) (w x - gridCopyWave l Q d b (η b γ) e G z K X (τ b * s) p x)
  have h₂ : ‖w x‖ ≤ ‖(u + w) x‖ + ‖u x‖ := by simpa [Pi.add_apply] using norm_sub_le (u x + w x) (u x)
  linarith [hA.trans (le_abs_self _), hu x]

end

/-!
## Grid Residual

Advance in one step from the post-time-correction equation by adding the full grid pulse family. Both gated and ungated corrections require only a total budget for the prior residual plus low-pass point forces.
-/

section

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}
    {V : Velocity} {v y U w : Slice} {F H M : Residual} {ℓ ν : ℝ}
    {R T : TensorField} {A₀ S₀ A₁ S₁ A₂ S₂ A₃ S₃ A₄ S₄ : ℝ}

variable [CriticalNS.Scale.Exponents]

@[expose] def gridForcePrice (Q l b a M U A₀ A₁ : ℝ) :=
  A₀ + A₁ + (1 + lowMass) * switchBudget U + 48 * gridLaplaceCost Q +
    defectPrice (M / CV) a (gridRadiusUpper Q) (gridProfileLog l b Q) /
      gridRadiusLower Q * b ^ (-selfForceDecay)

@[expose] def gridStressPrice (Q l b a M U ℓ S₀ S₁ : ℝ) :=
  S₀ + S₁ + (5 / 2 + lowMoment) * switchBudget U * ℓ + 48 * gridGradientCost Q * b⁻¹ +
    defectPrice (M / CV) a (gridRadiusUpper Q) (gridProfileLog l b Q) * b ^ (-selfStressDecay)

theorem gridWave_step {N c : ℝ}
    (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ a / b)
    (hd : ∀ k, b ^ (-γ₂) ≤ d k) (hK : K.rOut ≤ 1 / b ^ 4)
    (hs : 100 * (a * gridRadiusUpper Q) ≤ b ^ (2 - γ₂ / 3))
    (hgap : 4 * gridRadiusUpper Q ≤ b ^ (1 - separationExp - γ₂ / 3))
    (hℓ : b ^ (-γ₂) ≤ ℓ) (hh : 0 < ℓ / l⁻¹)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10)
    (hc : 0 ≤ c) (hL : ∀ j : ↥J, LipschitzWith (c / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1)))
    (hmove : ∀ i ∈ openOrbits b z t,
      dist (gridCenter l⁻¹ Q d b m e G z i t) (X i t) ≤ ℓ + separation b)
    (hn : (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i t)) ≤ N)
    (hu : SmoothSlice (V t)) (hv : SmoothSlice v) (hy : SmoothSlice y)
    (hU : SmoothSlice U) (hH : StepEquation l⁻¹ (√b)⁻¹ (V t + v + y) U H)
    (hp : DualPrice l⁻¹ (H +
      lowResidual hh (impulseSum (fun j : ↥J => rawCell l⁻¹ b Q m d e G j) z t)) A₀ S₀)
    (hMix : StressPrice l⁻¹ (gridMixStress l Q d b m e G z K X t (V t) v y) S₁ A₁) :
    let w := gridWave l Q d b m e G z K X t
    ∃ B : Residual, StepEquation l⁻¹ (√b)⁻¹ (V t + v + y + w)
        (U + leray (gridWaveRate l Q d b m e G z K X V t)) B ∧
      DualPrice l⁻¹ B (gridForcePrice Q l b a N c A₀ A₁) (gridStressPrice Q l b a N c ℓ S₀ S₁) := by
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (by positivity : (0 : ℝ) < b ^ (-γ₂)).trans_le (hd k)
  have hk := kernel_radius_le_one hb hK
  have hsmall (i : GridIndex J) (hi : i ∈ selectedOrbits z) :
      l * gridRadius Q d b z i ≤ 1 / 100 :=
    gridRadius_small hb hl hl' γ₂_nonneg hd hs hi
  have h₀ (i) (hi : i ∈ openOrbits b z t) : l * gridRadius Q d b z i * K.rOut < 1 / 2 ∧
      l * gridRadius Q d b z i * (1 + K.rOut) < 1 / 2 := by
    have hi' := (mem_openOrbits.mp hi).1
    constructor <;> nlinarith [mul_pos hl (gridRadius_pos hb' hd' Q hi'), hsmall i hi']
  have h₁ := fun i hi => (h₀ i hi).1
  have hw := gridWave_smooth (X := X) (m := m) (e := e) (G := G) hb' hl hd' h₁
  have hS := gridCopySource_smooth (X := X) (m := m) (e := e) (G := G) hb' hl hd' h₁
  have hν := gridWave_viscosity hb' hl hd' hk (fun i hi =>
    hsmall i (mem_openOrbits.mp (activeOrbits_subset hi)).1) hm hG hw
  have hT := gridSelfStress_price (X := X) hb hl hl' hK γ₂_nonneg hd hs hn
    selfStressDecay_le_eight (by scale_lp)
  rw [show (1 : ℝ) - selfStressDecay = -selfForceDecay by scale_lp] at hT
  obtain ⟨hforce, hstress⟩ := gridModulation_placement hb hl hd hk hgap
    (fun i hi => (h₀ i hi).2) hℓ hh hS hc hL hmove
  have hs₀ := switchBudget_nonneg hc
  have hs₃ : 0 < ℓ := (by positivity : (0 : ℝ) < b ^ (-γ₂)).trans_le hℓ
  have hM : DualPrice l⁻¹ (gridModulation l Q d b m e G z K X t hh hS)
      ((1 + lowMass) * switchBudget c) ((5 / 2 + lowMoment) * switchBudget c * ℓ) :=
    ⟨hforce, hstress.trans (ENNReal.ofReal_le_ofReal (gridModulation_price hb hℓ hc)),
      by positivity, by positivity⟩
  let g := impulseSum (fun j : ↥J => rawCell l⁻¹ b Q m d e G j) z t
  let P := sliceResidual l⁻¹ (momentum_smooth (hu.add hv) hU l⁻¹ (√b)⁻¹)
  have hP : StepEquation l⁻¹ (√b)⁻¹ (V t + v) U P := fun _ => rfl
  have hz : SmoothSlice (0 : Slice) := fun _ => contDiff_const
  have hR (φ : SpatialTest) : boxPair l⁻¹ φ (rawMomentum l⁻¹ (√b)⁻¹ (V t + v) y 0) =
      -lowResidual hh 0 φ - lowResidual hh g φ + (H - P + lowResidual hh g) φ := by
    have hm_eq := momentum_update l⁻¹ (√b)⁻¹ (hu.add hv) hy U 0
    rw [add_zero] at hm_eq
    have hzero : lowResidual hh 0 = 0 := rfl
    rw [hzero, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.sub_apply, hH φ, hP φ, hm_eq,
      boxPair_add _ _ (momentum_smooth (hu.add hv) hU _ _)
        (smooth_rawMomentum (hu.add hv) hy hz _ _)]
    ring
  have ha := gridWave_assemble (X := X) hb' hl hd' h₁ hh hu hv hy hU hz hP hR
  dsimp only at ha
  have he : P - lowResidual hh 0 + (H - P + lowResidual hh g) = H + lowResidual hh g := by
    change P - 0 + (H - P + lowResidual hh g) = _; abel
  rw [add_zero, he] at ha
  exact ⟨_, ha, (((hp.add (.of_stress (inv_pos.mpr hl) hMix)).add hM).sub hν).add
    (.of_stress (inv_pos.mpr hl) hT)⟩

end

/-!
## Grid Layer

Radius variation from the active-window midpoint to the current instant consumes at most 3/40 of a layer width, leaving 117/40 layer widths available between layers 7 and 10.
-/

section

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s l : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {V : Velocity}
    {i : GridIndex J} {n : ℕ} {E : ℝ → ℝ} {a c : ℝ} {H : ℝ≥0}

private theorem grid_window_clearance [CriticalNS.Scale.Exponents]
    (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith H E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a)
    (hw : windowRate H b a γ₁ < zeta n / 20)
    (ht : t ∈ gridWindow b i) (hact : 6 * η b γ₁ ≤ energyTime E b a t) :
    let R := shellRadius E c b a
    layer n (R (midpoint b i.1)) 7 + 117 / 40 * (zeta n * R t) < layer n (R t) 10 := by
  have hτ := τ_pos hb
  have h := active_window he hK hc hb ha hw (I := wide b i.1)
    (fun s hs u hu => (wide_diam _ s hs u hu).trans (by linarith)) ⟨t, ht, hact⟩
  have hm := layer_moving (shellRadius_pos he hc hb ha (h.1 t ht).le)
    (by norm_num : (0 : ℝ) ≤ 7) (by norm_num) (h.2 _ (midpoint_mem_wide hb i.1) _ ht)
  unfold layer at hm ⊢
  linarith

/-!
## Grid Window Layer

Deduce vanishing of all amplitudes at low-energy times from the realized nominal energy, and account for radius margins and displacements along moving time windows.
-/

@[expose] def travelBudget (Q : ℝ) := 4 * gridHeight Q / 3 + 3 + 2 * gridRadiusUpper Q

section

variable {k : ℕ} {T : ℝ} {v : Velocity}
variable [CriticalNS.Scale.Exponents]

theorem SupportedOptions.low_amplitude
    {d : Fin (k + 1) → ℝ} {z : ↥(timeCells (T / spacing b a)) → OptionSpace (Fin (k + 1))}
    (hz : SupportedOptions (energyAt E b a) z) (hb : 0 < b) (ha : 0 < a) (hd : ∀ i, 0 < d i)
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T - 1) (hη : η b γ₁ ≤ 1 / 16)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ (1 / 4) * |s - t|)
    (hg : ∀ s, gap (E s) a (energy v s))
    (ht : energyTime E b a t ≤ 6 * η b γ₁) (Q : ℝ) (i : GridIndex (timeCells (T / spacing b a))) :
    gridAmplitude Q d b (η b γ₁) (energyAt E b a) (gapAt E v b a) z i t = 0 := by
  rw [energyTime_eq E hb ha] at ht
  have hh := hz.nominal (s := t / τ b) hb ha hd Q hT hη he (hg _)
  rw [Energy.target_zero (η_pos hb _) ht, sq, zero_mul, mul_div_cancel₀ _ (τ_pos hb).ne'] at hh
  exact gridAmplitude_of_zero_nominal hb hd hh i

private theorem travelBudget_bound {y : Vec} {M ℓ : ℝ} (hb : 1 ≤ b)
    (hd : ∀ k, b ^ (-γ₂) ≤ d k) (hk : K.rOut ≤ 1)
    (hi : i ∈ selectedOrbits z) (ht : t ∈ gridWindow b i)
    (hℓ : ℓ ≤ 2 * η b γ₂) (hy : ‖y‖ ≤ ℓ) (hm : 0 ≤ M)
    (hM : 4 * τ b / 3 * M ≤ separation b) :
    4 * gridHeight Q / 3 + ‖y‖ + M * (t - gridStart b i) + gridRadius Q d b z i * (1 + K.rOut)
      ≤ travelBudget Q := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hd₀ : ∀ k, 0 < d k := fun k => (by positivity : (0 : ℝ) < b ^ (-γ₂)).trans_le (hd k)
  have h₁ : gridRadius Q d b z i ≤ gridRadiusUpper Q :=
    (gridRadius_upper hb γ₂_pos.le hd hi).trans
      (mul_le_of_le_one_right (by positivity) (by scale_rpow_le hb))
  have h₂ : gridRadius Q d b z i * (1 + K.rOut) ≤ gridRadius Q d b z i * 2 := by
    have := (gridRadius_pos hb₀ hd₀ Q hi).le; gcongr; linarith
  have h₃ : M * (t - gridStart b i) ≤ separation b := by
    calc M * (t - gridStart b i) = (t - gridStart b i) * M := mul_comm _ _
      _ ≤ 4 * τ b / 3 * M := by
          gcongr
          exact (le_abs_self _).trans (wide_diam _ _ ht _ (left_mem_Icc.mpr (gridEdge_order hb₀ i)))
      _ ≤ separation b := hM
  have h₄ : separation b ≤ 1 := by unfold separation; scale_rpow_le hb
  unfold travelBudget
  linarith [η_le_one hb γ₂_pos.le]

variable (pace : Pace)

theorem travelBudget_eventual {d₀ : ℝ} (he : ∀ t, 0 ≤ E t) (H : ℝ≥0)
    (hc : 0 < c) (hd : 0 < d₀) (Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let b := pace.B N n
      let a := pace.δ d₀ γ₁ N n
      windowRate H b a γ₁ < zeta n / 20 ∧
      ∀ t, 2 * η b γ₁ ≤ energyTime E b a t →
        travelBudget Q ≤ 117 / 40 * (zeta n * shellRadius E c b a t) := by
  have htb : 0 < travelBudget Q := by unfold travelBudget; positivity
  filter_upwards [eventually_window_rate (pace := pace) H hd γ₁_pos.le (by scale_lp),
    eventually_radius_gain (pace := pace) he hc hd γ₁_pos.le radiusExp_pos htb.le] with N hw hr
  intro n b a
  refine ⟨hw n, fun t ht => ?_⟩
  have h := hr n t ht
  rw [Real.rpow_zero, mul_one] at h
  exact h.le.trans (le_mul_of_one_le_left (htb.trans h).le (by norm_num))

end

/-!
## Grid Source Fixed

Connect realized amplitudes and support control to the point-force identity. All amplitudes vanish when energy is too low; when nonzero, point forces inside layer 10 are preserved under layer-13 tests.
-/

section

variable {C : ℝ} {v : Velocity}
variable [CriticalNS.Scale.Exponents]

theorem gridAmplitude_uniform (hb : 0 < b) (ha : 0 < a) (hd : ∀ i, 0 < d i)
    (hη : η b γ₁ ≤ 1 / 16) (hg : ∀ s, gap (E s) a (energy v s))
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ √(η b γ₁) * |s - t|)
    (h₀ : ∀ s t, |gapAt E v b a s - gapAt E v b a t| ≤ (1 / 4 + 4 * C) * |s - t|)
    (Q : ℝ) (z : ↥J → OptionSpace ι) (i : GridIndex J) :
    LipschitzWith (max primaryPeak (amplitudePrice C) / τ b ^ 2).toNNReal
      (gridAmplitude Q d b (η b γ₁) (energyAt E b a) (gapAt E v b a) z i) := by
  refine gridAmplitude_lip hb hd (le_max_left _ _) (fun j => ?_) i
  exact (cellAmp_uniform hd hb ha hη hg he h₀ Q j (kind (z j).1)).weaken
    (Real.toNNReal_mono (by gcongr; exact le_max_right _ _))

theorem grid_source_fixed (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith H E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hD : 0 < D)
    (hw : windowRate H b a γ₁ < zeta n / 20)
    (hd : ∀ k, 0 < d k) (hG : ∀ s, G s ≤ 10)
    (hA : ∀ i, ContinuousOn (gridAmplitude Q d b (η b γ₁) e G z i) (gridWindow b i))
    (hlow : energyTime E b a t ≤ 6 * η b γ₁ →
      ∀ i, gridAmplitude Q d b (η b γ₁) e G z i t = 0)
    (hbase : ∀ j : ↥J, D * flatDist (anchor (z j).1) 0 ≤
      layer n (shellRadius E c b a (midpoint b j)) 7)
    (hbudget : 2 * η b γ₁ ≤ energyTime E b a t →
      travelBudget Q ≤ 117 / 40 * (zeta n * shellRadius E c b a t))
    (hR : 0 < extendedRadius E c b a (η b γ₁) t)
    (hr : extendedRadius E c b a (η b γ₁) t ≤ D / 40) :
    let μ := impulseSum (fun j : ↥J => rawCell D b Q (η b γ₁) d e G j) z t
    gatedLayer n hR hr (gateTime E b a (η b γ₁) t) μ = μ := by
  refine impulseSum_fixed hb hd hR hr fun i hi hne => ?_
  have hη := η_pos hb γ₁
  have hact : 6 * η b γ₁ < energyTime E b a t := lt_of_not_ge fun h => hne (hlow h i)
  refine ⟨switch_one hη (by linarith), ?_⟩
  rw [extendedRadius_eq ha (by linarith : η b γ₁ ≤ energyTime E b a t), le_div_iff₀ hD, mul_comm]
  have htr := (physical_center_le hD _).trans
    (gridCenter_norm hD hb hd hη hG (hA i) (mem_openOrbits.mp hi).2)
  have hwin := grid_window_clearance he hK hc hb ha hw (mem_openOrbits.mp hi).2 hact.le
  have hbud := hbudget (by linarith)
  have hbase_i := hbase i.1
  unfold travelBudget at hbud
  dsimp only at hwin
  linarith [gridRadiusUpper_pos Q]

theorem grid_input_local {y : GridIndex J → Vec} {M ℓ : ℝ}
    (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith H E)
    (hc : 0 < c) (hb : 1 ≤ b) (ha : 0 < a) (hD : 0 < D)
    (hw : windowRate H b a γ₁ < zeta n / 20)
    (hd : ∀ k, b ^ (-γ₂) ≤ d k) (hG : ∀ s, G s ≤ 10)
    (hA : ∀ i, ContinuousOn (gridAmplitude Q d b (η b γ₁) e G z i) (gridWindow b i))
    (hlow : energyTime E b a t ≤ 6 * η b γ₁ →
      ∀ i, gridAmplitude Q d b (η b γ₁) e G z i t = 0)
    (hbase : ∀ j : ↥J, D * flatDist (anchor (z j).1) 0 ≤
      layer n (shellRadius E c b a (midpoint b j)) 7)
    (hbudget : 2 * η b γ₁ ≤ energyTime E b a t →
      travelBudget Q ≤ 117 / 40 * (zeta n * shellRadius E c b a t))
    (hk : K.rOut ≤ 1)
    (hinv : ∀ g y, K.normed volume (rotate g y) = K.normed volume y)
    (hℓ : ℓ ≤ 2 * η b γ₂) (hy : ∀ i ∈ selectedOrbits z, ‖y i‖ ≤ ℓ)
    (hm : 0 ≤ M) (hM : 4 * τ b / 3 * M ≤ separation b)
    (hX : ∀ i ∈ selectedOrbits z,
      X i (gridStart b i) = gridCenter D Q d b (η b γ₁) e G z i (gridStart b i) + y i ∧
      CenterMotion D⁻¹ (gridWindow b i) V (gridAmplitude Q d b (η b γ₁) e G z i) (gridDir z i) (X i))
    (hv : ∀ i ∈ selectedOrbits z, ∀ u ∈ gridWindow b i, ‖V u (scaledWrap D⁻¹ (X i u))‖ ≤ M) :
    let w := gridWaveInput D⁻¹ Q d b (η b γ₁) e G z K X t
    (energyTime E b a t ≤ 6 * η b γ₁ → w = 0) ∧ Equivariant w ∧
      ∀ x, layer n (shellRadius E c b a t) 10 / D < flatDist x 0 → w x = 0 := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hη := η_pos hb₀ γ₁
  have hd₀ : ∀ k, 0 < d k := fun k => (by positivity : (0 : ℝ) < b ^ (-γ₂)).trans_le (hd k)
  refine ⟨fun ht => by funext x; simp [gridWaveInput, pulseOrbit, hlow ht],
    gridWaveInput_equivariant hinv, gridWaveInput_outside hb₀ (inv_pos.mpr hD) hd₀ hinv ?_⟩
  intro i hi hne
  obtain ⟨hs, ht⟩ := mem_openOrbits.mp hi
  have hact : 6 * η b γ₁ < energyTime E b a t := lt_of_not_ge fun h => hne (hlow h i)
  have htr : D * flatDist (scaledWrap D⁻¹ (X i t)) 0 ≤
      D * flatDist (anchor (z i.1).1) 0 + 4 * gridHeight Q / 3 + ‖y i‖ + M * (t - gridStart b i) :=
    (physical_center_le hD _).trans
      (((hX i hs).2.radius (gridCenter_motion (hA i) D) (hX i hs).1 (hv i hs) ht).trans
        (by gcongr; exact gridCenter_norm hD hb₀ hd₀ hη hG (hA i) ht))
  have hwin := grid_window_clearance he hK hc hb₀ ha hw ht hact.le
  have hbud := (travelBudget_bound hb hd hk hs ht hℓ (hy i hs) hm hM).trans (hbudget (by linarith))
  have hbase_i := hbase i.1
  rw [le_div_iff₀ hD, mul_comm, mul_add, ← mul_assoc D, ← mul_assoc D, mul_inv_cancel₀ hD.ne', one_mul]
  dsimp only at hwin
  linarith

end

end

/-!
## Moving Trace

Extend the localized preimage of the correction field from the selection interval to the whole real line. Both endpoints of the orbit grid already lie outside the time support of the energy, where the gate vanishes.
-/

section

variable {n : ℕ} {E : ℝ → ℝ} {b a c D q t α β σ T : ℝ}
    {W Y Z H : Velocity} {R' : ℝ → ℝ} {ψ : ℝ → Torus → ℝ}

theorem energyTime_external (hb : 0 < b) (ha : 0 < a)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T - 1)
    (hwin : Icc (-gridEnd b (T / spacing b a)) (gridEnd b (T / spacing b a)) ⊆ Icc α β)
    (ht : t ∉ Ioo α β) : energyTime E b a t = 0 := by
  by_contra h
  have hinside : |t| < gridEnd b (T / spacing b a) := by
    rw [energyTime_eq E hb ha, energyAt] at h
    have hn : E (spacing b a * (t / τ b)) ≠ 0 := fun h₀ => by rw [h₀, zero_div] at h; contradiction
    have hp := spacing_pos hb ha
    have hτ := τ_pos hb
    have hu := hT _ hn
    rw [abs_mul, abs_of_pos hp] at hu
    have hh : |t / τ b| ≤ T / spacing b a := (le_div_iff₀ hp).mpr (by linarith)
    rw [abs_div, abs_of_pos hτ] at hh
    unfold gridEnd
    exact (div_lt_iff₀' hτ).mp (by linarith : |t| / τ b < T / spacing b a + 4)
  obtain ⟨hl, hr⟩ := abs_lt.mp hinside
  exact ht ⟨lt_of_le_of_lt (hwin (left_mem_Icc.mpr (hl.trans hr).le)).1 hl,
    lt_of_lt_of_le hr (hwin (right_mem_Icc.mpr (hl.trans hr).le)).2⟩

theorem equivariant_null : Equivariant 0 := fun _ _ => by simp

variable [CriticalNS.Scale.Exponents]

variable (m : MovingCut α β σ (relativeRadius D (extendedRadius E c b a q)) R'
    (layerGate n D 13 17 (extendedRadius E c b a q) (gateTime E b a q)) ψ)
include m

theorem localInput_quiet (hq : 0 < q)
    (hR : 0 < extendedRadius E c b a q t) (hr : extendedRadius E c b a q t ≤ D / 40)
    (Z : Velocity) (ht : energyTime E b a t ≤ 2 * q) :
    m.localInput Z t = 0 := by
  rw [m.localInput_layer Z hR hr, (gateTime_off hq ht).1, zero_smul]

theorem localInput_equivariant (ht : t ∈ Icc α β) (hz : Equivariant (Z t)) :
    Equivariant (m.localInput Z t) :=
  unitLocal_equivariant (m.pos t) (m.smooth t ht)
    (fun _ _ => by simp only [layerGate, layerCut, cutoff_act]) hz

omit m in
structure LayerTrace (n : ℕ) (E : ℝ → ℝ) (c b a D k q : ℝ) (W Y : Velocity) : Prop where
  trace : GlobalTrace W Y
  localAt : ∀ t, (energyTime E b a t ≤ q → W t = 0) ∧ Equivariant (W t) ∧
    ∀ x, layer n (shellRadius E c b a t) k / D < flatDist x 0 → W t x = 0

theorem localInput_trace (hb : 0 < b) (ha : 0 < a) (hq : 0 < q)
    (hR : ∀ t, 0 < extendedRadius E c b a q t) (hr : ∀ t, extendedRadius E c b a q t ≤ D / 40)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T - 1)
    (hwin : Icc (-gridEnd b (T / spacing b a)) (gridEnd b (T / spacing b a)) ⊆ Icc α β)
    (hab : α ≤ β) (h : TimeTrace Z H α β) (hz : ∀ t ∈ Icc α β, Equivariant (Z t)) :
    LayerTrace n E c b a D 17 (2 * q) (m.localInput Z) (extendZero α β (m.slope Z H)) := by
  have hzero (t : ℝ) (ht : t ∉ Ioo α β) : m.localInput Z t = 0 :=
    localInput_quiet m hq (hR t) (hr t) Z ((energyTime_external hb ha hT hwin ht).trans_le (by positivity))
  have he : extendZero α β (m.localInput Z) = m.localInput Z := by
    funext t
    by_cases ht : t ∈ Icc α β
    · exact extendZero_on ht _
    · exact (extendZero_off ht _).trans (hzero t fun h' => ht (Ioo_subset_Icc_self h')).symm
  have hglob : GlobalTrace (m.localInput Z) (extendZero α β (m.slope Z H)) := by
    have h' := (h.localize m).extend hab (hzero α (by simp)) (hzero β (by simp))
    rwa [he] at h'
  refine ⟨hglob, fun t => ⟨localInput_quiet m hq (hR t) (hr t) Z, ?_, fun x hx => ?_⟩⟩
  · by_cases hm : t ∈ Icc α β
    · exact localInput_equivariant m hm (hz t hm)
    · rw [hzero t fun hv => hm (Ioo_subset_Icc_self hv)]; exact equivariant_null
  · rcases le_or_gt (energyTime E b a t) (2 * q) with ht | ht
    · rw [localInput_quiet m hq (hR t) (hr t) Z ht]; rfl
    · have hd : 0 < D := by linarith [hR t, hr t]
      rw [← extendedRadius_eq ha (by linarith : q ≤ energyTime E b a t) c] at hx
      rw [m.localInput_layer Z (hR t) (hr t), Pi.smul_apply,
        unitLocal_outside (m.pos t)
          (layer_bounds n (hR t) hd (by norm_num : (0 : ℝ) ≤ 17) (by norm_num)).1
          (layer_small n (hR t) (hr t) (by norm_num) (by norm_num))
          (layerCut_outside n (hR t) hd (by norm_num)) _ x hx, smul_zero]

end

/-!
## Layer Trace

Layerwise support of the inductive preimage. Radii are used only on the preimage; the projected velocity retains equivariance while allowing nonlocal tails.
-/

section

variable [CriticalNS.Scale.Exponents]
variable {n : ℕ} {E : ℝ → ℝ} {b a c l D q r t k j : ℝ}
    {W Y Z H V : Velocity} {F : ℝ → Residual}

theorem LayerTrace.mono (h : LayerTrace n E c b a D k q W Y)
    (hc : 0 ≤ c) (hb : 0 < b) (ha : 0 < a) (hD : 0 < D) (hkj : k ≤ j) (hr : r ≤ q) :
    LayerTrace n E c b a D j r W Y := by
  refine ⟨h.trace, fun t => ?_⟩
  obtain ⟨hz, he, hl⟩ := h.localAt t
  have hlayer : layer n (shellRadius E c b a t) k ≤ layer n (shellRadius E c b a t) j := by
    rcases (shellRadius_nonneg hc hb ha E t).eq_or_lt with hR | hR
    · rw [← hR]; simp [layer]
    · exact (layer_strict n hR).monotone hkj
  exact ⟨fun ht => hz (ht.trans hr), he, fun x hx => hl x (lt_of_le_of_lt (by gcongr) hx)⟩

theorem LayerTrace.add (h : LayerTrace n E c b a D k q W Y)
    (g : LayerTrace n E c b a D k q Z H) :
    LayerTrace n E c b a D k q (W + Z) (Y + H) := by
  refine ⟨h.trace.add g.trace, fun t => ?_⟩
  obtain ⟨hz, he, hl⟩ := h.localAt t
  obtain ⟨gz, ge, gl⟩ := g.localAt t
  exact ⟨fun ht => by rw [Pi.add_apply, hz ht, gz ht, zero_add], gridEquivariant_add he ge,
    fun x hx => by rw [Pi.add_apply, Pi.add_apply, hl x hx, gl x hx, zero_add]⟩

private theorem LocatedInput.next_layer {P M : Velocity} (h : LocatedInput n E c a W Y)
    (hb : 0 < b) (hl : 0 < l) (he : b * l = a) (hc : 0 ≤ c) (hq : 0 < q) (hsmall : 2 * q ≤ 2)
    (hz : LayerTrace n E c b a (1 / l) 17 (2 * q) Z H)
    (hw : LayerTrace n E c b a (1 / l) 10 (6 * q) P M) :
    LayerTrace n E c b a (1 / l) 17 (2 * q)
      (rescaledVelocity b l W + Z + P) (rescaledSlope b l Y + H + M) := by
  subst a
  have ha := mul_pos hb hl
  have hd := one_div_pos.mpr hl
  have hres : LayerTrace n E c b (b * l) (1 / l) 0 2
      (rescaledVelocity b l W) (rescaledSlope b l Y) := by
    refine ⟨h.trace.rescale hb hl, fun t => ⟨?_, equivariant_scale (h.equiv _) _, fun x hx => ?_⟩⟩
    · intro ht; rw [rescaledVelocity, h.quiet _ ((quiet_physical hb hl t E 2).mp ht), smul_zero]
    · rw [layer_zero, radius_physical hb hl] at hx
      rw [rescaledVelocity, Pi.smul_apply, h.outside _ _ hx, smul_zero]
  exact ((hres.mono hc hb ha hd (by norm_num) hsmall).add hz).add
    (hw.mono hc hb ha hd (by norm_num) (by linarith))

end

/-!
## Trace Equation

Equations on the selection interval yield the full-time equation. Set the residual to zero on the exceptional set of the time slope, and use the actual action of momentum on divergence-free tests at full-measure times.
-/

section

variable {n : ℕ} {E : ℝ → ℝ} {b a c l D q r t k j : ℝ}
    {W Y Z H V : Velocity} {F : ℝ → Residual}

open Classical in
@[expose] def momentumResidual (D ν : ℝ) (u y : Slice) : Residual :=
  if h : SmoothSlice (momentum D ν u y) then sliceResidual D h else 0

private theorem StepEquation.residual_eq {ν : ℝ} {u y : Slice} {R : Residual}
    (h : StepEquation D ν u y R) (hu : SmoothSlice u) (hy : SmoothSlice y) :
    momentumResidual D ν u y = R := by
  rw [momentumResidual, dite_eq_left (momentum_smooth hu hy D ν)]
  ext φ; exact (h φ).symm

@[expose] def traceResidual (D ν : ℝ) (W Y : Velocity) (t : ℝ) :=
  momentumResidual D ν (projectVelocity W t) (projectVelocity Y t)

theorem LayerTrace.exterior [CriticalNS.Scale.Exponents]
    (h : LayerTrace n E c b a D k q W Y) (ν : ℝ) :
    ∀ᵐ t, energyTime E b a t ≤ q → traceResidual D ν W Y t = 0 := by
  filter_upwards [h.trace.derivative, ae_zero_epochs (E := Vec) {t | energyTime E b a t ≤ q},
    h.trace.leray.slope] with t hd hz hs ht
  have hy : Y t = 0 := funext fun x => hz ht _ _ (fun s hs => congrFun ((h.localAt s).1 hs) x) (hd x)
  have he : StepEquation D ν (projectVelocity W t) (projectVelocity Y t) 0 := by
    rw [projectVelocity, projectVelocity, (h.localAt t).1 ht, hy, leray_null]
    exact StepEquation.null D ν
  exact he.residual_eq (h.trace.leray.smooth t) hs

private theorem LayerTrace.transfer [CriticalNS.Scale.Exponents] {ν α β T : ℝ}
    (h : LayerTrace n E c b a D k q W Y)
    (hb : 0 < b) (ha : 0 < a) (hq : 0 ≤ q) {P : Residual → Prop} (h₀ : P 0)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T - 1)
    (hwin : Icc (-gridEnd b (T / spacing b a)) (gridEnd b (T / spacing b a)) ⊆ Icc α β)
    (he : ∀ᵐ t ∂volume.restrict (Icc α β), ∃ R,
      StepEquation D ν (projectVelocity W t) (projectVelocity Y t) R ∧ P R) :
    ∀ᵐ t, StepEquation D ν (projectVelocity W t) (projectVelocity Y t) (traceResidual D ν W Y t) ∧
      P (traceResidual D ν W Y t) := by
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp he, h.trace.leray.slope, h.exterior ν]
    with t ht hy hx
  have hv : SmoothSlice (projectVelocity W t) := h.trace.leray.smooth t
  change SmoothSlice (projectVelocity Y t) at hy
  have heq : StepEquation D ν (projectVelocity W t) (projectVelocity Y t) (traceResidual D ν W Y t) :=
    fun φ => by rw [traceResidual, momentumResidual, dite_eq_left (momentum_smooth hv hy D ν)]; rfl
  refine ⟨heq, ?_⟩
  by_cases hm : t ∈ Icc α β
  · obtain ⟨R, hR, hp⟩ := ht hm
    rw [traceResidual, hR.residual_eq hv hy]; exact hp
  · rw [hx ((energyTime_external hb ha hT hwin fun h' => hm (Ioo_subset_Icc_self h')).trans_le hq)]
    exact h₀

section

variable {ν α β T A S : ℝ} {u y : Slice} {R : Residual}
variable [CriticalNS.Scale.Exponents]

theorem LayerTrace.equation (h : LayerTrace n E c b a D k q W Y)
    (hb : 0 < b) (ha : 0 < a) (hq : 0 ≤ q) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T - 1)
    (hwin : Icc (-gridEnd b (T / spacing b a)) (gridEnd b (T / spacing b a)) ⊆ Icc α β)
    (he : ∀ᵐ t ∂volume.restrict (Icc α β), ∃ R,
      StepEquation D ν (projectVelocity W t) (projectVelocity Y t) R ∧ DualPrice D R A S) :
    ∀ᵐ t, StepEquation D ν (projectVelocity W t) (projectVelocity Y t) (traceResidual D ν W Y t) ∧
      DualPrice D (traceResidual D ν W Y t) A S :=
  h.transfer hb ha hq ((DualPrice.zero D).mono hA hS) hT hwin he

end

/-!
## Restore Trace

Return from normalized single-step coordinates to physical coordinates; the time slope accounts for both amplitude and time scaling factors.
-/

@[expose] def restoreVelocity (b l : ℝ) := pullVelocity (timeUnit b l)⁻¹ (U b l)
@[expose] def restoreSlope (b l : ℝ) := pullVelocity (timeUnit b l)⁻¹ (U b l * (timeUnit b l)⁻¹)
@[expose] def restoreResidual (b l : ℝ) (F : ℝ → Residual) (s : ℝ) :=
  b • F ((timeUnit b l)⁻¹ * s)

theorem trace_restored (h : GlobalTrace W Y) (hb : 0 < b) (hl : 0 < l) :
    GlobalTrace (restoreVelocity b l W) (restoreSlope b l Y) :=
  h.pull (inv_pos.mpr (timeUnit_pos hb hl)) (U b l)

private theorem restore_project (h : ∀ t, SmoothSlice (W t)) (b l : ℝ) :
    projectVelocity (restoreVelocity b l W) = restoreVelocity b l (projectVelocity W) :=
  funext fun _ => leray_smul (h _) _

theorem rescale_restore (hb : 0 < b) (hl : 0 < l) (V : Velocity) :
    rescaledVelocity b l (restoreVelocity b l V) = V := by
  funext t
  rw [rescaledVelocity, restoreVelocity, pullVelocity, inv_mul_cancel_left₀ (timeUnit_pos hb hl).ne',
    inv_smul_smul₀ (U_pos hb hl).ne']

theorem restore_add (b l : ℝ) (V W : Velocity) :
    restoreVelocity b l (V + W) = restoreVelocity b l V + restoreVelocity b l W :=
  funext fun _ => by simp only [restoreVelocity, pullVelocity, Pi.add_apply, smul_add]

/-!
## Restore Equation

Inverse rescaling of the physical equation and exact conversion of energy and Laplacian mass.
-/

private theorem restore_equation (h : GlobalTrace W Y) (hb : 0 < b) (hl : 0 < l)
    (he : ∀ᵐ t, StepEquation (1 / l) (√b)⁻¹ (projectVelocity W t) (projectVelocity Y t) (F t)) :
    ∀ᵐ s, StepEquation 1 1 (projectVelocity (restoreVelocity b l W) s)
      (projectVelocity (restoreSlope b l Y) s) (restoreResidual b l F s) := by
  have ht := timeUnit_pos hb hl
  have hu := U_pos hb hl
  filter_upwards [ae_pull_time (inv_pos.mpr ht) he, ae_pull_time (inv_pos.mpr ht) h.slope] with s hs hy
  have hv := (trace_restored h hb hl).smooth s
  apply (StepEquation.rescale_iff hb hl (smooth_leray hv) (divergenceX_leray hv)).mp
  rw [show leray (restoreVelocity b l W s) = restoreVelocity b l (projectVelocity W) s from
    congrFun (restore_project h.smooth b l) s, show projectVelocity (restoreSlope b l Y) s =
      restoreSlope b l (projectVelocity Y) s from leray_smul hy _,
    restoreVelocity, restoreSlope, pullVelocity, pullVelocity, restoreResidual,
    inv_smul_smul₀ hu.ne', inv_smul_smul₀ hb.ne', smul_smul,
    show (U b l)⁻¹ * timeUnit b l * (U b l * (timeUnit b l)⁻¹) = 1 by field_simp, one_smul]
  exact hs

private theorem restore_laplace (h : ∀ t, SmoothSlice (V t)) (hb : 0 < b) (hl : 0 < l) (s : ℝ) :
    (∫ x, ‖laplacianSlice (restoreVelocity b l V s) x‖ ∂dx) =
      √b * ((1 / l) * ∫ x, ‖laplacianSlice (V ((timeUnit b l)⁻¹ * s)) x‖ ∂dx) := by
  simp only [restoreVelocity, pullVelocity, laplacianSlice_smul (h _), Pi.smul_apply, norm_smul,
    Real.norm_of_nonneg (U_pos hb hl).le, integral_const_mul]
  rw [U, div_eq_mul_inv, one_div, mul_assoc]

/-!
## Restore Bounds

Estimate momentum, energy, and Laplacian only on the selection interval. Outside it, vanishing follows from support, and the full-measure set is rescaled jointly to physical time.
-/

section

variable {α β T b' a' : ℝ}
variable [CriticalNS.Scale.Exponents]

theorem LayerTrace.bounds (h : LayerTrace n E c b a (1 / l) k q W Y)
    (hb : 0 < b) (hl : 0 < l) (he : b * l = a) (hq : 0 ≤ q) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T - 1)
    (hwin : Icc (-gridEnd b (T / spacing b a)) (gridEnd b (T / spacing b a)) ⊆ Icc α β)
    (heq : ∀ᵐ t ∂volume.restrict (Icc α β), ∃ R,
      StepEquation (1 / l) (√b)⁻¹ (projectVelocity W t) (projectVelocity Y t) R ∧
      residualBudget b' a' (b • R) ≤ ENNReal.ofReal r)
    (hg : ∀ t ∈ Icc α β,
      √b * physicalL1 (1 / l) (physicalLaplace (1 / l) (projectVelocity W t)) ≤ b' ∧
      gap (E (timeUnit b l * t)) a' (∫ x, ‖(U b l • projectVelocity W t) x‖ ^ 2 ∂dx)) :
    PhysicalBounds E b' a' r (projectVelocity (restoreVelocity b l W))
      (projectVelocity (restoreSlope b l Y))
      (restoreResidual b l (traceResidual (1 / l) (√b)⁻¹ W Y)) := by
  subst a
  have ha := mul_pos hb hl
  have h₀ : residualBudget b' a' (b • (0 : Residual)) ≤ ENNReal.ofReal r := by
    simp [residualBudget, forceNorm, stressNorm, dualSize]
  have htr := h.transfer hb ha hq (P := fun R => residualBudget b' a' (b • R) ≤ ENNReal.ofReal r)
    h₀ hT hwin heq
  have hfull (t : ℝ) :
      √b * physicalL1 (1 / l) (physicalLaplace (1 / l) (projectVelocity W t)) ≤ b' ∧
      gap (E (timeUnit b l * t)) a' (∫ x, ‖(U b l • projectVelocity W t) x‖ ^ 2 ∂dx) := by
    by_cases ht : t ∈ Icc α β
    · exact hg t ht
    · have hE := energyTime_external hb ha hT hwin (t := t) fun h' => ht (Ioo_subset_Icc_self h')
      have hz := (h.localAt t).1 (hE.trans_le hq)
      rw [energyTime, mul_div_cancel_left₀ _ hb.ne', div_eq_iff ha.ne', zero_mul] at hE
      rw [projectVelocity, hz, leray_null, hE]
      simp [physicalLaplace, laplacian_null, physicalL1, gap, hb', ha']
  refine ⟨restore_equation h.trace hb hl (htr.mono fun _ ht => ht.1),
    ae_pull_time (inv_pos.mpr (timeUnit_pos hb hl)) (htr.mono fun _ ht => ht.2), fun s => ?_, fun s => ?_⟩
  · rw [restore_project h.trace.smooth, restore_laplace (V := projectVelocity W) h.trace.leray.smooth hb hl,
      ← physicalL1_laplace (one_div_pos.mpr hl)]
    exact (hfull _).1
  · rw [restore_project h.trace.smooth]
    have hi := (hfull ((timeUnit b l)⁻¹ * s)).2
    rwa [mul_inv_cancel_left₀ (timeUnit_pos hb hl).ne'] at hi

end

/-!
## Next Trace

Combine the prior field, localized correction, and realized pulses. Velocity projections add pointwise in time, while slope projections are used only on the common full-measure set.
-/

private theorem project_sum (hw : SmoothSlice (W t)) (hz : SmoothSlice (Z t)) (hv : SmoothSlice (V t)) :
    projectVelocity (W + Z + V) t = projectVelocity W t + projectVelocity Z t + projectVelocity V t := by
  simp only [projectVelocity, Pi.add_apply, leray_add (hw.add hz) hv, leray_add hw hz]

private theorem project_new (h : GlobalTrace W Y) (hz : GlobalTrace Z H) {M : Velocity}
    (hv : GlobalTrace V M) (hb : 0 < b) (hl : 0 < l) :
    projectVelocity (rescaledVelocity b l W + Z + V) =
      rescaledVelocity b l (projectVelocity W) + projectVelocity Z + projectVelocity V :=
  funext fun t => by
    rw [project_sum ((h.rescale hb hl).smooth t) (hz.smooth t) (hv.smooth t),
      ← rescale_project h.smooth]; rfl

section

variable {α β T b' a' : ℝ}
variable [CriticalNS.Scale.Exponents]

theorem LocatedInput.next_bounds {M : Velocity} (h : LocatedInput n E c a W Y)
    (hb : 0 < b) (hl : 0 < l) (he : b * l = a) (hc : 0 ≤ c) (hq : 0 < q) (hsmall : 2 * q ≤ 2)
    (hb' : 0 ≤ b') (hT : ∀ s, E s ≠ 0 → |s| ≤ T - 1)
    (hwin : Icc (-gridEnd b (T / spacing b a)) (gridEnd b (T / spacing b a)) ⊆ Icc α β)
    (hz : LayerTrace n E c b a (1 / l) 17 (2 * q) Z H)
    (hv : LayerTrace n E c b a (1 / l) 10 (6 * q) V M)
    (heq : ∀ᵐ t ∂volume.restrict (Icc α β), ∃ R,
      StepEquation (1 / l) (√b)⁻¹
        (rescaledVelocity b l (projectVelocity W) t + projectVelocity Z t + projectVelocity V t)
        (rescaledSlope b l (projectVelocity Y) t + projectVelocity H t + projectVelocity M t) R ∧
      residualBudget b' (a * q) (b • R) ≤ ENNReal.ofReal r)
    (hg : ∀ t ∈ Icc α β,
      let u := rescaledVelocity b l (projectVelocity W) t + projectVelocity Z t + projectVelocity V t
      √b * physicalL1 (1 / l) (physicalLaplace (1 / l) u) ≤ b' ∧
      gap (E (timeUnit b l * t)) (a * q) (∫ x, ‖(U b l • u) x‖ ^ 2 ∂dx)) :
    let I := rescaledVelocity b l W + Z + V
    let J := rescaledSlope b l Y + H + M
    let W' := restoreVelocity b l I
    let Y' := restoreSlope b l J
    let F' := restoreResidual b l (traceResidual (1 / l) (√b)⁻¹ I J)
    LocatedInput (n + 1) E c (a * q) W' Y' ∧
      PhysicalBounds E b' (a * q) r (projectVelocity W') (projectVelocity Y') F' ∧
      projectVelocity W' =
        projectVelocity W + restoreVelocity b l (projectVelocity Z + projectVelocity V) := by
  have ha : 0 < a := he ▸ mul_pos hb hl
  have h' := h.next_layer hb hl he hc hq hsmall hz hv
  have hloc : LocatedInput (n + 1) E c (a * q)
      (restoreVelocity b l (rescaledVelocity b l W + Z + V))
      (restoreSlope b l (rescaledSlope b l Y + H + M)) := by
    subst a
    have ht := (timeUnit_pos hb hl).ne'
    have g := h'.mono hc hb ha (one_div_pos.mpr hl) (by norm_num : (17 : ℝ) ≤ 20) le_rfl
    refine ⟨trace_restored h'.trace hb hl, fun _ => equivariant_scale (h'.localAt _).2.1 _,
      fun s x hx => ?_, fun s hs => ?_⟩
    · have h₀ := (g.localAt ((timeUnit b l)⁻¹ * s)).2.2 x
      rw [layer_twenty, radius_physical hb hl, mul_inv_cancel_left₀ ht] at h₀
      rw [restoreVelocity, pullVelocity, Pi.smul_apply, h₀ hx, smul_zero]
    · have h₀ := (h'.localAt ((timeUnit b l)⁻¹ * s)).1
      rw [quiet_physical hb hl, mul_inv_cancel_left₀ ht] at h₀
      rw [restoreVelocity, pullVelocity, h₀ (by linarith), smul_zero]
  have hproj_slope : ∀ᵐ t, projectVelocity (rescaledSlope b l Y + H + M) t =
      rescaledSlope b l (projectVelocity Y) t + projectVelocity H t + projectVelocity M t := by
    filter_upwards [ae_pull_time (timeUnit_pos hb hl) h.trace.slope, hz.trace.slope, hv.trace.slope] with t hy ht hm
    rw [project_sum (W := rescaledSlope b l Y) (hy.smul _) ht hm]
    exact congrArg (fun u => u + projectVelocity H t + projectVelocity M t) (leray_smul hy _)
  have hinc : projectVelocity (restoreVelocity b l (rescaledVelocity b l W + Z + V)) =
      projectVelocity W + restoreVelocity b l (projectVelocity Z + projectVelocity V) := by
    have hrr : restoreVelocity b l (rescaledVelocity b l (projectVelocity W)) = projectVelocity W := by
      funext t
      rw [restoreVelocity, pullVelocity, rescaledVelocity, mul_inv_cancel_left₀ (timeUnit_pos hb hl).ne',
        smul_inv_smul₀ (U_pos hb hl).ne']
    rw [restore_project (((h.trace.rescale hb hl).add hz.trace).add hv.trace).smooth,
      project_new h.trace hz.trace hv.trace hb hl, add_assoc, restore_add, hrr]
  refine ⟨hloc, ?_, hinc⟩
  refine h'.bounds hb hl he (by positivity) (by positivity) hb' hT hwin ?_ ?_
  · filter_upwards [heq, ae_restrict_of_ae hproj_slope] with t ht hproj
    rw [hproj, project_new h.trace hz.trace hv.trace hb hl]
    exact ht
  · intro t ht
    rw [project_new h.trace hz.trace hv.trace hb hl]
    exact hg t ht

end

/-!
## Grid Laplace

Recover the Laplacian mass budget. Retain the three coefficients for the prior solution, correction field, and grid pulses; only the correction cost carries a step polynomial.
-/

section

variable {u v w : Slice} {X Y₀ Q : ℝ}
variable [CriticalNS.Scale.Exponents]

theorem LocatedInput.laplace (h : LocatedInput n E c a W H)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) F)
    (hb : 0 < b) (hl : 0 < l) (t : ℝ) :
    physicalL1 (1 / l) (physicalLaplace (1 / l) (rescaledVelocity b l (projectVelocity W) t))
      ≤ √b := by
  rw [physicalL1_laplace (one_div_pos.mpr hl)]
  exact rescaledVelocity_laplace hb hl (h.trace.leray.smooth _) (g.laplace _)

theorem eventual_laplace_factor (Q : ℝ) (hX : 0 ≤ X) (j : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      (1 + X * m N n ^ j + 48 * gridLaplaceCost Q) * B N n ≤ B N (n + 1) := by
  filter_upwards [eventually_ge_atTop 2,
    absorb_ratios γ₁_lt_γ₂ (1 + X + 48 * gridLaplaceCost Q) j] with N hN hh
  intro n
  have hc := gridLaplaceCost_pos Q
  have hx : 1 ≤ m N n ^ j := one_le_pow₀ (adv_m_ge_one hN n)
  calc (1 + X * m N n ^ j + 48 * gridLaplaceCost Q) * B N n
    _ ≤ (1 + X + 48 * gridLaplaceCost Q) * m N n ^ j * B N n := by gcongr; nlinarith
    _ ≤ B N (n + 1) := absorb_laplacian (by positivity) (by simpa [Real.rpow_natCast] using hh n)

theorem LocatedInput.grid_laplace {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {d : ι → ℝ} {e G : ℝ → ℝ} {m₀ : ℝ} {K : Hill.Kernel} {Z : GridIndex J → ℝ → Vec}
    (h : LocatedInput n E c a W H)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) F)
    (hb : 0 < b) (hl : 0 < l) (hd : ∀ i, 0 < d i)
    (hK : K.rOut ≤ 1) (hs : ∀ i ∈ selectedOrbits z, l * gridRadius Q d b z i ≤ 1 / 100)
    (hm : 0 < m₀) (hG : ∀ s, G s ≤ 10) (hv : SmoothSlice v)
    (h₁ : physicalL1 (1 / l) (physicalLaplace (1 / l) v) ≤ X * √b) :
    let u := rescaledVelocity b l (projectVelocity W) t
    let w := gridWave l Q d b m₀ e G z K Z t
    √b * physicalL1 (1 / l) (physicalLaplace (1 / l) (u + v + w)) ≤ (1 + X + 48 * gridLaplaceCost Q) * b := by
  intro u w
  have hu : SmoothSlice u := (h.trace.leray.rescale hb hl).smooth _
  have hw : SmoothSlice w := gridWave_smooth hb hl hd fun i hi => by
    have hi' := (mem_openOrbits.mp hi).1
    nlinarith [mul_pos hl (gridRadius_pos hb hd Q hi'), hs i hi']
  have htri {f₁ f₂ : Slice} (hf₁ : SmoothSlice f₁) (hf₂ : SmoothSlice f₂) :
      physicalL1 (1 / l) (physicalLaplace (1 / l) (f₁ + f₂)) ≤
        physicalL1 (1 / l) (physicalLaplace (1 / l) f₁) +
          physicalL1 (1 / l) (physicalLaplace (1 / l) f₂) := by
    rw [physicalLaplace_add hf₁ hf₂]
    exact physicalL1_add (one_div_pos.mpr hl) (smooth_physicalLaplace hf₁ _) (smooth_physicalLaplace hf₂ _)
  have h₂ : physicalL1 (1 / l) (physicalLaplace (1 / l) w) ≤ 48 * gridLaplaceCost Q * √b := by
    rw [physicalL1_boxVolume (one_div_pos.mpr hl), one_div, inv_inv, mul_assoc]
    exact (gridWave_derivatives (X := Z) (t := t) (z := z) (e := e) hb hl hd hK
      (fun i hi => hs i (mem_openOrbits.mp (activeOrbits_subset hi)).1) hm hG).2
  calc √b * physicalL1 (1 / l) (physicalLaplace (1 / l) (u + v + w))
    _ ≤ √b * (√b + X * √b + 48 * gridLaplaceCost Q * √b) := by
        gcongr
        calc physicalL1 (1 / l) (physicalLaplace (1 / l) (u + v + w))
          _ ≤ physicalL1 (1 / l) (physicalLaplace (1 / l) (u + v)) +
                physicalL1 (1 / l) (physicalLaplace (1 / l) w) := htri (hu.add hv) hw
          _ ≤ (physicalL1 (1 / l) (physicalLaplace (1 / l) u) +
                physicalL1 (1 / l) (physicalLaplace (1 / l) v)) +
                physicalL1 (1 / l) (physicalLaplace (1 / l) w) := by gcongr; exact htri hu hv
          _ ≤ √b + X * √b + 48 * gridLaplaceCost Q * √b := by gcongr; exact h.laplace g hb hl t
    _ = (1 + X + 48 * gridLaplaceCost Q) * √b ^ 2 := by ring
    _ = (1 + X + 48 * gridLaplaceCost Q) * b := by rw [Real.sq_sqrt hb.le]

end

end

end CriticalNS.Scheme
