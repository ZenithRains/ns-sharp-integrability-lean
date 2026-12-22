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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grid Viscosity Bounds, Self and Cross Stresses, Peak Cores, and Grid Laplacians

Monograph chapter `CriticalNS.Iteration.GridViscosity` consolidating 17 topological layer sections.
-/

public section
noncomputable section

section Shard_GridViscosity

/-! Viscous force estimated via the velocity Laplacian mass; the (−1)-norm uses the full Frobenius gradient tensor with constant 1. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Scale Directions ChoiceSpace
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}

    {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

open Hill

variable {u : Slice} {P S ν : ℝ}

@[expose] def velocityTensor (D : ℝ) (u : Slice) : TensorField :=
  fun i j x => physicalDiff D j u x i

theorem velocityTensor_smooth (D : ℝ) (hu : SmoothSlice u) : SmoothTensor (velocityTensor D u) :=
  fun i j => smooth_physicalDiff hu D j i

private theorem velocityTensor_value (D : ℝ) (u : Slice) (x : Torus) :
    tensorValue (velocityTensor D u) x = spatialGradient D u x := rfl

private theorem velocityTensor_div (D : ℝ) (hu : SmoothSlice u) :
    physicalDiv D (velocityTensor D u) = physicalLaplace D u := by
  rw [physicalDiv,tensorDiv,Finset.smul_sum,physicalLaplace_eq hu]
  rfl

private theorem viscosity_stress (D : ℝ) (hu : SmoothSlice u) :
    sliceResidual D (smooth_physicalLaplace hu D) = stressResidual D (velocityTensor_smooth D hu) := by
  ext φ
  rw [sliceResidual_apply,← boxPair_Div,velocityTensor_div D hu]

private theorem viscosity_price (hD : 0 < D) (hu : SmoothSlice u) (hν : 0 ≤ ν)
    (hp : ν * (∫ x, ‖physicalLaplace D u x‖ ∂boxVolume D⁻¹) ≤ P)
    (hs : ν * (∫ x, ‖spatialGradient D u x‖ ∂boxVolume D⁻¹) ≤ S) :
    DualPrice D (ν • sliceResidual D (smooth_physicalLaplace hu D)) P S := by
  have hT : StressPrice D (velocityTensor D u)
      (∫ x, ‖spatialGradient D u x‖ ∂boxVolume D⁻¹)
      (∫ x, ‖physicalLaplace D u x‖ ∂boxVolume D⁻¹) := by
    refine ⟨velocityTensor_smooth _ hu,le_rfl,?_⟩
    rw [velocityTensor_div D hu,physicalL1_boxVolume hD]
  have h := (DualPrice.of_stress hD hT).smul ν
  rw [abs_of_nonneg hν] at h
  rw [viscosity_stress D hu]
  exact h.mono hp hs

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
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l*gridRadius Q d b z i ≤ 1/100)
    (p : ↥(copies (activeOrbits Q d b m e G z t))) :
    SmoothSlice (gridCopyWave l Q d b m e G z K X t p.val) := by
  have hp := gridCopy_active_mem p.property
  have h := gridRadius_pos hb hd Q hp
  have hh : l * gridRadius Q d b z p.val.1 * K.rOut < 1/2 :=
    (mul_le_of_le_one_right (mul_pos hl h).le hK).trans_lt
      ((hr _ (copies_mem.mp p.property)).trans_lt (by norm_num))
  exact (smooth_profile hl h hh _ _).smul _

@[expose] def gridGradientCost (Q : ℝ) := profileSlopeCost * (gridMass / gridRadiusLower Q)
@[expose] def gridLaplaceCost (Q : ℝ) := 3 * hessianConstant * (gridMass / gridRadiusLower Q ^ 2)

theorem gridGradientCost_pos (Q : ℝ) : 0 < gridGradientCost Q :=
  mul_pos profileSlopeCost_pos (div_pos gridMass_pos (gridRadiusLower_pos Q))

theorem gridLaplaceCost_pos (Q : ℝ) : 0 < gridLaplaceCost Q :=
  mul_pos (mul_pos (by norm_num) hessianConstant_pos)
    (div_pos gridMass_pos (pow_pos (gridRadiusLower_pos Q) 2))

private theorem active_integral_bound {W : Type*} [NormedAddCommGroup W] {C : ℝ}
    {f : ↥(copies (activeOrbits Q d b m e G z t)) → Torus → W}
    (hb : 0 < b) (hC : 0 ≤ C) (hf : ∀ j, Continuous (f j))
    (h : ∀ j, (∫ x, ‖f j x‖ ∂boxVolume l) ≤ C) :
    (∫ x, ‖(∑ j, f j) x‖ ∂boxVolume l) ≤ 48 * C := by
  simp only [Finset.sum_apply]
  refine (integral_norm_sum_le hf _).trans ((Finset.sum_le_sum fun j _ => h j).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe]
  apply mul_le_mul_of_nonneg_right _ hC
  exact_mod_cast activeCopies_card hb

theorem gridWave_derivatives (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hK : K.rOut ≤ 1)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l*gridRadius Q d b z i ≤ 1/100)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) :
    let w := gridWave l Q d b m e G z K X t
    (∫ x, ‖spatialGradient l⁻¹ w x‖ ∂boxVolume l) ≤ 48 * (gridGradientCost Q * b^(-(1/2:ℝ))) ∧
    (∫ x, ‖physicalLaplace l⁻¹ w x‖ ∂boxVolume l) ≤ 48 * (gridLaplaceCost Q * √b) := by
  have hu := gridCopy_active_smooth (X := X) hb hl hd hK hr
  dsimp only
  rw [gridWave_active_sum hb,spatialGradient_sum hu,physicalLaplace_sum hu]
  constructor
  · refine active_integral_bound hb (mul_nonneg (gridGradientCost_pos _).le (by positivity))
      (fun p => continuous_spatialGradient _ (hu p)) ?_
    intro p
    have hi := gridCopy_active_mem p.property
    exact wave_gradient_scale hl (gridRadius_pos hb hd Q hi) (hr _ (copies_mem.mp p.property))
      hK (gridCopyDir_norm _ _) hb (gridRadiusLower_pos Q) (gridRadius_lower hb hd hi)
      (gridAmplitude_mass hb hd hm hG hi) _
  · refine active_integral_bound hb (mul_nonneg (gridLaplaceCost_pos _).le (by positivity))
      (fun p => (smooth_physicalLaplace (hu p) _).continuous) ?_
    intro p
    have hi := gridCopy_active_mem p.property
    have hp := gridRadius_pos hb hd Q hi
    have hk : l*gridRadius Q d b z p.val.1*(1+K.rOut) ≤ 1/4 := by
      nlinarith [hr _ (copies_mem.mp p.property),mul_pos hl hp]
    exact wave_laplacian_scale hl hp hk (gridCopyDir_norm _ _) hb (gridRadiusLower_pos Q)
      (gridRadius_lower hb hd hi) (gridAmplitude_mass hb hd hm hG hi) _

private theorem gridWave_viscosity (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hK : K.rOut ≤ 1)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l*gridRadius Q d b z i ≤ 1/100)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hw : SmoothSlice (gridWave l Q d b m e G z K X t)) :
    DualPrice l⁻¹ ((√b)⁻¹ • sliceResidual l⁻¹ (smooth_physicalLaplace hw l⁻¹))
      (48 * gridLaplaceCost Q) (48 * gridGradientCost Q * b⁻¹) := by
  have h := gridWave_derivatives (X := X) hb hl hd hK hr hm hG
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

@[expose] def gridProfileLog (l b Q : ℝ) :=
  1 + max 0 (Real.log (b / (l*gridRadiusLower Q)))

theorem gridProfileLog_ge (l b Q : ℝ) : 1 ≤ gridProfileLog l b Q :=
  le_add_of_nonneg_right (le_max_left _ _)

private theorem gridProfileLog_bound (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hi : i ∈ selectedOrbits z) (hr : l*gridRadius Q d b z i ≤ 1/100) :
    profileLog (l*gridRadius Q d b z i) ≤ gridProfileLog l b Q := by
  have h := mul_pos hl (gridRadius_pos hb hd Q hi)
  refine (profileLog_le h (by linarith)).trans
    (add_le_add le_rfl ((Real.log_le_log (one_div_pos.mpr h) ?_).trans (le_max_right _ _)))
  rw [div_le_div_iff₀ h (mul_pos hl (gridRadiusLower_pos Q)),one_mul,mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (gridRadius_lower hb hd hi) hl.le

private theorem gridWave_mass (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hK : K.rOut ≤ 1)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l*gridRadius Q d b z i ≤ 1/100)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) :
    (∫ x, ‖gridWave l Q d b m e G z K X t x‖ ∂boxVolume l) ≤
      48 * (waveMassCost gridMass (gridProfileLog l b Q) * τ b) := by
  have hu := gridCopy_active_smooth (X := X) hb hl hd hK hr
  have hv := velocityCost_pos
  have hw := gridMass_pos
  have ht := τ_pos hb
  have hL := zero_lt_one.trans_le (gridProfileLog_ge l b Q)
  rw [gridWave_active_sum hb]
  refine active_integral_bound hb (by unfold waveMassCost; positivity) (fun p =>
    (hu p).continuous) ?_
  intro p
  have hi := gridCopy_active_mem p.property
  have hs := hr _ (copies_mem.mp p.property)
  have h := wave_mass_bound hl (gridRadius_pos hb hd Q hi) hs hK (gridCopyDir_norm z p.val)
    (gridAmplitude_mass (t := t) (e := e) hb hd hm hG hi) hL.le
    (gridProfileLog_bound hb hl hd hi hs) (gridCopyPos l X t p.val)
  exact (le_add_of_nonneg_right (integral_nonneg fun x =>
    mul_nonneg (div_nonneg (flatDist_nonneg _ _) hl.le) (norm_nonneg _))).trans h

private theorem gridAmplitude_over_radius (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hi : i ∈ selectedOrbits z) :
    |gridAmplitude Q d b m e G z i t| / gridRadius Q d b z i ≤
      gridHeight Q / gridRadiusLower Q * b^(5/2:ℝ) := by
  have h := gridHeight_pos Q
  have hc := gridRadiusLower_pos Q
  have hr : gridRadiusLower Q / b ≤ gridRadius Q d b z i :=
    (div_le_iff₀' hb).mpr (gridRadius_lower hb hd hi)
  refine (div_le_div₀ (by positivity) (gridAmplitude_height_rpow hb hd hm hG)
    (div_pos hc hb) hr).trans_eq ?_
  rw [show (5/2:ℝ) = 3/2+1 by norm_num,Real.rpow_add hb,Real.rpow_one]
  field_simp

private theorem active_pointwise_bound {W : Type*} [NormedAddCommGroup W] {C : ℝ}
    {f : ↥(copies (activeOrbits Q d b m e G z t)) → Torus → W}
    (hb : 0 < b) (hC : 0 ≤ C) {x : Torus} (h : ∀ j, ‖f j x‖ ≤ C) :
    ‖(∑ j, f j) x‖ ≤ 48 * C := by
  rw [Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h j).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe]
  apply mul_le_mul_of_nonneg_right _ hC
  exact_mod_cast activeCopies_card hb

theorem gridWave_top (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hK : K.rOut ≤ 1)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l*gridRadius Q d b z i ≤ 1/100)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (x : Torus) :
    let w := gridWave l Q d b m e G z K X t
    ‖w x‖ ≤ 48 * (valueTailCost greenCost * (gridHeight Q * b^(3/2:ℝ))) ∧
      ‖spatialGradient l⁻¹ w x‖ ≤ 48 * (gradientTailCost greenCost *
        (gridHeight Q / gridRadiusLower Q * b^(5/2:ℝ))) := by
  have hu := gridCopy_active_smooth (X := X) hb hl hd hK hr
  have h := gridHeight_pos Q
  have hc := gridRadiusLower_pos Q
  have h₀ := value_cost_pos
  have h₁ := gradient_cost_pos
  have H (p : ↥(copies (activeOrbits Q d b m e G z t))) :=
    wave_top hl (gridRadius_pos hb hd Q (gridCopy_active_mem p.property))
      (hr _ (copies_mem.mp p.property)) hK (gridCopyDir_norm z p.val) (gridCopyPos l X t p.val)
      (gridAmplitude Q d b m e G z p.val.1 t) x
  dsimp only
  rw [gridWave_active_sum hb,spatialGradient_sum hu]
  constructor
  · exact active_pointwise_bound hb (by positivity) fun p =>
      (H p).1.trans (mul_le_mul_of_nonneg_left (gridAmplitude_height_rpow hb hd hm hG) h₀.le)
  · exact active_pointwise_bound hb (by positivity) fun p =>
      (H p).2.trans (mul_le_mul_of_nonneg_left
        (gridAmplitude_over_radius hb hd hm hG (gridCopy_active_mem p.property)) h₁.le)

end CriticalNS.Scheme

end Shard_GridViscosity

section Shard_GridMixStress

/-! Mixed stress on the current grid. Spatial costs are computed only over nonzero copies, retaining the individual radius scale and logarithm of each prior small kernel. -/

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

private theorem gridMixStress_active :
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

private theorem gridCopy_second_moment (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hi : i ∈ selectedOrbits z) :
    |gridAmplitude Q d b m e G z i t| * gridRadius Q d b z i ^ 2 ≤
      gridMass / gridRadiusLower Q * b^(-(1/2:ℝ)) :=
  new_second_moment hb (gridRadiusLower_pos Q) (gridRadius_lower hb hd hi)
    (gridAmplitude_mass hb hd hm hG hi)

private theorem gridMixStress_weight (hl : 0 < l) (hb : 1 ≤ b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hK : K.rOut ≤ 1)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l*gridRadius Q d b z i ≤ 1/100)
    (hsep : GridSeparated l b z X t)
    (ht : ∀ j ∈ I, 0 < r j ∧ l*r j ≤ 1/100 ∧ r j ≤ b^(-ρ_s))
    (hK' : ∀ j ∈ I, (K' j).rOut ≤ 1) (hξ : ∀ j ∈ I, ‖ξ j‖ = 1)
    (hA : ∀ j ∈ I, |A j| * r j ≤ S j * √b)
    (hL' : ∀ j ∈ I, 0 ≤ L' j ∧ profileLog (l*r j) ≤ L' j)
    (hxy : ∀ p ∈ copies (activeOrbits Q d b m e G z t), ∀ j ∈ I,
      l * separation b ≤ flatDist (gridCopyPos l X t p) (Y j))
    (hu : SmoothSlice u) (hu₀ : divergenceX u = 0)
    (hF : ∀ x, ‖u x‖ ≤ F * b^driftVelExp) (hH : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ H * b^driftGradExp)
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

private theorem mixCoefficient_mono (hP : 0 ≤ P) (hC : 0 ≤ C) (hL : 0 ≤ L)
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

private theorem mixStress_price {M : TensorField} {n N : ℕ}
    (hb : 1 ≤ b) (hP : 0 ≤ P) (hC : 0 ≤ C) (hL : 0 ≤ L) (hT : 0 ≤ B₀)
    (hO : O ≤ B₀ * b^(-smallPriorDecay)) (hF : 0 ≤ F) (hH : 0 ≤ H) (hn : n ≤ N)
    (hM : SmoothTensor M)
    (h : ∀ a ∈ Icc (0:ℝ) 1, ∀ c ∈ Icc (0:ℝ) 1,
      stressWeight l a c M ≤ mixPulsePrice n b P C L F H O a c) :
    StressPrice l⁻¹ M (mixCoefficient N P C L B₀ (3*F) * b^(-mixStressDecay))
      (mixCoefficient N P C L B₀ H * b^(-mixForceDecay)) := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨hm,hd⟩ := mixPulsePrice_bounds n hb hP hC hL hT hO hF hH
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

private theorem gridMixStress_price {M : TensorField} {n : ℕ} (hb : 1 ≤ b)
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
    StressPrice l⁻¹ M (mixCoefficient 48 P C L T (3*F) * b^(-mixStressDecay))
      (mixCoefficient 48 P C L T H * b^(-mixForceDecay)) := by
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
    (ht : ∀ j ∈ I, 0 < r j ∧ l*r j ≤ 1/100 ∧ r j ≤ b^(-ρ_s))
    (hK' : ∀ j ∈ I, (K' j).rOut ≤ 1) (hξ : ∀ j ∈ I, ‖ξ j‖ = 1)
    (hA : ∀ j ∈ I, |A j| * r j ≤ S j * √b)
    (hL' : ∀ j ∈ I, 0 ≤ L' j ∧ profileLog (l*r j) ≤ L' j)
    (hxy : ∀ p ∈ copies (activeOrbits Q d b m e G z t), ∀ j ∈ I,
      l * separation b ≤ flatDist (gridCopyPos l X t p) (Y j))
    (hu : SmoothSlice u) (hu₀ : divergenceX u = 0)
    (hF : ∀ x, ‖u x‖ ≤ F * b^driftVelExp) (hH : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ H * b^driftGradExp)
    (hy : SmoothSlice y) (hy₀ : ∀ x, ‖y x‖ ≤ 1) (hy₁ : ∀ x, ‖spatialGradient l⁻¹ y x‖ ≤ 1) :
    let v := ∑ j ∈ I, A j • profile l (r j) (K' j) (ξ j) (Y j)
    let P := gridMass
    let C := gridMass / gridRadiusLower Q
    let L := gridProfileLog l b Q
    let T := ∑ j ∈ I, priorPairCoefficient (S j) (L' j) P C L
    StressPrice l⁻¹ (gridMixStress l Q d b m e G z K X t u v y)
      (mixCoefficient 48 P C L T (3*F) * b^(-mixStressDecay))
      (mixCoefficient 48 P C L T H * b^(-mixForceDecay)) := by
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

end Shard_GridMixStress

section Shard_GridSelfStress

/-! Profile errors priced by the nominal energy of each orbit. Total mass and divergence share a budget while keeping distinct exponents for smooth terms and periodic copies. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Scale Directions ChoiceSpace
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}

    {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

open Hill

variable {M C σ L : ℝ}

@[expose] def profileDefectFactor (b γ D C L : ℝ) :=
  defectSmoothingCost * b^(-(8:ℝ)) + defectPeriodicCost * ((D*C)^3 * b^(-6+γ)) * L

private theorem orbit_energy_weight {κ : Type*} (I : Finset κ) (r A : κ → ℝ) :
    (∑ p ∈ copies I, A p.1 ^ 2 * r p.1 ^ 3) =
      (∑ i ∈ I, nominal orbitCount CV (r i) (A i)) / CV := by
  rw [orbit_sum_nominal,Finset.sum_div]
  have h := CV_pos
  refine Finset.sum_congr rfl fun p _ => ?_
  field_simp

private theorem gridSelfStress_weight (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hK : K.rOut ≤ 1/b^4) (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hs : 100*(D*gridRadiusUpper Q) ≤ b^(2-γ/3)) :
    let T := gridSelfStress l Q d b m e G z K X t
    let M := (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i t))
    stressWeight l 1 (gridRadiusLower Q/b) T ≤
      M / CV * profileDefectFactor b γ D (gridRadiusUpper Q) (gridProfileLog l b Q) := by
  intro T M
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  let I := copies (openOrbits b z t)
  let A := fun i => gridAmplitude Q d b m e G z i t
  let r := gridRadius Q d b z
  let W := fun p : GridCopy J => shiftedError l (r p.1) K (gridCopyDir z p)
    (gridCopyPos l X t p) (A p.1)
  have hi (p) (hp : p ∈ I) := (mem_openOrbits.mp (copies_mem.mp hp)).1
  have hr (p) (hp : p ∈ I) : 0 < r p.1 := gridRadius_pos hb' hd' Q (hi p hp)
  have hsmall (p) (hp : p ∈ I) : l*r p.1 ≤ 1/100 :=
    gridRadius_small hb hl hl' hg hd hs (hi p hp)
  have hW (p) (hp : p ∈ I) : SmoothTensor (W p) :=
    smooth_shiftedError hl (hr p hp) ((mul_le_of_le_one_right (mul_pos hl (hr p hp)).le
      (kernel_radius_le_one hb hK)).trans_lt ((hsmall p hp).trans_lt (by norm_num)))
      (gridCopyDir_norm _ _) _ _
  have hM : M/CV = ∑ p ∈ I, A p.1 ^ 2 * r p.1 ^ 3 :=
    (orbit_energy_weight (openOrbits b z t) r A).symm
  rw [hM,Finset.sum_mul]
  refine (stressWeight_sum hl zero_le_one (div_pos (gridRadiusLower_pos Q) hb').le hW).trans ?_
  refine Finset.sum_le_sum fun p hp => ?_
  have h := shifted_error_rate (A := A p.1) hl (hr p hp) hb (hsmall p hp) hl'
    (gridRadius_upper hb hg hd (hi p hp)) hK (gridCopyDir_norm z p)
    le_rfl (gridProfileLog_ge l b Q) (gridProfileLog_bound hb' hl hd' (hi p hp) (hsmall p hp))
    (gridCopyPos l X t p)
  rw [stressWeight,one_mul]
  refine le_trans (add_le_add le_rfl ?_) h
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hb').mpr (gridRadius_lower hb' hd' (hi p hp)))
    (physicalL1_nonneg (inv_pos.mpr hl) _)

private theorem stressWeight_price {T : TensorField} (hl : 0 < l) (hb : 0 < b) (hc : 0 < C)
    (hT : SmoothTensor T) (h : stressWeight l 1 (C/b) T ≤ M) :
    StressPrice l⁻¹ T M (M / C * b) := by
  rw [stressWeight,one_mul] at h
  have hn := physicalL1_nonneg (inv_pos.mpr hl) (physicalDiv l⁻¹ T)
  refine ⟨hT,?_,?_⟩
  · rw [inv_inv]
    exact (le_add_of_nonneg_right (mul_nonneg (div_pos hc hb).le hn)).trans h
  · have hx := (le_add_of_nonneg_left (tensorMass_nonneg _ _)).trans h
    exact ((le_div_iff₀' (div_pos hc hb)).mpr hx).trans_eq (by field_simp)

private theorem gridSelfStress_price (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hK : K.rOut ≤ 1/b^4) (hg : 0 ≤ γ) (hd : ∀ k, b^(-γ) ≤ d k)
    (hs : 100*(D*gridRadiusUpper Q) ≤ b^(2-γ/3))
    (hn : (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i t)) ≤ M)
    (hσ : σ ≤ 8) (hγ : σ ≤ 6-γ) :
    let T := gridSelfStress l Q d b m e G z K X t
    let C := defectPrice (M/CV) D (gridRadiusUpper Q) (gridProfileLog l b Q)
    StressPrice l⁻¹ T (C * b^(-σ)) (C / gridRadiusLower Q * b^(1-σ)) := by
  intro T C
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  have hT : SmoothTensor T := by
    refine gridSelfStress_smooth hb' hl hd' ?_
    intro i hi
    have hi' := (mem_openOrbits.mp hi).1
    exact (mul_le_of_le_one_right (mul_pos hl (gridRadius_pos hb' hd' Q hi')).le
      (kernel_radius_le_one hb hK)).trans_lt
      ((gridRadius_small hb hl hl' hg hd hs hi').trans_lt (by norm_num))
  have hD : 0 < D := (mul_pos hl hb').trans_le ((le_div_iff₀ hb').mp hl')
  have hL := zero_lt_one.trans_le (gridProfileLog_ge l b Q)
  have hr := gridRadiusUpper_pos Q
  have hp := defectSmoothingCost_pos
  have hq := defectPeriodicCost_pos
  have hx := defect_rate_le hb hp.le hq.le (show 0 ≤ (D*gridRadiusUpper Q)^3 by positivity)
    hL.le hσ hγ
  have hM : 0 ≤ M := by
    refine le_trans (Finset.sum_nonneg ?_) hn
    intro i hi
    have h := gridRadius_pos hb' hd' Q (mem_openOrbits.mp hi).1
    have hc := CV_pos
    unfold nominal
    positivity
  have h : stressWeight l 1 (gridRadiusLower Q / b) T ≤ C * b^(-σ) := by
    refine (gridSelfStress_weight hb hl hl' hK hg hd hs).trans ?_
    unfold C defectPrice
    rw [mul_assoc]
    exact mul_le_mul (div_le_div_of_nonneg_right hn CV_pos.le) hx
      (by unfold profileDefectFactor; positivity) (div_nonneg hM CV_pos.le)
  rw [show C / gridRadiusLower Q * b^(1-σ) = C * b^(-σ) / gridRadiusLower Q * b by
    rw [sub_eq_add_neg,Real.rpow_add hb',Real.rpow_one]; ring]
  exact stressWeight_price hl hb' (gridRadiusLower_pos _) hT h

private theorem gridSelfStress_public (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ D/b)
    (hK : K.rOut ≤ 1/b^4) (hd : ∀ k, b^(-γ₂) ≤ d k)
    (hs : 100*(D*gridRadiusUpper Q) ≤ b^(2-γ₂/3))
    (hn : (∑ i ∈ openOrbits b z t, nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i t)) ≤ M)
    (hT : SmoothTensor (gridSelfStress l Q d b m e G z K X t)) :
    let C := defectPrice (M / CV) D (gridRadiusUpper Q) (gridProfileLog l b Q)
    DualPrice l⁻¹ (stressResidual l⁻¹ hT) (C / gridRadiusLower Q * b ^ (-selfForceDecay))
      (C * b ^ (-selfStressDecay)) := by
  intro C
  have h := gridSelfStress_price (X := X) hb hl hl' hK γ₂_nonneg hd hs hn
    selfStressDecay_le_eight (by unfold selfStressDecay; linarith)
  rw [show (1 : ℝ) - selfStressDecay = -selfForceDecay by
    unfold selfStressDecay selfForceDecay; ring] at h
  exact DualPrice.of_stress (inv_pos.mpr hl) h

private theorem gridNominal_le_ten (hm : 0 < m) (hG : G s ≤ 10)
    (hn : (∑ i ∈ openOrbits b z (τ b*s), nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i (τ b*s))) = Energy.target m (e s) (G s)^2) :
    (∑ i ∈ openOrbits b z (τ b*s), nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i (τ b*s))) ≤ 10 := by
  rw [hn]
  exact (pow_le_pow_left₀ (Energy.target_nonneg _ _ _) (Energy.target_le hm hG _) 2).trans_eq
    (Real.sq_sqrt (by norm_num))

end CriticalNS.Scheme

end Shard_GridSelfStress

section Shard_GridTravel

/-! From the cell anchor of the realized time grid to the ideal pulse path, retaining the product of full-window length 4τ/3 and the amplitude upper bound. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Hill Pulse Scale Directions ChoiceSpace
open scoped NNReal
variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s l : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {V : Velocity}

variable {i : GridIndex J}

private theorem physical_center_le (hD : 0 < D) (x : Vec) :
    D * flatDist (scaledWrap D⁻¹ x) 0 ≤ ‖x‖ := by
  have h := flatDist_scaledWrap_le (inv_pos.mpr hD) x 0
  have h₀ : scaledWrap D⁻¹ 0 = 0 := by rw [scaledWrap,smul_zero,wrap_zero]
  rw [h₀,dist_zero_right] at h
  exact (mul_le_mul_of_nonneg_left h hD.le).trans_eq (mul_inv_cancel_left₀ hD.ne' _)

private theorem gridBase_radial (z : ↥J → OptionSpace ι) (i : GridIndex J) :
    flatDist (gridBase z i) 0 ≤ flatDist (anchor (z i.1).1) 0 := by
  unfold gridBase
  split
  · rw [flatDist_self]
    exact flatDist_nonneg _ _
  exact le_rfl

private theorem gridCenter_start_norm (hD : 0 < D) (hb : 0 < b) (Q : ℝ) (d : ι → ℝ)
    (m : ℝ) (e G : ℝ → ℝ) (z : ↥J → OptionSpace ι) (i : GridIndex J) :
    ‖gridCenter D Q d b m e G z i (gridStart b i)‖ = D * flatDist (gridBase z i) 0 := by
  rw [gridCenter,gridPath_initial hb,add_zero,norm_smul,Real.norm_of_nonneg hD.le,
    ← rep_dist,sub_zero]

private theorem gridCenter_travel (hb : 0 < b) (hd : ∀ k, 0 < d k) (hm : 0 < m)
    (hG : ∀ s, G s ≤ 10)
    (hA : ContinuousOn (gridAmplitude Q d b m e G z i) (gridWindow b i))
    (ht : t ∈ gridWindow b i) (D : ℝ) :
    dist (gridCenter D Q d b m e G z i t) (gridCenter D Q d b m e G z i (gridStart b i)) ≤
      4*gridHeight Q/3 := by
  have ht₀ := gridEdge_order hb i
  have hs : gridStart b i ∈ wide b i.1 := left_mem_Icc.mpr ht₀
  have hu := (gridCenter_motion hA D).speed_bound (U := gridHeight Q / τ b)
    (fun s _ => by rw [gridDir_norm, mul_one]; exact gridAmplitude_height hb hd hm hG) t ht _ hs
  have hp := τ_pos hb
  exact (hu.trans (mul_le_mul_of_nonneg_left (wide_diam _ t ht _ hs)
    (div_nonneg (gridHeight_pos Q).le hp.le))).trans_eq (by field_simp)

theorem gridCenter_norm (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k) (hm : 0 < m)
    (hG : ∀ s, G s ≤ 10)
    (hA : ContinuousOn (gridAmplitude Q d b m e G z i) (gridWindow b i))
    (ht : t ∈ gridWindow b i) :
    ‖gridCenter D Q d b m e G z i t‖ ≤
      D * flatDist (anchor (z i.1).1) 0 + 4*gridHeight Q/3 := by
  have h := gridCenter_travel hb hd hm hG hA ht D
  have h₁ := norm_sub_norm_le (gridCenter D Q d b m e G z i t)
    (gridCenter D Q d b m e G z i (gridStart b i))
  rw [gridCenter_start_norm hD hb] at h₁
  rw [dist_eq_norm] at h
  linarith only [h₁,h,mul_le_mul_of_nonneg_left (gridBase_radial z i) hD.le]


private theorem gridPoint_travel (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k) (hm : 0 < m)
    (hG : ∀ s, G s ≤ 10)
    (hA : ContinuousOn (gridAmplitude Q d b m e G z i) (gridWindow b i))
    (ht : t ∈ gridWindow b i) :
    D * flatDist (scaledWrap D⁻¹ (gridCenter D Q d b m e G z i t)) 0 ≤
      D * flatDist (anchor (z i.1).1) 0 + 4*gridHeight Q/3 :=
  (physical_center_le hD _).trans (gridCenter_norm hD hb hd hm hG hA ht)

private theorem gridActual_travel {y : Vec} {M : ℝ}
    (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k) (hm : 0 < m)
    (hG : ∀ s, G s ≤ 10)
    (hA : ContinuousOn (gridAmplitude Q d b m e G z i) (gridWindow b i))
    (hX : CenterMotion D⁻¹ (gridWindow b i) V (gridAmplitude Q d b m e G z i) (gridDir z i) (X i))
    (hi : X i (gridStart b i) = gridCenter D Q d b m e G z i (gridStart b i) + y)
    (hv : ∀ u ∈ gridWindow b i, ‖V u (scaledWrap D⁻¹ (X i u))‖ ≤ M)
    (ht : t ∈ gridWindow b i) :
    D * flatDist (scaledWrap D⁻¹ (X i t)) 0 ≤
      D * flatDist (anchor (z i.1).1) 0 + 4*gridHeight Q/3 + ‖y‖ + M*(t-gridStart b i) := by
  refine (physical_center_le hD _).trans ?_
  exact (hX.radius (gridCenter_motion hA D) hi hv ht).trans
    (add_le_add (add_le_add (gridCenter_norm hD hb hd hm hG hA ht) le_rfl) le_rfl)


end CriticalNS.Scheme

end Shard_GridTravel

section Shard_GridPeakCore

/-! Selection and interference of compensating kernels. Sum only over copies with nonzero amplitude; removing the main kernel leaves at most 47 copies.
Since the kernels under consideration have radius at most one quarter of the separation distance, all remaining centers are separated by at least three quarters of that distance. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m l t s γ r a : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {p : GridCopy J} {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {x : Torus}

private theorem active_compensation (hb : 0 < b) (hd : ∀ k, 0 < d k) (hη : η b γ ≤ 1/16)
    (he : 1 ≤ e s) (hg : min (e s) 1 ≤ G s) (hj : adjacent s ⊆ J)
    (Q : ℝ) (z : ↥J → OptionSpace ι) :
    ∃ j : ↥J, (j,true) ∈ activeOrbits Q d b (η b γ) e G z (τ b*s) ∧
      coreFactor * (τ b)⁻¹ ≤ gridAmplitude Q d b (η b γ) e G z (j,true) (τ b*s) ∧
      gridRadius Q d b z (j,true) = b⁻¹ := by
  have hp := primary_small (J := J) (w := fun j => cellWeight Q d e j (selectedKind z j))
    (fun j _ => cellWeight_small Q hd e _ _) s
  obtain ⟨j,hj,hA⟩ := comp_large orbitCount_pos CV_pos (τ_pos hb) window_nonneg
    (fun _ => window_pair) (η_pos hb γ) hη hg he hp.2 hj
  let i : ↥J := ⟨j,hj⟩
  have h : coreFactor * (τ b)⁻¹ ≤ gridAmplitude Q d b (η b γ) e G z (i,true) (τ b*s) := by
    rw [gridAmplitude_compensation hb]
    exact hA
  have hn := (lt_of_lt_of_le (mul_pos coreFactor_pos (inv_pos.mpr (τ_pos hb))) h).ne'
  refine ⟨i,mem_activeOrbits.mpr ⟨?_,hn⟩,h,rfl⟩
  exact by_contra fun ho => hn (gridAmplitude_off hb ho)

private theorem gridCopy_core (hb : 0 < b) (hl : 0 < l) (hK : K.rOut ≤ 1/4)
    (hr : l/b ≤ 1/100) (hf : √3 * greenCost 0 * (l/b)^3 ≤ 1/4)
    (hs : gridRadius Q d b z p.1 = b⁻¹)
    (hx : flatDist x (gridCopyPos l X t p) ≤ l/b/4) (m : ℝ) (e G : ℝ → ℝ) :
    3/2 * |gridAmplitude Q d b m e G z p.1 t| ≤ ‖gridCopyWave l Q d b m e G z K X t p x‖ := by
  rw [gridCopyWave,Pi.smul_apply,norm_smul,Real.norm_eq_abs,hs,mul_comm]
  rw [div_eq_mul_inv l b] at hr hf hx
  exact mul_le_mul_of_nonneg_left
    (profile_core hl (inv_pos.mpr hb) hr hK (gridCopyDir_norm z p) hf hx) (abs_nonneg _)

private theorem grid_far_radius {y z : Torus} (hb : 1 ≤ b) (hl : 0 < l)
    (hsep : l * separation b ≤ flatDist y z) (hx : flatDist x y ≤ l/b/4) :
    3/4 * separation b ≤ flatDist x z/l := by
  have ht := flatDist_triangle y x z
  rw [flatDist_comm y x] at ht
  rw [div_eq_mul_inv l b] at hx
  rw [le_div_iff₀ hl]
  linarith [mul_le_mul_of_nonneg_left (radius_small hb) hl.le]

@[expose] def gridOtherCost := (4/3:ℝ)^3 * valueTailCost greenCost * gridMass

private theorem gridOtherCost_pos : 0 < gridOtherCost :=
  mul_pos (mul_pos (by norm_num) value_cost_pos) gridMass_pos

private theorem gridCopy_far (hb : 1 ≤ b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hK : K.rOut ≤ 1)
    (hp : p ∈ copies (activeOrbits Q d b m e G z t))
    (hr : l * gridRadius Q d b z p.1 ≤ 1/100)
    (hx : 3/4 * separation b ≤ flatDist x (gridCopyPos l X t p)/l) :
    ‖gridCopyWave l Q d b m e G z K X t p x‖ ≤ gridOtherCost * b^(-farDecay) := by
  have hb' := zero_lt_one.trans_le hb
  have hi := gridCopy_active_mem hp
  have hs := gridRadius_pos hb' hd Q hi
  have ha := gridAmplitude_mass (t := t) (e := e) (Q := Q) hb' hd hm hG hi
  have hv := value_cost_pos
  have hδ := separation_pos hb'
  rw [gridCopyWave,Pi.smul_apply,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (profile_tail hl hs hr hK (gridCopyDir_norm z p) _ _)
    (abs_nonneg _)).trans ?_
  rw [← mul_div_assoc,mul_left_comm |gridAmplitude _ _ _ _ _ _ _ _ _|]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < (3/4*separation b)^3)
    (pow_le_pow_left₀ (by positivity) (hx.trans (le_add_of_nonneg_left hs.le)) 3)).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha hv.le)
    (by positivity : 0 ≤ (3/4*separation b)^3)).trans_eq ?_
  rw [← far_exponent hb',gridOtherCost]
  ring

private theorem grid_interference (hb : 1 ≤ b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hK : K.rOut ≤ 1)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l * gridRadius Q d b z i ≤ 1/100)
    (hsep : GridSeparated l b z X t)
    (hp : p ∈ copies (activeOrbits Q d b m e G z t))
    (hx : flatDist x (gridCopyPos l X t p) ≤ l/b/4) :
    ‖gridWave l Q d b m e G z K X t x - gridCopyWave l Q d b m e G z K X t p x‖ ≤
      47 * gridOtherCost * b^(-farDecay) := by
  classical
  let I := copies (activeOrbits Q d b m e G z t)
  let W (i : GridCopy J) := gridCopyWave l Q d b m e G z K X t i x
  have hI : I.card ≤ 48 := activeCopies_card (zero_lt_one.trans_le hb)
  have hn : (I.erase p).card ≤ 47 := by
    rw [Finset.card_erase_of_mem hp]
    exact Nat.sub_le_sub_right hI 1
  have he : gridWave l Q d b m e G z K X t x = ∑ i ∈ I, W i := by
    rw [gridWave_active (zero_lt_one.trans_le hb),Finset.sum_apply]
    rfl
  rw [he]
  change ‖(∑ i ∈ I, W i) - W p‖ ≤ _
  rw [← Finset.sum_erase_eq_sub hp]
  have hmem {i} (hi : i ∈ I) : i ∈ copies (openOrbits b z t) :=
    copies_mem.mpr (activeOrbits_subset (copies_mem.mp hi))
  have hother (i) (hi : i ∈ I.erase p) : ‖W i‖ ≤ gridOtherCost * b^(-farDecay) := by
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    exact gridCopy_far hb hl hd hm hG hK hi (hr i.1 (copies_mem.mp hi))
      (grid_far_radius hb hl (hsep p (hmem hp) i (hmem hi) hne) hx)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hother).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul, mul_assoc (47:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
    (mul_pos gridOtherCost_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hb) _)).le

private theorem grid_dominant_core {u : Slice} (hb : 1 ≤ b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) (hG : ∀ s, G s ≤ 10) (hK : K.rOut ≤ 1/4)
    (hr : ∀ i ∈ activeOrbits Q d b m e G z t, l * gridRadius Q d b z i ≤ 1/100)
    (hf : √3 * greenCost 0 * (l/b)^3 ≤ 1/4)
    (hsep : GridSeparated l b z X t)
    (hp : p ∈ copies (activeOrbits Q d b m e G z t)) (hs : gridRadius Q d b z p.1 = b⁻¹)
    (hx : flatDist x (gridCopyPos l X t p) ≤ l/b/4) :
    3/2 * |gridAmplitude Q d b m e G z p.1 t| - 47 * gridOtherCost * b^(-farDecay) - ‖u x‖ ≤
      ‖(u + gridWave l Q d b m e G z K X t) x‖ := by
  have hr' : l/b ≤ 1/100 := by
    rw [div_eq_mul_inv,← hs]
    exact hr p.1 (copies_mem.mp hp)
  have hc := gridCopy_core (zero_lt_one.trans_le hb) hl hK hr' hf hs hx m e G
  have hi := grid_interference hb hl hd hm hG (by linarith : K.rOut ≤ 1) hr hsep hp hx
  let a := gridWave l Q d b m e G z K X t x
  let w := gridCopyWave l Q d b m e G z K X t p x
  have h₁ : ‖w‖ ≤ ‖a‖ + ‖a-w‖ := by simpa using norm_sub_le a (a-w)
  have h₂ : ‖a‖ ≤ ‖u x + a‖ + ‖u x‖ := by simpa using norm_sub_le (u x + a) (u x)
  rw [Pi.add_apply]
  exact (sub_le_iff_le_add.mpr ((sub_le_iff_le_add.mpr
    (hc.trans (h₁.trans (add_le_add le_rfl hi)))).trans h₂))

theorem grid_peak_copy {u : Slice}
    (hb : 1 ≤ b) (hl : 0 < l) (hd : ∀ k, 0 < d k) (hG : ∀ s, G s ≤ 10)
    (hK : K.rOut ≤ 1/4) (hr : ∀ i ∈ selectedOrbits z, l * gridRadius Q d b z i ≤ 1/100)
    (hf : √3 * greenCost 0 * (l/b)^3 ≤ 1/4) (hη : η b γ ≤ 1/16)
    (he : 1 ≤ e s) (hg : min (e s) 1 ≤ G s) (hj : adjacent s ⊆ J)
    (hsep : GridSeparated l b z X (τ b*s)) (hu : ∀ x, ‖u x‖ ≤ 1)
    (hsize : 2 * (47 * gridOtherCost + 1) / coreFactor ≤ b) :
    let w := gridWave l Q d b (η b γ) e G z K X (τ b*s)
    ∃ j : ↥J, (j,true) ∈ activeOrbits Q d b (η b γ) e G z (τ b*s) ∧
      coreFactor * (τ b)⁻¹ ≤ gridAmplitude Q d b (η b γ) e G z (j,true) (τ b*s) ∧
      ∀ x, flatDist x (scaledWrap l (X (j,true) (τ b*s))) ≤ l/b/4 →
        coreFactor * (b^2/l) ≤ ‖(U b l • (u+w)) x‖ := by
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨j,hj,hA,hs⟩ := active_compensation hb' hd hη he hg hj Q z
  let p : GridCopy J := ((j,true),1)
  have hp : p ∈ copies (activeOrbits Q d b (η b γ) e G z (τ b*s)) := copies_mem.mpr hj
  have hfine : 47 * gridOtherCost * b^(-farDecay) ≤ 47 * gridOtherCost :=
    mul_le_of_le_one_right (mul_nonneg (by norm_num) gridOtherCost_pos.le)
      (Real.rpow_le_one_of_one_le_of_nonpos hb (neg_nonpos.mpr farDecay_pos.le))
  have hc := (div_le_iff₀' coreFactor_pos).mp (hsize.trans (inverse_τ_ge hb))
  intro w
  refine ⟨j,hj,hA,fun x hx => ?_⟩
  have hx' : flatDist x (gridCopyPos l X (τ b*s) p) ≤ l/b/4 := by
    simpa only [p,gridCopyPos,act_one] using hx
  have hm := grid_dominant_core (u := u) hb hl hd (η_pos hb' γ) hG hK
    (fun i hi => hr i (mem_openOrbits.mp (activeOrbits_subset hi)).1) hf hsep hp hs hx'
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (U_pos hb' hl).le,← U_peak hb',mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hm) (U_pos hb' hl).le
  have ha := hA.trans (le_abs_self _)
  change coreFactor * (τ b)⁻¹ ≤
    3/2 * |gridAmplitude Q d b (η b γ) e G z (j,true) (τ b*s)| - _ - _
  linarith only [ha,hc,hfine,hu x]

end CriticalNS.Scheme

end Shard_GridPeakCore

section Shard_GridResidual

/-! Advance in one step from the post-time-correction equation by adding the full grid pulse family. Both gated and ungated corrections require only a total budget for the prior residual plus low-pass point forces. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Scale Directions ChoiceSpace
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}

    {i : GridIndex J} {l γ a T : ℝ} {E : ℝ → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

open Hill

variable {V : Velocity} {v y U w : Slice} {F H M : Residual} {ℓ ν : ℝ}
    {R T : TensorField} {A₀ S₀ A₁ S₁ A₂ S₂ A₃ S₃ A₄ S₄ : ℝ}

@[expose] def waveResidual (D ν : ℝ) (H M : Residual) {R T : TensorField} {w : Slice}
    (hR : SmoothTensor R) (hw : SmoothSlice w) (hT : SmoothTensor T) : Residual :=
  H + stressResidual D hR + M - ν • sliceResidual D (smooth_physicalLaplace hw D) +
    stressResidual D hT

private theorem waveResidual_price (hD : 0 < D) (hH : DualPrice D H A₀ S₀)
    (hR : StressPrice D R S₁ A₁) (hM : DualPrice D M A₂ S₂)
    (hw : SmoothSlice w) (hν : DualPrice D (ν • sliceResidual D
      (smooth_physicalLaplace hw D)) A₃ S₃)
    (hT : StressPrice D T S₄ A₄) :
    DualPrice D (waveResidual D ν H M hR.smooth hw hT.smooth)
      (A₀+A₁+A₂+A₃+A₄) (S₀+S₁+S₂+S₃+S₄) :=
  (((hH.add (.of_stress hD hR)).add hM).sub hν).add (.of_stress hD hT)

private theorem gridWave_after_correction
    (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*K.rOut < 1/2) (hℓ : 0 < ℓ)
    (hu : SmoothSlice (V t)) (hv : SmoothSlice v) (hy : SmoothSlice y)
    (hU : SmoothSlice U) (hH : StepEquation l⁻¹ ν (V t + v + y) U H) :
    let g := impulseSum (fun j : ↥J => rawCell l⁻¹ b Q m d e G j) z t
    let w := gridWave l Q d b m e G z K X t
    let hW : SmoothSlice w := gridWave_smooth hb hl hd hk
    let hS : ∀ p ∈ copies (openOrbits b z t), SmoothSlice (gridCopySource l Q d b m e G z K X t p) :=
      gridCopySource_smooth hb hl hd hk
    let hM : SmoothTensor (gridMixStress l Q d b m e G z K X t (V t) v y) :=
      gridMixStress_smooth hb hl hd hk hu hv hy
    let hT : SmoothTensor (gridSelfStress l Q d b m e G z K X t) := gridSelfStress_smooth hb hl hd hk
    StepEquation l⁻¹ ν (V t + v + y + w)
      (U + leray (gridWaveRate l Q d b m e G z K X V t))
      (waveResidual l⁻¹ ν (H + lowResidual hℓ g)
        (gridModulation l Q d b m e G z K X t hℓ hS) hM hW hT) := by
  intro g w hW hS hM hT
  have hz : SmoothSlice (0 : Slice) := fun _ => contDiff_const
  let P := sliceResidual l⁻¹ (momentum_smooth (hu.add hv) hU l⁻¹ ν)
  have hp : StepEquation l⁻¹ ν (V t + v) U P := fun _ => rfl
  have hzero : lowResidual hℓ 0 = 0 := rfl
  have hR (φ : SpatialTest) : boxPair l⁻¹ φ (rawMomentum l⁻¹ ν (V t + v) y 0) =
      -lowResidual hℓ 0 φ - lowResidual hℓ g φ + (H - P + lowResidual hℓ g) φ := by
    have hm := momentum_update l⁻¹ ν (hu.add hv) hy U 0
    rw [add_zero] at hm
    rw [hzero,LinearMap.zero_apply,LinearMap.add_apply,LinearMap.sub_apply,hH φ,hp φ,hm,
      boxPair_add _ _ (momentum_smooth (hu.add hv) hU _ _)
        (smooth_rawMomentum (hu.add hv) hy hz _ _)]
    ring
  have ha := gridWave_assemble (X := X) hb hl hd hk hℓ hu hv hy hU hz hp hR
  dsimp only at ha
  have he : P - lowResidual hℓ 0 + (H - P + lowResidual hℓ g) = H + lowResidual hℓ g := by
    rw [hzero]
    abel
  rw [add_zero,he] at ha
  exact ha

@[expose] def gridForcePrice (Q l b a M U A₀ A₁ : ℝ) :=
  A₀ + A₁ + (1+lowMass)*switchBudget U + 48*gridLaplaceCost Q +
    defectPrice (M/CV) a (gridRadiusUpper Q) (gridProfileLog l b Q) /
      gridRadiusLower Q * b ^ (-selfForceDecay)

@[expose] def gridStressPrice (Q l b a M U ℓ S₀ S₁ : ℝ) :=
  S₀ + S₁ + (5/2+lowMoment)*switchBudget U*ℓ + 48*gridGradientCost Q*b⁻¹ +
    defectPrice (M / CV) a (gridRadiusUpper Q) (gridProfileLog l b Q) * b ^ (-selfStressDecay)

theorem gridWave_step {N c : ℝ}
    (hb : 1 ≤ b) (hl : 0 < l) (hl' : l ≤ a/b)
    (hd : ∀ k, b^(-γ₂) ≤ d k) (hK : K.rOut ≤ 1/b^4)
    (hs : 100*(a*gridRadiusUpper Q) ≤ b^(2-γ₂/3))
    (hgap : 4*gridRadiusUpper Q ≤ b^(1-separationExp-γ₂/3))
    (hℓ : b^(-γ₂) ≤ ℓ) (hh : 0 < ℓ/l⁻¹)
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
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb' _).trans_le (hd k)
  have hk := kernel_radius_le_one hb hK
  have hsmall (i : GridIndex J) (hi : i ∈ selectedOrbits z) :
      l*gridRadius Q d b z i ≤ 1/100 :=
    gridRadius_small hb hl hl' γ₂_nonneg hd hs hi
  have h₀ (i) (hi : i ∈ openOrbits b z t) : l*gridRadius Q d b z i*K.rOut < 1/2 ∧
      l*gridRadius Q d b z i*(1+K.rOut) < 1/2 := by
    have hi' := (mem_openOrbits.mp hi).1
    constructor <;> nlinarith [mul_pos hl (gridRadius_pos hb' hd' Q hi'),hsmall i hi']
  have h₁ := fun i hi => (h₀ i hi).1
  have h₂ := fun i hi => (h₀ i hi).2
  have hw := gridWave_smooth (X := X) (m := m) (e := e) (G := G) hb' hl hd' h₁
  have hS := gridCopySource_smooth (X := X) (m := m) (e := e) (G := G) hb' hl hd' h₁
  have hν := gridWave_viscosity hb' hl hd' hk (fun i hi =>
    hsmall i (mem_openOrbits.mp (activeOrbits_subset hi)).1) hm hG hw
  have hT := gridSelfStress_price (X := X) hb hl hl' hK γ₂_nonneg hd hs hn
    selfStressDecay_le_eight (by unfold selfStressDecay; linarith)
  rw [show (1 : ℝ) - selfStressDecay = -selfForceDecay by
    unfold selfStressDecay selfForceDecay; ring] at hT
  obtain ⟨hforce,hstress⟩ := gridModulation_placement hb hl hd hk hgap h₂ hℓ hh hS hc hL hmove
  have hs₀ := switchBudget_nonneg hc
  have hs₁ := lowMass_pos
  have hs₂ := lowMoment_pos
  have hs₃ := (Real.rpow_pos_of_pos hb' _).trans_le hℓ
  have hM : DualPrice l⁻¹ (gridModulation l Q d b m e G z K X t hh hS)
      ((1+lowMass)*switchBudget c) ((5/2+lowMoment)*switchBudget c*ℓ) :=
    ⟨hforce,hstress.trans (ENNReal.ofReal_le_ofReal (gridModulation_price hb hℓ hc)),
      by positivity,by positivity⟩
  exact ⟨_,gridWave_after_correction (X := X) hb' hl hd' h₁ hh hu hv hy hU hH,
    waveResidual_price (inv_pos.mpr hl) hp hMix hM hw hν hT⟩

end CriticalNS.Scheme

end Shard_GridResidual

section Shard_GridLayer

/-! Radius variation from the active-window midpoint to the current instant consumes at most 3/40 of a layer width, leaving 117/40 layer widths available between layers 7 and 10. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Hill Pulse Scale Directions ChoiceSpace
open scoped NNReal
variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s l : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {V : Velocity}

open Radial
variable {i : GridIndex J} {n : ℕ} {E : ℝ → ℝ} {a c : ℝ} {H : ℝ≥0}

private theorem window_clearance {R S : ℝ} (hs : 0 < S)
    (hr : |R-S| / S < zeta n/10) :
    layer n R 7 + 117/40 * (zeta n * S) < layer n S 10 := by
  have h := layer_moving hs (by norm_num : (0:ℝ) ≤ 7) (by norm_num) hr
  unfold layer at h ⊢
  linarith

private theorem grid_window_clearance (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith H E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a)
    (hw : windowRate H b a γ₁ < zeta n/20)
    (ht : t ∈ gridWindow b i) (hact : 6 * η b γ₁ ≤ energyTime E b a t) :
    let R := shellRadius E c b a
    layer n (R (midpoint b i.1)) 7 + 117/40 * (zeta n * R t) < layer n (R t) 10 := by
  have hτ := τ_pos hb
  have h := active_window he hK hc hb ha hw (I := wide b i.1)
    (fun s hs u hu => (wide_diam _ s hs u hu).trans (by linarith)) ⟨t,ht,hact⟩
  exact window_clearance (shellRadius_pos he hc hb ha (h.1 t ht).le)
    (h.2 _ (midpoint_mem_wide hb i.1) _ ht)

private theorem gridPoint_layer (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith H E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hD : 0 < D)
    (hw : windowRate H b a γ₁ < zeta n/20)
    (ht : t ∈ gridWindow b i) (hact : 6 * η b γ₁ ≤ energyTime E b a t)
    (hd : ∀ k, 0 < d k) (hm : 0 < m) (hG : ∀ s, G s ≤ 10)
    (hA : ContinuousOn (gridAmplitude Q d b m e G z i) (gridWindow b i))
    (hbase : D * flatDist (anchor (z i.1).1) 0 ≤ layer n (shellRadius E c b a (midpoint b i.1)) 7)
    (hbudget : 4*gridHeight Q/3 ≤ 117/40 * (zeta n * shellRadius E c b a t)) :
    flatDist (scaledWrap D⁻¹ (gridCenter D Q d b m e G z i t)) 0 <
      layer n (shellRadius E c b a t) 10 / D := by
  rw [lt_div_iff₀ hD,mul_comm]
  exact ((gridPoint_travel hD hb hd hm hG hA ht).trans (add_le_add hbase hbudget)).trans_lt
    (grid_window_clearance he hK hc hb ha hw ht hact)

private theorem gridInput_layer {y : Vec} {M : ℝ} (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith H E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hD : 0 < D)
    (hw : windowRate H b a γ₁ < zeta n/20)
    (ht : t ∈ gridWindow b i) (hact : 6 * η b γ₁ ≤ energyTime E b a t)
    (hd : ∀ k, 0 < d k) (hm : 0 < m) (hG : ∀ s, G s ≤ 10)
    (hA : ContinuousOn (gridAmplitude Q d b m e G z i) (gridWindow b i))
    (hX : CenterMotion D⁻¹ (gridWindow b i) V (gridAmplitude Q d b m e G z i) (gridDir z i) (X i))
    (hi : X i (gridStart b i) = gridCenter D Q d b m e G z i (gridStart b i) + y)
    (hv : ∀ u ∈ gridWindow b i, ‖V u (scaledWrap D⁻¹ (X i u))‖ ≤ M)
    (hbase : D * flatDist (anchor (z i.1).1) 0 ≤ layer n (shellRadius E c b a (midpoint b i.1)) 7)
    (hbudget : 4*gridHeight Q/3 + ‖y‖ + M*(t-gridStart b i) + gridRadius Q d b z i*(1+K.rOut)
      ≤ 117/40 * (zeta n * shellRadius E c b a t)) :
    flatDist (scaledWrap D⁻¹ (X i t)) 0 + D⁻¹*gridRadius Q d b z i*(1+K.rOut) <
      layer n (shellRadius E c b a t) 10 / D := by
  rw [lt_div_iff₀ hD,mul_comm,mul_add,← mul_assoc D,← mul_assoc D,mul_inv_cancel₀ hD.ne',one_mul]
  have h := gridActual_travel hD hb hd hm hG hA hX hi hv ht
  have hwin := grid_window_clearance he hK hc hb ha hw ht hact
  dsimp only at hwin
  linarith only [hbase,hbudget,h,hwin]


end CriticalNS.Scheme

end Shard_GridLayer

section Shard_GridWindowLayer

/-! Deduce vanishing of all amplitudes at low-energy times from the realized nominal energy, and account for radius margins and displacements along moving time windows. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Hill Pulse Scale Directions ChoiceSpace
open scoped NNReal
variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s l : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {V : Velocity}

open Radial
variable {i : GridIndex J} {n : ℕ} {E : ℝ → ℝ} {a c : ℝ} {H : ℝ≥0}
variable {k : ℕ} {T : ℝ} {v : Velocity}

theorem SupportedOptions.low_amplitude
    {d : Fin (k+1) → ℝ} {z : ↥(timeCells (T/spacing b a)) → OptionSpace (Fin (k+1))}
    (hz : SupportedOptions (energyAt E b a) z) (hb : 0 < b) (ha : 0 < a) (hd : ∀ i, 0 < d i)
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hη : η b γ₁ ≤ 1/16)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ (1/4) * |s-t|)
    (hg : ∀ s, gap (E s) a (energy v s))
    (ht : energyTime E b a t ≤ 6 * η b γ₁) (Q : ℝ) (i : GridIndex (timeCells (T/spacing b a))) :
    gridAmplitude Q d b (η b γ₁) (energyAt E b a) (gapAt E v b a) z i t = 0 := by
  rw [energyTime_eq E hb ha] at ht
  have hh := hz.nominal (s := t / τ b) hb ha hd Q hT hη he (hg _)
  rw [Energy.target_zero (η_pos hb _) ht, sq, zero_mul, mul_div_cancel₀ _ (τ_pos hb).ne'] at hh
  exact gridAmplitude_of_zero_nominal hb hd hh i

@[expose] def travelBudget (Q : ℝ) := 4*gridHeight Q/3 + 3 + 2*gridRadiusUpper Q

private theorem travelBudget_path (Q : ℝ) : 4*gridHeight Q/3 ≤ travelBudget Q := by
  unfold travelBudget
  linarith [gridRadiusUpper_pos Q]

private theorem travelBudget_pos (Q : ℝ) : 0 < travelBudget Q :=
  lt_of_lt_of_le (by have := gridHeight_pos Q; positivity) (travelBudget_path Q)

private theorem travelBudget_bound {y : Vec} {M ℓ : ℝ} (hb : 1 ≤ b)
    (hd : ∀ k, b^(-γ₂) ≤ d k) (hk : K.rOut ≤ 1)
    (hi : i ∈ selectedOrbits z) (ht : t ∈ gridWindow b i)
    (hℓ : ℓ ≤ 2*η b γ₂) (hy : ‖y‖ ≤ ℓ) (hm : 0 ≤ M)
    (hM : 4 * τ b / 3 * M ≤ separation b) :
    4*gridHeight Q/3 + ‖y‖ + M*(t-gridStart b i) + gridRadius Q d b z i*(1+K.rOut)
      ≤ travelBudget Q := by
  have hb₀ := zero_lt_one.trans_le hb
  have hγ := γ₁_pos.le.trans γ₁_lt_γ₂.le
  have hd₀ : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb₀ _).trans_le (hd k)
  have h₁ : gridRadius Q d b z i ≤ gridRadiusUpper Q :=
    (gridRadius_upper hb hγ hd hi).trans (mul_le_of_le_one_right (gridRadiusUpper_pos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos hb (by linarith [γ₂_lt_quarter])))
  have h₂ := mul_le_mul_of_nonneg_left (show 1 + K.rOut ≤ 2 by linarith)
    (gridRadius_pos hb₀ hd₀ Q hi).le
  have h₃ : M * (t - gridStart b i) ≤ separation b := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (wide_diam _ _ ht _ (left_mem_Icc.mpr (gridEdge_order hb₀ i)))) hm).trans hM
  have h₄ : separation b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb
    (by unfold separationExp; linarith [σ_pos])
  unfold travelBudget
  linarith only [h₁,h₂,h₃,h₄,hy,hℓ,η_le_one hb hγ]

theorem travelBudget_eventual {d₀ : ℝ} (he : ∀ t, 0 ≤ E t) (H : ℝ≥0)
    (hc : 0 < c) (hd : 0 < d₀) (Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let b := pace.B N n
      let a := pace.δ d₀ γ₁ N n
      windowRate H b a γ₁ < zeta n/20 ∧
      ∀ t, 2 * η b γ₁ ≤ energyTime E b a t →
        travelBudget Q ≤ 117/40 * (zeta n * shellRadius E c b a t) := by
  filter_upwards [eventually_window_rate (pace := pace) H hd γ₁_pos.le (by linarith [γ₁_lt_one_seventh]),
    eventually_radius_gain (pace := pace) he hc hd γ₁_pos.le radiusExp_pos
      (travelBudget_pos Q).le] with N hw hr
  intro n b a
  refine ⟨hw n,fun t ht => ?_⟩
  have h := hr n t ht
  rw [Real.rpow_zero,mul_one] at h
  exact h.le.trans (le_mul_of_one_le_left ((travelBudget_pos Q).trans h).le (by norm_num))


end CriticalNS.Scheme

end Shard_GridWindowLayer

section Shard_GridSourceFixed

/-! Connect realized amplitudes and support control to the point-force identity. All amplitudes vanish when energy is too low; when nonzero, point forces inside layer 10 are preserved under layer-13 tests. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Hill Pulse Scale Directions ChoiceSpace
open scoped NNReal
variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s l : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {V : Velocity}

open Radial
variable {i : GridIndex J} {n : ℕ} {E : ℝ → ℝ} {a c : ℝ} {H : ℝ≥0}

variable {C : ℝ} {v : Velocity}

theorem gridAmplitude_uniform (hb : 0 < b) (ha : 0 < a) (hd : ∀ i, 0 < d i)
    (hη : η b γ₁ ≤ 1/16) (hg : ∀ s, gap (E s) a (energy v s))
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ √(η b γ₁) * |s-t|)
    (h₀ : ∀ s t, |gapAt E v b a s - gapAt E v b a t| ≤ (1/4+4*C) * |s-t|)
    (Q : ℝ) (z : ↥J → OptionSpace ι) (i : GridIndex J) :
    LipschitzWith (max primaryPeak (amplitudePrice C) / τ b ^ 2).toNNReal
      (gridAmplitude Q d b (η b γ₁) (energyAt E b a) (gapAt E v b a) z i) := by
  refine gridAmplitude_lip hb hd (le_max_left _ _) (fun j => ?_) i
  exact (cellAmp_uniform hd hb ha hη hg he h₀ Q j (kind (z j).1)).weaken
    (Real.toNNReal_mono (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

theorem grid_source_fixed (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith H E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hD : 0 < D)
    (hw : windowRate H b a γ₁ < zeta n/20)
    (hd : ∀ k, 0 < d k) (hG : ∀ s, G s ≤ 10)
    (hA : ∀ i, ContinuousOn (gridAmplitude Q d b (η b γ₁) e G z i) (gridWindow b i))
    (hlow : energyTime E b a t ≤ 6*η b γ₁ →
      ∀ i, gridAmplitude Q d b (η b γ₁) e G z i t = 0)
    (hbase : ∀ j : ↥J, D * flatDist (anchor (z j).1) 0 ≤
      layer n (shellRadius E c b a (midpoint b j)) 7)
    (hbudget : 2*η b γ₁ ≤ energyTime E b a t →
      travelBudget Q ≤ 117/40 * (zeta n * shellRadius E c b a t))
    (hR : 0 < extendedRadius E c b a (η b γ₁) t)
    (hr : extendedRadius E c b a (η b γ₁) t ≤ D/40) :
    let μ := impulseSum (fun j : ↥J => rawCell D b Q (η b γ₁) d e G j) z t
    gatedLayer n hR hr (gateTime E b a (η b γ₁) t) μ = μ := by
  refine impulseSum_fixed hb hd hR hr fun i hi hne => ?_
  have hη := η_pos hb γ₁
  have hact : 6*η b γ₁ < energyTime E b a t := lt_of_not_ge fun h => hne (hlow h i)
  refine ⟨switch_one hη (by linarith),?_⟩
  rw [extendedRadius_eq ha (by linarith : η b γ₁ ≤ energyTime E b a t)]
  exact (gridPoint_layer he hK hc hb ha hD hw (mem_openOrbits.mp hi).2 hact.le hd hη hG
    (hA i) (hbase i.1) ((travelBudget_path Q).trans (hbudget (by linarith)))).le

private theorem gridWaveInput_zero (h : ∀ i, gridAmplitude Q d b m e G z i t = 0) :
    gridWaveInput l Q d b m e G z K X t = 0 := by
  funext x
  simp [gridWaveInput,pulseOrbit,h]


theorem grid_input_local {y : GridIndex J → Vec} {M ℓ : ℝ}
    (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith H E)
    (hc : 0 < c) (hb : 1 ≤ b) (ha : 0 < a) (hD : 0 < D)
    (hw : windowRate H b a γ₁ < zeta n/20)
    (hd : ∀ k, b^(-γ₂) ≤ d k) (hG : ∀ s, G s ≤ 10)
    (hA : ∀ i, ContinuousOn (gridAmplitude Q d b (η b γ₁) e G z i) (gridWindow b i))
    (hlow : energyTime E b a t ≤ 6*η b γ₁ →
      ∀ i, gridAmplitude Q d b (η b γ₁) e G z i t = 0)
    (hbase : ∀ j : ↥J, D * flatDist (anchor (z j).1) 0 ≤
      layer n (shellRadius E c b a (midpoint b j)) 7)
    (hbudget : 2*η b γ₁ ≤ energyTime E b a t →
      travelBudget Q ≤ 117/40 * (zeta n * shellRadius E c b a t))
    (hk : K.rOut ≤ 1)
    (hinv : ∀ g y, K.normed volume (rotate g y) = K.normed volume y)
    (hℓ : ℓ ≤ 2*η b γ₂) (hy : ∀ i ∈ selectedOrbits z, ‖y i‖ ≤ ℓ)
    (hm : 0 ≤ M) (hM : 4 * τ b / 3 * M ≤ separation b)
    (hX : ∀ i ∈ selectedOrbits z,
      X i (gridStart b i) = gridCenter D Q d b (η b γ₁) e G z i (gridStart b i) + y i ∧
      CenterMotion D⁻¹ (gridWindow b i) V (gridAmplitude Q d b (η b γ₁) e G z i) (gridDir z i) (X i))
    (hv : ∀ i ∈ selectedOrbits z, ∀ u ∈ gridWindow b i, ‖V u (scaledWrap D⁻¹ (X i u))‖ ≤ M) :
    let w := gridWaveInput D⁻¹ Q d b (η b γ₁) e G z K X t
    (energyTime E b a t ≤ 6*η b γ₁ → w = 0) ∧ Equivariant w ∧
      ∀ x, layer n (shellRadius E c b a t) 10 / D < flatDist x 0 → w x = 0 := by
  have hb₀ := zero_lt_one.trans_le hb
  have hη := η_pos hb₀ γ₁
  have hd₀ : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb₀ _).trans_le (hd k)
  refine ⟨fun ht => gridWaveInput_zero (hlow ht),gridWaveInput_equivariant hinv,
    gridWaveInput_outside hb₀ (inv_pos.mpr hD) hd₀ hinv ?_⟩
  intro i hi hne
  obtain ⟨hs,ht⟩ := mem_openOrbits.mp hi
  have hact : 6*η b γ₁ < energyTime E b a t := lt_of_not_ge fun h => hne (hlow h i)
  exact (gridInput_layer he hK hc hb₀ ha hD hw ht hact.le hd₀ hη hG (hA i)
    (hX i hs).2 (hX i hs).1 (hv i hs) (hbase i.1)
    ((travelBudget_bound hb hd hk hs ht hℓ (hy i hs) hm hM).trans (hbudget (by linarith)))).le


end CriticalNS.Scheme

end Shard_GridSourceFixed

section Shard_MovingTrace

/-! Extend the localized preimage of the correction field from the selection interval to the whole real line. Both endpoints of the orbit grid already lie outside the time support of the energy, where the gate vanishes. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial
open scoped NNReal
variable {n : ℕ} {E : ℝ → ℝ} {b a c D q t α β σ T : ℝ}
    {W Y Z H : Velocity} {R' : ℝ → ℝ} {ψ : ℝ → Torus → ℝ}

private theorem energyTime_inside (hb : 0 < b) (ha : 0 < a)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1) (ht : energyTime E b a t ≠ 0) :
    |t| < gridEnd b (T/spacing b a) := by
  rw [energyTime_eq E hb ha,energyAt] at ht
  have hn : E (spacing b a * (t / τ b)) ≠ 0 := fun h => by rw [h,zero_div] at ht; contradiction
  have hp := spacing_pos hb ha
  have hτ := τ_pos hb
  have hu := hT _ hn
  rw [abs_mul,abs_of_pos hp] at hu
  have hh : |t / τ b| ≤ T/spacing b a :=
    (le_div_iff₀ hp).mpr (by linarith)
  rw [abs_div,abs_of_pos hτ] at hh
  unfold gridEnd
  exact (div_lt_iff₀' hτ).mp (by linarith : |t| / τ b < T/spacing b a + 4)

theorem energyTime_external (hb : 0 < b) (ha : 0 < a)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (ht : t ∉ Ioo α β) : energyTime E b a t = 0 := by
  by_contra h
  obtain ⟨hl,hr⟩ := abs_lt.mp (energyTime_inside hb ha hT h)
  exact ht ⟨lt_of_le_of_lt (hwin (left_mem_Icc.mpr (hl.trans hr).le)).1 hl,
    lt_of_lt_of_le hr (hwin (right_mem_Icc.mpr (hl.trans hr).le)).2⟩

theorem equivariant_null : Equivariant 0 := by
  intro g x
  simp

variable (m : MovingCut α β σ (relativeRadius D (extendedRadius E c b a q)) R'
    (layerGate n D 13 17 (extendedRadius E c b a q) (gateTime E b a q)) ψ)
include m

theorem localInput_quiet (hq : 0 < q)
    (hR : 0 < extendedRadius E c b a q t) (hr : extendedRadius E c b a q t ≤ D/40)
    (Z : Velocity) (ht : energyTime E b a t ≤ 2*q) :
    m.localInput Z t = 0 := by
  rw [m.localInput_layer Z hR hr,(gateTime_off hq ht).1,zero_smul]

private theorem localInput_layer_outside (ha : 0 < a) (hq : 0 < q)
    (hR : 0 < extendedRadius E c b a q t) (hr : extendedRadius E c b a q t ≤ D/40)
    (Z : Velocity) (x : Torus) (hx : layer n (shellRadius E c b a t) 17 / D < flatDist x 0) :
    m.localInput Z t x = 0 := by
  rcases le_or_gt (energyTime E b a t) (2*q) with ht|ht
  · rw [localInput_quiet m hq hR hr Z ht]
    rfl
  have hd : 0 < D := by linarith
  rw [← extendedRadius_eq ha (by linarith : q ≤ energyTime E b a t) c] at hx
  rw [m.localInput_layer Z hR hr,Pi.smul_apply,
    unitLocal_outside (m.pos t)
      (layer_bounds n hR hd (by norm_num : (0:ℝ) ≤ 17) (by norm_num)).1
      (layer_small n hR hr (by norm_num) (by norm_num))
      (layerCut_outside n hR hd (by norm_num)) _ x hx,smul_zero]

theorem localInput_equivariant (ht : t ∈ Icc α β) (hz : Equivariant (Z t)) :
    Equivariant (m.localInput Z t) :=
  unitLocal_equivariant (m.pos t) (m.smooth t ht)
    (fun g x => by simp only [layerGate,layerCut,cutoff_act]) hz


private theorem localInput_global (hb : 0 < b) (ha : 0 < a) (hq : 0 < q)
    (hR : ∀ t, 0 < extendedRadius E c b a q t) (hr : ∀ t, extendedRadius E c b a q t ≤ D/40)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (hab : α ≤ β) (h : TimeTrace Z H α β) :
    GlobalTrace (m.localInput Z) (extendZero α β (m.slope Z H)) := by
  have hzero : ∀ t, t ∉ Ioo α β → m.localInput Z t = 0 := by
    intro t ht
    exact localInput_quiet m hq (hR t) (hr t) Z
      ((energyTime_external hb ha hT hwin ht).trans_le (by positivity))
  have he : extendZero α β (m.localInput Z) = m.localInput Z := by
    funext t
    by_cases ht : t ∈ Icc α β
    · exact extendZero_on ht _
    exact (extendZero_off ht _).trans (hzero t (fun h => ht (Ioo_subset_Icc_self h))).symm
  have h' := (h.localize m).extend hab (hzero α (by simp)) (hzero β (by simp))
  rwa [he] at h'

omit m in
structure LayerTrace (n : ℕ) (E : ℝ → ℝ) (c b a D k q : ℝ) (W Y : Velocity) : Prop where
  trace : GlobalTrace W Y
  localAt : ∀ t, (energyTime E b a t ≤ q → W t = 0) ∧ Equivariant (W t) ∧
    ∀ x, layer n (shellRadius E c b a t) k / D < flatDist x 0 → W t x = 0

theorem localInput_trace (hb : 0 < b) (ha : 0 < a) (hq : 0 < q)
    (hR : ∀ t, 0 < extendedRadius E c b a q t) (hr : ∀ t, extendedRadius E c b a q t ≤ D/40)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (hab : α ≤ β) (h : TimeTrace Z H α β) (hz : ∀ t ∈ Icc α β, Equivariant (Z t)) :
    LayerTrace n E c b a D 17 (2*q) (m.localInput Z) (extendZero α β (m.slope Z H)) := by
  refine ⟨localInput_global m hb ha hq hR hr hT hwin hab h, fun t => ?_⟩
  have ht := localInput_quiet m hq (hR t) (hr t) Z
  refine ⟨ht,?_,localInput_layer_outside m ha hq (hR t) (hr t) Z⟩
  by_cases hm : t ∈ Icc α β
  · exact localInput_equivariant m hm (hz t hm)
  rw [ht ((energyTime_external hb ha hT hwin
    (fun hv => hm (Ioo_subset_Icc_self hv))).trans_le (by positivity))]
  exact equivariant_null


end CriticalNS.Scheme

end Shard_MovingTrace

section Shard_LayerTrace

/-! Layerwise support of the inductive preimage. Radii are used only on the preimage; the projected velocity retains equivariance while allowing nonlocal tails. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial
open scoped ENNReal NNReal
variable {n : ℕ} {E : ℝ → ℝ} {b a c l D q r t k j : ℝ}
    {W Y Z H V : Velocity} {F : ℝ → Residual}

private theorem layer_mono_weak (n : ℕ) {R : ℝ} (hr : 0 ≤ R) : Monotone (layer n R) := by
  rcases hr.eq_or_lt with h|h
  · subst R
    intro i j _
    simp [layer]
  exact (layer_strict n h).monotone

theorem LayerTrace.mono (h : LayerTrace n E c b a D k q W Y)
    (hc : 0 ≤ c) (hb : 0 < b) (ha : 0 < a) (hD : 0 < D) (hkj : k ≤ j) (hr : r ≤ q) :
    LayerTrace n E c b a D j r W Y := by
  refine ⟨h.trace,fun t => ?_⟩
  obtain ⟨hz,he,hl⟩ := h.localAt t
  exact ⟨fun ht => hz (ht.trans hr), he, fun x hx => hl x <|
    lt_of_le_of_lt (div_le_div_of_nonneg_right
      (layer_mono_weak n (shellRadius_nonneg hc hb ha E t) hkj) hD.le) hx⟩

theorem LayerTrace.add (h : LayerTrace n E c b a D k q W Y)
    (g : LayerTrace n E c b a D k q Z H) :
    LayerTrace n E c b a D k q (W+Z) (Y+H) := by
  refine ⟨h.trace.add g.trace,fun t => ?_⟩
  obtain ⟨hz,he,hl⟩ := h.localAt t
  obtain ⟨gz,ge,gl⟩ := g.localAt t
  refine ⟨fun ht => by rw [Pi.add_apply,hz ht,gz ht,zero_add], gridEquivariant_add he ge,?_⟩
  intro x hx
  rw [Pi.add_apply,Pi.add_apply,hl x hx,gl x hx,zero_add]

private theorem LocatedInput.rescaled_trace (h : LocatedInput n E c a W Y)
    (hb : 0 < b) (hl : 0 < l) (he : b*l = a) :
    LayerTrace n E c b a (1/l) 0 2 (rescaledVelocity b l W) (rescaledSlope b l Y) := by
  subst a
  refine ⟨h.trace.rescale hb hl,fun t => ⟨?_,equivariant_scale (h.equiv _) _,?_⟩⟩
  · intro ht
    rw [rescaledVelocity,h.quiet _ ((quiet_physical hb hl t E 2).mp ht),smul_zero]
  intro x hx
  rw [layer_zero,radius_physical hb hl] at hx
  rw [rescaledVelocity,Pi.smul_apply,h.outside _ _ hx,smul_zero]

private theorem LocatedInput.next_layer {P M : Velocity} (h : LocatedInput n E c a W Y)
    (hb : 0 < b) (hl : 0 < l) (he : b*l = a) (hc : 0 ≤ c) (hq : 0 < q) (hsmall : 2*q ≤ 2)
    (hz : LayerTrace n E c b a (1/l) 17 (2*q) Z H)
    (hw : LayerTrace n E c b a (1/l) 10 (6*q) P M) :
    LayerTrace n E c b a (1/l) 17 (2*q)
      (rescaledVelocity b l W + Z + P) (rescaledSlope b l Y + H + M) := by
  have ha := he ▸ mul_pos hb hl
  have hd := one_div_pos.mpr hl
  exact (((h.rescaled_trace hb hl he).mono hc hb ha hd (by norm_num) hsmall).add hz).add
    (hw.mono hc hb ha hd (by norm_num) (by linarith))


end CriticalNS.Scheme

end Shard_LayerTrace

section Shard_TraceEquation

/-! Equations on the selection interval yield the full-time equation. Set the residual to zero on the exceptional set of the time slope, and use the actual action of momentum on divergence-free tests at full-measure times. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial
open scoped ENNReal NNReal
variable {n : ℕ} {E : ℝ → ℝ} {b a c l D q r t k j : ℝ}
    {W Y Z H V : Velocity} {F : ℝ → Residual}

variable {ν α β T A S : ℝ} {u y : Slice} {R : Residual}

open Classical in
@[expose] def momentumResidual (D ν : ℝ) (u y : Slice) : Residual :=
  if h : SmoothSlice (momentum D ν u y) then sliceResidual D h else 0

private theorem StepEquation.residual_eq (h : StepEquation D ν u y R)
    (hu : SmoothSlice u) (hy : SmoothSlice y) : momentumResidual D ν u y = R := by
  rw [momentumResidual,dite_eq_left (momentum_smooth hu hy D ν)]
  ext φ
  exact (h φ).symm

@[expose] def traceResidual (D ν : ℝ) (W Y : Velocity) (t : ℝ) :=
  momentumResidual D ν (projectVelocity W t) (projectVelocity Y t)

private theorem projected_eqn (h : GlobalTrace W Y) (D ν : ℝ) :
    ∀ᵐ t, StepEquation D ν (projectVelocity W t) (projectVelocity Y t) (traceResidual D ν W Y t) := by
  filter_upwards [h.leray.slope] with t ht
  change SmoothSlice (projectVelocity Y t) at ht
  have hv : SmoothSlice (projectVelocity W t) := h.leray.smooth _
  intro φ
  rw [traceResidual,momentumResidual,dite_eq_left (momentum_smooth hv ht D ν)]
  rfl

private theorem LayerTrace.slope_quiet (h : LayerTrace n E c b a D k q W Y) :
    ∀ᵐ t, energyTime E b a t ≤ q → Y t = 0 := by
  filter_upwards [h.trace.derivative,ae_zero_epochs (E := Vec)
    {t | energyTime E b a t ≤ q}] with t hd hz
  intro ht
  funext x
  exact hz ht _ _ (fun s hs => congrFun ((h.localAt s).1 hs) x) (hd x)

theorem LayerTrace.exterior (h : LayerTrace n E c b a D k q W Y) (ν : ℝ) :
    ∀ᵐ t, energyTime E b a t ≤ q → traceResidual D ν W Y t = 0 := by
  filter_upwards [h.slope_quiet,h.trace.leray.slope] with t hy hs
  intro ht
  have he : StepEquation D ν (projectVelocity W t) (projectVelocity Y t) 0 := by
    rw [projectVelocity,projectVelocity,(h.localAt t).1 ht,hy ht,leray_null]
    exact StepEquation.null D ν
  exact he.residual_eq (h.trace.leray.smooth t) hs

private theorem LayerTrace.transfer (h : LayerTrace n E c b a D k q W Y)
    (hb : 0 < b) (ha : 0 < a) (hq : 0 ≤ q) {P : Residual → Prop} (h₀ : P 0)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (he : ∀ᵐ t ∂volume.restrict (Icc α β), ∃ R,
      StepEquation D ν (projectVelocity W t) (projectVelocity Y t) R ∧ P R) :
    ∀ᵐ t, StepEquation D ν (projectVelocity W t) (projectVelocity Y t) (traceResidual D ν W Y t) ∧
      P (traceResidual D ν W Y t) := by
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp he,
    h.trace.leray.slope,h.exterior ν,projected_eqn h.trace D ν] with t ht hy hx heq
  refine ⟨heq,?_⟩
  by_cases hm : t ∈ Icc α β
  · obtain ⟨R,hR,hp⟩ := ht hm
    rw [traceResidual,hR.residual_eq (h.trace.leray.smooth t) hy]
    exact hp
  rw [hx ((energyTime_external hb ha hT hwin
    (fun h' => hm (Ioo_subset_Icc_self h'))).trans_le hq)]
  exact h₀

theorem LayerTrace.equation (h : LayerTrace n E c b a D k q W Y)
    (hb : 0 < b) (ha : 0 < a) (hq : 0 ≤ q) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (he : ∀ᵐ t ∂volume.restrict (Icc α β), ∃ R,
      StepEquation D ν (projectVelocity W t) (projectVelocity Y t) R ∧ DualPrice D R A S) :
    ∀ᵐ t, StepEquation D ν (projectVelocity W t) (projectVelocity Y t) (traceResidual D ν W Y t) ∧
      DualPrice D (traceResidual D ν W Y t) A S :=
  h.transfer hb ha hq ((DualPrice.zero D).mono hA hS) hT hwin he


end CriticalNS.Scheme

end Shard_TraceEquation

section Shard_RestoreTrace

/-! Return from normalized single-step coordinates to physical coordinates; the time slope accounts for both amplitude and time scaling factors. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial
open scoped ENNReal NNReal
variable {n : ℕ} {E : ℝ → ℝ} {b a c l D q r t k j : ℝ}
    {W Y Z H V : Velocity} {F : ℝ → Residual}

@[expose] def restoreVelocity (b l : ℝ) := pullVelocity (timeUnit b l)⁻¹ (U b l)
@[expose] def restoreSlope (b l : ℝ) := pullVelocity (timeUnit b l)⁻¹ (U b l * (timeUnit b l)⁻¹)
@[expose] def restoreResidual (b l : ℝ) (F : ℝ → Residual) (s : ℝ) :=
  b • F ((timeUnit b l)⁻¹ * s)

theorem trace_restored (h : GlobalTrace W Y) (hb : 0 < b) (hl : 0 < l) :
    GlobalTrace (restoreVelocity b l W) (restoreSlope b l Y) :=
  h.pull (inv_pos.mpr (timeUnit_pos hb hl)) (U b l)

private theorem restore_project (h : ∀ t, SmoothSlice (W t)) (b l : ℝ) :
    projectVelocity (restoreVelocity b l W) = restoreVelocity b l (projectVelocity W) := by
  funext s
  exact leray_smul (h _) _

private theorem restore_project_slope (h : GlobalTrace W Y) (hb : 0 < b) (hl : 0 < l) :
    ∀ᵐ s, projectVelocity (restoreSlope b l Y) s = restoreSlope b l (projectVelocity Y) s := by
  filter_upwards [ae_pull_time (inv_pos.mpr (timeUnit_pos hb hl)) h.slope] with s hs
  exact leray_smul hs _

theorem rescale_restore (hb : 0 < b) (hl : 0 < l) (V : Velocity) :
    rescaledVelocity b l (restoreVelocity b l V) = V := by
  funext t
  rw [rescaledVelocity,restoreVelocity,pullVelocity,inv_mul_cancel_left₀ (timeUnit_pos hb hl).ne',
    inv_smul_smul₀ (U_pos hb hl).ne']

private theorem restore_rescale (hb : 0 < b) (hl : 0 < l) (V : Velocity) :
    restoreVelocity b l (rescaledVelocity b l V) = V := by
  funext t
  rw [restoreVelocity,pullVelocity,rescaledVelocity,mul_inv_cancel_left₀ (timeUnit_pos hb hl).ne',
    smul_inv_smul₀ (U_pos hb hl).ne']

theorem restore_add (b l : ℝ) (V W : Velocity) :
    restoreVelocity b l (V+W) = restoreVelocity b l V + restoreVelocity b l W := by
  funext t
  simp only [restoreVelocity,pullVelocity,Pi.add_apply,smul_add]

private theorem LayerTrace.restore (h : LayerTrace n E c b a (1/l) 17 (2*q) W Y)
    (hc : 0 ≤ c) (hb : 0 < b) (hl : 0 < l) (he : b*l = a) :
    LocatedInput (n+1) E c (a*q) (restoreVelocity b l W) (restoreSlope b l Y) := by
  subst a
  have ht := (timeUnit_pos hb hl).ne'
  have g := h.mono hc hb (mul_pos hb hl) (one_div_pos.mpr hl)
    (by norm_num : (17:ℝ) ≤ 20) le_rfl
  refine ⟨trace_restored h.trace hb hl, fun s => equivariant_scale (h.localAt _).2.1 _,?_,?_⟩
  · intro s x hx
    have h' := (g.localAt ((timeUnit b l)⁻¹ * s)).2.2 x
    rw [layer_twenty,radius_physical hb hl,mul_inv_cancel_left₀ ht] at h'
    rw [restoreVelocity,pullVelocity,Pi.smul_apply,h' hx,smul_zero]
  intro s hs
  have hz := (h.localAt ((timeUnit b l)⁻¹ * s)).1
  rw [quiet_physical hb hl,mul_inv_cancel_left₀ ht] at hz
  rw [restoreVelocity,pullVelocity,hz (by linarith),smul_zero]


end CriticalNS.Scheme

end Shard_RestoreTrace

section Shard_RestoreEquation

/-! Inverse rescaling of the physical equation and exact conversion of energy and Laplacian mass. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial
open scoped ENNReal NNReal
variable {n : ℕ} {E : ℝ → ℝ} {b a c l D q r t k j : ℝ}
    {W Y Z H V : Velocity} {F : ℝ → Residual}

private theorem restore_equation (h : GlobalTrace W Y) (hb : 0 < b) (hl : 0 < l)
    (he : ∀ᵐ t, StepEquation (1/l) (√b)⁻¹ (projectVelocity W t) (projectVelocity Y t) (F t)) :
    ∀ᵐ s, StepEquation 1 1 (projectVelocity (restoreVelocity b l W) s)
      (projectVelocity (restoreSlope b l Y) s) (restoreResidual b l F s) := by
  have ht := timeUnit_pos hb hl
  have hu := U_pos hb hl
  filter_upwards [ae_pull_time (inv_pos.mpr ht) he,restore_project_slope h hb hl] with s hs hy
  have hv := (trace_restored h hb hl).smooth s
  apply (StepEquation.rescale_iff hb hl (smooth_leray hv) (divergenceX_leray hv)).mp
  rw [show leray (restoreVelocity b l W s) = restoreVelocity b l (projectVelocity W) s from
    congrFun (restore_project h.smooth b l) s,hy,restoreVelocity,restoreSlope,pullVelocity,pullVelocity,
    restoreResidual,inv_smul_smul₀ hu.ne',inv_smul_smul₀ hb.ne',smul_smul,
    show (U b l)⁻¹ * timeUnit b l * (U b l * (timeUnit b l)⁻¹) = 1 by field_simp,one_smul]
  exact hs

private theorem restore_laplace (h : ∀ t, SmoothSlice (V t)) (hb : 0 < b) (hl : 0 < l) (s : ℝ) :
    (∫ x, ‖laplacianSlice (restoreVelocity b l V s) x‖ ∂dx) =
      √b * ((1/l) * ∫ x, ‖laplacianSlice (V ((timeUnit b l)⁻¹ * s)) x‖ ∂dx) := by
  simp only [restoreVelocity,pullVelocity,laplacianSlice_smul (h _),Pi.smul_apply,norm_smul,
    Real.norm_of_nonneg (U_pos hb hl).le,integral_const_mul]
  rw [U,div_eq_mul_inv,one_div,mul_assoc]

private theorem physical_grid_time (hb : 0 < b) (hl : 0 < l) (he : b*l = a) (s : ℝ) :
    spacing b a * s = timeUnit b l * (τ b * s) := by
  subst a
  rw [← time_spacing hb hl]
  ring

private theorem restore_gap (hb : 0 < b) (hl : 0 < l) (he : b*l = a)
    (hg : ∀ s, gap (E (spacing b a * s)) r (∫ x, ‖(U b l • V (τ b*s)) x‖^2 ∂dx)) :
    ∀ s, gap (E s) r (energy (restoreVelocity b l V) s) := by
  intro s
  have h := hg (((timeUnit b l)⁻¹*s)/τ b)
  rwa [physical_grid_time hb hl he,mul_div_cancel₀ _ (τ_pos hb).ne',
    mul_inv_cancel_left₀ (timeUnit_pos hb hl).ne'] at h


end CriticalNS.Scheme

end Shard_RestoreEquation

section Shard_RestoreBounds

/-! Estimate momentum, energy, and Laplacian only on the selection interval. Outside it, vanishing follows from support, and the full-measure set is rescaled jointly to physical time. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial
open scoped ENNReal NNReal
variable {n : ℕ} {E : ℝ → ℝ} {b a c l D q r t k j : ℝ}
    {W Y Z H V : Velocity} {F : ℝ → Residual}

variable {α β T b' a' : ℝ}

private theorem restore_bounds (h : GlobalTrace W Y) (hb : 0 < b) (hl : 0 < l)
    (he : ∀ᵐ t, StepEquation (1/l) (√b)⁻¹ (projectVelocity W t) (projectVelocity Y t) (F t) ∧
      residualBudget b' a' (b • F t) ≤ ENNReal.ofReal r)
    (hΔ : ∀ t, √b * physicalL1 (1/l) (physicalLaplace (1/l) (projectVelocity W t)) ≤ b')
    (hg : ∀ t, gap (E (timeUnit b l * t)) a' (∫ x, ‖(U b l • projectVelocity W t) x‖^2 ∂dx)) :
    PhysicalBounds E b' a' r (projectVelocity (restoreVelocity b l W))
      (projectVelocity (restoreSlope b l Y)) (restoreResidual b l F) := by
  refine ⟨restore_equation h hb hl (he.mono fun _ ht => ht.1),?_,?_,?_⟩
  · exact ae_pull_time (inv_pos.mpr (timeUnit_pos hb hl)) (he.mono fun _ ht => ht.2)
  · intro s
    rw [restore_project h.smooth,restore_laplace (V := projectVelocity W) h.leray.smooth hb hl,
      ← physicalL1_laplace (one_div_pos.mpr hl)]
    exact hΔ _
  intro s
  rw [restore_project h.smooth]
  have hi := hg ((timeUnit b l)⁻¹*s)
  rwa [mul_inv_cancel_left₀ (timeUnit_pos hb hl).ne'] at hi

theorem LayerTrace.bounds (h : LayerTrace n E c b a (1/l) k q W Y)
    (hb : 0 < b) (hl : 0 < l) (he : b*l = a) (hq : 0 ≤ q) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (heq : ∀ᵐ t ∂volume.restrict (Icc α β), ∃ R,
      StepEquation (1/l) (√b)⁻¹ (projectVelocity W t) (projectVelocity Y t) R ∧
      residualBudget b' a' (b • R) ≤ ENNReal.ofReal r)
    (hg : ∀ t ∈ Icc α β,
      √b * physicalL1 (1/l) (physicalLaplace (1/l) (projectVelocity W t)) ≤ b' ∧
      gap (E (timeUnit b l * t)) a' (∫ x, ‖(U b l • projectVelocity W t) x‖^2 ∂dx)) :
    PhysicalBounds E b' a' r (projectVelocity (restoreVelocity b l W))
      (projectVelocity (restoreSlope b l Y))
      (restoreResidual b l (traceResidual (1/l) (√b)⁻¹ W Y)) := by
  subst a
  have ha := mul_pos hb hl
  have h₀ : residualBudget b' a' (b • (0:Residual)) ≤ ENNReal.ofReal r := by
    simp [residualBudget,forceNorm,stressNorm,dualSize]
  have hfull (t : ℝ) :
      √b * physicalL1 (1/l) (physicalLaplace (1/l) (projectVelocity W t)) ≤ b' ∧
      gap (E (timeUnit b l * t)) a' (∫ x, ‖(U b l • projectVelocity W t) x‖^2 ∂dx) := by
    by_cases ht : t ∈ Icc α β
    · exact hg t ht
    have hE := energyTime_external hb ha hT hwin (t := t)
      (fun h' => ht (Ioo_subset_Icc_self h'))
    have hz := (h.localAt t).1 (hE.trans_le hq)
    rw [energyTime,mul_div_cancel_left₀ _ hb.ne',div_eq_iff ha.ne',zero_mul] at hE
    rw [projectVelocity,hz,leray_null,hE]
    simp [physicalLaplace,laplacian_null,physicalL1,gap,hb',ha']
  exact restore_bounds h.trace hb hl
    (h.transfer hb ha hq (P := fun R => residualBudget b' a' (b • R) ≤ ENNReal.ofReal r)
      h₀ hT hwin heq) (fun t => (hfull t).1) (fun t => (hfull t).2)


end CriticalNS.Scheme

end Shard_RestoreBounds

section Shard_NextTrace

/-! Combine the prior field, localized correction, and realized pulses. Velocity projections add pointwise in time, while slope projections are used only on the common full-measure set. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial
open scoped ENNReal NNReal
variable {n : ℕ} {E : ℝ → ℝ} {b a c l D q r t k j : ℝ}
    {W Y Z H V : Velocity} {F : ℝ → Residual}

variable {α β T b' a' : ℝ}

private theorem project_sum (hw : SmoothSlice (W t)) (hz : SmoothSlice (Z t)) (hv : SmoothSlice (V t)) :
    projectVelocity (W + Z + V) t = projectVelocity W t + projectVelocity Z t + projectVelocity V t := by
  simp only [projectVelocity,Pi.add_apply,leray_add (hw.add hz) hv,leray_add hw hz]

private theorem project_new (h : GlobalTrace W Y) (hz : GlobalTrace Z H) {M : Velocity}
    (hv : GlobalTrace V M) (hb : 0 < b) (hl : 0 < l) :
    projectVelocity (rescaledVelocity b l W + Z + V) =
      rescaledVelocity b l (projectVelocity W) + projectVelocity Z + projectVelocity V := by
  funext t
  rw [project_sum ((h.rescale hb hl).smooth t) (hz.smooth t) (hv.smooth t),
    ← rescale_project h.smooth]
  rfl

private theorem project_slope_new (h : GlobalTrace W Y) (hz : GlobalTrace Z H) {M : Velocity}
    (hv : GlobalTrace V M) (hb : 0 < b) (hl : 0 < l) :
    ∀ᵐ t, projectVelocity (rescaledSlope b l Y + H + M) t =
      rescaledSlope b l (projectVelocity Y) t + projectVelocity H t + projectVelocity M t := by
  filter_upwards [ae_pull_time (timeUnit_pos hb hl) h.slope,hz.slope,hv.slope] with t hy ht hm
  rw [project_sum (W := rescaledSlope b l Y) (hy.smul _) ht hm]
  exact congrArg (fun u => u + projectVelocity H t + projectVelocity M t) (leray_smul hy _)

private theorem velocity_increment (h : GlobalTrace W Y) (hz : GlobalTrace Z H) {M : Velocity}
    (hv : GlobalTrace V M) (hb : 0 < b) (hl : 0 < l) :
    projectVelocity (restoreVelocity b l (rescaledVelocity b l W + Z + V)) =
      projectVelocity W + restoreVelocity b l (projectVelocity Z + projectVelocity V) := by
  rw [restore_project (((h.rescale hb hl).add hz).add hv).smooth,project_new h hz hv hb hl,
    add_assoc,restore_add,restore_rescale hb hl]

theorem LocatedInput.next_bounds {M : Velocity} (h : LocatedInput n E c a W Y)
    (hb : 0 < b) (hl : 0 < l) (he : b*l = a) (hc : 0 ≤ c) (hq : 0 < q) (hsmall : 2*q ≤ 2)
    (hb' : 0 ≤ b') (hT : ∀ s, E s ≠ 0 → |s| ≤ T-1)
    (hwin : Icc (-gridEnd b (T/spacing b a)) (gridEnd b (T/spacing b a)) ⊆ Icc α β)
    (hz : LayerTrace n E c b a (1/l) 17 (2*q) Z H)
    (hv : LayerTrace n E c b a (1/l) 10 (6*q) V M)
    (heq : ∀ᵐ t ∂volume.restrict (Icc α β), ∃ R,
      StepEquation (1/l) (√b)⁻¹
        (rescaledVelocity b l (projectVelocity W) t + projectVelocity Z t + projectVelocity V t)
        (rescaledSlope b l (projectVelocity Y) t + projectVelocity H t + projectVelocity M t) R ∧
      residualBudget b' (a*q) (b • R) ≤ ENNReal.ofReal r)
    (hg : ∀ t ∈ Icc α β,
      let u := rescaledVelocity b l (projectVelocity W) t + projectVelocity Z t + projectVelocity V t
      √b * physicalL1 (1/l) (physicalLaplace (1/l) u) ≤ b' ∧
      gap (E (timeUnit b l * t)) (a*q) (∫ x, ‖(U b l • u) x‖^2 ∂dx)) :
    let I := rescaledVelocity b l W + Z + V
    let J := rescaledSlope b l Y + H + M
    let W' := restoreVelocity b l I
    let Y' := restoreSlope b l J
    let F' := restoreResidual b l (traceResidual (1/l) (√b)⁻¹ I J)
    LocatedInput (n+1) E c (a*q) W' Y' ∧
      PhysicalBounds E b' (a*q) r (projectVelocity W') (projectVelocity Y') F' ∧
      projectVelocity W' =
        projectVelocity W + restoreVelocity b l (projectVelocity Z + projectVelocity V) := by
  have ha : 0 < a := he ▸ mul_pos hb hl
  have h' := h.next_layer hb hl he hc hq hsmall hz hv
  refine ⟨h'.restore hc hb hl he,?_,velocity_increment h.trace hz.trace hv.trace hb hl⟩
  refine h'.bounds hb hl he (by positivity) (by positivity) hb' hT hwin ?_ ?_
  · filter_upwards [heq,ae_restrict_of_ae
      (project_slope_new h.trace hz.trace hv.trace hb hl)] with t ht hproj
    rw [hproj,project_new h.trace hz.trace hv.trace hb hl]
    exact ht
  intro t ht
  rw [project_new h.trace hz.trace hv.trace hb hl]
  exact hg t ht


end CriticalNS.Scheme

end Shard_NextTrace

section Shard_GridLaplace

/-! Recover the Laplacian mass budget. Retain the three coefficients for the prior solution, correction field, and grid pulses; only the correction cost carries a step polynomial. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial
open scoped ENNReal NNReal
variable {n : ℕ} {E : ℝ → ℝ} {b a c l D q r t k j : ℝ}
    {W Y Z H V : Velocity} {F : ℝ → Residual}

variable {u v w : Slice} {X Y₀ Q : ℝ}

private theorem laplace_triangle (hD : 0 < D) (hu : SmoothSlice u) (hv : SmoothSlice v) :
    physicalL1 D (physicalLaplace D (u+v)) ≤
      physicalL1 D (physicalLaplace D u) + physicalL1 D (physicalLaplace D v) := by
  rw [physicalLaplace_add hu hv]
  exact physicalL1_add hD (smooth_physicalLaplace hu D) (smooth_physicalLaplace hv D)

private theorem laplace_restore_sum (hD : 0 < D) (hb : 0 < b)
    (hu : SmoothSlice u) (hv : SmoothSlice v) (hw : SmoothSlice w)
    (h₀ : physicalL1 D (physicalLaplace D u) ≤ √b)
    (h₁ : physicalL1 D (physicalLaplace D v) ≤ X * √b)
    (h₂ : physicalL1 D (physicalLaplace D w) ≤ Y₀ * √b) :
    √b * physicalL1 D (physicalLaplace D (u+v+w)) ≤ (1+X+Y₀) * b := by
  have h := (laplace_triangle hD (hu.add hv) hw).trans
    (add_le_add ((laplace_triangle hD hu hv).trans (add_le_add h₀ h₁)) h₂)
  refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq ?_
  calc
    _ = (1+X+Y₀) * (√b)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hb.le]

theorem LocatedInput.laplace (h : LocatedInput n E c a W H)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) F)
    (hb : 0 < b) (hl : 0 < l) (t : ℝ) :
    physicalL1 (1/l) (physicalLaplace (1/l) (rescaledVelocity b l (projectVelocity W) t))
      ≤ √b := by
  rw [physicalL1_laplace (one_div_pos.mpr hl)]
  exact rescaledVelocity_laplace hb hl (h.trace.leray.smooth _) (g.laplace _)

theorem eventual_laplace_factor (Q : ℝ) (hX : 0 ≤ X) (j : ℕ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      (1+X*m N n^j+48*gridLaplaceCost Q)*B N n ≤ B N (n+1) := by
  filter_upwards [eventually_ge_atTop 2,
    absorb_ratios γ₁_lt_γ₂ (1+X+48*gridLaplaceCost Q) j] with N hN hh
  intro n
  have h := hh n
  rw [Real.rpow_natCast] at h
  have hc := gridLaplaceCost_pos Q
  have hx : 1 ≤ m N n ^ j := one_le_pow₀ (adv_m_ge_one hN n)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (B_pos N n).le)
    (absorb_laplacian (by positivity) h)
  nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hx)]


open Directions ChoiceSpace
theorem LocatedInput.grid_laplace {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {d : ι → ℝ} {e G : ℝ → ℝ} {m₀ : ℝ} {K : Hill.Kernel} {Z : GridIndex J → ℝ → Vec}
    (h : LocatedInput n E c a W H)
    (g : PhysicalBounds E b a r (projectVelocity W) (projectVelocity H) F)
    (hb : 0 < b) (hl : 0 < l) (hd : ∀ i, 0 < d i)
    (hK : K.rOut ≤ 1) (hs : ∀ i ∈ selectedOrbits z, l*gridRadius Q d b z i ≤ 1/100)
    (hm : 0 < m₀) (hG : ∀ s, G s ≤ 10) (hv : SmoothSlice v)
    (h₁ : physicalL1 (1/l) (physicalLaplace (1/l) v) ≤ X * √b) :
    let u := rescaledVelocity b l (projectVelocity W) t
    let w := gridWave l Q d b m₀ e G z K Z t
    √b * physicalL1 (1/l) (physicalLaplace (1/l) (u+v+w)) ≤ (1+X+48*gridLaplaceCost Q)*b := by
  intro u w
  have hw : SmoothSlice w := by
    refine gridWave_smooth hb hl hd (fun i hi => ?_)
    have hi' := (mem_openOrbits.mp hi).1
    nlinarith [mul_pos hl (gridRadius_pos hb hd Q hi'),hs i hi']
  refine laplace_restore_sum (one_div_pos.mpr hl) hb
    ((h.trace.leray.rescale hb hl).smooth _) hv hw (h.laplace g hb hl t) h₁ ?_
  rw [physicalL1_boxVolume (one_div_pos.mpr hl),one_div,inv_inv,mul_assoc]
  exact (gridWave_derivatives (X := Z) (t := t) (z := z) (e := e) hb hl hd hK
    (fun i hi => hs i (mem_openOrbits.mp (activeOrbits_subset hi)).1) hm hG).2


end CriticalNS.Scheme

end Shard_GridLaplace
