module

public import CriticalNS.Iteration.GridActive
public import CriticalNS.Iteration.GridWaveEquation
public import CriticalNS.Iteration.DampedGatePrice
public import CriticalNS.Correction.DampedVelocity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 黏性力由速度 Laplace 质量估计，负一阶范数用完整的 Frobenius 梯度张量，常数为一。 -/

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

variable {u : Slice} {P S ν : ℝ}

def velocityTensor (D : ℝ) (u : Slice) : TensorField :=
  fun i j x => physicalDiff D j u x i

theorem velocityTensor_smooth (D : ℝ) (hu : SmoothSlice u) : SmoothTensor (velocityTensor D u) :=
  fun i j => smooth_physicalDiff hu D j i

theorem velocityTensor_value (D : ℝ) (u : Slice) (x : Torus) :
    tensorValue (velocityTensor D u) x = spatialGradient D u x := rfl

theorem velocityTensor_div (D : ℝ) (hu : SmoothSlice u) :
    physicalDiv D (velocityTensor D u) = physicalLaplace D u := by
  rw [physicalDiv,tensorDiv,Finset.smul_sum,physicalLaplace_eq hu]
  rfl

theorem viscosity_stress (D : ℝ) (hu : SmoothSlice u) :
    sliceResidual D (smooth_physicalLaplace hu D) = stressResidual D (velocityTensor_smooth D hu) := by
  ext φ
  rw [sliceResidual_apply,← boxPair_Div,velocityTensor_div D hu]

theorem viscosity_price (hD : 0 < D) (hu : SmoothSlice u) (hν : 0 ≤ ν)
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

def gridGradientCost (Q : ℝ) := profileSlopeCost * (gridMass / gridRadiusLower Q)
def gridLaplaceCost (Q : ℝ) := 3 * hessianConstant * (gridMass / gridRadiusLower Q ^ 2)

theorem gridGradientCost_pos (Q : ℝ) : 0 < gridGradientCost Q :=
  mul_pos profileSlopeCost_pos (div_pos gridMass_pos (gridRadiusLower_pos Q))

theorem gridLaplaceCost_pos (Q : ℝ) : 0 < gridLaplaceCost Q :=
  mul_pos (mul_pos (by norm_num) hessianConstant_pos)
    (div_pos gridMass_pos (pow_pos (gridRadiusLower_pos Q) 2))

theorem active_integral_bound {W : Type*} [NormedAddCommGroup W] {C : ℝ}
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

theorem gridWave_viscosity (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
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

def gridProfileLog (l b Q : ℝ) :=
  1 + max 0 (Real.log (b / (l*gridRadiusLower Q)))

theorem gridProfileLog_ge (l b Q : ℝ) : 1 ≤ gridProfileLog l b Q :=
  le_add_of_nonneg_right (le_max_left _ _)

theorem gridProfileLog_bound (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hi : i ∈ selectedOrbits z) (hr : l*gridRadius Q d b z i ≤ 1/100) :
    profileLog (l*gridRadius Q d b z i) ≤ gridProfileLog l b Q := by
  have h := mul_pos hl (gridRadius_pos hb hd Q hi)
  refine (profileLog_le h (by linarith)).trans
    (add_le_add le_rfl ((Real.log_le_log (one_div_pos.mpr h) ?_).trans (le_max_right _ _)))
  rw [div_le_div_iff₀ h (mul_pos hl (gridRadiusLower_pos Q)),one_mul,mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (gridRadius_lower hb hd hi) hl.le

theorem gridWave_mass (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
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

theorem gridAmplitude_over_radius (hb : 0 < b) (hd : ∀ k, 0 < d k)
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

theorem active_pointwise_bound {W : Type*} [NormedAddCommGroup W] {C : ℝ}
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
