module

public import Hexagon.SingleWaveInput
public import Hexagon.GridModulation
public import Hexagon.DampedSingleSource
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 单份切换源。半径的三次方放大二十四倍，调制误差沿用相同切换总量。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Chart Rotations Hexagon.Fourier Damped Pulse Scale Directions ChoiceSpace Hill
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {i : GridIndex J} {l γ a : ℝ} {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

open scoped ENNReal
variable {U ℓ R h : ℝ}

def singleModulation (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) (hh : 0 < h) (hS : ∀ i ∈ openOrbits b z t,
      SmoothSlice (singleSource l Q d b m e G z K X t i)) : Residual :=
  sliceResidual l⁻¹ (smoothSlice_sum _ hS) -
    lowResidual hh (impulseSum (fun j : ↥J => singleRaw l⁻¹ b Q m d e G j) z t)

def singleSwitchRadius (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) (i : GridIndex J) :=
  modulationRadius l (singleRadius Q d b z i) K (scaledWrap l (X i t))
    (scaledWrap l (gridCenter l⁻¹ Q d b m e G z i t))

theorem singleSwitchRadius_le (hl : 0 < l) (Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) (i : GridIndex J) :
    singleSwitchRadius l Q d b m e G z K X t i ≤ singleRadius Q d b z i * (1+K.rOut) +
      dist (gridCenter l⁻¹ Q d b m e G z i t) (X i t) := by
  unfold singleSwitchRadius modulationRadius
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (flatDist_scaledWrap_le hl _ _)
    (inv_pos.mpr hl).le).trans_eq (inv_mul_cancel_left₀ hl.ne' _))

theorem singleItem_modulation (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : l*singleRadius Q d b z i*(1+K.rOut) < 1/2)
    (hh : 0 < h) (hi : i ∈ openOrbits b z t)
    (hu : SmoothSlice (singleSource l Q d b m e G z K X t i)) :
    let f := sliceResidual l⁻¹ hu -
      lowResidual hh (projectForce (singlePointSource l⁻¹ Q d b m e G z t i))
    let w := 24 * switchWeight Q d b m e G z t i
    let R := singleSwitchRadius l Q d b m e G z K X t i
    forceNorm f ≤ ENNReal.ofReal ((1+lowMass)*w) ∧
    stressNorm l⁻¹ f ≤ ENNReal.ofReal ((R + lowMoment*h*l⁻¹)*w) := by
  have hr := singleRadius_pos hb hd Q (mem_openOrbits.mp hi).1
  have H := profile_modulation (p := scaledWrap l (X i t))
    (A := deriv (gridAmplitude Q d b m e G z i) t) hl hr hk (gridDir_norm z i) hh
    (scaledWrap l (gridCenter l⁻¹ Q d b m e G z i t)) hu
  have he : impulseMass (singleRadius Q d b z i) (deriv (gridAmplitude Q d b m e G z i) t) =
      24 * switchWeight Q d b m e G z t i := by
    rw [switchWeight,impulseMass,impulseMass,singleRadius_cube]
    ring
  rw [he] at H
  simp only [singlePointSource,inv_inv]
  exact H

theorem singleModulation_bounds (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*singleRadius Q d b z i*(1+K.rOut) < 1/2)
    (hh : 0 < h) (hS : ∀ i ∈ openOrbits b z t, SmoothSlice (singleSource l Q d b m e G z K X t i))
    (hU : 0 ≤ U) (hL : ∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1))) (hR : 0 ≤ R)
    (hs : ∀ i ∈ openOrbits b z t, singleSwitchRadius l Q d b m e G z K X t i ≤ R) :
    let f := singleModulation l Q d b m e G z K X t hh hS
    forceNorm f ≤ ENNReal.ofReal ((1+lowMass)*switchBudget U) ∧
    stressNorm l⁻¹ f ≤ ENNReal.ofReal ((R + lowMoment*h*l⁻¹)*switchBudget U) := by
  let I := openOrbits b z t
  let w := fun i => 24 * switchWeight Q d b m e G z t i
  have hn (i : ↥I) : 0 ≤ w i.val :=
    mul_nonneg (by norm_num) (switchWeight_nonneg hb hd (mem_openOrbits.mp i.property).1)
  have ht : ∑ i : ↥I, w i.val ≤ switchBudget U := by
    have he : (∑ i : ↥I, w i.val) = ∑ i ∈ I, w i := I.sum_attach w
    rw [he]
    unfold w
    rw [← Finset.mul_sum]
    exact switchWeight_total hb hd hU hL t
  have H (i : ↥I) := singleItem_modulation hb hl hd (hk _ i.property) hh i.property
    (hS i.val i.property)
  have hp := lowMoment_pos
  have h₀ := add_nonneg zero_le_one lowMass_pos.le
  have h₁ : 0 ≤ R+lowMoment*h*l⁻¹ := by positivity
  dsimp only
  rw [singleModulation,source_minus_low_sum hS l⁻¹ hh _ (singleImpulseSum (inv_pos.mpr hl) hb hd)]
  constructor
  · refine dualSize_sum_bound (K := fun i : ↥I => (1+lowMass)*w i.val)
      (fun i _ => mul_nonneg h₀ (hn i)) (fun i _ => (H i).1) ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ht h₀
  · refine dualSize_sum_bound (K := fun i : ↥I => (R+lowMoment*h*l⁻¹)*w i.val)
      (fun i _ => mul_nonneg h₁ (hn i)) (fun i _ => (H i).2.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (add_le_add (hs _ i.property) le_rfl) (hn i)))) ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ht h₁

theorem singleModulation_placement (hb : 1 ≤ b) (hl : 0 < l)
    (hd : ∀ k, b^(-γ₂) ≤ d k) (hK : K.rOut ≤ 1)
    (hgap : 4*(radiusMultiplier*gridRadiusUpper Q) ≤ b^(9/10-γ₂/3))
    (hk : ∀ i ∈ openOrbits b z t, l*singleRadius Q d b z i*(1+K.rOut) < 1/2)
    (hℓ : b^(-γ₂) ≤ ℓ) (hh : 0 < ℓ/l⁻¹)
    (hS : ∀ i ∈ openOrbits b z t, SmoothSlice (singleSource l Q d b m e G z K X t i))
    (hU : 0 ≤ U) (hL : ∀ j : ↥J, LipschitzWith (U / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1)))
    (hm : ∀ i ∈ openOrbits b z t,
      dist (gridCenter l⁻¹ Q d b m e G z i t) (X i t) ≤ ℓ + separation b) :
    let f := singleModulation l Q d b m e G z K X t hh hS
    forceNorm f ≤ ENNReal.ofReal ((1+lowMass)*switchBudget U) ∧
    stressNorm l⁻¹ f ≤ ENNReal.ofReal
      (((1+lowMoment)*ℓ + 3/2*separation b)*switchBudget U) := by
  have hb' := zero_lt_one.trans_le hb
  have hd' : ∀ i, 0 < d i := fun i => (Real.rpow_pos_of_pos hb' _).trans_le (hd i)
  have hs := separation_pos hb'
  have hℓ' := (Real.rpow_pos_of_pos hb' _).trans_le hℓ
  have hR : ∀ i ∈ openOrbits b z t,
      singleSwitchRadius l Q d b m e G z K X t i ≤ ℓ + 3/2*separation b := by
    intro i hi
    refine (singleSwitchRadius_le hl Q d b m e G z K X t i).trans ?_
    have hc := singleRadius_core hb hK (by norm_num [γ₂] : 0 ≤ γ₂) hd hgap
      (mem_openOrbits.mp hi).1
    linarith [hm i hi]
  have h := singleModulation_bounds hb' hl hd' hk hh hS hU hL (by positivity) hR
  rwa [show ℓ + 3/2*separation b + lowMoment*(ℓ/l⁻¹)*l⁻¹ =
    (1+lowMoment)*ℓ + 3/2*separation b by field_simp; ring] at h

end Hexagon.Positive.Plain
