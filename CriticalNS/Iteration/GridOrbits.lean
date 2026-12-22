module

public import CriticalNS.Correction.CellMisfits
public import CriticalNS.Correction.DampedEvolution
public import CriticalNS.Correction.LocalizedCorrection
public import CriticalNS.Iteration.AdvectionBands
public import CriticalNS.Iteration.DampedTime
public import CriticalNS.Iteration.EnergySwitches
public import CriticalNS.Iteration.PulseFamilies
public import CriticalNS.Transport.PulseInteraction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pulse Modulations, Prior Pulse Sums, Active Grid Orbits, and Wave Energies

Monograph chapter `CriticalNS.Iteration.GridOrbits` consolidating 9 topological layer sections.
-/

public section
noncomputable section

section Shard_PulseMix

/-!
Mixed tensors from Section 4. Off-diagonal terms are summed over ordered pairs without choosing a total order on pulse indices.
Each self-interaction tensor includes the constant vector moving with its center, cancelling termwise against the subtracted broad drift.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Damped CriticalNS.Scheme

variable {ι : Type*} {I : Finset ι} {w : ι → Slice} {R : ι → TensorField}
  {u v z : Slice}

theorem smoothTensor_finset (hR : ∀ i ∈ I, SmoothTensor (R i)) :
    SmoothTensor (∑ i ∈ I, R i) := by
  intro j k
  rw [show (∑ i ∈ I, R i) j k = fun x => ∑ i ∈ I, R i j k x by
    funext x; simp only [Finset.sum_apply]]
  exact ContDiff.sum (fun i hi => hR i hi j k)

theorem physicalDiv_finset (hR : ∀ i ∈ I, SmoothTensor (R i)) (D : ℝ) :
    physicalDiv D (∑ i ∈ I, R i) = ∑ i ∈ I, physicalDiv D (R i) := by
  ext x j
  rw [physicalDiv_apply]
  conv_rhs => rw [Finset.sum_apply]
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj j
  change _ = L (∑ i ∈ I, physicalDiv D (R i) x)
  rw [map_sum]
  change _ = ∑ i ∈ I, physicalDiv D (R i) x j
  simp_rw [physicalDiv_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (∑ i ∈ I, R i) j k = fun x => ∑ i ∈ I, R i j k x by
      funext t; simp only [Finset.sum_apply],
    partialX_sum I (g := fun i => R i j k) (fun i hi => hR i hi j k)]
  exact Finset.mul_sum _ _ _

private theorem outer_sum_left (I : Finset ι) (w : ι → Slice) (u : Slice) :
    outerTensor (∑ i ∈ I, w i) u = ∑ i ∈ I, outerTensor (w i) u := by
  ext j k x
  have he : (∑ i ∈ I, w i x) j = ∑ i ∈ I, w i x j :=
    map_sum (EuclideanSpace.proj j : Vec →L[ℝ] ℝ) (fun i => w i x) I
  simp only [outerTensor, Finset.sum_apply, he, Finset.sum_mul]

private theorem outer_sum_right (u : Slice) (I : Finset ι) (w : ι → Slice) :
    outerTensor u (∑ i ∈ I, w i) = ∑ i ∈ I, outerTensor u (w i) := by
  ext j k x
  have he : (∑ i ∈ I, w i x) k = ∑ i ∈ I, w i x k :=
    map_sum (EuclideanSpace.proj k : Vec →L[ℝ] ℝ) (fun i => w i x) I
  simp only [outerTensor, Finset.sum_apply, he, Finset.mul_sum]

private theorem outer_square_add (u v : Slice) :
    outerTensor (u+v) (u+v) = outerTensor u u + (advectiveStress u v + outerTensor v v) := by
  ext i j x
  simp only [outerTensor, advectiveStress, Pi.add_apply, PiLp.add_apply]
  ring

private theorem advective_finset (u : Slice) (I : Finset ι) (w : ι → Slice) :
    advectiveStress u (∑ i ∈ I, w i) = ∑ i ∈ I, advectiveStress u (w i) := by
  simp only [advectiveStress, outer_sum_left, outer_sum_right, Finset.sum_add_distrib]

@[expose] def crossStress (I : Finset ι) (w : ι → Slice) :=
  outerTensor (∑ i ∈ I, w i) (∑ i ∈ I, w i) - ∑ i ∈ I, outerTensor (w i) (w i)

private theorem crossStress_eq [DecidableEq ι] (I : Finset ι) (w : ι → Slice) :
    crossStress I w = ∑ i ∈ I, ∑ j ∈ I.erase i, outerTensor (w i) (w j) := by
  rw [crossStress, outer_sum_left, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [outer_sum_right, ← Finset.add_sum_erase I _ hi, add_sub_cancel_left]

@[expose] def backgroundStress (u v z : Slice) (p : Torus) (f : Slice) :=
  driftStress p u f + advectiveStress v f + advectiveStress z f

@[expose] def mixStress (I : Finset ι) (u v z : Slice) (p : ι → Torus) (w : ι → Slice) :=
  (∑ i ∈ I, backgroundStress u v z (p i) (w i)) + crossStress I w

private theorem smooth_backgroundStress (hu : SmoothSlice u) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (p : Torus) {f : Slice} (hf : SmoothSlice f) :
    SmoothTensor (backgroundStress u v z p f) :=
  smoothTensor_add (smoothTensor_add (smooth_driftStress hu hf p) (smooth_advectiveStress hv hf))
    (smooth_advectiveStress hz hf)

private theorem smooth_crossStress (hw : ∀ i ∈ I, SmoothSlice (w i)) : SmoothTensor (crossStress I w) :=
  (smooth_outerTensor (smoothSlice_sum I hw) (smoothSlice_sum I hw)).sub
    (smoothTensor_finset (fun i hi => smooth_outerTensor (hw i hi) (hw i hi)))

theorem smooth_mixStress (hu : SmoothSlice u) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (p : ι → Torus) (hw : ∀ i ∈ I, SmoothSlice (w i)) :
    SmoothTensor (mixStress I u v z p w) :=
  smoothTensor_add (smoothTensor_finset (fun i hi =>
    smooth_backgroundStress hu hv hz (p i) (hw i hi))) (smooth_crossStress hw)

private theorem background_split (u v z : Slice) (p : Torus) (f : Slice) :
    backgroundStress u v z p f + pulseTransport f (u p) =
      advectiveStress (u+v+z) f + outerTensor f f := by
  rw [backgroundStress, pulseTransport, advectiveStress_add, advectiveStress_add,
    ← driftStress_split p u f]
  abel

private theorem mix_split (I : Finset ι) (u v z : Slice) (p : ι → Torus) (w : ι → Slice) :
    let W := ∑ i ∈ I, w i
    outerTensor (u+v+z+W) (u+v+z+W) =
      outerTensor (u+v) (u+v) + (advectiveStress (u+v) z + outerTensor z z) +
      mixStress I u v z p w + ∑ i ∈ I, pulseTransport (w i) (u (p i)) := by
  dsimp only
  have he := Finset.sum_congr (rfl : I = I) (fun i _ => background_split u v z (p i) (w i))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← advective_finset] at he
  rw [outer_square_add (u+v+z), outer_square_add (u+v), mixStress, crossStress]
  rw [show (∑ i ∈ I, pulseTransport (w i) (u (p i))) =
    (advectiveStress (u+v+z) (∑ i ∈ I, w i) + ∑ i ∈ I, outerTensor (w i) (w i)) -
      ∑ i ∈ I, backgroundStress u v z (p i) (w i) from eq_sub_of_add_eq' he]
  abel

private theorem momentum_split (hu : SmoothSlice u) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hw : ∀ i ∈ I, SmoothSlice (w i)) (D ν : ℝ) (p : ι → Torus)
    (X Z : Slice) (Y : ι → Slice) :
    let W := ∑ i ∈ I, w i
    momentum D ν (u+v+z+W) (X+Z+∑ i ∈ I, Y i) =
      momentum D ν (u+v) X + rawMomentum D ν (u+v) z Z +
      physicalDiv D (mixStress I u v z p w) +
      (∑ i ∈ I, (Y i + physicalDiv D (pulseTransport (w i) (u (p i))))) -
      ν • physicalLaplace D W := by
  have hV := hu.add hv
  have hW := smoothSlice_sum I hw
  have h₀ := smooth_outerTensor hV hV
  have h₁ := smoothTensor_add (smooth_advectiveStress hV hz) (smooth_outerTensor hz hz)
  have h₂ := smooth_mixStress hu hv hz p hw
  have h₃ (i : ι) (hi : i ∈ I) := smooth_pulseTransport (hw i hi) (u (p i))
  dsimp only
  rw [momentum, momentum, rawMomentum, physicalLaplace_add (hV.add hz) hW,
    physicalLaplace_add hV hz, mix_split I u v z p w,
    physicalDiv_add (smoothTensor_add (smoothTensor_add h₀ h₁) h₂) (smoothTensor_finset h₃),
    physicalDiv_add (smoothTensor_add h₀ h₁) h₂, physicalDiv_add h₀ h₁,
    physicalDiv_finset h₃, Finset.sum_add_distrib, smul_add, smul_add]
  abel

theorem boxPair_finset (D : ℝ) (φ : SpatialTest) (hw : ∀ i ∈ I, SmoothSlice (w i)) :
    boxPair D φ (∑ i ∈ I, w i) = ∑ i ∈ I, boxPair D φ (w i) :=
  energyPair_sum_right (test_smooth φ) hw D⁻¹

theorem smooth_rawMomentum {Z : Slice} (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hZ : SmoothSlice Z) (D ν : ℝ) : SmoothSlice (rawMomentum D ν v z Z) :=
  (hZ.sub ((smooth_physicalLaplace hz D).smul _)).add
    ((smoothTensor_add (smooth_advectiveStress hv hz) (smooth_outerTensor hz hz)).div.smul _)

private theorem momentum_pair_split {X Z : Slice} {Y : ι → Slice}
    (hu : SmoothSlice u) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hw : ∀ i ∈ I, SmoothSlice (w i)) (hX : SmoothSlice X) (hZ : SmoothSlice Z)
    (hY : ∀ i ∈ I, SmoothSlice (Y i)) (D ν : ℝ) (p : ι → Torus) (φ : SpatialTest) :
    let W := ∑ i ∈ I, w i
    boxPair D φ (momentum D ν (u+v+z+W) (X+Z+∑ i ∈ I, Y i)) =
      boxPair D φ (momentum D ν (u+v) X) + boxPair D φ (rawMomentum D ν (u+v) z Z) +
      boxPair D φ (physicalDiv D (mixStress I u v z p w)) +
      (∑ i ∈ I, (boxPair D φ (Y i) + boxPair D φ (physicalDiv D (pulseTransport (w i) (u (p i)))))) -
      ν * boxPair D φ (physicalLaplace D W) := by
  have h₀ := momentum_smooth (hu.add hv) hX D ν
  have h₁ := smooth_rawMomentum (hu.add hv) hz hZ D ν
  have h₂ : SmoothSlice (physicalDiv D (mixStress I u v z p w)) :=
    (smooth_mixStress hu hv hz p hw).div.smul _
  have h₃ (i : ι) (hi : i ∈ I) :
      SmoothSlice (physicalDiv D (pulseTransport (w i) (u (p i)))) :=
    (smooth_pulseTransport (hw i hi) _).div.smul _
  have h₄ := fun i hi => (hY i hi).add (h₃ i hi)
  have h₅ := smoothSlice_sum I h₄
  have h₆ := (smooth_physicalLaplace (smoothSlice_sum I hw) D).smul ν
  dsimp only
  rw [momentum_split hu hv hz hw D ν p X Z Y,
    boxPair_sub D φ (((h₀.add h₁).add h₂).add h₅) h₆, boxPair_smul,
    boxPair_add D φ ((h₀.add h₁).add h₂) h₅, boxPair_add D φ (h₀.add h₁) h₂,
    boxPair_add D φ h₀ h₁, boxPair_finset D φ h₄]
  exact congrArg (fun q => boxPair D φ (momentum D ν (u+v) X) +
    boxPair D φ (rawMomentum D ν (u+v) z Z) + boxPair D φ (physicalDiv D (mixStress I u v z p w)) +
    q - ν * boxPair D φ (physicalLaplace D (∑ i ∈ I, w i)))
    (Finset.sum_congr rfl fun i hi => boxPair_add D φ (hY i hi) (h₃ i hi))

/-! Full pulse expansion tested against the projected time slope; here X and Z are the velocity slopes of the prior field and correction. -/
private theorem pulse_momentum_pair {X Z : Slice} {l : ℝ} {K : ι → Hill.Kernel}
    {r : ι → ℝ} {ξ : ι → Vec}
    (hu : SmoothSlice u) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hX : SmoothSlice X) (hZ : SmoothSlice Z) (hl : 0 < l)
    (hr : ∀ i ∈ I, 0 < r i) (hk : ∀ i ∈ I, l*r i*(K i).rOut < 1/2)
    (hξ : ∀ i ∈ I, ‖ξ i‖ = 1)
    (ν : ℝ) (p : ι → Torus) (A A' : ι → ℝ) (φ : SpatialTest) :
    let w := fun i => A i • profile l (r i) (K i) (ξ i) (p i)
    let Y := fun i => inputSlope l (r i) (K i) (ξ i) (p i) (A i) (A' i) u
    let W := ∑ i ∈ I, w i
    let T := ∑ i ∈ I, shiftedError l (r i) (K i) (ξ i) (p i) (A i)
    boxPair l⁻¹ φ (momentum l⁻¹ ν (u+v+z+W) (X+Z+∑ i ∈ I, leray (Y i))) =
      boxPair l⁻¹ φ (momentum l⁻¹ ν (u+v) X) + boxPair l⁻¹ φ (rawMomentum l⁻¹ ν (u+v) z Z) +
      boxPair l⁻¹ φ (physicalDiv l⁻¹ (mixStress I u v z p w)) +
      (∑ i ∈ I, boxPair l⁻¹ φ (A' i • inputProfile l (r i) (K i) (ξ i) (p i))) -
      ν * boxPair l⁻¹ φ (physicalLaplace l⁻¹ W) + boxPair l⁻¹ φ (physicalDiv l⁻¹ T) := by
  intro w Y W T
  have hw (i : ι) (hi : i ∈ I) : SmoothSlice (w i) :=
    (smooth_profile hl (hr i hi) (hk i hi) (ξ i) (p i)).smul _
  have hY (i : ι) (hi : i ∈ I) : SmoothSlice (leray (Y i)) :=
    smooth_leray (smooth_inputSlope hl (hr i hi) (hk i hi) (ξ i) (p i) (A i) (A' i) u)
  have hT (i : ι) (hi : i ∈ I) :=
    smooth_shiftedError hl (hr i hi) (hk i hi) (hξ i hi) (p i) (A i)
  have hD (i : ι) (hi : i ∈ I) :
      SmoothSlice (physicalDiv l⁻¹ (shiftedError l (r i) (K i) (ξ i) (p i) (A i))) :=
    (hT i hi).div.smul _
  have hs := Finset.sum_congr (rfl : I = I)
    (fun i hi => pulse_equation_pair hl (hr i hi) (hk i hi) (hξ i hi) (p i) (A i) (A' i) u φ)
  dsimp only [w,Y,W,T] at *
  rw [momentum_pair_split hu hv hz hw hX hZ hY l⁻¹ ν p φ, hs, Finset.sum_add_distrib,
    physicalDiv_finset hT, boxPair_finset l⁻¹ φ hD]
  abel

end CriticalNS.Pulse

end Shard_PulseMix

section Shard_PulseAssembly

/-!
Residual assembly at a fixed instant. The prior field and time correction enter solely through their respective equations against projected test fields.
The difference between ideal and realized-amplitude sources is kept separate, with low-pass filtering applied only to the former.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Damped CriticalNS.Scheme

variable {ι : Type*} {I : Finset ι} {u v z X Z : Slice} {D ν l ℓ : ℝ}
  {F F₀ G Rz : Residual}

@[expose] def sliceResidual (D : ℝ) {u : Slice} (hu : SmoothSlice u) : Residual :=
  forceAction (boxVolume D⁻¹) u (smooth_integrable_finite hu)

theorem sliceResidual_apply (D : ℝ) (hu : SmoothSlice u) (φ : SpatialTest) :
    sliceResidual D hu φ = boxPair D φ u := rfl

theorem source_minus_low_sum {S : ι → Slice} (hS : ∀ i ∈ I, SmoothSlice (S i))
    (D : ℝ) (hℓ : 0 < ℓ) (μ : ι → Residual) (hμ : G = ∑ i ∈ I, μ i) :
    sliceResidual D (smoothSlice_sum I hS) - lowResidual hℓ G =
      ∑ i : I, (sliceResidual D (hS i.val i.property) - lowResidual hℓ (μ i.val)) := by
  apply LinearMap.ext
  intro φ
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, sliceResidual_apply, boxPair_finset D φ hS,
    lowResidual, LinearMap.comp_apply, hμ]
  rw [Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (I.sum_attach (fun i => boxPair D φ (S i))).symm
    (I.sum_attach (fun i => μ i (lowTest hℓ φ))).symm

/-! Given the weak equation for the time correction, deduce directly the weak equation for the iterated field.
Here F₀ is the prior residual fed into the time correction and G is the sum of ideal pulse sources. -/
theorem assemble {K : ι → Hill.Kernel} {r : ι → ℝ} {ξ : ι → Vec}
    (hu : SmoothSlice u) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hX : SmoothSlice X) (hZ : SmoothSlice Z) (hl : 0 < l) (hℓ : 0 < ℓ)
    (hr : ∀ i ∈ I, 0 < r i) (hk : ∀ i ∈ I, l*r i*(K i).rOut < 1/2)
    (hξ : ∀ i ∈ I, ‖ξ i‖ = 1) (p : ι → Torus) (A A' : ι → ℝ)
    (hF : StepEquation l⁻¹ ν (u+v) X F)
    (hR : ∀ φ : SpatialTest, boxPair l⁻¹ φ (rawMomentum l⁻¹ ν (u+v) z Z) =
      -lowResidual hℓ F₀ φ - lowResidual hℓ G φ + Rz φ) :
    let w := fun i => A i • profile l (r i) (K i) (ξ i) (p i)
    let Y := fun i => inputSlope l (r i) (K i) (ξ i) (p i) (A i) (A' i) u
    let S := fun i => A' i • inputProfile l (r i) (K i) (ξ i) (p i)
    let Q := fun i => shiftedError l (r i) (K i) (ξ i) (p i) (A i)
    let hw : ∀ i ∈ I, SmoothSlice (w i) := fun i hi =>
      (smooth_profile hl (hr i hi) (hk i hi) (ξ i) (p i)).smul _
    let hS : ∀ i ∈ I, SmoothSlice (S i) := fun i hi =>
      (inputProfile_smooth hl (hr i hi) (hk i hi) (ξ i) (p i)).smul _
    let hQ : ∀ i ∈ I, SmoothTensor (Q i) := fun i hi =>
      smooth_shiftedError hl (hr i hi) (hk i hi) (hξ i hi) (p i) (A i)
    StepEquation l⁻¹ ν (u+v+z+∑ i ∈ I, w i) (X+Z+∑ i ∈ I, leray (Y i))
      (F - lowResidual hℓ F₀ + Rz +
        stressResidual l⁻¹ (smooth_mixStress hu hv hz p hw) +
        (sliceResidual l⁻¹ (smoothSlice_sum I hS) - lowResidual hℓ G) -
        ν • sliceResidual l⁻¹ (smooth_physicalLaplace (smoothSlice_sum I hw) l⁻¹) +
        stressResidual l⁻¹ (smoothTensor_finset hQ)) := by
  intro w Y S Q hw hS hQ φ
  have he := pulse_momentum_pair hu hv hz hX hZ hl hr hk hξ ν p A A' φ
  dsimp only [w, Y] at *
  rw [he, ← hF φ, hR φ]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, sliceResidual_apply, boxPair_finset l⁻¹ φ hS,
    ← boxPair_Div, S, Q]
  abel

end CriticalNS.Pulse

end Shard_PulseAssembly

section Shard_PulseMixCost

/-!
Two masses of the mixed tensor. Independent nonnegative weights may be assigned,
while cross terms use the same componentwise estimate without double-counting when both masses are computed together.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Damped

variable {ι : Type*} {I : Finset ι} {u v z : Slice} {w : ι → Slice} {p : ι → Torus}
    {l a c : ℝ} {F H : TensorField} {M : ι → TensorField}

@[expose] def stressWeight (l a c : ℝ) (F : TensorField) :=
  a * tensorMass (boxVolume l) F + c * physicalL1 l⁻¹ (physicalDiv l⁻¹ F)

private theorem stressWeight_add (hl : 0 < l) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hF : SmoothTensor F) (hH : SmoothTensor H) :
    stressWeight l a c (F+H) ≤ stressWeight l a c F + stressWeight l a c H := by
  have h₁ : Continuous (physicalDiv l⁻¹ F) := (hF.div.smul _).continuous
  have h₂ : Continuous (physicalDiv l⁻¹ H) := (hH.div.smul _).continuous
  simp only [stressWeight, physicalDiv_add hF hH, physicalL1_boxVolume (inv_pos.mpr hl), inv_inv]
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (integral_norm_add_le (continuous_tensorValue hF) (continuous_tensorValue hH) _) ha)
    (mul_le_mul_of_nonneg_left (integral_norm_add_le h₁ h₂ _) hc)

private theorem integral_norm_finset_le {E : Type*} [NormedAddCommGroup E] {f : ι → Torus → E}
    (hf : ∀ i ∈ I, Continuous (f i)) (μ : Measure Torus) [IsFiniteMeasure μ] :
    (∫ x, ‖∑ i ∈ I, f i x‖ ∂μ) ≤ ∑ i ∈ I, ∫ x, ‖f i x‖ ∂μ := by
  have hi (i : ι) (hi : i ∈ I) :=
    (hf i hi).norm.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  rw [← integral_finsetSum _ hi]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ hi) (ae_of_all _ fun _ => norm_sum_le _ _)

theorem stressWeight_sum (hl : 0 < l) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hM : ∀ i ∈ I, SmoothTensor (M i)) :
    stressWeight l a c (∑ i ∈ I, M i) ≤ ∑ i ∈ I, stressWeight l a c (M i) := by
  have h₁ (i : ι) (hi : i ∈ I) : Continuous (physicalDiv l⁻¹ (M i)) :=
    ((hM i hi).div.smul _).continuous
  simp only [stressWeight, physicalDiv_finset hM, physicalL1_boxVolume (inv_pos.mpr hl),
    inv_inv, tensorMass, tensorValue_sum, Finset.sum_apply, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (integral_norm_finset_le (fun i hi => continuous_tensorValue (hM i hi)) _) ha)
    (mul_le_mul_of_nonneg_left (integral_norm_finset_le h₁ _) hc)

private theorem stressWeight_joint (hl : 0 < l) (ha : a ≤ 1) (hc : c ≤ 1) (F : TensorField) :
    stressWeight l a c F ≤ tensorMass (boxVolume l) F + physicalL1 l⁻¹ (physicalDiv l⁻¹ F) := by
  have hd : 0 ≤ physicalL1 l⁻¹ (physicalDiv l⁻¹ F) := by
    rw [physicalL1_boxVolume (inv_pos.mpr hl)]
    exact integral_nonneg fun _ => norm_nonneg _
  exact add_le_add (mul_le_of_le_one_left (tensorMass_nonneg _ _) ha)
    (mul_le_of_le_one_left hd hc)

private theorem stressWeight_background {T U V W : ℝ} {f : Slice} {y : Torus}
    (hl : 0 < l) (ha : a ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hu : SmoothSlice u) (hv : SmoothSlice v) (hz : SmoothSlice z) (hf : SmoothSlice f)
    (hm : tensorMass (boxVolume l) (driftStress y u f) ≤ T)
    (hd : physicalL1 l⁻¹ (physicalDiv l⁻¹ (driftStress y u f)) ≤ U)
    (hV : EntryProducts l v f V) (hW : EntryProducts l z f W) :
    stressWeight l a c (backgroundStress u v z y f) ≤ a*T + c*U + 18*V + 18*W := by
  have h₀ := smooth_driftStress hu hf y
  have h₁ := smooth_advectiveStress hv hf
  have h₂ := smooth_advectiveStress hz hf
  have h {F H : TensorField} (hf : SmoothTensor F) (hh : SmoothTensor H) :=
    stressWeight_add hl ha.1 hc.1 hf hh
  refine (h (smoothTensor_add h₀ h₁) h₂).trans (add_le_add ((h h₀ h₁).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm ha.1)
      (mul_le_mul_of_nonneg_left hd hc.1)) ?_)) ?_)
  · exact (stressWeight_joint hl ha.2 hc.2 _).trans (hV.advective hl hv hf)
  · exact (stressWeight_joint hl ha.2 hc.2 _).trans (hW.advective hl hz hf)

private theorem stressWeight_cross [DecidableEq ι] {P : ι → ι → ℝ}
    (hl : 0 < l) (ha : a ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ i ∈ I, SmoothSlice (w i))
    (hp : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → EntryProducts l (w i) (w j) (P i j)) :
    stressWeight l a c (crossStress I w) ≤
      ∑ i ∈ I, ∑ j ∈ I.erase i, 9 * P i j := by
  have h₁ (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I.erase i) :=
    smooth_outerTensor (hw i hi) (hw j (Finset.mem_of_mem_erase hj))
  rw [crossStress_eq]
  refine (stressWeight_sum hl ha.1 hc.1
    (fun i hi => smoothTensor_finset (h₁ i hi))).trans (Finset.sum_le_sum fun i hi => ?_)
  refine (stressWeight_sum hl ha.1 hc.1 (h₁ i hi)).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj' := Finset.mem_of_mem_erase hj
  exact (stressWeight_joint hl ha.2 hc.2 _).trans
    ((hp i hi j hj' (Finset.ne_of_mem_erase hj)).outer hl (hw i hi) (hw j hj'))

private theorem stressWeight_mix [DecidableEq ι] {T U V W : ι → ℝ} {P : ι → ι → ℝ}
    (hl : 0 < l) (ha : a ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hu : SmoothSlice u) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hw : ∀ i ∈ I, SmoothSlice (w i))
    (hm : ∀ i ∈ I, tensorMass (boxVolume l) (driftStress (p i) u (w i)) ≤ T i)
    (hd : ∀ i ∈ I, physicalL1 l⁻¹ (physicalDiv l⁻¹ (driftStress (p i) u (w i))) ≤ U i)
    (hV : ∀ i ∈ I, EntryProducts l v (w i) (V i))
    (hW : ∀ i ∈ I, EntryProducts l z (w i) (W i))
    (hp : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → EntryProducts l (w i) (w j) (P i j)) :
    stressWeight l a c (mixStress I u v z p w) ≤
      ∑ i ∈ I, (a*T i + c*U i + 18*V i + 18*W i + ∑ j ∈ I.erase i, 9 * P i j) := by
  have hb (i : ι) (hi : i ∈ I) := smooth_backgroundStress hu hv hz (p i) (hw i hi)
  rw [Finset.sum_add_distrib]
  refine (stressWeight_add hl ha.1 hc.1 (smoothTensor_finset hb) (smooth_crossStress hw)).trans
    (add_le_add ((stressWeight_sum hl ha.1 hc.1 hb).trans (Finset.sum_le_sum fun i hi => ?_))
      (stressWeight_cross hl ha hc hw hp))
  exact stressWeight_background hl ha hc hu hv hz (hw i hi) (hm i hi) (hd i hi) (hV i hi) (hW i hi)

@[expose] def mixCost (n : ℕ) (a c T U V W P : ℝ) :=
  (n:ℝ) * (a*T + c*U + 18*V + 18*W + ((n-1 : ℕ) : ℝ) * (9*P))

private theorem mix_cost_uniform {T U V W P : ℝ}
    (hl : 0 < l) (ha : a ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hu : SmoothSlice u) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hw : ∀ i ∈ I, SmoothSlice (w i))
    (hm : ∀ i ∈ I, tensorMass (boxVolume l) (driftStress (p i) u (w i)) ≤ T)
    (hd : ∀ i ∈ I, physicalL1 l⁻¹ (physicalDiv l⁻¹ (driftStress (p i) u (w i))) ≤ U)
    (hV : ∀ i ∈ I, EntryProducts l v (w i) V)
    (hW : ∀ i ∈ I, EntryProducts l z (w i) W)
    (hp : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → EntryProducts l (w i) (w j) P) :
    stressWeight l a c (mixStress I u v z p w) ≤ mixCost I.card a c T U V W P := by
  classical
  refine (stressWeight_mix (T := fun _ => T) (U := fun _ => U) (V := fun _ => V)
    (W := fun _ => W) (P := fun _ _ => P) hl ha hc hu hv hz hw hm hd hV hW hp).trans_eq ?_
  rw [mixCost, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi => by
    rw [Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul]

private theorem weighted_residual {price : ℝ → ℝ → ℝ} (hl : 0 < l) (hF : SmoothTensor F)
    (h : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ Set.Icc (0:ℝ) 1,
      stressWeight l a c F ≤ price a c) :
    forceNorm (stressResidual l⁻¹ hF) ≤ ENNReal.ofReal (price 0 1) ∧
    stressNorm l⁻¹ (stressResidual l⁻¹ hF) ≤ ENNReal.ofReal (price 1 0) := by
  have h₀ : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · refine (stressResidual_forceNorm _ hF).trans (ENNReal.ofReal_le_ofReal ?_)
    have hb := h 0 h₀ 1 h₁
    rw [stressWeight, zero_mul, zero_add, one_mul, physicalL1_boxVolume (inv_pos.mpr hl)] at hb
    exact hb
  · refine (stressResidual_stressNorm (inv_pos.mpr hl) hF).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [inv_inv]
    simpa only [stressWeight, zero_mul, add_zero, one_mul] using h 1 h₁ 0 h₀

end CriticalNS.Pulse

end Shard_PulseMixCost

section Shard_GridEnergy

/-! Compute nominal energies of both main and compensating pulses on the selected realized orbits, and locate a large compensating amplitude at each high-energy instant. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Scale Energy Directions ChoiceSpace
variable {ι : Type} {J : Finset ℤ} {T b a γ Q : ℝ} {E G : ℝ → ℝ} {d : ι → ℝ}

@[expose] def selectedKind (z : ↥J → OptionSpace ι) (j : ℤ) : Unit ⊕ ι :=
  if h : j ∈ J then kind (z ⟨j,h⟩).1 else Sum.inl ()

private theorem selectedKind_eq (z : ↥J → OptionSpace ι) (j : ↥J) :
    selectedKind z j = kind (z j).1 := by simp [selectedKind,j.property]

private theorem sum_selected (z : ↥J → OptionSpace ι) (f : ℤ → Unit ⊕ ι → ℝ) :
    (∑ j : ↥J, f j (kind (z j).1)) = ∑ j ∈ J, f j (selectedKind z j) := by
  rw [← J.sum_attach]
  simp_rw [selectedKind_eq]
  rfl

@[expose] def primaryNominal (Q : ℝ) (d : ι → ℝ) (b s : ℝ) (j : ℤ) (i : Unit ⊕ ι) :=
  let l := choiceLength Q d i
  nominal orbitCount CV (primaryRadius amplitudeFactor (τ b) l)
    (primaryAmp l (τ b) (primaryWindow (s-j)))

@[expose] def compensationNominal (Q : ℝ) (d : ι → ℝ) (b a γ : ℝ) (E G : ℝ → ℝ)
    (s : ℝ) (j : ℤ) (i : Unit ⊕ ι) :=
  nominal orbitCount CV b⁻¹
    (cellAmp Q d (τ b) (η b γ) (energyAt E b a) G j i (τ b * s))

private theorem selected_primary [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
    [DiscreteTopology ι] [BorelSpace ι] (hb : 0 < b) (hd : ∀ i, 0 < d i) (Q : ℝ)
    {μ : ↥J → Measure (Primary ι)} {z : ↥J → OptionSpace ι} {e : ℝ → ℝ}
    (hblank : ∀ j : ↥J, ¬activeCell e j → μ j = Measure.dirac blank)
    (hz : ∀ j, z j ∈ (optionLaw (μ j)).support) (s : ℝ) :
    (∑ j : ↥J, primaryNominal Q d b s j (kind (z j).1)) =
      primary J (fun j => cellWeight Q d e j (selectedKind z j)) s := by
  rw [sum_selected z (primaryNominal Q d b s)]
  let l := fun j => choiceLength Q d (selectedKind z j)
  refine (primary_summed amplitudeFactor_pos (τ_pos hb) orbitCount CV J l
    (fun j _ => (choiceLength_mem Q hd _).1) s).trans ?_
  apply Finset.sum_congr rfl
  intro j hj
  have he := supported_weight (hblank ⟨j,hj⟩) (hz ⟨j,hj⟩) Q d
  have hk : selectedKind z j = kind (z ⟨j,hj⟩).1 := selectedKind_eq z ⟨j,hj⟩
  dsimp only [l]
  rw [hk,he]

private theorem cellAmp_global (hb : 0 < b) (z : ↥J → OptionSpace ι) {j : ℤ} (hj : j ∈ J)
    (Q : ℝ) (d : ι → ℝ) (γ : ℝ) (e G : ℝ → ℝ) (s : ℝ) :
    cellAmp Q d (τ b) (η b γ) e G j (selectedKind z j) (τ b * s) =
    compAmp orbitCount CV (τ b)
      (fillValue (η b γ) e G J (fun j => cellWeight Q d e j (selectedKind z j)) s)
      window s j := by
  have h := localAmp_eq_global hj (fun j => cellWeight Q d e j (selectedKind z j))
    orbitCount CV (τ b) (η b γ) e G (τ b*s)
  rw [mul_div_cancel_left₀ _ (τ_pos hb).ne'] at h
  exact h


private theorem selected_compensation (hb : 0 < b) (z : ↥J → OptionSpace ι) (Q : ℝ) (d : ι → ℝ)
    (a γ : ℝ) (E G : ℝ → ℝ) (s : ℝ) :
    let e := energyAt E b a
    let w := fun j => cellWeight Q d e j (selectedKind z j)
    (∑ j : ↥J, compensationNominal Q d b a γ E G s j (kind (z j).1)) =
      ∑ j ∈ J, nominal orbitCount CV b⁻¹
        (compAmp orbitCount CV (τ b) (fillValue (η b γ) e G J w s) window s j) := by
  intro e w
  rw [sum_selected z (compensationNominal Q d b a γ E G s)]
  exact Finset.sum_congr rfl fun j hj => congrArg (nominal orbitCount CV b⁻¹)
    (cellAmp_global hb z hj Q d γ e G s)

theorem grid_nominal [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
    [DiscreteTopology ι] [BorelSpace ι] (hb : 0 < b) (ha : 0 < a) (hd : ∀ i, 0 < d i)
    (Q : ℝ) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hs : η b γ ≤ 1/16)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ (1/4) * |s-t|)
    {s v : ℝ} (hg : gap (E (spacing b a * s)) a v)
    (hG : G s = (E (spacing b a * s)-v)/a)
    {μ : ↥(timeCells (T/spacing b a)) → Measure (Primary ι)}
    {z : ↥(timeCells (T/spacing b a)) → OptionSpace ι}
    (hblank : ∀ j : ↥(timeCells (T/spacing b a)),
      ¬activeCell (energyAt E b a) j → μ j = Measure.dirac blank)
    (hz : ∀ j, z j ∈ (optionLaw (μ j)).support) :
    (∑ j : ↥(timeCells (T/spacing b a)),
      (primaryNominal Q d b s j (kind (z j).1) +
        compensationNominal Q d b a γ E G s j (kind (z j).1))) =
      Energy.target (η b γ) (energyAt E b a s) (G s) ^ 2 := by
  let J := timeCells (T/spacing b a)
  let w := fun j => cellWeight Q d (energyAt E b a) j (selectedKind z j)
  have heq : grid (T/spacing b a) = J := (timeCells_eq _).symm
  have h := cell_balance (w := w) hT hb ha orbitCount_pos CV_pos hs he hg hG
    (fun j _ => cellWeight_small Q hd _ _ _) (fun _ _ hw => cellWeight_active hw)
  dsimp only at h
  rw [heq] at h
  rw [Finset.sum_add_distrib,selected_primary hb hd Q hblank hz,selected_compensation hb]
  exact h

private theorem grid_active (hb : 0 < b) (ha : 0 < a) (hd : ∀ i, 0 < d i)
    (Q : ℝ) (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hs : η b γ ≤ 1/16)
    {s : ℝ} (he : 1 ≤ energyAt E b a s) (hG : min (energyAt E b a s) 1 ≤ G s)
    (z : ↥(timeCells (T/spacing b a)) → OptionSpace ι) :
    ∃ j : ↥(timeCells (T/spacing b a)), Pulse.coefficient orbitCount CV / 4 * (τ b)⁻¹ ≤
      cellAmp Q d (τ b) (η b γ) (energyAt E b a) G j (kind (z j).1) (τ b * s) := by
  let J := timeCells (T/spacing b a)
  let w := fun j => cellWeight Q d (energyAt E b a) j (selectedKind z j)
  have hw : ∀ j ∈ J, w j ∈ Icc (0:ℝ) (1/16) := fun j _ => cellWeight_small Q hd _ _ _
  obtain ⟨j,hj,hj'⟩ := active_compensation hT hb ha orbitCount_pos CV_pos hs hG he
    (primary_small hw s).2
  rw [← timeCells_eq] at hj
  refine ⟨⟨j,hj⟩,?_⟩
  rw [← selectedKind_eq,cellAmp_global hb z hj]
  exact hj'


end CriticalNS.Scheme

end Shard_GridEnergy

section Shard_PulseModulation

/-! Pair low-pass point forces directly with compactly supported realized inputs. The low-pass error is evaluated at the ideal center,
and the displacement cost uses only the Lipschitz constant of the original test function.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse

open MeasureTheory Set Filter Chart Rotations CriticalNS.Fourier Damped Scale Hill
open scoped Real RealInnerProductSpace ENNReal

variable {μ : Measure Torus} {u : Slice} {ξ : Vec} {l D r A h R : ℝ}
    {K : Hill.Kernel} {p y : Torus}

private theorem impulse_mass_error {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {u φ : X → V} {m a : V} {R : ℝ}
    (hu : Integrable u μ) (hm : (∫ x, u x ∂μ) = m)
    (hp : Integrable (fun x => ⟪φ x,u x⟫) μ)
    (hr : ∀ᵐ x ∂μ, u x ≠ 0 → ‖φ x - a‖ ≤ R) :
    |(∫ x, ⟪φ x,u x⟫ ∂μ) - ⟪a,m⟫| ≤ R * (∫ x, ‖u x‖ ∂μ) := by
  have hi : Integrable (fun x => ⟪a,u x⟫) μ := (innerSL ℝ a).integrable_comp hu
  rw [← hm,← integral_inner hu,← integral_sub hp hi,← Real.norm_eq_abs,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hu.norm.const_mul R)
  filter_upwards [hr] with x hx
  by_cases hz : u x = 0
  · simp [hz]
  rw [← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hx hz) (norm_nonneg _))

private theorem inputProfile_integral (hl : 0 < l) (hr : 0 < r) (K : Hill.Kernel)
    (ξ : Vec) (p : Torus) (A : ℝ) :
    (∫ x, (A • inputProfile l r K ξ p) x ∂boxVolume l) = (2*π*r^3*A) • ξ := by
  let _ : Measure.IsAddRightInvariant dx := by unfold dx; infer_instance
  simp only [Pi.smul_apply, inputProfile]
  rw [integral_smul,boxVolume,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_sub_right_eq_self,integral_periodInput (mul_pos hl hr)]
  simp only [smul_smul]
  congr 1
  field_simp

private theorem impulse_test_error (hh : 0 < h) (hu : Integrable u μ)
    (hm : (∫ x, u x ∂μ) = A • ξ) (φ : SpatialTest)
    (hr : ∀ᵐ x ∂μ, u x ≠ 0 → ‖φ.val x - (lowTest hh φ).val y‖ ≤ R) :
    |(forceAction μ u hu - lowResidual hh (projectForce (A • forceAt y ξ))) φ| ≤
      R * (∫ x, ‖u x‖ ∂μ) := by
  change |(∫ x, ⟪φ.val x,u x⟫ ∂μ) - A * ⟪ξ,(lowTest hh φ).val y⟫| ≤ _
  rw [real_inner_comm _ ξ,← real_inner_smul_right]
  exact impulse_mass_error hu hm (integrable_inner_continuous (test_smooth φ).continuous hu) hr

private theorem impulse_force (hh : 0 < h) (hu : Integrable u μ)
    (hm : (∫ x, u x ∂μ) = A • ξ) (y : Torus) :
    forceNorm (forceAction μ u hu - lowResidual hh (projectForce (A • forceAt y ξ))) ≤
      ENNReal.ofReal ((1+lowMass) * (∫ x, ‖u x‖ ∂μ)) := by
  refine (forceNorm_le_iff (mul_nonneg (add_nonneg zero_le_one lowMass_pos.le)
    (integral_nonneg fun _ => norm_nonneg _))).mpr fun φ hφ => impulse_test_error hh hu hm φ ?_
  apply Eventually.of_forall
  intro x _
  rw [lowTest_eq]
  apply (norm_sub_le _ _).trans
  have h₀ := (finite_lowSymbol hh).norm_vector_le (test_smooth φ).integrable (ae_of_all _ hφ) y
  rw [mul_one] at h₀
  exact add_le_add (hφ x) (h₀.trans (integral_abs_low hh))

private theorem impulse_stress (hh : 0 < h) (hD : 0 < D) (hu : Integrable u μ)
    (hm : (∫ x, u x ∂μ) = A • ξ) (hR : 0 ≤ R)
    (hs : ∀ᵐ x ∂μ, u x ≠ 0 → D * flatDist y x ≤ R) :
    stressNorm D (forceAction μ u hu - lowResidual hh (projectForce (A • forceAt y ξ))) ≤
      ENNReal.ofReal ((R + lowMoment*h*D) * (∫ x, ‖u x‖ ∂μ)) := by
  have hc := lowMoment_pos
  refine (stressNorm_le_iff (mul_nonneg (by positivity : 0 ≤ R + lowMoment*h*D)
    (integral_nonneg fun _ => norm_nonneg _))).mpr fun φ hφ => impulse_test_error hh hu hm φ ?_
  filter_upwards [hs] with x hx
  intro hu'
  have hl := gradient_lipschitz hD (test_smooth φ) hφ
  have hp := hl y x
  rw [mul_one] at hp
  rw [lowTest_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (φ.val y) _).trans
    (add_le_add (hp.trans (hx hu')) ?_)
  rw [norm_sub_rev]
  exact (norm_low_sub_le hh (test_smooth φ).integrable (mul_nonneg hD.le zero_le_one)
    hl y).trans_eq (by unfold lowMoment; ring)

@[expose] def impulseMass (r A : ℝ) := 2*π*(|A| * r^3)

@[expose] def modulationRadius (l r : ℝ) (K : Hill.Kernel) (p y : Torus) :=
  r*(1+K.rOut) + l⁻¹ * flatDist y p

theorem modulationRadius_nonneg (hl : 0 < l) (hr : 0 < r) (K : Hill.Kernel) (p y : Torus) :
    0 ≤ modulationRadius l r K p y := by
  have hk := K.rOut_pos
  exact add_nonneg (by positivity) (mul_nonneg (inv_pos.mpr hl).le (flatDist_nonneg _ _))

private theorem inputProfile_modulationRadius (hl : 0 < l) (hr : 0 < r) (K : Hill.Kernel) (ξ : Vec)
    (p y : Torus) (A : ℝ) {x : Torus} (hx : (A • inputProfile l r K ξ p) x ≠ 0) :
    l⁻¹ * flatDist y x ≤ modulationRadius l r K p y := by
  have hs : flatDist p x ≤ l*r*(1+K.rOut) := by
    rw [flatDist_comm]
    exact le_of_not_ge fun h => hx (by rw [Pi.smul_apply,inputProfile_zero hl hr K ξ p x h,smul_zero])
  refine (mul_le_mul_of_nonneg_left ((flatDist_triangle y p x).trans
    (add_le_add le_rfl hs)) (inv_pos.mpr hl).le).trans_eq ?_
  unfold modulationRadius
  field_simp
  ring

theorem profile_modulation (hl : 0 < l) (hr : 0 < r) (hk : l*r*(1+K.rOut) < 1/2)
    (hξ : ‖ξ‖ = 1) (hh : 0 < h) (y : Torus)
    (hu : SmoothSlice (A • inputProfile l r K ξ p)) :
    let G := sliceResidual l⁻¹ hu -
      lowResidual hh (projectForce ((2*π*r^3*A) • forceAt y ξ))
    forceNorm G ≤ ENNReal.ofReal ((1+lowMass) * impulseMass r A) ∧
    stressNorm l⁻¹ G ≤ ENNReal.ofReal
      ((modulationRadius l r K p y + lowMoment*h*l⁻¹) * impulseMass r A) := by
  have hm : (∫ x, (A • inputProfile l r K ξ p) x ∂boxVolume (l⁻¹)⁻¹) = (2*π*r^3*A) • ξ := by
    rw [inv_inv,inputProfile_integral hl hr]
  have hv : (∫ x, ‖(A • inputProfile l r K ξ p) x‖ ∂boxVolume (l⁻¹)⁻¹) = impulseMass r A := by
    rw [inv_inv,inputProfile_mass hl hr hk hξ,impulseMass]
  intro G
  rw [← hv]
  exact ⟨impulse_force hh (smooth_integrable_finite hu) hm y,
    impulse_stress hh (inv_pos.mpr hl) (smooth_integrable_finite hu) hm
      (modulationRadius_nonneg hl hr K p y) (ae_of_all _ fun _ =>
        inputProfile_modulationRadius hl hr K ξ p y A)⟩

end CriticalNS.Pulse

end Shard_PulseModulation

section Shard_PulseMixScale

/-!
Physical costs of the realized mixing terms, allowing new and prior pulses to have distinct kernels, radii, and logarithmic bounds.
Interactions among broad drift, prior small pulses, corrections, and new pulses are retained termwise.
-/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Damped
open scoped Real

variable {ι κ : Type*} {I : Finset ι} {J : Finset κ}
  {u v z : Slice} {K : ι → Hill.Kernel} {ξ : ι → Vec} {X : ι → Torus} {r A : ι → ℝ}
  {K' : κ → Hill.Kernel} {η : κ → Vec} {Y : κ → Torus} {s B S L' : κ → ℝ}
  {b l P Q L F G O : ℝ}

theorem smooth_wave_family {a : ι → ℝ} (hl : 0 < l)
    (hr : ∀ i ∈ I, 0 < r i) (hs : ∀ i ∈ I, l*r i ≤ 1/100)
    (hK : ∀ i ∈ I, (K i).rOut ≤ 1) (ξ : ι → Vec) (X : ι → Torus) :
    ∀ i ∈ I, SmoothSlice (a i • profile l (r i) (K i) (ξ i) (X i)) := by
  intro i hi
  exact (smooth_profile hl (hr i hi)
    (by nlinarith [mul_pos hl (hr i hi), hs i hi, hK i hi] : l*r i*(K i).rOut < 1/2)
    (ξ i) (X i)).smul _

private theorem small_old_products (hl : 0 < l) (hb : 0 < b)
    (hr : ∀ i ∈ I, 0 < r i) (hs : ∀ i ∈ I, l*r i ≤ 1/100)
    (hK : ∀ i ∈ I, (K i).rOut ≤ 1) (hξ : ∀ i ∈ I, ‖ξ i‖ = 1)
    (h₃ : ∀ i ∈ I, |A i| * r i ^ 3 ≤ P * τ b)
    (h₂ : ∀ i ∈ I, |A i| * r i ^ 2 ≤ Q * b^(-(1/2:ℝ)))
    (hL : 0 ≤ L) (hlog : ∀ i ∈ I, profileLog (l*r i) ≤ L)
    (ht : ∀ j ∈ J, 0 < s j ∧ l*s j ≤ 1/100 ∧ s j ≤ b^(-ρ_s))
    (hK' : ∀ j ∈ J, (K' j).rOut ≤ 1) (hη : ∀ j ∈ J, ‖η j‖ = 1)
    (hB : ∀ j ∈ J, |B j| * s j ≤ S j * √b)
    (hL' : ∀ j ∈ J, 0 ≤ L' j ∧ profileLog (l*s j) ≤ L' j)
    (hsep : ∀ i ∈ I, ∀ j ∈ J, l * separation b ≤ flatDist (X i) (Y j)) :
    let w := fun i => A i • profile l (r i) (K i) (ξ i) (X i)
    let f := ∑ j ∈ J, B j • profile l (s j) (K' j) (η j) (Y j)
    ∀ i ∈ I, EntryProducts l f (w i) (∑ j ∈ J, priorPairScale b (S j) (L' j) P Q L) := by
  intro w f i hi
  have hw := smooth_wave_family (a := A) hl hr hs hK ξ X
  have hv := smooth_wave_family (a := B) hl (fun j hj => (ht j hj).1)
    (fun j hj => (ht j hj).2.1) hK' η Y
  refine EntryProducts.sum_left hv (hw i hi) fun j hj => ?_
  exact prior_products hl hb (hsep i hi j hj) (hr i hi) (hs i hi) (hK i hi) (hξ i hi)
    (ht j hj).1 (ht j hj).2.1 (hK' j hj) (hη j hj) (h₃ i hi) (h₂ i hi)
    (ht j hj).2.2 (hB j hj) hL (hlog i hi) (hL' j hj).1 (hL' j hj).2

@[expose] def mixPulsePrice (n : ℕ) (b P Q L F G O a c : ℝ) :=
  mixCost n a c (3*F * waveMassCost P L * b^(-driftEnergyDecay))
    (G * waveMassCost P L * b^(-driftForceDecay)) O
    ((2 * (entryMassCost*L*P) + entrySlopeCost*Q) * b^(-(1/2:ℝ)))
    (newPairScale b (separation b) P Q L)

private theorem mix_pulse_price (hl : 0 < l) (hb : 1 ≤ b)
    (hr : ∀ i ∈ I, 0 < r i) (hs : ∀ i ∈ I, l*r i ≤ 1/100)
    (hK : ∀ i ∈ I, (K i).rOut ≤ 1) (hξ : ∀ i ∈ I, ‖ξ i‖ = 1)
    (h₃ : ∀ i ∈ I, |A i| * r i ^ 3 ≤ P * τ b)
    (h₂ : ∀ i ∈ I, |A i| * r i ^ 2 ≤ Q * b^(-(1/2:ℝ)))
    (hL : 0 ≤ L) (hlog : ∀ i ∈ I, profileLog (l*r i) ≤ L)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → l * separation b ≤ flatDist (X i) (X j))
    (hu : SmoothSlice u) (hu₀ : divergenceX u = 0)
    (hF : ∀ x, ‖u x‖ ≤ F * b^driftVelExp) (hG : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ G * b^driftGradExp)
    (hz : SmoothSlice z) (hz₀ : ∀ x, ‖z x‖ ≤ 1) (hz₁ : ∀ x, ‖spatialGradient l⁻¹ z x‖ ≤ 1)
    (hv : SmoothSlice v)
    (hO : ∀ i ∈ I, EntryProducts l v (A i • profile l (r i) (K i) (ξ i) (X i)) O) :
    let w := fun i => A i • profile l (r i) (K i) (ξ i) (X i)
    ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ Set.Icc (0:ℝ) 1,
      stressWeight l a c (mixStress I u v z X w) ≤ mixPulsePrice I.card b P Q L F G O a c := by
  intro w a ha c hc
  have hb' : 0 < b := by linarith
  have hw := smooth_wave_family (a := A) hl hr hs hK ξ X
  have hd (i : ι) (hi : i ∈ I) := wave_drift hl (hr i hi) (hs i hi) (hK i hi)
    (hξ i hi) hb' (h₃ i hi) hL (hlog i hi) hu hu₀ hF hG (X i)
  refine mix_cost_uniform hl ha hc hu hv hz hw (fun i hi => (hd i hi).1)
    (fun i hi => (hd i hi).2.1) hO ?_ ?_
  · intro i hi
    exact (correction_products hl hb (hr i hi) (hs i hi) (hK i hi) (hξ i hi)
      (h₃ i hi) (h₂ i hi) hL (hlog i hi) (X i) hz hz₀ hz₁).symm
  intro i hi j hj hji
  exact new_products hl hb' (separation_pos hb') (hsep i hi j hj hji)
    (hr i hi) (hs i hi) (hK i hi) (hξ i hi) (hr j hj) (hs j hj) (hK j hj) (hξ j hj)
    (h₃ i hi) (h₂ i hi) (h₃ j hj) (h₂ j hj) hL (hlog i hi) (hlog j hj)

@[expose] def newPairCoefficient (P Q L : ℝ) :=
  2*(farValueCost*P)*(entryMassCost*L*P) +
  2*(farFirstCost*P)*(entryMassCost*L*P) +
  2*(farValueCost*P)*(entrySlopeCost*Q)

@[expose] def priorPairCoefficient (S J P Q L : ℝ) :=
  farValueCost*S*(entryMassCost*L*P) + farValueCost*P*(entryMassCost*J*S) +
  ((farFirstCost*S*(entryMassCost*L*P) + farValueCost*P*(entrySlopeCost*S)) +
  (farValueCost*S*(entrySlopeCost*Q) + farFirstCost*P*(entryMassCost*J*S)))

theorem prior_budget_sum (hb : 1 ≤ b) (hS : ∀ j ∈ J, 0 ≤ S j) (hJ : ∀ j ∈ J, 0 ≤ L' j)
    (hP : 0 ≤ P) (hL : 0 ≤ L) (Q : ℝ) :
    (∑ j ∈ J, priorPairScale b (S j) (L' j) P Q L) ≤
      (∑ j ∈ J, priorPairCoefficient (S j) (L' j) P Q L) * b^(-smallPriorDecay) := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => priorPairScale_le hb (hS j hj) (hJ j hj) hP hL Q

@[expose] def mixCoefficient (n : ℕ) (P Q L T R : ℝ) :=
  (n:ℝ) * (R * waveMassCost P L + 18*T +
    18*(2*(entryMassCost*L*P) + entrySlopeCost*Q) +
    ((n-1:ℕ):ℝ) * (9*newPairCoefficient P Q L))

private theorem mixPulsePrice_le {T a c σ₀ : ℝ} (n : ℕ) (hb : 1 ≤ b)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hO : O ≤ T * b^(-smallPriorDecay)) (hσ : σ₀ ≤ 1/2)
    (hσ_prior : σ₀ ≤ smallPriorDecay) (hσ_pair : σ₀ ≤ pairDecay)
    (hd : a * (3*F * waveMassCost P L * b^(-driftEnergyDecay)) +
      c * (G * waveMassCost P L * b^(-driftForceDecay)) ≤
        (a*(3*F)+c*G) * waveMassCost P L * b^(-σ₀)) :
    mixPulsePrice n b P Q L F G O a c ≤ mixCoefficient n P Q L T (a*(3*F)+c*G) * b^(-σ₀) := by
  have hm := entryMassCost_pos
  have hn := entrySlopeCost_pos
  have hp : 0 ≤ newPairCoefficient P Q L := by
    have hf := farValueCost_pos
    have hg := farFirstCost_pos
    unfold newPairCoefficient
    positivity
  have hp₀ := (newPairScale_le hb hP hL Q).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb
      (neg_le_neg hσ_pair)) hp)
  have ho := hO.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hb (neg_le_neg hσ_prior)) hT)
  rw [mixPulsePrice, mixCost]
  conv_rhs =>
    rw [mixCoefficient, mul_assoc (n:ℝ), add_mul, add_mul, add_mul, mul_assoc 18 T,
      mul_assoc 18 (2*_+_), mul_assoc ((n-1:ℕ):ℝ), mul_assoc 9]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (add_le_add hd (mul_le_mul_of_nonneg_left ho (by norm_num))) ?_) ?_) (by positivity)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hb (neg_le_neg hσ)) (by positivity)) (by norm_num)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp₀ (by norm_num)) (by positivity)

theorem mixPulsePrice_bounds {T : ℝ} (n : ℕ) (hb : 1 ≤ b)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hO : O ≤ T * b^(-smallPriorDecay)) (hF : 0 ≤ F) (hG : 0 ≤ G) :
    mixPulsePrice n b P Q L F G O 1 0 ≤ mixCoefficient n P Q L T (3*F) * b^(-mixStressDecay) ∧
    mixPulsePrice n b P Q L F G O 0 1 ≤ mixCoefficient n P Q L T G * b^(-mixForceDecay) := by
  have hm : 0 ≤ waveMassCost P L := by
    have := velocityCost_pos
    unfold waveMassCost
    positivity
  constructor
  · have hd : 1 * (3*F * waveMassCost P L * b^(-driftEnergyDecay)) +
        0 * (G * waveMassCost P L * b^(-driftForceDecay)) ≤
        (1*(3*F)+0*G) * waveMassCost P L * b^(-mixStressDecay) := by
      simp only [one_mul, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb
        (neg_le_neg mixStressDecay_le_driftEnergyDecay)) (by positivity)
    simpa only [one_mul, zero_mul, add_zero] using
      mixPulsePrice_le n hb hP hQ hL hT hO mixStressDecay_le_half
        mixStressDecay_le_smallPriorDecay mixStressDecay_le_pairDecay hd
  · have hd : 0 * (3*F * waveMassCost P L * b^(-driftEnergyDecay)) +
        1 * (G * waveMassCost P L * b^(-driftForceDecay)) ≤
        (0*(3*F)+1*G) * waveMassCost P L * b^(-mixForceDecay) := by
      simp only [one_mul, zero_mul, zero_add]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb
        (neg_le_neg mixForceDecay_le_driftForceDecay)) (by positivity)
    simpa only [one_mul, zero_mul, zero_add] using
      mixPulsePrice_le (F := F) (G := G) (a := 0) (c := 1) n hb hP hQ hL hT hO
        mixForceDecay_le_half mixForceDecay_le_smallPriorDecay mixForceDecay_le_pairDecay hd

private theorem mix_residual_bounds {T : ℝ} {R : TensorField} (hl : 0 < l) (hR : SmoothTensor R)
    (n : ℕ) (hb : 1 ≤ b) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hL : 0 ≤ L)
    (hT : 0 ≤ T) (hO : O ≤ T * b^(-smallPriorDecay)) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (h : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ Set.Icc (0:ℝ) 1,
      stressWeight l a c R ≤ mixPulsePrice n b P Q L F G O a c) :
    forceNorm (stressResidual l⁻¹ hR) ≤
      ENNReal.ofReal (mixCoefficient n P Q L T G * b^(-mixForceDecay)) ∧
    stressNorm l⁻¹ (stressResidual l⁻¹ hR) ≤
      ENNReal.ofReal (mixCoefficient n P Q L T (3*F) * b^(-mixStressDecay)) := by
  obtain ⟨hm,hd⟩ := mixPulsePrice_bounds n hb hP hQ hL hT hO hF hG
  obtain ⟨h₀,h₁⟩ := weighted_residual hl hR h
  exact ⟨h₀.trans (ENNReal.ofReal_le_ofReal hd), h₁.trans (ENNReal.ofReal_le_ofReal hm)⟩

/-! Finite sum of new pulses against all prior small kernels, without assuming any componentwise product bound. -/
theorem actual_mix_price (hl : 0 < l) (hb : 1 ≤ b)
    (hr : ∀ i ∈ I, 0 < r i) (hs : ∀ i ∈ I, l*r i ≤ 1/100)
    (hK : ∀ i ∈ I, (K i).rOut ≤ 1) (hξ : ∀ i ∈ I, ‖ξ i‖ = 1)
    (h₃ : ∀ i ∈ I, |A i| * r i ^ 3 ≤ P * τ b)
    (h₂ : ∀ i ∈ I, |A i| * r i ^ 2 ≤ Q * b^(-(1/2:ℝ)))
    (hL : 0 ≤ L) (hlog : ∀ i ∈ I, profileLog (l*r i) ≤ L)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → l * separation b ≤ flatDist (X i) (X j))
    (ht : ∀ j ∈ J, 0 < s j ∧ l*s j ≤ 1/100 ∧ s j ≤ b^(-ρ_s))
    (hK' : ∀ j ∈ J, (K' j).rOut ≤ 1) (hη : ∀ j ∈ J, ‖η j‖ = 1)
    (hB : ∀ j ∈ J, |B j| * s j ≤ S j * √b)
    (hL' : ∀ j ∈ J, 0 ≤ L' j ∧ profileLog (l*s j) ≤ L' j)
    (hxy : ∀ i ∈ I, ∀ j ∈ J, l * separation b ≤ flatDist (X i) (Y j))
    (hu : SmoothSlice u) (hu₀ : divergenceX u = 0)
    (hF : ∀ x, ‖u x‖ ≤ F * b^driftVelExp) (hG : ∀ x, ‖spatialGradient l⁻¹ u x‖ ≤ G * b^driftGradExp)
    (hz : SmoothSlice z) (hz₀ : ∀ x, ‖z x‖ ≤ 1) (hz₁ : ∀ x, ‖spatialGradient l⁻¹ z x‖ ≤ 1) :
    let w := fun i => A i • profile l (r i) (K i) (ξ i) (X i)
    let v := ∑ j ∈ J, B j • profile l (s j) (K' j) (η j) (Y j)
    let O := ∑ j ∈ J, priorPairScale b (S j) (L' j) P Q L
    ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ Set.Icc (0:ℝ) 1,
      stressWeight l a c (mixStress I u v z X w) ≤ mixPulsePrice I.card b P Q L F G O a c := by
  have hv := smoothSlice_sum J (smooth_wave_family (a := B) hl (fun j hj => (ht j hj).1)
    (fun j hj => (ht j hj).2.1) hK' η Y)
  exact mix_pulse_price hl hb hr hs hK hξ h₃ h₂ hL hlog hsep hu hu₀ hF hG hz hz₀ hz₁ hv
    (small_old_products hl (by linarith : 0 < b) hr hs hK hξ h₃ h₂ hL hlog
      ht hK' hη hB hL' hxy)

end CriticalNS.Pulse

end Shard_PulseMixScale

section Shard_GridOrbits

/-! Two realized pulses of an option. The cell time is s and current unit time is t = τ b * s;
all paths and amplitudes are differentiated with respect to t. Cells with an empty main option retain only the compensating orbit. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Chart Rotations CriticalNS.Fourier Damped Pulse Scale Directions ChoiceSpace
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}

/-! false denotes the main pulse; true denotes the compensating pulse. -/
abbrev GridIndex (J : Finset ℤ) := ↥J × Bool

@[expose] def gridStart (b : ℝ) (i : GridIndex J) := lowerEdge b (midpoint b i.1)

@[expose] def gridStop (b : ℝ) (i : GridIndex J) := upperEdge b (midpoint b i.1)

@[expose] def gridWindow (b : ℝ) (i : GridIndex J) := Icc (gridStart b i) (gridStop b i)

@[expose] def selectedOrbits (z : ↥J → OptionSpace ι) : Finset (GridIndex J) :=
  open Classical in
  Finset.univ.filter fun i => i.2 = true ∨ kind (z i.1).1 ≠ Sum.inl ()

@[expose] def openOrbits (b : ℝ) (z : ↥J → OptionSpace ι) (t : ℝ) : Finset (GridIndex J) :=
  open Classical in (selectedOrbits z).filter fun i => t ∈ gridWindow b i

@[expose] def gridLength (Q : ℝ) (d : ι → ℝ) (z : ↥J → OptionSpace ι) (j : ↥J) :=
  choiceLength Q d (kind (z j).1)

@[expose] def gridPrimaryDir (z : ↥J → OptionSpace ι) (j : ↥J) : Dir :=
  value (0,0) (fun p _ => p.2) (z j).1

@[expose] def gridDir (z : ↥J → OptionSpace ι) (i : GridIndex J) : Vec :=
  if i.2 then (z i.1).2.val else direction (gridPrimaryDir z i.1)

@[expose] def gridBase (z : ↥J → OptionSpace ι) (i : GridIndex J) : Torus :=
  if i.2 then 0 else value 0 (fun _ y => y) (z i.1).1

@[expose] def gridRadius (Q : ℝ) (d : ι → ℝ) (b : ℝ) (z : ↥J → OptionSpace ι)
    (i : GridIndex J) : ℝ :=
  if i.2 then b⁻¹ else primaryRadius amplitudeFactor (τ b) (gridLength Q d z i.1)

@[expose] def gridAmplitude (Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (i : GridIndex J) : ℝ → ℝ :=
  if i.2 then cellAmp Q d (τ b) m e G i.1 (kind (z i.1).1)
  else waveAmplitude (gridLength Q d z i.1) (τ b) (midpoint b i.1)

/-- The ideal path has zero relative displacement at the start of the full window. -/
@[expose] def gridPath (Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (i : GridIndex J) : ℝ → Vec :=
  if i.2 then idealPath (gridStart b i) 0 (gridDir z i) (gridAmplitude Q d b m e G z i)
  else wavePath (gridLength Q d z i.1) (τ b) (midpoint b i.1) (gridPrimaryDir z i.1) 0

/-- Physical coordinates of period D, prior to adding collision-avoidance shifts and prior-field drift. -/
@[expose] def gridCenter (D Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (i : GridIndex J) (t : ℝ) : Vec :=
  D • rep (gridBase z i) + gridPath Q d b m e G z i t

variable {i : GridIndex J}

theorem mem_selectedOrbits : i ∈ selectedOrbits z ↔
    i.2 = true ∨ kind (z i.1).1 ≠ Sum.inl () := by simp [selectedOrbits]

theorem mem_openOrbits : i ∈ openOrbits b z t ↔ i ∈ selectedOrbits z ∧ t ∈ gridWindow b i :=
  by simp only [openOrbits,Finset.mem_filter]

theorem gridEdge_order (hb : 0 < b) (i : GridIndex J) : gridStart b i ≤ gridStop b i :=
  edge_order hb _

theorem gridDir_norm (z : ↥J → OptionSpace ι) (i : GridIndex J) : ‖gridDir z i‖ = 1 := by
  unfold gridDir
  split
  · exact vector_norm _
  · exact direction_norm _

theorem gridCenter_wrapped (hD : 0 < D) :
    scaledWrap D⁻¹ (gridCenter D Q d b m e G z i t) =
      gridBase z i + scaledWrap D⁻¹ (gridPath Q d b m e G z i t) := by
  rw [gridCenter,scaledWrap_add,scaledWrap,inv_smul_smul₀ hD.ne',wrap_rep]

theorem gridCenter_motion (hA : ContinuousOn (gridAmplitude Q d b m e G z i) (gridWindow b i))
    (D : ℝ) : IdealMotion (gridWindow b i) (gridAmplitude Q d b m e G z i) (gridDir z i)
      (gridCenter D Q d b m e G z i) := by
  have h : IdealMotion (gridWindow b i) (gridAmplitude Q d b m e G z i) (gridDir z i)
      (gridPath Q d b m e G z i) := by
    rcases i with ⟨j,_|_⟩
    · exact wave_motion _ _ _ _ _ _
    · exact idealPath_motion hA 0 _
  exact fun s hs => (h s hs).const_add _

theorem gridPath_initial (hb : 0 < b) (Q : ℝ) (d : ι → ℝ) (m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (i : GridIndex J) :
    gridPath Q d b m e G z i (gridStart b i) = 0 := by
  rcases i with ⟨j,_|_⟩
  · exact wave_initial (τ_pos hb) (gridLength Q d z j) (midpoint b j) _ 0
      (by unfold gridStart lowerEdge; dsimp; linarith [τ_pos hb])
  · exact idealPath_initial _ _ _ _

theorem gridLength_pos (hd : ∀ k, 0 < d k) (Q : ℝ) {j : ↥J}
    (hi : (j,false) ∈ selectedOrbits z) : 0 < gridLength Q d z j := by
  have hn : kind (z j).1 ≠ Sum.inl () := (mem_selectedOrbits.mp hi).resolve_left (by simp)
  unfold gridLength
  cases h : kind (z j).1 with
  | inl a => exact (hn h).elim
  | inr k => exact travelLength_pos Q (hd k)

theorem gridRadius_pos (hb : 0 < b) (hd : ∀ k, 0 < d k) (Q : ℝ) (hi : i ∈ selectedOrbits z) :
    0 < gridRadius Q d b z i := by
  rcases i with ⟨j,_|_⟩
  · exact primaryRadius_pos amplitudeFactor_pos (gridLength_pos hd Q hi) (τ_pos hb)
  · exact inv_pos.mpr hb

theorem gridAmplitude_primary (hb : 0 < b) (j : ↥J) :
    gridAmplitude Q d b m e G z (j,false) (τ b * s) =
      primaryAmp (gridLength Q d z j) (τ b) (primaryWindow (s-j.val)) := by
  simp only [gridAmplitude,Bool.false_eq_true,ite_false,waveAmplitude,midpoint,← mul_sub,
    mul_div_cancel_left₀ _ (τ_pos hb).ne']

theorem gridAmplitude_compensation (hb : 0 < b) {γ : ℝ} (j : ↥J) :
    gridAmplitude Q d b (η b γ) e G z (j,true) (τ b * s) =
    compAmp orbitCount CV (τ b)
      (fillValue (η b γ) e G J (fun k => cellWeight Q d e k (selectedKind z k)) s)
      window s j := by
  have h := cellAmp_global hb z j.property Q d γ e G s
  rw [selectedKind_eq] at h
  exact h

theorem gridAmplitude_not_selected (hi : i ∉ selectedOrbits z) :
    gridAmplitude Q d b m e G z i = 0 := by
  have hn := mt mem_selectedOrbits.mpr hi
  push Not at hn
  funext t
  simp [gridAmplitude,hn.1,gridLength,hn.2,choiceLength,waveAmplitude,primaryAmp]

theorem gridWindow_iff (hb : 0 < b) :
    τ b * s ∈ gridWindow b i ↔ |s-i.1.val| ≤ 2/3 := by
  have ht := τ_pos hb
  rw [gridWindow,mem_Icc,gridStart,gridStop,lowerEdge,upperEdge,midpoint,abs_le]
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor <;> apply (mul_le_mul_iff_right₀ ht).mp <;> linarith
  · rintro ⟨h₁,h₂⟩
    constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ ht.le,mul_le_mul_of_nonneg_left h₂ ht.le]

theorem gridAmplitude_outside (hb : 0 < b) (ht : t ≤ gridStart b i ∨ gridStop b i ≤ t) :
    gridAmplitude Q d b m e G z i t = 0 := by
  have ht' : 2 * τ b / 3 ≤ |t-midpoint b i.1| := by
    rw [le_abs]
    unfold gridStart gridStop lowerEdge upperEdge at ht
    rcases ht with h | h
    · right; linarith
    · left; linarith
  unfold gridAmplitude
  split
  · have ho : 2/3 ≤ |t / τ b - i.1.val| := by
      rw [show t / τ b - i.1.val = (t-τ b*i.1.val)/τ b by
        rw [sub_div,mul_div_cancel_left₀ _ (τ_pos hb).ne'],abs_div,abs_of_pos (τ_pos hb),
        le_div_iff₀ (τ_pos hb)]
      unfold midpoint at ht'
      linarith
    simp [cellAmp,localAmp,compAmp,window_off ho]
  · exact wave_zero (τ_pos hb) _ (by linarith [τ_pos hb])

theorem gridAmplitude_off (hb : 0 < b) (hi : i ∉ openOrbits b z t) :
    gridAmplitude Q d b m e G z i t = 0 := by
  by_cases hs : i ∈ selectedOrbits z
  · have h : t ∉ gridWindow b i := fun h => hi (mem_openOrbits.mpr ⟨hs,h⟩)
    apply gridAmplitude_outside hb
    simp only [gridWindow,mem_Icc,not_and_or,not_le] at h
    exact h.imp le_of_lt le_of_lt
  · rw [gridAmplitude_not_selected hs, Pi.zero_apply]

theorem gridAmplitude_lip (hb : 0 < b) (hd : ∀ k, 0 < d k) {C : ℝ}
    (hC : primaryPeak ≤ C)
    (hL : ∀ j : ↥J, LipschitzWith (C / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1))) (i : GridIndex J) :
    LipschitzWith (C / τ b ^ 2).toNNReal (gridAmplitude Q d b m e G z i) := by
  unfold gridAmplitude
  split
  · exact hL _
  apply lipschitzWith_of_nnNorm_deriv_le ((wave_smooth _ _ _).differentiable (by simp))
  intro u
  have hl : gridLength Q d z i.1 ∈ Icc (0:ℝ) 1 := choiceLength_mem _ hd _
  have ht := τ_pos hb
  have hC' := primaryPeak_nonneg.trans hC
  rw [← NNReal.coe_le_coe,coe_nnNorm,Real.norm_eq_abs,Real.coe_toNNReal _ (by positivity),
    wave_deriv,abs_mul,abs_of_nonneg (div_nonneg hl.1 (sq_nonneg _)), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) hl.2).trans
    ((primaryPeak_bound _).trans hC)) (sq_nonneg _)

theorem openOrbits_card (hb : 0 < b) (z : ↥J → OptionSpace ι) (t : ℝ) :
    (openOrbits b z t).card ≤ 4 := by
  refine (Finset.card_le_card_of_injOn (t := adjacent (t/τ b) ×ˢ (Finset.univ : Finset Bool))
    (fun i : GridIndex J => (i.1.val,i.2)) ?_ ?_).trans ?_
  · intro i hi
    have hw := (mem_openOrbits.mp hi).2
    rw [← mul_div_cancel₀ t (τ_pos hb).ne',gridWindow_iff hb] at hw
    exact Finset.mem_product.mpr ⟨mem_adjacent (by dsimp; linarith),Finset.mem_univ _⟩
  · intro i _ j _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (@Prod.snd ℤ Bool) h)
  · simp [Finset.card_product,adjacent_card]

theorem gridAmplitude_nonneg (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (Q m : ℝ) (e G : ℝ → ℝ) (z : ↥J → OptionSpace ι) (i : GridIndex J) (t : ℝ) :
    0 ≤ gridAmplitude Q d b m e G z i t := by
  rcases i with ⟨j,_|_⟩
  · exact mul_nonneg (div_nonneg (choiceLength_mem Q hd _).1 (τ_pos hb).le) (window_nonneg _)
  · exact compAmp_nonneg orbitCount_pos CV_pos (τ_pos hb) (Real.sqrt_nonneg _)
      window_nonneg _ _

private theorem gridAmplitude_deriv_primary (hb : 0 < b) (j : ↥J) :
    deriv (gridAmplitude Q d b m e G z (j,false)) (τ b * s) =
      gridLength Q d z j / τ b^2 * deriv primaryWindow (s-j.val) := by
  simp only [gridAmplitude,Bool.false_eq_true,ite_false,wave_deriv,midpoint,← mul_sub,
    mul_div_cancel_left₀ _ (τ_pos hb).ne']

end CriticalNS.Scheme

end Shard_GridOrbits

section Shard_GridRate

/-! Compute the realized energy difference quotient in the time variable of unit grid spacing. Cancel the square-root loss in the low-energy regime against the slow variation of energy, then choose an amplitude constant independent of the iteration step. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Pulse
open scoped NNReal

variable {D b a l γ C r : ℝ} {E : ℝ → ℝ} {v u : Velocity}

@[expose] def gapAt (E : ℝ → ℝ) (u : Velocity) (b a s : ℝ) :=
  (E (spacing b a * s) - energy u (spacing b a * s)) / a

private theorem gapAt_eq (E : ℝ → ℝ) (u : Velocity) (hb : 0 < b) (hl : 0 < l) (s : ℝ) :
    gapAt E u b (b*l) s = energyAt E b (b*l) s -
      physicalEnergy (1/l) (rescaledVelocity b l u (τ b*s)) := by
  rw [gapAt,energyAt,sub_div,rescaledVelocity_energy hb hl,← time_spacing hb hl,
    ← mul_assoc, mul_comm (timeUnit b l) (τ b)]
  rfl

theorem gapAt_mem (ha : 0 < a) (hg : ∀ t, gap (E t) a (energy u t)) (s : ℝ) :
    min (energyAt E b a s) 1 ≤ gapAt E u b a s ∧ gapAt E u b a s ≤ 10 ∧
      (energyAt E b a s ≤ 1 → gapAt E u b a s = energyAt E b a s) := by
  have h := gap_scaled ha (hg (spacing b a*s))
  exact ⟨h.1,h.2.1,fun h' => h.2.2 (h'.trans one_le_two)⟩

private theorem gapAt_rate {L M : ℝ} (hb : 0 < b) (hl : 0 < l)
    (he : ∀ s t, |energyAt E b (b*l) s - energyAt E b (b*l) t| ≤ L * |s-t|)
    (hv : ∀ s t, |physicalEnergy (1/l) (rescaledVelocity b l u s) -
      physicalEnergy (1/l) (rescaledVelocity b l u t)| ≤ M * |s-t|) (s t : ℝ) :
    |gapAt E u b (b*l) s - gapAt E u b (b*l) t| ≤ (L + M * τ b) * |s-t| := by
  rw [gapAt_eq E u hb hl, gapAt_eq E u hb hl, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (he s t) (hv (τ b*s) (τ b*t))).trans_eq ?_)
  rw [← mul_sub,abs_mul,abs_of_pos (τ_pos hb),add_mul,mul_assoc]

theorem small_sqrt {q : ℝ} (hs : q ≤ 1/16) : √q ≤ 1/4 := by
  rw [Real.sqrt_le_iff]
  exact ⟨by norm_num,by linarith⟩

theorem gapAt_uniform (hb : 0 < b) (hl : 0 < l) (hC : 0 ≤ C)
    (hs : η b γ ≤ 1/16) (hr : r ≤ 1)
    (he : ∀ s t, |energyAt E b (b*l) s - energyAt E b (b*l) t| ≤ √(η b γ) * |s-t|)
    (hv : ∀ s t, |physicalEnergy (1/l) (rescaledVelocity b l u s) -
      physicalEnergy (1/l) (rescaledVelocity b l u t)| ≤ 2*(r+1)*(C/τ b) * |s-t|) (s t : ℝ) :
    |gapAt E u b (b*l) s - gapAt E u b (b*l) t| ≤ (1/4 + 4*C) * |s-t| := by
  refine (gapAt_rate hb hl he hv s t).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [mul_assoc (2*(r+1)),div_mul_cancel₀ _ (τ_pos hb).ne']
  exact add_le_add (small_sqrt hs) (mul_le_mul_of_nonneg_right (by linarith) hC)


@[expose] def amplitudePrice (C : ℝ) :=
  orbitLip window_lipschitz.choose Energy.transition_lip.choose 1 (1/4 + 4*C) 1
    primaryWindow_sq_lipschitz.choose

theorem amplitudePrice_nonneg (hC : 0 ≤ C) : 0 ≤ amplitudePrice C := by
  have hp := Pulse.coefficient_pos orbitCount_pos CV_pos
  have hk := Energy.transition_lip.choose_spec.1
  unfold amplitudePrice orbitLip ampCost fillCost
  positivity

private theorem orbitLip_cancel {q T K L L₀ : ℝ} (hq : 0 < q) :
    orbitLip T K (√q) L₀ q L = orbitLip T K 1 L₀ 1 L := by
  unfold orbitLip ampCost fillCost
  have h := Real.sqrt_pos.mpr hq
  rw [Real.sqrt_one,mul_one,mul_one]
  field_simp

theorem cellAmp_uniform {ι : Type} {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hb : 0 < b) (ha : 0 < a) (hs : η b γ ≤ 1/16)
    (hg : ∀ t, gap (E t) a (energy u t))
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ √(η b γ) * |s-t|)
    (h₀ : ∀ s t, |gapAt E u b a s - gapAt E u b a t| ≤ (1/4+4*C) * |s-t|)
    (Q : ℝ) (j : ℤ) (i : Unit ⊕ ι) :
    LipschitzWith (amplitudePrice C / (τ b)^2).toNNReal
      (cellAmp Q d (τ b) (η b γ) (energyAt E b a) (gapAt E u b a) j i) := by
  have hk := Energy.transition_lip.choose_spec
  have h := cellAmp_lip (τ_pos hb) (η_pos hb γ) hs hk.1 hk.2 primaryWindow_sq_lipschitz.choose_spec
    window_lipschitz.choose_spec hd (gapAt_mem ha hg) he (small_sqrt hs) h₀ Q j i
  rw [orbitLip_cancel (η_pos hb γ)] at h
  exact h


end CriticalNS.Scheme

end Shard_GridRate

section Shard_PriorPulseSum

/-! Classify prior pulses by the radius over the entire orbit: large kernels control drift and its derivatives, while small kernels control physical masses via their individual logarithms. -/

variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Damped
open scoped Real

variable {κ : Type} {I : Finset κ} {v : κ → Slice}
  {K : κ → Hill.Kernel} {ξ : κ → Vec} {X : κ → Torus} {r A S J : κ → ℝ}
  {b l Z D : ℝ}

theorem spatialGradient_finset (hv : ∀ i ∈ I, SmoothSlice (v i)) (D : ℝ) :
    spatialGradient D (∑ i ∈ I, v i) = ∑ i ∈ I, spatialGradient D (v i) := by
  rw [← I.sum_attach v,← I.sum_attach (fun i => spatialGradient D (v i))]
  exact spatialGradient_sum (U := fun i : ↥I => v i) (fun i => hv i i.2) D

theorem divergenceX_finset (hv : ∀ i ∈ I, SmoothSlice (v i)) :
    divergenceX (∑ i ∈ I, v i) = ∑ i ∈ I, divergenceX (v i) := by
  rw [← I.sum_attach v,← I.sum_attach (fun i => divergenceX (v i))]
  exact divergenceX_sum (V := fun i : ↥I => v i) (fun i => hv i i.2)

theorem waves_solenoidal (hl : 0 < l) (hr : ∀ i ∈ I, 0 < r i)
    (hs : ∀ i ∈ I, l*r i ≤ 1/100) (hK : ∀ i ∈ I, (K i).rOut ≤ 1)
    (ξ : κ → Vec) (X : κ → Torus) (A : κ → ℝ) :
    divergenceX (∑ i ∈ I, A i • profile l (r i) (K i) (ξ i) (X i)) = 0 := by
  rw [divergenceX_finset (smooth_wave_family (a := A) hl hr hs hK ξ X)]
  exact Finset.sum_eq_zero fun i hi => wave_solenoidal hl (hr i hi)
    (by nlinarith [mul_pos hl (hr i hi),hs i hi,hK i hi] : l*r i*(K i).rOut < 1/2) _ _ _

private theorem broad_amplitude {a s : ℝ} (hb : 0 < b)
    (hs : b^(-ρ_s) ≤ s) (ha : |a| * s ≤ Z * √b) :
    |a| ≤ Z * b^driftVelExp ∧ |a| / s ≤ Z * b^driftGradExp := by
  have h := (Real.rpow_pos_of_pos hb (-ρ_s)).trans_le hs
  have hZ := nonneg_of_mul_nonneg_left ((mul_nonneg (abs_nonneg a) h.le).trans ha)
    (Real.sqrt_pos.mpr hb)
  have h₁ : |a| ≤ Z * b^driftVelExp := by
    rw [← mul_le_mul_iff_left₀ h,mul_assoc]
    refine ha.trans (mul_le_mul_of_nonneg_left ?_ hZ)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (Real.rpow_pos_of_pos hb _).le)
    rw [← Real.rpow_add hb,Real.sqrt_eq_rpow]
    apply le_of_eq
    congr 1
    unfold driftVelExp
    ring
  refine ⟨h₁,(div_le_iff₀ h).mpr ?_⟩
  rw [mul_assoc]
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hZ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (Real.rpow_pos_of_pos hb _).le)
  rw [← Real.rpow_add hb]
  apply le_of_eq
  congr 1
  unfold driftVelExp driftGradExp
  ring

private theorem broad_wave {s a : ℝ} {η : Vec} {k : Hill.Kernel}
    (hl : 0 < l) (hb : 0 < b) (hs : b^(-ρ_s) ≤ s) (hs' : l*s ≤ 1/100)
    (hk : k.rOut ≤ 1) (hη : ‖η‖ = 1) (ha : |a| * s ≤ Z * √b) (y x : Torus) :
    let u := a • profile l s k η y
    ‖u x‖ ≤ valueTailCost greenCost * (Z * b^driftVelExp) ∧
    ‖spatialGradient l⁻¹ u x‖ ≤ gradientTailCost greenCost * (Z * b^driftGradExp) := by
  obtain ⟨h₁,h₂⟩ := wave_top hl ((Real.rpow_pos_of_pos hb _).trans_le hs) hs' hk hη y a x
  obtain ⟨ha₁,ha₂⟩ := broad_amplitude hb hs ha
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left ha₁ value_cost_pos.le),
    h₂.trans (mul_le_mul_of_nonneg_left ha₂ gradient_cost_pos.le)⟩

theorem broad_sum (hl : 0 < l) (hb : 0 < b)
    (hr : ∀ i ∈ I, b^(-ρ_s) ≤ r i) (hs : ∀ i ∈ I, l*r i ≤ 1/100)
    (hK : ∀ i ∈ I, (K i).rOut ≤ 1) (hξ : ∀ i ∈ I, ‖ξ i‖ = 1)
    (ha : ∀ i ∈ I, |A i| * r i ≤ S i * √b)
    (hz : ∑ i ∈ I, S i ≤ Z) (X : κ → Torus) (x : Torus) :
    let u := ∑ i ∈ I, A i • profile l (r i) (K i) (ξ i) (X i)
    ‖u x‖ ≤ valueTailCost greenCost * Z * b^driftVelExp ∧
    ‖spatialGradient l⁻¹ u x‖ ≤ gradientTailCost greenCost * Z * b^driftGradExp := by
  have hu := smooth_wave_family (a := A) hl
    (fun i hi => (Real.rpow_pos_of_pos hb _).trans_le (hr i hi)) hs hK ξ X
  have h i hi := broad_wave hl hb (hr i hi) (hs i hi) (hK i hi) (hξ i hi) (ha i hi) (X i) x
  dsimp only
  rw [spatialGradient_finset hu]
  simp only [Finset.sum_apply]
  constructor
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi => (h i hi).1).trans ?_)
    rw [← Finset.mul_sum,← Finset.sum_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz value_cost_pos.le)
      (Real.rpow_pos_of_pos hb _).le
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi => (h i hi).2).trans ?_)
    rw [← Finset.mul_sum,← Finset.sum_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz gradient_cost_pos.le)
      (Real.rpow_pos_of_pos hb _).le

private theorem small_wave_mass {s a L : ℝ} {η : Vec} {k : Hill.Kernel}
    (hl : 0 < l) (hb : 0 < b) (hs : 0 < s) (hs' : l*s ≤ 1/100)
    (hk : k.rOut ≤ 1) (hη : ‖η‖ = 1) (hs₀ : s ≤ b^(-ρ_s))
    (ha : |a| * s ≤ Z * √b) (hL : 0 ≤ L) (hj : profileLog (l*s) ≤ L) (y : Torus) :
    let u := a • profile l s k η y
    (∫ x, ‖u x‖ ∂boxVolume l) ≤ 4*π * velocityCost * (Z * L) * b^(-smallMassDecay) ∧
    (∫ x, ‖spatialGradient l⁻¹ u x‖ ∂boxVolume l) ≤ profileSlopeCost * Z * b^smallSlopeExp := by
  have hu := velocityCost_pos
  have hg := profileSlopeCost_pos
  obtain ⟨h₃,h₂⟩ := prior_moments hb hs hs₀ ha
  rw [Real.sqrt_eq_rpow,← Real.rpow_add hb,
    show (1/2:ℝ) + -(2 * ρ_s) = -smallMassDecay by unfold smallMassDecay; ring] at h₃
  intro u
  constructor
  · refine (le_add_of_nonneg_right (integral_nonneg (μ := boxVolume l) (fun x =>
      mul_nonneg (div_nonneg (flatDist_nonneg x y) hl.le)
        (norm_nonneg (spatialGradient l⁻¹ u x))))).trans
      ((wave_mass_moment hl hs hs' hk hη y a).trans ?_)
    refine (mul_le_mul_of_nonneg_left hj (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃
      (by positivity : 0 ≤ 4*π*velocityCost)) hL).trans_eq ?_
    ring
  · refine (wave_gradient_mass hl hs hs' hk hη y a).trans ?_
    refine (mul_le_of_le_one_right (by positivity) ?_).trans ?_
    · exact pow_le_one₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr
        (by linarith [mul_pos hl hs]))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ hg.le

private theorem small_sum (hl : 0 < l) (hb : 0 < b)
    (hr : ∀ i ∈ I, 0 < r i) (hs : ∀ i ∈ I, l*r i ≤ 1/100)
    (hK : ∀ i ∈ I, (K i).rOut ≤ 1) (hξ : ∀ i ∈ I, ‖ξ i‖ = 1)
    (hs₀ : ∀ i ∈ I, r i ≤ b^(-ρ_s))
    (ha : ∀ i ∈ I, |A i| * r i ≤ S i * √b)
    (hj : ∀ i ∈ I, 0 ≤ J i ∧ profileLog (l*r i) ≤ J i)
    (X : κ → Torus) :
    let u := ∑ i ∈ I, A i • profile l (r i) (K i) (ξ i) (X i)
    (∫ x, ‖u x‖ ∂boxVolume l) ≤
      4*π * velocityCost * (∑ i ∈ I, S i * J i) * b^(-smallMassDecay) ∧
    (∫ x, ‖spatialGradient l⁻¹ u x‖ ∂boxVolume l) ≤
      profileSlopeCost * (∑ i ∈ I, S i) * b^smallSlopeExp := by
  have hu := smooth_wave_family (a := A) hl hr hs hK ξ X
  have h i hi := small_wave_mass hl hb (hr i hi) (hs i hi) (hK i hi) (hξ i hi)
    (hs₀ i hi) (ha i hi) (hj i hi).1 (hj i hi).2 (X i)
  dsimp only
  rw [spatialGradient_finset hu]
  simp only [Finset.sum_apply]
  constructor
  · refine (integral_norm_finset_le (fun i hi => (hu i hi).continuous) _).trans ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => (h i hi).1
  · refine (integral_norm_finset_le (fun i hi => continuous_spatialGradient l⁻¹ (hu i hi)) _).trans ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => (h i hi).2

theorem small_sum_uniform {L : ℝ} (hl : 0 < l) (hb : 0 < b)
    (hr : ∀ i ∈ I, 0 < r i) (hs : ∀ i ∈ I, l*r i ≤ 1/100)
    (hK : ∀ i ∈ I, (K i).rOut ≤ 1) (hξ : ∀ i ∈ I, ‖ξ i‖ = 1)
    (hs₀ : ∀ i ∈ I, r i ≤ b^(-ρ_s))
    (ha : ∀ i ∈ I, |A i| * r i ≤ S i * √b)
    (hz : ∑ i ∈ I, S i ≤ Z) (hL : 0 ≤ L) (hj : ∀ i ∈ I, profileLog (l*r i) ≤ L)
    (X : κ → Torus) :
    let u := ∑ i ∈ I, A i • profile l (r i) (K i) (ξ i) (X i)
    (∫ x, ‖u x‖ ∂boxVolume l) ≤ 4*π * velocityCost * (Z*L) * b^(-smallMassDecay) ∧
    (∫ x, ‖spatialGradient l⁻¹ u x‖ ∂boxVolume l) ≤ profileSlopeCost * Z * b^smallSlopeExp := by
  obtain ⟨hm,hg⟩ := small_sum (J := fun _ => L) hl hb hr hs hK hξ hs₀ ha
    (fun i hi => ⟨hL,hj i hi⟩) X
  have hv := velocityCost_pos
  rw [← Finset.sum_mul] at hm
  exact ⟨hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hz hL) (by positivity)) (Real.rpow_pos_of_pos hb _).le),
    hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz profileSlopeCost_pos.le)
      (Real.rpow_pos_of_pos hb _).le)⟩

end CriticalNS.Pulse

end Shard_PriorPulseSum
