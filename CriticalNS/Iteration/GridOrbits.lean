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
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pulse Modulations, Prior Pulse Sums, Active Grid Orbits, and Wave Energies

Monograph chapter `CriticalNS.Iteration.GridOrbits` consolidating 9 topological layer sections.
-/

public section
noncomputable section

open MeasureTheory CriticalNS.Fourier CriticalNS.Scheme Set Filter
open scoped Real FourierTransform Topology NNReal

namespace CriticalNS.Pulse

open Chart Hill Damped

/-!
## Pulse Mix

Mixed tensors from Section 4. Off-diagonal terms are summed over ordered pairs without choosing a total order on pulse indices.
Each self-interaction tensor includes the constant vector moving with its center, cancelling termwise against the subtracted broad drift.
-/

section

variable {ι : Type*} {I : Finset ι} {w : ι → Slice} {R : ι → TensorField}
  {u v z : Slice}

theorem smoothTensor_finset (hR : ∀ i ∈ I, SmoothTensor (R i)) :
    SmoothTensor (∑ i ∈ I, R i) := fun j k => by
  rw [show (∑ i ∈ I, R i) j k = fun x => ∑ i ∈ I, R i j k x by funext x; simp only [Finset.sum_apply]]
  exact ContDiff.sum fun i hi => hR i hi j k

theorem physicalDiv_finset (hR : ∀ i ∈ I, SmoothTensor (R i)) (D : ℝ) :
    physicalDiv D (∑ i ∈ I, R i) = ∑ i ∈ I, physicalDiv D (R i) := by
  ext x j
  rw [physicalDiv_apply]
  conv_rhs => rw [Finset.sum_apply]
  change _ = (EuclideanSpace.proj j : Vec →L[ℝ] ℝ) (∑ i ∈ I, physicalDiv D (R i) x)
  rw [map_sum]
  change _ = ∑ i ∈ I, physicalDiv D (R i) x j
  simp_rw [physicalDiv_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (∑ i ∈ I, R i) j k = fun x => ∑ i ∈ I, R i j k x by funext t; simp only [Finset.sum_apply],
    partialX_sum I (g := fun i => R i j k) fun i hi => hR i hi j k]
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

@[expose] def crossStress (I : Finset ι) (w : ι → Slice) :=
  outerTensor (∑ i ∈ I, w i) (∑ i ∈ I, w i) - ∑ i ∈ I, outerTensor (w i) (w i)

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
    (smoothTensor_finset fun i hi => smooth_outerTensor (hw i hi) (hw i hi))

theorem smooth_mixStress (hu : SmoothSlice u) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (p : ι → Torus) (hw : ∀ i ∈ I, SmoothSlice (w i)) :
    SmoothTensor (mixStress I u v z p w) :=
  smoothTensor_add (smoothTensor_finset fun i hi => smooth_backgroundStress hu hv hz (p i) (hw i hi))
    (smooth_crossStress hw)

private theorem mix_split (I : Finset ι) (u v z : Slice) (p : ι → Torus) (w : ι → Slice) :
    let W := ∑ i ∈ I, w i
    outerTensor (u+v+z+W) (u+v+z+W) =
      outerTensor (u+v) (u+v) + (advectiveStress (u+v) z + outerTensor z z) +
      mixStress I u v z p w + ∑ i ∈ I, pulseTransport (w i) (u (p i)) := by
  have hsq (a b : Slice) :
      outerTensor (a + b) (a + b) = outerTensor a a + (advectiveStress a b + outerTensor b b) := by
    ext i j x; simp only [outerTensor, advectiveStress, Pi.add_apply, PiLp.add_apply]; ring
  have hadv : advectiveStress (u + v + z) (∑ i ∈ I, w i) = ∑ i ∈ I, advectiveStress (u + v + z) (w i) := by
    simp only [advectiveStress, outer_sum_left, outer_sum_right, Finset.sum_add_distrib]
  have he : (∑ i ∈ I, (backgroundStress u v z (p i) (w i) + pulseTransport (w i) (u (p i)))) =
      ∑ i ∈ I, (advectiveStress (u + v + z) (w i) + outerTensor (w i) (w i)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [backgroundStress, pulseTransport, advectiveStress_add, advectiveStress_add,
        ← driftStress_split (p i) u (w i)]
      abel
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hadv] at he
  dsimp only
  rw [hsq (u + v + z), hsq (u + v), mixStress, crossStress,
    show (∑ i ∈ I, pulseTransport (w i) (u (p i))) =
      (advectiveStress (u + v + z) (∑ i ∈ I, w i) + ∑ i ∈ I, outerTensor (w i) (w i)) -
        ∑ i ∈ I, backgroundStress u v z (p i) (w i) from eq_sub_of_add_eq' he]
  abel

theorem boxPair_finset (D : ℝ) (φ : SpatialTest) (hw : ∀ i ∈ I, SmoothSlice (w i)) :
    boxPair D φ (∑ i ∈ I, w i) = ∑ i ∈ I, boxPair D φ (w i) :=
  energyPair_sum_right (test_smooth φ) hw D⁻¹

theorem smooth_rawMomentum {Z : Slice} (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hZ : SmoothSlice Z) (D ν : ℝ) : SmoothSlice (rawMomentum D ν v z Z) :=
  (hZ.sub ((smooth_physicalLaplace hz D).smul _)).add
    ((smoothTensor_add (smooth_advectiveStress hv hz) (smooth_outerTensor hz hz)).div.smul _)

end

/-!
## Pulse Assembly

Residual assembly at a fixed instant. The prior field and time correction enter solely through their respective equations against projected test fields.
The difference between ideal and realized-amplitude sources is kept separate, with low-pass filtering applied only to the former.
-/

section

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
  apply LinearMap.ext; intro φ
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, sliceResidual_apply, boxPair_finset D φ hS,
    lowResidual, LinearMap.comp_apply, hμ]
  rw [Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (I.sum_attach fun i => boxPair D φ (S i)).symm
    (I.sum_attach fun i => μ i (lowTest hℓ φ)).symm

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
  have hV := hu.add hv
  have hW := smoothSlice_sum I hw
  have hY (i : ι) (hi : i ∈ I) : SmoothSlice (leray (Y i)) :=
    smooth_leray (smooth_inputSlope hl (hr i hi) (hk i hi) (ξ i) (p i) (A i) (A' i) u)
  have hT₀ := smooth_outerTensor hV hV
  have hT₁ := smoothTensor_add (smooth_advectiveStress hV hz) (smooth_outerTensor hz hz)
  have hT₂ := smooth_mixStress hu hv hz p hw
  have hT₃ (i : ι) (hi : i ∈ I) := smooth_pulseTransport (hw i hi) (u (p i))
  have hmom : momentum l⁻¹ ν (u + v + z + ∑ i ∈ I, w i) (X + Z + ∑ i ∈ I, leray (Y i)) =
      momentum l⁻¹ ν (u + v) X + rawMomentum l⁻¹ ν (u + v) z Z +
        physicalDiv l⁻¹ (mixStress I u v z p w) +
        (∑ i ∈ I, (leray (Y i) + physicalDiv l⁻¹ (pulseTransport (w i) (u (p i))))) -
        ν • physicalLaplace l⁻¹ (∑ i ∈ I, w i) := by
    rw [momentum, momentum, rawMomentum, physicalLaplace_add (hV.add hz) hW,
      physicalLaplace_add hV hz, mix_split I u v z p w,
      physicalDiv_add (smoothTensor_add (smoothTensor_add hT₀ hT₁) hT₂) (smoothTensor_finset hT₃),
      physicalDiv_add (smoothTensor_add hT₀ hT₁) hT₂, physicalDiv_add hT₀ hT₁,
      physicalDiv_finset hT₃, Finset.sum_add_distrib, smul_add, smul_add]
    abel
  have h₀ := momentum_smooth hV hX l⁻¹ ν
  have h₁ := smooth_rawMomentum hV hz hZ l⁻¹ ν
  have h₂ : SmoothSlice (physicalDiv l⁻¹ (mixStress I u v z p w)) := hT₂.div.smul _
  have h₃ (i : ι) (hi : i ∈ I) : SmoothSlice (physicalDiv l⁻¹ (pulseTransport (w i) (u (p i)))) :=
    (hT₃ i hi).div.smul _
  have h₄ (i : ι) (hi : i ∈ I) := (hY i hi).add (h₃ i hi)
  have hpair : boxPair l⁻¹ φ (momentum l⁻¹ ν (u + v + z + ∑ i ∈ I, w i) (X + Z + ∑ i ∈ I, leray (Y i))) =
      boxPair l⁻¹ φ (momentum l⁻¹ ν (u + v) X) + boxPair l⁻¹ φ (rawMomentum l⁻¹ ν (u + v) z Z) +
        boxPair l⁻¹ φ (physicalDiv l⁻¹ (mixStress I u v z p w)) +
        (∑ i ∈ I, (boxPair l⁻¹ φ (leray (Y i)) + boxPair l⁻¹ φ (physicalDiv l⁻¹ (pulseTransport (w i) (u (p i)))))) -
        ν * boxPair l⁻¹ φ (physicalLaplace l⁻¹ (∑ i ∈ I, w i)) := by
    rw [hmom, boxPair_sub l⁻¹ φ (((h₀.add h₁).add h₂).add (smoothSlice_sum I h₄))
        ((smooth_physicalLaplace hW l⁻¹).smul ν),
      boxPair_smul, boxPair_add l⁻¹ φ ((h₀.add h₁).add h₂) (smoothSlice_sum I h₄),
      boxPair_add l⁻¹ φ (h₀.add h₁) h₂, boxPair_add l⁻¹ φ h₀ h₁, boxPair_finset l⁻¹ φ h₄]
    congr 2
    exact Finset.sum_congr rfl fun i hi => boxPair_add l⁻¹ φ (hY i hi) (h₃ i hi)
  have hD (i : ι) (hi : i ∈ I) : SmoothSlice (physicalDiv l⁻¹ (Q i)) := (hQ i hi).div.smul _
  have hsum : (∑ i ∈ I, (boxPair l⁻¹ φ (leray (Y i)) +
      boxPair l⁻¹ φ (physicalDiv l⁻¹ (pulseTransport (w i) (u (p i)))))) =
      (∑ i ∈ I, boxPair l⁻¹ φ (S i)) + boxPair l⁻¹ φ (physicalDiv l⁻¹ (∑ i ∈ I, Q i)) := by
    rw [Finset.sum_congr rfl fun i hi =>
        pulse_equation_pair hl (hr i hi) (hk i hi) (hξ i hi) (p i) (A i) (A' i) u φ,
      Finset.sum_add_distrib, physicalDiv_finset hQ, boxPair_finset l⁻¹ φ hD]
  rw [hpair, hsum, ← hF φ, hR φ]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    sliceResidual_apply, boxPair_finset l⁻¹ φ hS, ← boxPair_Div]
  abel

end

/-!
## Pulse Mix Cost

Two masses of the mixed tensor. Independent nonnegative weights may be assigned,
while cross terms use the same componentwise estimate without double-counting when both masses are computed together.
-/

section

open Scale

variable {ι : Type*} {I : Finset ι} {u v z : Slice} {w : ι → Slice} {p : ι → Torus}
    {l a c : ℝ} {F H : TensorField} {M : ι → TensorField}

@[expose] def stressWeight (l a c : ℝ) (F : TensorField) :=
  a * tensorMass (boxVolume l) F + c * physicalL1 l⁻¹ (physicalDiv l⁻¹ F)

private theorem stressWeight_add (hl : 0 < l) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hF : SmoothTensor F) (hH : SmoothTensor H) :
    stressWeight l a c (F+H) ≤ stressWeight l a c F + stressWeight l a c H := by
  simp only [stressWeight, physicalDiv_add hF hH, physicalL1_boxVolume (inv_pos.mpr hl), inv_inv]
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  gcongr
  · exact integral_norm_add_le (continuous_tensorValue hF) (continuous_tensorValue hH) _
  · exact integral_norm_add_le (hF.div.smul _).continuous (hH.div.smul _).continuous _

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
  simp only [stressWeight, physicalDiv_finset hM, physicalL1_boxVolume (inv_pos.mpr hl),
    inv_inv, tensorMass, tensorValue_sum, Finset.sum_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  gcongr
  · exact integral_norm_finset_le (fun i hi => continuous_tensorValue (hM i hi)) _
  · exact integral_norm_finset_le (fun i hi => ((hM i hi).div.smul _).continuous) _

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
  have hjoint (F : TensorField) :
      stressWeight l a c F ≤ tensorMass (boxVolume l) F + physicalL1 l⁻¹ (physicalDiv l⁻¹ F) := by
    have hnn : 0 ≤ physicalL1 l⁻¹ (physicalDiv l⁻¹ F) := by
      rw [physicalL1_boxVolume (inv_pos.mpr hl)]; exact integral_nonneg fun _ => norm_nonneg _
    exact add_le_add (mul_le_of_le_one_left (tensorMass_nonneg _ _) ha.2) (mul_le_of_le_one_left hnn hc.2)
  have hbg (i : ι) (hi : i ∈ I) := smooth_backgroundStress hu hv hz (p i) (hw i hi)
  have hcross_eq : crossStress I w = ∑ i ∈ I, ∑ j ∈ I.erase i, outerTensor (w i) (w j) := by
    rw [crossStress, outer_sum_left, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by
      rw [outer_sum_right, ← Finset.add_sum_erase I _ hi, add_sub_cancel_left]
  have hcross : stressWeight l a c (crossStress I w) ≤ ∑ i ∈ I, ∑ j ∈ I.erase i, 9 * P := by
    have h₁ (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I.erase i) :=
      smooth_outerTensor (hw i hi) (hw j (Finset.mem_of_mem_erase hj))
    rw [hcross_eq]
    refine (stressWeight_sum hl ha.1 hc.1 fun i hi => smoothTensor_finset (h₁ i hi)).trans
      (Finset.sum_le_sum fun i hi => (stressWeight_sum hl ha.1 hc.1 (h₁ i hi)).trans
        (Finset.sum_le_sum fun j hj => ?_))
    have hj' := Finset.mem_of_mem_erase hj
    exact (hjoint _).trans ((hp i hi j hj' (Finset.ne_of_mem_erase hj)).outer hl (hw i hi) (hw j hj'))
  have hsum : stressWeight l a c (mixStress I u v z p w) ≤
      ∑ i ∈ I, (a * T + c * U + 18 * V + 18 * W + ∑ j ∈ I.erase i, 9 * P) := by
    rw [Finset.sum_add_distrib]
    refine (stressWeight_add hl ha.1 hc.1 (smoothTensor_finset hbg) (smooth_crossStress hw)).trans
      (add_le_add ((stressWeight_sum hl ha.1 hc.1 hbg).trans (Finset.sum_le_sum fun i hi => ?_)) hcross)
    have h₀ := smooth_driftStress hu (hw i hi) (p i)
    have h₁ := smooth_advectiveStress hv (hw i hi)
    have h₂ := smooth_advectiveStress hz (hw i hi)
    calc stressWeight l a c (backgroundStress u v z (p i) (w i))
        ≤ stressWeight l a c (driftStress (p i) u (w i)) +
            stressWeight l a c (advectiveStress v (w i)) +
            stressWeight l a c (advectiveStress z (w i)) :=
          (stressWeight_add hl ha.1 hc.1 (smoothTensor_add h₀ h₁) h₂).trans
            (add_le_add (stressWeight_add hl ha.1 hc.1 h₀ h₁) le_rfl)
      _ ≤ (a * T + c * U) + 18 * V + 18 * W := by
          refine add_le_add (add_le_add ?_ ((hjoint _).trans ((hV i hi).advective hl hv (hw i hi))))
            ((hjoint _).trans ((hW i hi).advective hl hz (hw i hi)))
          have := hm i hi; have := hd i hi; have := ha.1; have := hc.1; unfold stressWeight; gcongr
      _ = a * T + c * U + 18 * V + 18 * W := by ring
  refine hsum.trans_eq ?_
  rw [mixCost, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi => by
    rw [Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul]

end

end CriticalNS.Pulse

namespace CriticalNS.Scheme

/-!
## Grid Energy

Compute nominal energies of both main and compensating pulses on the selected realized orbits, and locate a large compensating amplitude at each high-energy instant.
-/

open Chart Rotations Damped
open scoped ContDiff

open Pulse Scale Energy Directions ChoiceSpace
variable {ι : Type} {J : Finset ℤ} {T b a γ Q : ℝ} {E G : ℝ → ℝ} {d : ι → ℝ}

@[expose] def selectedKind (z : ↥J → OptionSpace ι) (j : ℤ) : Unit ⊕ ι :=
  if h : j ∈ J then kind (z ⟨j,h⟩).1 else Sum.inl ()

private theorem selectedKind_eq (z : ↥J → OptionSpace ι) (j : ↥J) :
    selectedKind z j = kind (z j).1 := by simp [selectedKind, j.property]

@[expose] def primaryNominal (Q : ℝ) (d : ι → ℝ) (b s : ℝ) (j : ℤ) (i : Unit ⊕ ι) :=
  let l := choiceLength Q d i
  nominal orbitCount CV (primaryRadius amplitudeFactor (τ b) l)
    (primaryAmp l (τ b) (primaryWindow (s-j)))

@[expose] def compensationNominal (Q : ℝ) (d : ι → ℝ) (b a γ : ℝ) (E G : ℝ → ℝ)
    (s : ℝ) (j : ℤ) (i : Unit ⊕ ι) :=
  nominal orbitCount CV b⁻¹
    (cellAmp Q d (τ b) (η b γ) (energyAt E b a) G j i (τ b * s))

private theorem cellAmp_global (hb : 0 < b) (z : ↥J → OptionSpace ι) {j : ℤ} (hj : j ∈ J)
    (Q : ℝ) (d : ι → ℝ) (γ : ℝ) (e G : ℝ → ℝ) (s : ℝ) :
    cellAmp Q d (τ b) (η b γ) e G j (selectedKind z j) (τ b * s) =
    compAmp orbitCount CV (τ b)
      (fillValue (η b γ) e G J (fun j => cellWeight Q d e j (selectedKind z j)) s)
      window s j := by
  have h := localAmp_eq_global hj (fun j => cellWeight Q d e j (selectedKind z j))
    orbitCount CV (τ b) (η b γ) e G (τ b * s)
  rwa [mul_div_cancel_left₀ _ (τ_pos hb).ne'] at h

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
  let J := timeCells (T / spacing b a)
  let e := energyAt E b a
  let w := fun j => cellWeight Q d e j (selectedKind z j)
  have hsum (f : ℤ → Unit ⊕ ι → ℝ) : (∑ j : ↥J, f j (kind (z j).1)) = ∑ j ∈ J, f j (selectedKind z j) := by
    rw [← J.sum_attach]; simp_rw [selectedKind_eq]; rfl
  have hprim : (∑ j : ↥J, primaryNominal Q d b s j (kind (z j).1)) = primary J w s := by
    rw [hsum]
    refine (primary_summed amplitudeFactor_pos (τ_pos hb) orbitCount CV J
      (fun j => choiceLength Q d (selectedKind z j)) (fun _ _ => (choiceLength_mem Q hd _).1) s).trans ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    dsimp only [w]
    rw [selectedKind_eq z ⟨j, hj⟩, supported_weight (hblank ⟨j, hj⟩) (hz ⟨j, hj⟩) Q d]
  have hcomp : (∑ j : ↥J, compensationNominal Q d b a γ E G s j (kind (z j).1)) =
      ∑ j ∈ J, nominal orbitCount CV b⁻¹ (compAmp orbitCount CV (τ b) (fillValue (η b γ) e G J w s) window s j) := by
    rw [hsum]
    exact Finset.sum_congr rfl fun j hj =>
      congrArg (nominal orbitCount CV b⁻¹) (cellAmp_global hb z hj Q d γ e G s)
  have h := cell_balance (w := w) hT hb ha orbitCount_pos CV_pos hs he hg hG
    (fun j _ => cellWeight_small Q hd _ _ _) (fun _ _ hw => cellWeight_active hw)
  dsimp only at h
  rw [(timeCells_eq _).symm] at h
  rw [Finset.sum_add_distrib, hprim, hcomp]
  exact h

end CriticalNS.Scheme

namespace CriticalNS.Pulse

open Chart Damped Scale Hill

/-!
## Pulse Modulation

Pair low-pass point forces directly with compactly supported realized inputs. The low-pass error is evaluated at the ideal center,
and the displacement cost uses only the Lipschitz constant of the original test function.
-/

section

open Rotations
open scoped RealInnerProductSpace ENNReal

variable {μ : Measure Torus} {u : Slice} {ξ : Vec} {l D r A h R : ℝ}
    {K : Hill.Kernel} {p y : Torus}

private theorem impulse_test_error (hh : 0 < h) (hu : Integrable u μ)
    (hm : (∫ x, u x ∂μ) = A • ξ) (φ : SpatialTest)
    (hr : ∀ᵐ x ∂μ, u x ≠ 0 → ‖φ.val x - (lowTest hh φ).val y‖ ≤ R) :
    |(forceAction μ u hu - lowResidual hh (projectForce (A • forceAt y ξ))) φ| ≤
      R * (∫ x, ‖u x‖ ∂μ) := by
  change |(∫ x, ⟪φ.val x, u x⟫ ∂μ) - A * ⟪ξ, (lowTest hh φ).val y⟫| ≤ _
  have hi : Integrable (fun x => ⟪(lowTest hh φ).val y, u x⟫) μ := (innerSL ℝ _).integrable_comp hu
  rw [real_inner_comm _ ξ, ← real_inner_smul_right, ← hm, ← integral_inner hu,
    ← integral_sub (integrable_inner_continuous (test_smooth φ).continuous hu) hi,
    ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hu.norm.const_mul R) ?_
  filter_upwards [hr] with x hx
  by_cases hz : u x = 0
  · simp [hz]
  rw [← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hx hz) (norm_nonneg _))

@[expose] def impulseMass (r A : ℝ) := 2*π*(|A| * r^3)

@[expose] def modulationRadius (l r : ℝ) (K : Hill.Kernel) (p y : Torus) :=
  r*(1+K.rOut) + l⁻¹ * flatDist y p

theorem modulationRadius_nonneg (hl : 0 < l) (hr : 0 < r) (K : Hill.Kernel) (p y : Torus) :
    0 ≤ modulationRadius l r K p y := by
  have := K.rOut_pos; have := flatDist_nonneg y p; unfold modulationRadius; positivity

theorem profile_modulation (hl : 0 < l) (hr : 0 < r) (hk : l*r*(1+K.rOut) < 1/2)
    (hξ : ‖ξ‖ = 1) (hh : 0 < h) (y : Torus)
    (hu : SmoothSlice (A • inputProfile l r K ξ p)) :
    let G := sliceResidual l⁻¹ hu -
      lowResidual hh (projectForce ((2*π*r^3*A) • forceAt y ξ))
    forceNorm G ≤ ENNReal.ofReal ((1+lowMass) * impulseMass r A) ∧
    stressNorm l⁻¹ G ≤ ENNReal.ofReal
      ((modulationRadius l r K p y + lowMoment*h*l⁻¹) * impulseMass r A) := by
  have hm : (∫ x, (A • inputProfile l r K ξ p) x ∂boxVolume (l⁻¹)⁻¹) = (2 * π * r ^ 3 * A) • ξ := by
    simp only [inv_inv, Pi.smul_apply, inputProfile]
    rw [integral_smul, boxVolume, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      integral_sub_right_eq_self, integral_periodInput (mul_pos hl hr)]
    simp only [smul_smul]; congr 1; field_simp
  have hv : (∫ x, ‖(A • inputProfile l r K ξ p) x‖ ∂boxVolume (l⁻¹)⁻¹) = impulseMass r A := by
    rw [inv_inv, inputProfile_mass hl hr hk hξ, impulseMass]
  have hint := smooth_integrable_finite (μ := boxVolume (l⁻¹)⁻¹) hu
  have hlow := lowMass_pos; have hmom := lowMoment_pos
  have hmod := modulationRadius_nonneg hl hr K p y
  have him : 0 ≤ impulseMass r A := by unfold impulseMass; positivity
  intro G
  rw [← hv]
  refine ⟨(forceNorm_le_iff (by positivity)).mpr fun φ hφ =>
      impulse_test_error hh hint hm φ (.of_forall fun x _ => ?_),
    (stressNorm_le_iff (by positivity)).mpr fun φ hφ =>
      impulse_test_error hh hint hm φ (.of_forall fun x hx => ?_)⟩
  · rw [lowTest_eq]
    have h₀ := (finite_lowSymbol hh).norm_vector_le (test_smooth φ).integrable (ae_of_all _ hφ) y
    rw [mul_one] at h₀
    exact (norm_sub_le _ _).trans (add_le_add (hφ x) (h₀.trans (integral_abs_low hh)))
  · have hlip := gradient_lipschitz (inv_pos.mpr hl) (test_smooth φ) hφ
    have hs : flatDist p x ≤ l * r * (1 + K.rOut) := by
      rw [flatDist_comm]
      exact le_of_not_ge fun h => hx (by rw [Pi.smul_apply, inputProfile_zero hl hr K ξ p x h, smul_zero])
    have hrad : l⁻¹ * flatDist y x ≤ modulationRadius l r K p y := by
      refine (mul_le_mul_of_nonneg_left ((flatDist_triangle y p x).trans (add_le_add le_rfl hs))
        (by positivity)).trans_eq ?_
      unfold modulationRadius; field_simp; ring
    have hp := hlip y x; rw [mul_one] at hp
    rw [lowTest_eq]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (φ.val y) _).trans (add_le_add (hp.trans hrad) ?_)
    rw [norm_sub_rev]
    exact (norm_low_sub_le hh (test_smooth φ).integrable (by positivity) hlip y).trans_eq
      (by unfold lowMoment; ring)

end

/-!
## Pulse Mix Scale

Physical costs of the realized mixing terms, allowing new and prior pulses to have distinct kernels, radii, and logarithmic bounds.
Interactions among broad drift, prior small pulses, corrections, and new pulses are retained termwise.
-/

section

variable {ι κ : Type*} {I : Finset ι} {J : Finset κ}
  {u v z : Slice} {K : ι → Hill.Kernel} {ξ : ι → Vec} {X : ι → Torus} {r A : ι → ℝ}
  {K' : κ → Hill.Kernel} {η : κ → Vec} {Y : κ → Torus} {s B S L' : κ → ℝ}
  {b l P Q L F G O : ℝ}

theorem smooth_wave_family {a : ι → ℝ} (hl : 0 < l)
    (hr : ∀ i ∈ I, 0 < r i) (hs : ∀ i ∈ I, l*r i ≤ 1/100)
    (hK : ∀ i ∈ I, (K i).rOut ≤ 1) (ξ : ι → Vec) (X : ι → Torus) :
    ∀ i ∈ I, SmoothSlice (a i • profile l (r i) (K i) (ξ i) (X i)) := fun i hi =>
  (smooth_profile hl (hr i hi)
    (by nlinarith [mul_pos hl (hr i hi), hs i hi, hK i hi] : l * r i * (K i).rOut < 1 / 2)
    (ξ i) (X i)).smul _

variable [CriticalNS.Scale.Exponents]

@[expose] def mixPulsePrice (n : ℕ) (b P Q L F G O a c : ℝ) :=
  mixCost n a c (3*F * waveMassCost P L * b^(-driftEnergyDecay))
    (G * waveMassCost P L * b^(-driftForceDecay)) O
    ((2 * (entryMassCost*L*P) + entrySlopeCost*Q) * b^(-(1/2:ℝ)))
    (newPairScale b (separation b) P Q L)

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

theorem mixPulsePrice_bounds {T : ℝ} (n : ℕ) (hb : 1 ≤ b)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hO : O ≤ T * b^(-smallPriorDecay)) (hF : 0 ≤ F) (hG : 0 ≤ G) :
    mixPulsePrice n b P Q L F G O 1 0 ≤ mixCoefficient n P Q L T (3*F) * b^(-mixStressDecay) ∧
    mixPulsePrice n b P Q L F G O 0 1 ≤ mixCoefficient n P Q L T G * b^(-mixForceDecay) := by
  have := velocityCost_pos; have := entryMassCost_pos; have := entrySlopeCost_pos
  have := farValueCost_pos; have := farFirstCost_pos
  have hm : 0 ≤ waveMassCost P L := by unfold waveMassCost; positivity
  have hp : 0 ≤ newPairCoefficient P Q L := by unfold newPairCoefficient; positivity
  have hstep {a c σ₀ : ℝ} (hσ : σ₀ ≤ 1 / 2) (hσp : σ₀ ≤ smallPriorDecay) (hσq : σ₀ ≤ pairDecay)
      (hd : a * (3 * F * waveMassCost P L * b ^ (-driftEnergyDecay)) +
        c * (G * waveMassCost P L * b ^ (-driftForceDecay)) ≤
        (a * (3 * F) + c * G) * waveMassCost P L * b ^ (-σ₀)) :
      mixPulsePrice n b P Q L F G O a c ≤ mixCoefficient n P Q L T (a * (3 * F) + c * G) * b ^ (-σ₀) := by
    have hp₀ : newPairScale b (separation b) P Q L ≤ newPairCoefficient P Q L * b ^ (-σ₀) :=
      (newPairScale_le hb hP hL Q).trans (by change newPairCoefficient P Q L * _ ≤ _; gcongr)
    have ho : O ≤ T * b ^ (-σ₀) := hO.trans (by gcongr)
    rw [mixPulsePrice, mixCost, mixCoefficient]
    calc (n : ℝ) * (a * (3 * F * waveMassCost P L * b ^ (-driftEnergyDecay)) +
            c * (G * waveMassCost P L * b ^ (-driftForceDecay)) + 18 * O +
            18 * ((2 * (entryMassCost * L * P) + entrySlopeCost * Q) * b ^ (-(1 / 2 : ℝ))) +
            ((n - 1 : ℕ) : ℝ) * (9 * newPairScale b (separation b) P Q L))
        ≤ (n : ℝ) * ((a * (3 * F) + c * G) * waveMassCost P L * b ^ (-σ₀) + 18 * (T * b ^ (-σ₀)) +
            18 * ((2 * (entryMassCost * L * P) + entrySlopeCost * Q) * b ^ (-σ₀)) +
            ((n - 1 : ℕ) : ℝ) * (9 * (newPairCoefficient P Q L * b ^ (-σ₀)))) := by gcongr
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have h := hstep (a := 1) (c := 0) mixStressDecay_le_half mixStressDecay_le_smallPriorDecay
      mixStressDecay_le_pairDecay (by
        simp only [one_mul, zero_mul, add_zero]
        have := mixStressDecay_le_driftEnergyDecay; gcongr)
    simpa only [one_mul, zero_mul, add_zero] using h
  · have h := hstep (a := 0) (c := 1) mixForceDecay_le_half mixForceDecay_le_smallPriorDecay
      mixForceDecay_le_pairDecay (by
        simp only [one_mul, zero_mul, zero_add]
        have := mixForceDecay_le_driftForceDecay; gcongr)
    simpa only [one_mul, zero_mul, zero_add] using h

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
  intro w v O a ha c hc
  have hb' : 0 < b := by linarith
  have hw := smooth_wave_family (a := A) hl hr hs hK ξ X
  have hv_fam := smooth_wave_family (a := B) hl (fun j hj => (ht j hj).1) (fun j hj => (ht j hj).2.1) hK' η Y
  have hd (i : ι) (hi : i ∈ I) := wave_drift hl (hr i hi) (hs i hi) (hK i hi)
    (hξ i hi) hb' (h₃ i hi) hL (hlog i hi) hu hu₀ hF hG (X i)
  refine mix_cost_uniform hl ha hc hu (smoothSlice_sum J hv_fam) hz hw
    (fun i hi => (hd i hi).1) (fun i hi => (hd i hi).2.1) ?_ ?_ ?_
  · exact fun i hi => EntryProducts.sum_left hv_fam (hw i hi) fun j hj =>
      prior_products hl hb' (hxy i hi j hj) (hr i hi) (hs i hi) (hK i hi) (hξ i hi)
        (ht j hj).1 (ht j hj).2.1 (hK' j hj) (hη j hj) (h₃ i hi) (h₂ i hi)
        (ht j hj).2.2 (hB j hj) hL (hlog i hi) (hL' j hj).1 (hL' j hj).2
  · exact fun i hi => (correction_products hl hb (hr i hi) (hs i hi) (hK i hi) (hξ i hi)
      (h₃ i hi) (h₂ i hi) hL (hlog i hi) (X i) hz hz₀ hz₁).symm
  · exact fun i hi j hj hji => new_products hl hb' (separation_pos hb') (hsep i hi j hj hji)
      (hr i hi) (hs i hi) (hK i hi) (hξ i hi) (hr j hj) (hs j hj) (hK j hj) (hξ j hj)
      (h₃ i hi) (h₂ i hi) (h₃ j hj) (h₂ j hj) hL (hlog i hi) (hlog j hj)

end

end CriticalNS.Pulse

namespace CriticalNS.Scheme

open Chart Rotations Damped Pulse Scale

/-!
## Grid Orbits

Two realized pulses of an option. The cell time is s and current unit time is t = τ b * s;
all paths and amplitudes are differentiated with respect to t. Cells with an empty main option retain only the compensating orbit.
-/

section

open Directions ChoiceSpace
open scoped ContDiff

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

theorem mem_openOrbits : i ∈ openOrbits b z t ↔ i ∈ selectedOrbits z ∧ t ∈ gridWindow b i := by
  simp only [openOrbits, Finset.mem_filter]

theorem gridEdge_order (hb : 0 < b) (i : GridIndex J) : gridStart b i ≤ gridStop b i :=
  edge_order hb _

theorem gridDir_norm (z : ↥J → OptionSpace ι) (i : GridIndex J) : ‖gridDir z i‖ = 1 := by
  unfold gridDir; split
  · exact vector_norm _
  · exact direction_norm _

theorem gridCenter_wrapped (hD : 0 < D) :
    scaledWrap D⁻¹ (gridCenter D Q d b m e G z i t) =
      gridBase z i + scaledWrap D⁻¹ (gridPath Q d b m e G z i t) := by
  rw [gridCenter, scaledWrap_add, scaledWrap, inv_smul_smul₀ hD.ne', wrap_rep]

theorem gridCenter_motion (hA : ContinuousOn (gridAmplitude Q d b m e G z i) (gridWindow b i))
    (D : ℝ) : IdealMotion (gridWindow b i) (gridAmplitude Q d b m e G z i) (gridDir z i)
      (gridCenter D Q d b m e G z i) := by
  have h : IdealMotion (gridWindow b i) (gridAmplitude Q d b m e G z i) (gridDir z i)
      (gridPath Q d b m e G z i) := by
    rcases i with ⟨j, _ | _⟩
    · exact wave_motion _ _ _ _ _ _
    · exact idealPath_motion hA 0 _
  exact fun s hs => (h s hs).const_add _

theorem gridPath_initial (hb : 0 < b) (Q : ℝ) (d : ι → ℝ) (m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (i : GridIndex J) :
    gridPath Q d b m e G z i (gridStart b i) = 0 := by
  rcases i with ⟨j, _ | _⟩
  · exact wave_initial (τ_pos hb) (gridLength Q d z j) (midpoint b j) _ 0
      (by unfold gridStart lowerEdge; dsimp; linarith [τ_pos hb])
  · exact idealPath_initial _ _ _ _

theorem gridLength_pos (hd : ∀ k, 0 < d k) (Q : ℝ) {j : ↥J}
    (hi : (j,false) ∈ selectedOrbits z) : 0 < gridLength Q d z j := by
  have hn : kind (z j).1 ≠ Sum.inl () := (mem_selectedOrbits.mp hi).resolve_left (by simp)
  unfold gridLength
  cases h : kind (z j).1 with
  | inl _ => exact (hn h).elim
  | inr k => exact travelLength_pos Q (hd k)

theorem gridRadius_pos (hb : 0 < b) (hd : ∀ k, 0 < d k) (Q : ℝ) (hi : i ∈ selectedOrbits z) :
    0 < gridRadius Q d b z i := by
  rcases i with ⟨j, _ | _⟩
  · exact primaryRadius_pos amplitudeFactor_pos (gridLength_pos hd Q hi) (τ_pos hb)
  · exact inv_pos.mpr hb

theorem gridAmplitude_primary (hb : 0 < b) (j : ↥J) :
    gridAmplitude Q d b m e G z (j,false) (τ b * s) =
      primaryAmp (gridLength Q d z j) (τ b) (primaryWindow (s-j.val)) := by
  simp only [gridAmplitude, Bool.false_eq_true, ite_false, waveAmplitude, midpoint, ← mul_sub,
    mul_div_cancel_left₀ _ (τ_pos hb).ne']

theorem gridAmplitude_compensation (hb : 0 < b) {γ : ℝ} (j : ↥J) :
    gridAmplitude Q d b (η b γ) e G z (j,true) (τ b * s) =
    compAmp orbitCount CV (τ b)
      (fillValue (η b γ) e G J (fun k => cellWeight Q d e k (selectedKind z k)) s)
      window s j := by
  have h := cellAmp_global hb z j.property Q d γ e G s
  rwa [selectedKind_eq] at h

theorem gridAmplitude_not_selected (hi : i ∉ selectedOrbits z) :
    gridAmplitude Q d b m e G z i = 0 := by
  have hn := mt mem_selectedOrbits.mpr hi; push Not at hn
  funext t; simp [gridAmplitude, hn.1, gridLength, hn.2, choiceLength, waveAmplitude, primaryAmp]

theorem gridWindow_iff (hb : 0 < b) :
    τ b * s ∈ gridWindow b i ↔ |s-i.1.val| ≤ 2/3 := by
  have ht := τ_pos hb
  rw [gridWindow, mem_Icc, gridStart, gridStop, lowerEdge, upperEdge, midpoint, abs_le]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨(mul_le_mul_iff_right₀ ht).mp (by linarith),
      (mul_le_mul_iff_right₀ ht).mp (by linarith)⟩,
    fun ⟨h₁, h₂⟩ => ⟨by nlinarith, by nlinarith⟩⟩

theorem gridAmplitude_outside (hb : 0 < b) (ht : t ≤ gridStart b i ∨ gridStop b i ≤ t) :
    gridAmplitude Q d b m e G z i t = 0 := by
  have ht' : 2 * τ b / 3 ≤ |t - midpoint b i.1| := by
    rw [le_abs]; unfold gridStart gridStop lowerEdge upperEdge at ht
    rcases ht with h | h <;> [right; left] <;> linarith
  unfold gridAmplitude; split
  · have ho : 2 / 3 ≤ |t / τ b - i.1.val| := by
      rw [show t / τ b - i.1.val = (t - τ b * i.1.val) / τ b by
        rw [sub_div, mul_div_cancel_left₀ _ (τ_pos hb).ne'], abs_div, abs_of_pos (τ_pos hb),
        le_div_iff₀ (τ_pos hb)]
      unfold midpoint at ht'; linarith
    simp [cellAmp, localAmp, compAmp, window_off ho]
  · exact wave_zero (τ_pos hb) _ (by linarith [τ_pos hb])

theorem gridAmplitude_off (hb : 0 < b) (hi : i ∉ openOrbits b z t) :
    gridAmplitude Q d b m e G z i t = 0 := by
  by_cases hs : i ∈ selectedOrbits z
  · have h : t ∉ gridWindow b i := fun h => hi (mem_openOrbits.mpr ⟨hs, h⟩)
    simp only [gridWindow, mem_Icc, not_and_or, not_le] at h
    exact gridAmplitude_outside hb (h.imp le_of_lt le_of_lt)
  · rw [gridAmplitude_not_selected hs, Pi.zero_apply]

theorem gridAmplitude_lip (hb : 0 < b) (hd : ∀ k, 0 < d k) {C : ℝ}
    (hC : primaryPeak ≤ C)
    (hL : ∀ j : ↥J, LipschitzWith (C / τ b ^ 2).toNNReal
      (cellAmp Q d (τ b) m e G j (kind (z j).1))) (i : GridIndex J) :
    LipschitzWith (C / τ b ^ 2).toNNReal (gridAmplitude Q d b m e G z i) := by
  unfold gridAmplitude; split
  · exact hL _
  refine lipschitzWith_of_nnNorm_deriv_le ((wave_smooth _ _ _).differentiable (by simp)) fun u => ?_
  have hl : gridLength Q d z i.1 ∈ Icc (0 : ℝ) 1 := choiceLength_mem _ hd _
  have ht := τ_pos hb
  have hC' := primaryPeak_nonneg.trans hC
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity),
    wave_deriv, abs_mul, abs_of_nonneg (div_nonneg hl.1 (sq_nonneg _)), div_mul_eq_mul_div]
  gcongr
  exact (mul_le_of_le_one_left (abs_nonneg _) hl.2).trans ((primaryPeak_bound _).trans hC)

theorem openOrbits_card (hb : 0 < b) (z : ↥J → OptionSpace ι) (t : ℝ) :
    (openOrbits b z t).card ≤ 4 := by
  refine (Finset.card_le_card_of_injOn (t := adjacent (t / τ b) ×ˢ (Finset.univ : Finset Bool))
    (fun i : GridIndex J => (i.1.val, i.2)) ?_ ?_).trans (by simp [Finset.card_product, adjacent_card])
  · intro i hi
    have hw := (mem_openOrbits.mp hi).2
    rw [← mul_div_cancel₀ t (τ_pos hb).ne', gridWindow_iff hb] at hw
    exact Finset.mem_product.mpr ⟨mem_adjacent (by dsimp; linarith), Finset.mem_univ _⟩
  · exact fun _ _ _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (@Prod.snd ℤ Bool) h)

theorem gridAmplitude_nonneg (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (Q m : ℝ) (e G : ℝ → ℝ) (z : ↥J → OptionSpace ι) (i : GridIndex J) (t : ℝ) :
    0 ≤ gridAmplitude Q d b m e G z i t := by
  rcases i with ⟨j, _ | _⟩
  · exact mul_nonneg (div_nonneg (choiceLength_mem Q hd _).1 (τ_pos hb).le) (window_nonneg _)
  · exact compAmp_nonneg orbitCount_pos CV_pos (τ_pos hb) (Real.sqrt_nonneg _) window_nonneg _ _

end

/-!
## Grid Rate

Compute the realized energy difference quotient in the time variable of unit grid spacing. Cancel the square-root loss in the low-energy regime against the slow variation of energy, then choose an amplitude constant independent of the iteration step.
-/

section

open scoped ContDiff

variable {D b a l γ C r : ℝ} {E : ℝ → ℝ} {v u : Velocity}

@[expose] def gapAt (E : ℝ → ℝ) (u : Velocity) (b a s : ℝ) :=
  (E (spacing b a * s) - energy u (spacing b a * s)) / a

theorem gapAt_mem (ha : 0 < a) (hg : ∀ t, gap (E t) a (energy u t)) (s : ℝ) :
    min (energyAt E b a s) 1 ≤ gapAt E u b a s ∧ gapAt E u b a s ≤ 10 ∧
      (energyAt E b a s ≤ 1 → gapAt E u b a s = energyAt E b a s) := by
  have h := gap_scaled ha (hg (spacing b a * s))
  exact ⟨h.1, h.2.1, fun h' => h.2.2 (h'.trans one_le_two)⟩

theorem small_sqrt {q : ℝ} (hs : q ≤ 1/16) : √q ≤ 1/4 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩

theorem gapAt_uniform (hb : 0 < b) (hl : 0 < l) (hC : 0 ≤ C)
    (hs : η b γ ≤ 1/16) (hr : r ≤ 1)
    (he : ∀ s t, |energyAt E b (b*l) s - energyAt E b (b*l) t| ≤ √(η b γ) * |s-t|)
    (hv : ∀ s t, |physicalEnergy (1/l) (rescaledVelocity b l u s) -
      physicalEnergy (1/l) (rescaledVelocity b l u t)| ≤ 2*(r+1)*(C/τ b) * |s-t|) (s t : ℝ) :
    |gapAt E u b (b*l) s - gapAt E u b (b*l) t| ≤ (1/4 + 4*C) * |s-t| := by
  have hgap (x : ℝ) : gapAt E u b (b * l) x =
      energyAt E b (b * l) x - physicalEnergy (1 / l) (rescaledVelocity b l u (τ b * x)) := by
    rw [gapAt, energyAt, sub_div, rescaledVelocity_energy hb hl, ← time_spacing hb hl,
      ← mul_assoc, mul_comm (timeUnit b l) (τ b)]; rfl
  have hτ := τ_pos hb
  calc |gapAt E u b (b * l) s - gapAt E u b (b * l) t|
      = |(energyAt E b (b * l) s - energyAt E b (b * l) t) -
          (physicalEnergy (1 / l) (rescaledVelocity b l u (τ b * s)) -
            physicalEnergy (1 / l) (rescaledVelocity b l u (τ b * t)))| := by
        rw [hgap s, hgap t, sub_sub_sub_comm]
    _ ≤ √(η b γ) * |s - t| + 2 * (r + 1) * (C / τ b) * |τ b * s - τ b * t| :=
        (abs_sub _ _).trans (add_le_add (he s t) (hv (τ b * s) (τ b * t)))
    _ = (√(η b γ) + 2 * (r + 1) * C) * |s - t| := by
        rw [← mul_sub, abs_mul, abs_of_pos hτ]; field_simp
    _ ≤ (1 / 4 + 4 * C) * |s - t| := by
        have := small_sqrt hs; gcongr; linarith

@[expose] def amplitudePrice (C : ℝ) :=
  orbitLip window_lipschitz.choose Energy.transition_lip.choose 1 (1/4 + 4*C) 1
    primaryWindow_sq_lipschitz.choose

theorem amplitudePrice_nonneg (hC : 0 ≤ C) : 0 ≤ amplitudePrice C := by
  have := Pulse.coefficient_pos orbitCount_pos CV_pos
  have := Energy.transition_lip.choose_spec.1
  unfold amplitudePrice orbitLip ampCost fillCost; positivity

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
  have hcancel : orbitLip window_lipschitz.choose Energy.transition_lip.choose (√(η b γ)) (1 / 4 + 4 * C)
      (η b γ) primaryWindow_sq_lipschitz.choose = amplitudePrice C := by
    have := Real.sqrt_pos.mpr (η_pos hb γ)
    unfold amplitudePrice orbitLip ampCost fillCost
    rw [Real.sqrt_one, mul_one, mul_one]; field_simp
  rwa [hcancel] at h

end

end CriticalNS.Scheme

namespace CriticalNS.Pulse

/-!
## Prior Pulse Sum

Classify prior pulses by the radius over the entire orbit: large kernels control drift and its derivatives, while small kernels control physical masses via their individual logarithms.
-/

open Chart Hill Scale Damped

variable {κ : Type} {I : Finset κ} {v : κ → Slice}
  {K : κ → Hill.Kernel} {ξ : κ → Vec} {X : κ → Torus} {r A S J : κ → ℝ}
  {b l Z D : ℝ}

theorem spatialGradient_finset (hv : ∀ i ∈ I, SmoothSlice (v i)) (D : ℝ) :
    spatialGradient D (∑ i ∈ I, v i) = ∑ i ∈ I, spatialGradient D (v i) := by
  rw [← I.sum_attach v, ← I.sum_attach fun i => spatialGradient D (v i)]
  exact spatialGradient_sum (U := fun i : ↥I => v i) (fun i => hv i i.2) D

theorem divergenceX_finset (hv : ∀ i ∈ I, SmoothSlice (v i)) :
    divergenceX (∑ i ∈ I, v i) = ∑ i ∈ I, divergenceX (v i) := by
  rw [← I.sum_attach v, ← I.sum_attach fun i => divergenceX (v i)]
  exact divergenceX_sum (V := fun i : ↥I => v i) fun i => hv i i.2

theorem waves_solenoidal (hl : 0 < l) (hr : ∀ i ∈ I, 0 < r i)
    (hs : ∀ i ∈ I, l*r i ≤ 1/100) (hK : ∀ i ∈ I, (K i).rOut ≤ 1)
    (ξ : κ → Vec) (X : κ → Torus) (A : κ → ℝ) :
    divergenceX (∑ i ∈ I, A i • profile l (r i) (K i) (ξ i) (X i)) = 0 := by
  rw [divergenceX_finset (smooth_wave_family (a := A) hl hr hs hK ξ X)]
  exact Finset.sum_eq_zero fun i hi => wave_solenoidal hl (hr i hi)
    (by nlinarith [mul_pos hl (hr i hi), hs i hi, hK i hi] : l * r i * (K i).rOut < 1 / 2) _ _ _

variable [CriticalNS.Scale.Exponents]

theorem broad_sum (hl : 0 < l) (hb : 0 < b)
    (hr : ∀ i ∈ I, b^(-ρ_s) ≤ r i) (hs : ∀ i ∈ I, l*r i ≤ 1/100)
    (hK : ∀ i ∈ I, (K i).rOut ≤ 1) (hξ : ∀ i ∈ I, ‖ξ i‖ = 1)
    (ha : ∀ i ∈ I, |A i| * r i ≤ S i * √b)
    (hz : ∑ i ∈ I, S i ≤ Z) (X : κ → Torus) (x : Torus) :
    let u := ∑ i ∈ I, A i • profile l (r i) (K i) (ξ i) (X i)
    ‖u x‖ ≤ valueTailCost greenCost * Z * b^driftVelExp ∧
    ‖spatialGradient l⁻¹ u x‖ ≤ gradientTailCost greenCost * Z * b^driftGradExp := by
  have hu := smooth_wave_family (a := A) hl (fun i hi => (by positivity : 0 < b ^ (-ρ_s)).trans_le (hr i hi))
    hs hK ξ X
  have hterm (i : κ) (hi : i ∈ I) :
      ‖(A i • profile l (r i) (K i) (ξ i) (X i)) x‖ ≤ valueTailCost greenCost * (S i * b ^ driftVelExp) ∧
      ‖spatialGradient l⁻¹ (A i • profile l (r i) (K i) (ξ i) (X i)) x‖ ≤
        gradientTailCost greenCost * (S i * b ^ driftGradExp) := by
    have hri : 0 < r i := (by positivity : 0 < b ^ (-ρ_s)).trans_le (hr i hi)
    have hSi : 0 ≤ S i := nonneg_of_mul_nonneg_left ((mul_nonneg (abs_nonneg _) hri.le).trans (ha i hi))
      (Real.sqrt_pos.mpr hb)
    have ha₁ : |A i| ≤ S i * b ^ driftVelExp := by
      have hmul : b ^ driftVelExp * b ^ (-ρ_s) = √b := by
        rw [← Real.rpow_add hb, Real.sqrt_eq_rpow]; congr 1; unfold driftVelExp; ring
      refine (mul_le_mul_iff_left₀ hri).mp ?_
      calc |A i| * r i ≤ S i * √b := ha i hi
        _ = S i * (b ^ driftVelExp * b ^ (-ρ_s)) := by rw [hmul]
        _ ≤ S i * (b ^ driftVelExp * r i) := by gcongr; exact hr i hi
        _ = S i * b ^ driftVelExp * r i := by ring
    have ha₂ : |A i| / r i ≤ S i * b ^ driftGradExp := by
      have hmul : b ^ driftGradExp * b ^ (-ρ_s) = b ^ driftVelExp := by
        rw [← Real.rpow_add hb]; congr 1; unfold driftVelExp driftGradExp; ring
      refine (div_le_iff₀ hri).mpr ?_
      calc |A i| ≤ S i * b ^ driftVelExp := ha₁
        _ = S i * (b ^ driftGradExp * b ^ (-ρ_s)) := by rw [hmul]
        _ ≤ S i * (b ^ driftGradExp * r i) := by gcongr; exact hr i hi
        _ = S i * b ^ driftGradExp * r i := by ring
    obtain ⟨h₁, h₂⟩ := wave_top hl hri (hs i hi) (hK i hi) (hξ i hi) (X i) (A i) x
    have := value_cost_pos; have := gradient_cost_pos
    exact ⟨h₁.trans (by gcongr), h₂.trans (by gcongr)⟩
  have := value_cost_pos; have := gradient_cost_pos
  dsimp only
  rw [spatialGradient_finset hu]
  simp only [Finset.sum_apply]
  refine ⟨?_, ?_⟩
  · calc ‖∑ i ∈ I, (A i • profile l (r i) (K i) (ξ i) (X i)) x‖
        ≤ ∑ i ∈ I, (valueTailCost greenCost * (S i * b ^ driftVelExp)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (hterm i hi).1)
      _ = valueTailCost greenCost * (∑ i ∈ I, S i) * b ^ driftVelExp := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
      _ ≤ valueTailCost greenCost * Z * b ^ driftVelExp := by gcongr
  · calc ‖∑ i ∈ I, spatialGradient l⁻¹ (A i • profile l (r i) (K i) (ξ i) (X i)) x‖
        ≤ ∑ i ∈ I, (gradientTailCost greenCost * (S i * b ^ driftGradExp)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (hterm i hi).2)
      _ = gradientTailCost greenCost * (∑ i ∈ I, S i) * b ^ driftGradExp := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
      _ ≤ gradientTailCost greenCost * Z * b ^ driftGradExp := by gcongr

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
  have hu := smooth_wave_family (a := A) hl hr hs hK ξ X
  have hv := velocityCost_pos; have hg := profileSlopeCost_pos
  have hterm (i : κ) (hi : i ∈ I) :
      let f := A i • profile l (r i) (K i) (ξ i) (X i)
      (∫ x, ‖f x‖ ∂boxVolume l) ≤ 4 * π * velocityCost * (S i * L) * b ^ (-smallMassDecay) ∧
      (∫ x, ‖spatialGradient l⁻¹ f x‖ ∂boxVolume l) ≤ profileSlopeCost * S i * b ^ smallSlopeExp := by
    have hri := hr i hi
    obtain ⟨h₃, h₂⟩ := prior_moments hb hri (hs₀ i hi) (ha i hi)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb,
      show (1 / 2 : ℝ) + -(2 * ρ_s) = -smallMassDecay by unfold smallMassDecay; ring] at h₃
    intro f
    refine ⟨?_, ?_⟩
    · calc (∫ x, ‖f x‖ ∂boxVolume l)
          ≤ (∫ x, ‖f x‖ ∂boxVolume l) + ∫ x, flatDist x (X i) / l * ‖spatialGradient l⁻¹ f x‖ ∂boxVolume l :=
            le_add_of_nonneg_right (integral_nonneg fun x =>
              mul_nonneg (div_nonneg (flatDist_nonneg x (X i)) hl.le) (norm_nonneg _))
        _ ≤ 4 * π * velocityCost * (|A i| * r i ^ 3) * profileLog (l * r i) :=
            wave_mass_moment hl hri (hs i hi) (hK i hi) (hξ i hi) (X i) (A i)
        _ ≤ 4 * π * velocityCost * (|A i| * r i ^ 3) * L := by
            have := hj i hi; gcongr
        _ ≤ 4 * π * velocityCost * (S i * b ^ (-smallMassDecay)) * L := by gcongr
        _ = 4 * π * velocityCost * (S i * L) * b ^ (-smallMassDecay) := by ring
    · have hfrac : (1 / (l * r i + 1)) ^ 3 ≤ 1 :=
        pow_le_one₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith [mul_pos hl hri]))
      calc (∫ x, ‖spatialGradient l⁻¹ f x‖ ∂boxVolume l)
          ≤ profileSlopeCost * (|A i| * r i ^ 2) * (1 / (l * r i + 1)) ^ 3 :=
            wave_gradient_mass hl hri (hs i hi) (hK i hi) (hξ i hi) (X i) (A i)
        _ ≤ profileSlopeCost * (|A i| * r i ^ 2) := mul_le_of_le_one_right (by positivity) hfrac
        _ ≤ profileSlopeCost * (S i * b ^ smallSlopeExp) := by gcongr
        _ = profileSlopeCost * S i * b ^ smallSlopeExp := by ring
  dsimp only
  rw [spatialGradient_finset hu]
  simp only [Finset.sum_apply]
  refine ⟨?_, ?_⟩
  · calc (∫ x, ‖∑ i ∈ I, (A i • profile l (r i) (K i) (ξ i) (X i)) x‖ ∂boxVolume l)
        ≤ ∑ i ∈ I, (4 * π * velocityCost * (S i * L) * b ^ (-smallMassDecay)) :=
          (integral_norm_finset_le (fun i hi => (hu i hi).continuous) _).trans
            (Finset.sum_le_sum fun i hi => (hterm i hi).1)
      _ = 4 * π * velocityCost * ((∑ i ∈ I, S i) * L) * b ^ (-smallMassDecay) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ 4 * π * velocityCost * (Z * L) * b ^ (-smallMassDecay) := by gcongr
  · calc (∫ x, ‖∑ i ∈ I, spatialGradient l⁻¹ (A i • profile l (r i) (K i) (ξ i) (X i)) x‖ ∂boxVolume l)
        ≤ ∑ i ∈ I, (profileSlopeCost * S i * b ^ smallSlopeExp) :=
          (integral_norm_finset_le (fun i hi => continuous_spatialGradient l⁻¹ (hu i hi)) _).trans
            (Finset.sum_le_sum fun i hi => (hterm i hi).2)
      _ = profileSlopeCost * (∑ i ∈ I, S i) * b ^ smallSlopeExp := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ profileSlopeCost * Z * b ^ smallSlopeExp := by gcongr

end CriticalNS.Pulse
