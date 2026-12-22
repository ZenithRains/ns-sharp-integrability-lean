module

public import CriticalNS.Iteration.PulseEquation
public import CriticalNS.Iteration.PulseDrift
import CriticalNS.Iteration.FinitePulseEnergy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
第 4 节混合张量。非对角项以有序对求和，无需给脉冲编号选择全序。
每个自作用张量包含随中心运动的常向量，和宽漂移的扣除项逐项抵消。
-/

@[expose] public section
noncomputable section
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

theorem outer_sum_left (I : Finset ι) (w : ι → Slice) (u : Slice) :
    outerTensor (∑ i ∈ I, w i) u = ∑ i ∈ I, outerTensor (w i) u := by
  ext j k x
  have he : (∑ i ∈ I, w i x) j = ∑ i ∈ I, w i x j :=
    map_sum (EuclideanSpace.proj j : Vec →L[ℝ] ℝ) (fun i => w i x) I
  simp only [outerTensor, Finset.sum_apply, he, Finset.sum_mul]

theorem outer_sum_right (u : Slice) (I : Finset ι) (w : ι → Slice) :
    outerTensor u (∑ i ∈ I, w i) = ∑ i ∈ I, outerTensor u (w i) := by
  ext j k x
  have he : (∑ i ∈ I, w i x) k = ∑ i ∈ I, w i x k :=
    map_sum (EuclideanSpace.proj k : Vec →L[ℝ] ℝ) (fun i => w i x) I
  simp only [outerTensor, Finset.sum_apply, he, Finset.mul_sum]

theorem outer_square_add (u v : Slice) :
    outerTensor (u+v) (u+v) = outerTensor u u + (advectiveStress u v + outerTensor v v) := by
  ext i j x
  simp only [outerTensor, advectiveStress, Pi.add_apply, PiLp.add_apply]
  ring

theorem advective_finset (u : Slice) (I : Finset ι) (w : ι → Slice) :
    advectiveStress u (∑ i ∈ I, w i) = ∑ i ∈ I, advectiveStress u (w i) := by
  simp only [advectiveStress, outer_sum_left, outer_sum_right, Finset.sum_add_distrib]

def crossStress (I : Finset ι) (w : ι → Slice) :=
  outerTensor (∑ i ∈ I, w i) (∑ i ∈ I, w i) - ∑ i ∈ I, outerTensor (w i) (w i)

theorem crossStress_eq [DecidableEq ι] (I : Finset ι) (w : ι → Slice) :
    crossStress I w = ∑ i ∈ I, ∑ j ∈ I.erase i, outerTensor (w i) (w j) := by
  rw [crossStress, outer_sum_left, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [outer_sum_right, ← Finset.add_sum_erase I _ hi, add_sub_cancel_left]

def backgroundStress (u v z : Slice) (p : Torus) (f : Slice) :=
  driftStress p u f + advectiveStress v f + advectiveStress z f

def mixStress (I : Finset ι) (u v z : Slice) (p : ι → Torus) (w : ι → Slice) :=
  (∑ i ∈ I, backgroundStress u v z (p i) (w i)) + crossStress I w

theorem smooth_backgroundStress (hu : SmoothSlice u) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (p : Torus) {f : Slice} (hf : SmoothSlice f) :
    SmoothTensor (backgroundStress u v z p f) :=
  smoothTensor_add (smoothTensor_add (smooth_driftStress hu hf p) (smooth_advectiveStress hv hf))
    (smooth_advectiveStress hz hf)

theorem smooth_crossStress (hw : ∀ i ∈ I, SmoothSlice (w i)) : SmoothTensor (crossStress I w) :=
  (smooth_outerTensor (smoothSlice_sum I hw) (smoothSlice_sum I hw)).sub
    (smoothTensor_finset (fun i hi => smooth_outerTensor (hw i hi) (hw i hi)))

theorem smooth_mixStress (hu : SmoothSlice u) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (p : ι → Torus) (hw : ∀ i ∈ I, SmoothSlice (w i)) :
    SmoothTensor (mixStress I u v z p w) :=
  smoothTensor_add (smoothTensor_finset (fun i hi =>
    smooth_backgroundStress hu hv hz (p i) (hw i hi))) (smooth_crossStress hw)

theorem background_split (u v z : Slice) (p : Torus) (f : Slice) :
    backgroundStress u v z p f + pulseTransport f (u p) =
      advectiveStress (u+v+z) f + outerTensor f f := by
  rw [backgroundStress, pulseTransport, advectiveStress_add, advectiveStress_add,
    ← driftStress_split p u f]
  abel

theorem mix_split (I : Finset ι) (u v z : Slice) (p : ι → Torus) (w : ι → Slice) :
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

theorem momentum_split (hu : SmoothSlice u) (hv : SmoothSlice v) (hz : SmoothSlice z)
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

theorem momentum_pair_split {X Z : Slice} {Y : ι → Slice}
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

/-- 对时间斜率作投影的完整脉冲展开。这里 X、Z 是旧场和修正的速度斜率。 -/
theorem pulse_momentum_pair {X Z : Slice} {l : ℝ} {K : ι → Hill.Kernel}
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
