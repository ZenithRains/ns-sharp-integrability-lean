module

public import CriticalNS.Iteration.GridWaveInput
public import CriticalNS.Iteration.GridImpulseSum
public import CriticalNS.Iteration.PulseAssembly
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 网格上的单项与有限和。振幅导数的源项与沿轨道的时间导数分别保留，位移误差按每条理想轨道配对。 -/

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

variable {V : Velocity} {u v y U Y : Slice} {F F₀ Ry : Residual} {ℓ ν : ℝ}

def gridCopyWave (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) (p : GridCopy J) : Slice :=
  gridAmplitude Q d b m e G z p.1 t •
    profile l (gridRadius Q d b z p.1) K (gridCopyDir z p) (gridCopyPos l X t p)

def gridCopySource (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) (p : GridCopy J) : Slice :=
  deriv (gridAmplitude Q d b m e G z p.1) t •
    inputProfile l (gridRadius Q d b z p.1) K (gridCopyDir z p) (gridCopyPos l X t p)

def gridMixStress (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) (u v y : Slice) : TensorField :=
  mixStress (copies (openOrbits b z t)) u v y (gridCopyPos l X t)
    (gridCopyWave l Q d b m e G z K X t)

def gridSelfStress (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) : TensorField :=
  ∑ p ∈ copies (openOrbits b z t), shiftedError l (gridRadius Q d b z p.1) K
    (gridCopyDir z p) (gridCopyPos l X t p) (gridAmplitude Q d b m e G z p.1 t)

theorem gridCopyWave_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*K.rOut < 1/2)
    (p : GridCopy J) (hp : p ∈ copies (openOrbits b z t)) :
    SmoothSlice (gridCopyWave l Q d b m e G z K X t p) :=
  (smooth_profile hl (gridRadius_pos hb hd Q (mem_openOrbits.mp (copies_mem.mp hp)).1)
    (hk _ (copies_mem.mp hp)) _ _).smul _

theorem gridCopySource_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*K.rOut < 1/2)
    (p : GridCopy J) (hp : p ∈ copies (openOrbits b z t)) :
    SmoothSlice (gridCopySource l Q d b m e G z K X t p) :=
  (inputProfile_smooth hl (gridRadius_pos hb hd Q (mem_openOrbits.mp (copies_mem.mp hp)).1)
    (hk _ (copies_mem.mp hp)) _ _).smul _

theorem gridWaveRate_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*K.rOut < 1/2) :
    SmoothSlice (gridWaveRate l Q d b m e G z K X V t) :=
  smoothSlice_sum _ (fun _ hp =>
    smooth_inputSlope hl (gridRadius_pos hb hd Q (mem_openOrbits.mp (copies_mem.mp hp)).1)
      (hk _ (copies_mem.mp hp)) _ _ _ _ _)

theorem gridMixStress_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*K.rOut < 1/2)
    (hu : SmoothSlice u) (hv : SmoothSlice v) (hy : SmoothSlice y) :
    SmoothTensor (gridMixStress l Q d b m e G z K X t u v y) :=
  smooth_mixStress hu hv hy _ (gridCopyWave_smooth hb hl hd hk)

theorem gridSelfStress_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*K.rOut < 1/2) :
    SmoothTensor (gridSelfStress l Q d b m e G z K X t) :=
  smoothTensor_finset (fun _ hp => smooth_shiftedError hl
    (gridRadius_pos hb hd Q (mem_openOrbits.mp (copies_mem.mp hp)).1)
    (hk _ (copies_mem.mp hp)) (gridCopyDir_norm _ _) _ _)

/-- 单脉冲实空间振幅切换减去低通理想点力。 -/
def gridModulation (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) (hℓ : 0 < ℓ) (hS : ∀ p ∈ copies (openOrbits b z t),
      SmoothSlice (gridCopySource l Q d b m e G z K X t p)) : Residual :=
  ∑ p : ↥(copies (openOrbits b z t)), (sliceResidual l⁻¹ (hS p.val p.property) -
    lowResidual hℓ (projectForce (gridPointSource l⁻¹ Q d b m e G z t p.val)))

theorem gridModulation_eq (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hℓ : 0 < ℓ) (hS : ∀ p ∈ copies (openOrbits b z t),
      SmoothSlice (gridCopySource l Q d b m e G z K X t p)) :
    gridModulation l Q d b m e G z K X t hℓ hS =
      sliceResidual l⁻¹ (smoothSlice_sum _ hS) -
      lowResidual hℓ (impulseSum (fun j : ↥J => rawCell l⁻¹ b Q m d e G j) z t) :=
  (source_minus_low_sum hS l⁻¹ hℓ (fun p =>
    projectForce (gridPointSource l⁻¹ Q d b m e G z t p))
      (impulseSum_copies (inv_pos.mpr hl) hb hd)).symm

theorem gridWave_assemble
    (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*K.rOut < 1/2) (hℓ : 0 < ℓ)
    (hu : SmoothSlice (V t)) (hv : SmoothSlice v) (hy : SmoothSlice y)
    (hU : SmoothSlice U) (hY : SmoothSlice Y)
    (hF : StepEquation l⁻¹ ν (V t + v) U F)
    (hR : ∀ φ : SpatialTest, boxPair l⁻¹ φ (rawMomentum l⁻¹ ν (V t + v) y Y) =
      -lowResidual hℓ F₀ φ -
      lowResidual hℓ (impulseSum (fun j : ↥J => rawCell l⁻¹ b Q m d e G j) z t) φ + Ry φ) :
    let w := gridWave l Q d b m e G z K X t
    let hW : SmoothSlice w := gridWave_smooth hb hl hd hk
    let hS : ∀ p ∈ copies (openOrbits b z t), SmoothSlice (gridCopySource l Q d b m e G z K X t p) :=
      gridCopySource_smooth hb hl hd hk
    let hM : SmoothTensor (gridMixStress l Q d b m e G z K X t (V t) v y) :=
      gridMixStress_smooth hb hl hd hk hu hv hy
    let hT : SmoothTensor (gridSelfStress l Q d b m e G z K X t) := gridSelfStress_smooth hb hl hd hk
    StepEquation l⁻¹ ν (V t + v + y + w)
      (U + Y + leray (gridWaveRate l Q d b m e G z K X V t))
      (F - lowResidual hℓ F₀ + Ry + stressResidual l⁻¹ hM +
        gridModulation l Q d b m e G z K X t hℓ hS -
        ν • sliceResidual l⁻¹ (smooth_physicalLaplace hW l⁻¹) + stressResidual l⁻¹ hT) := by
  intro w hW hS hM hT φ
  have hr (p : GridCopy J) (hp : p ∈ copies (openOrbits b z t)) :
      0 < gridRadius Q d b z p.1 :=
    gridRadius_pos hb hd Q (mem_openOrbits.mp (copies_mem.mp hp)).1
  have hk' (p : GridCopy J) (hp : p ∈ copies (openOrbits b z t)) :
      l*gridRadius Q d b z p.1*K.rOut < 1/2 := hk _ (copies_mem.mp hp)
  have h := assemble (K := fun _ => K) (r := fun p : GridCopy J => gridRadius Q d b z p.1)
    (ξ := gridCopyDir z) hu hv hy hU hY hl hℓ hr hk' (fun p _ => gridCopyDir_norm z p)
    (gridCopyPos l X t) (fun p => gridAmplitude Q d b m e G z p.1 t)
    (fun p => deriv (gridAmplitude Q d b m e G z p.1) t) hF hR φ
  rw [gridModulation_eq hb hl hd]
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,sliceResidual_apply] at h ⊢
  unfold w
  rw [gridWave_copies hb,gridWaveRate,leray_sum _ (fun p hp =>
    smooth_inputSlope hl (hr p hp) (hk' p hp) _ _ _ _ _)]
  exact h

theorem gridWave_pulse_equation
    (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*gridRadius Q d b z i*K.rOut < 1/2) :
    let I := copies (openOrbits b z t)
    let W := gridCopyWave l Q d b m e G z K X t
    let T := ∑ p ∈ I, pulseTransport (W p) (V t (gridCopyPos l X t p))
    leray (gridWaveRate l Q d b m e G z K X V t) + leray (physicalDiv l⁻¹ T) =
      leray (∑ p ∈ I, gridCopySource l Q d b m e G z K X t p) +
      leray (physicalDiv l⁻¹ (gridSelfStress l Q d b m e G z K X t)) := by
  intro I W T
  have hr (p : GridCopy J) (hp : p ∈ I) : 0 < gridRadius Q d b z p.1 :=
    gridRadius_pos hb hd Q (mem_openOrbits.mp (copies_mem.mp hp)).1
  have hk' (p : GridCopy J) (hp : p ∈ I) : l*gridRadius Q d b z p.1*K.rOut < 1/2 :=
    hk _ (copies_mem.mp hp)
  have hT (p) (hp : p ∈ I) := smooth_pulseTransport
    (show SmoothSlice (W p) from gridCopyWave_smooth hb hl hd hk p hp) (V t (gridCopyPos l X t p))
  have hQ (p) (hp : p ∈ I) := smooth_shiftedError hl (hr p hp) (hk' p hp)
    (gridCopyDir_norm z p) (gridCopyPos l X t p) (gridAmplitude Q d b m e G z p.1 t)
  have hDiv {R : TensorField} (h : SmoothTensor R) : SmoothSlice (physicalDiv l⁻¹ R) := h.div.smul _
  unfold T gridWaveRate gridSelfStress
  rw [physicalDiv_finset hT,physicalDiv_finset hQ,
    leray_sum _ (fun p hp => smooth_inputSlope hl (hr p hp) (hk' p hp) _ _ _ _ _),
    leray_sum _ (fun p hp => hDiv (hT p hp)),
    leray_sum _ (gridCopySource_smooth hb hl hd hk),
    leray_sum _ (fun p hp => hDiv (hQ p hp))]
  unfold I
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p hp => pulse_equation hl (hr p hp) (hk' p hp)
    (gridCopyDir_norm z p) (gridCopyPos l X t p) (gridAmplitude Q d b m e G z p.1 t)
    (deriv (gridAmplitude Q d b m e G z p.1) t) (V t)

end CriticalNS.Scheme
