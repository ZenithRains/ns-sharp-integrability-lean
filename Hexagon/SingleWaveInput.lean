module

public import Hexagon.DampedSingleRadius
public import Hexagon.GridWaveTrace
public import Hexagon.GridWaveEquation

/-! 全环面单份脉冲的投影前速度、时间导数、切换源与两项应力。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Chart Rotations Hexagon.Fourier Damped Pulse Scale Directions ChoiceSpace Hill
open scoped Real ContDiff NNReal

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {i : GridIndex J} {l γ a : ℝ} {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec}

variable {V : Velocity} {u v y : Slice}

def singleItem (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) (i : GridIndex J) : Slice :=
  gridAmplitude Q d b m e G z i t •
    profile l (singleRadius Q d b z i) K (gridDir z i) (scaledWrap l (X i t))

def singleSource (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) (i : GridIndex J) : Slice :=
  deriv (gridAmplitude Q d b m e G z i) t •
    inputProfile l (singleRadius Q d b z i) K (gridDir z i) (scaledWrap l (X i t))

def singleMixStress (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) (u v y : Slice) : TensorField :=
  mixStress (openOrbits b z t) u v y (fun i => scaledWrap l (X i t))
    (singleItem l Q d b m e G z K X t)

def singleSelfStress (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec)
    (t : ℝ) : TensorField :=
  ∑ i ∈ openOrbits b z t, shiftedError l (singleRadius Q d b z i) K
    (gridDir z i) (scaledWrap l (X i t)) (gridAmplitude Q d b m e G z i t)

def singleWaveInput (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ) (z : ↥J → OptionSpace ι)
    (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec) : Velocity :=
  ∑ i ∈ selectedOrbits z, movingInput l (singleRadius Q d b z i) K (gridDir z i)
    (gridAmplitude Q d b m e G z i) (X i)

def singleWaveRate (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ) (z : ↥J → OptionSpace ι)
    (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec) (V : Velocity) (t : ℝ) : Slice :=
  ∑ i ∈ openOrbits b z t, movingRate l (singleRadius Q d b z i) K (gridDir z i)
    (gridAmplitude Q d b m e G z i) (X i) V t

theorem singleItem_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*singleRadius Q d b z i*K.rOut < 1/2)
    (i) (hi : i ∈ openOrbits b z t) :
    SmoothSlice (singleItem l Q d b m e G z K X t i) :=
  (smooth_profile hl (singleRadius_pos hb hd Q (mem_openOrbits.mp hi).1)
    (hk _ hi) _ _).smul _

theorem singleSource_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*singleRadius Q d b z i*K.rOut < 1/2)
    (i) (hi : i ∈ openOrbits b z t) :
    SmoothSlice (singleSource l Q d b m e G z K X t i) :=
  (inputProfile_smooth hl (singleRadius_pos hb hd Q (mem_openOrbits.mp hi).1)
    (hk _ hi) _ _).smul _

theorem singleWaveRate_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*singleRadius Q d b z i*K.rOut < 1/2) :
    SmoothSlice (singleWaveRate l Q d b m e G z K X V t) :=
  smoothSlice_sum _ (fun _ hi =>
    smooth_inputSlope hl (singleRadius_pos hb hd Q (mem_openOrbits.mp hi).1) (hk _ hi) _ _ _ _ _)

theorem singleMixStress_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*singleRadius Q d b z i*K.rOut < 1/2)
    (hu : SmoothSlice u) (hv : SmoothSlice v) (hy : SmoothSlice y) :
    SmoothTensor (singleMixStress l Q d b m e G z K X t u v y) :=
  smooth_mixStress hu hv hy _ (singleItem_smooth hb hl hd hk)

theorem singleSelfStress_smooth (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ openOrbits b z t, l*singleRadius Q d b z i*K.rOut < 1/2) :
    SmoothTensor (singleSelfStress l Q d b m e G z K X t) :=
  smoothTensor_finset (fun i hi => smooth_shiftedError hl
    (singleRadius_pos hb hd Q (mem_openOrbits.mp hi).1) (hk _ hi) (gridDir_norm z i) _ _)

theorem singleWaveInput_project (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ selectedOrbits z, l*singleRadius Q d b z i*K.rOut < 1/2) :
    leray (singleWaveInput l Q d b m e G z K X t) = singleWave l Q d b m e G z K X t := by
  have hs (i) (hi : i ∈ selectedOrbits z) :=
    inputProfile_smooth hl (singleRadius_pos hb hd Q hi) (hk _ hi) (gridDir z i)
      (scaledWrap l (X i t))
  simp only [singleWaveInput,Finset.sum_apply,movingInput,singleWave]
  rw [leray_sum _ (fun i hi => (hs i hi).smul _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [leray_smul (hs i hi),inputProfile_leray hl (singleRadius_pos hb hd Q hi) (hk _ hi)]

theorem singleWaveInput_trace (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ selectedOrbits z, l*singleRadius Q d b z i*K.rOut < 1/2)
    (hX : ∀ i ∈ selectedOrbits z, CenterMotion l (gridWindow b i) V
      (gridAmplitude Q d b m e G z i) (gridDir z i) (X i))
    (hL : ∀ i ∈ selectedOrbits z, ∃ L, LipschitzOnWith L (X i) (gridWindow b i))
    (hA : ∀ i ∈ selectedOrbits z, ∃ C, LipschitzWith C (gridAmplitude Q d b m e G z i)) :
    GlobalTrace (singleWaveInput l Q d b m e G z K X) (singleWaveRate l Q d b m e G z K X V) := by
  have he : singleWaveRate l Q d b m e G z K X V =
      ∑ i ∈ selectedOrbits z, movingRate l (singleRadius Q d b z i) K (gridDir z i)
        (gridAmplitude Q d b m e G z i) (X i) V := by
    funext t
    rw [singleWaveRate,Finset.sum_apply]
    refine Finset.sum_subset (fun i hi => (mem_openOrbits.mp hi).1) ?_
    intro i hi h
    have ht : t ∉ gridWindow b i := fun ht => h (mem_openOrbits.mpr ⟨hi,ht⟩)
    exact movingRate_zero hl (singleRadius_pos hb hd Q hi) (hk _ hi) _ _ _ (gridAmplitude_off hb h)
      (gridAmplitude_deriv_outside hb ht)
  rw [he]
  refine GlobalTrace.sum _ fun i hi => ?_
  obtain ⟨L,hL⟩ := hL _ hi
  obtain ⟨C,hA⟩ := hA _ hi
  exact fun s t _ => movingInput_trace hl (singleRadius_pos hb hd Q hi) (hk _ hi)
    (gridEdge_order hb i) (hX _ hi) hL hA (fun _ ht => gridAmplitude_outside hb ht) s t

end Hexagon.Positive.Plain
