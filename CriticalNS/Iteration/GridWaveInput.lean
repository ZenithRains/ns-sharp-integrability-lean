module

public import CriticalNS.Iteration.GridWave
public import CriticalNS.Iteration.PulseRegularity
public import CriticalNS.Iteration.StepInput
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 完整轨道族的紧支撑原像及其时间导数。原像在全实轴定义，微分表达式只保留当前窗中的旋转副本。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Hill Pulse Scale Directions ChoiceSpace
open scoped NNReal
variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s l : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {V : Velocity}

def gridWaveInput (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ) (z : ↥J → OptionSpace ι)
    (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec) (t : ℝ) : Slice :=
  ∑ i ∈ selectedOrbits z, pulseOrbit (periodInput (l*gridRadius Q d b z i) K)
    (gridDir z i) (scaledWrap l (X i t)) (gridAmplitude Q d b m e G z i t)

def gridWaveRate (l Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ) (z : ↥J → OptionSpace ι)
    (K : Hill.Kernel) (X : GridIndex J → ℝ → Vec) (V : Velocity) (t : ℝ) : Slice :=
  ∑ p ∈ copies (openOrbits b z t), inputSlope l (gridRadius Q d b z p.1) K
    (rotate p.2 (gridDir z p.1)) (act p.2 (scaledWrap l (X p.1 t)))
    (gridAmplitude Q d b m e G z p.1 t) (deriv (gridAmplitude Q d b m e G z p.1) t) (V t)

theorem gridWaveInput_copies :
    gridWaveInput l Q d b m e G z K X t =
      ∑ p ∈ copies (selectedOrbits z), gridAmplitude Q d b m e G z p.1 t •
        inputProfile l (gridRadius Q d b z p.1) K (rotate p.2 (gridDir z p.1))
          (act p.2 (scaledWrap l (X p.1 t))) := by
  funext x
  simp only [gridWaveInput,copies,Finset.sum_product,Finset.sum_apply,pulseOrbit,
    Pi.smul_apply,inputProfile]

theorem gridWaveInput_project (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ selectedOrbits z, l*gridRadius Q d b z i*K.rOut < 1/2) :
    leray (gridWaveInput l Q d b m e G z K X t) = gridWave l Q d b m e G z K X t := by
  rw [gridWaveInput_copies,gridWave]
  have hs (p) (hp : p ∈ copies (selectedOrbits z)) :=
    inputProfile_smooth hl (gridRadius_pos hb hd Q (copies_mem.mp hp)) (hk _ (copies_mem.mp hp))
      (rotate p.2 (gridDir z p.1)) (act p.2 (scaledWrap l (X p.1 t)))
  rw [leray_sum _ (fun p hp => (hs p hp).smul _),
    orbit_sum_profiles _ _ _ (fun i => gridAmplitude Q d b m e G z i t) _ _
      (fun i => scaledWrap l (X i t))]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hi := copies_mem.mp hp
  rw [leray_smul (hs p hp),inputProfile_leray hl (gridRadius_pos hb hd Q hi) (hk _ hi)]

theorem gridWaveInput_equivariant (hK : ∀ g y, K.normed volume (rotate g y) = K.normed volume y) :
    Equivariant (gridWaveInput l Q d b m e G z K X t) := by
  apply (equivariant_iff_push _).mpr
  intro g
  rw [gridWaveInput,push_sum]
  refine Finset.sum_congr rfl fun i _ => (equivariant_iff_push _).mp ?_ g
  exact pulseOrbit_equivariant (fun a => periodInput_push a _ K (hK a) _) _ _

theorem gridWaveInput_outside {R : ℝ} (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hK : ∀ g y, K.normed volume (rotate g y) = K.normed volume y)
    (hc : ∀ i ∈ openOrbits b z t, gridAmplitude Q d b m e G z i t ≠ 0 →
      flatDist (scaledWrap l (X i t)) 0 + l*gridRadius Q d b z i*(1+K.rOut) ≤ R)
    (x : Torus) (hx : R < flatDist x 0) : gridWaveInput l Q d b m e G z K X t x = 0 := by
  rw [gridWaveInput,Finset.sum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases hz : gridAmplitude Q d b m e G z i t = 0
  · simp [pulseOrbit,hz]
  have ht : i ∈ openOrbits b z t := by_contra fun h => hz (gridAmplitude_off hb h)
  exact pulseOrbit_zero (fun g => periodInput_push g _ K (hK g) _)
    (fun _ h => periodInput_zero (mul_pos hl (gridRadius_pos hb hd Q hi)) K _ h) _ _
    ((hc i ht hz).trans hx.le)


end CriticalNS.Scheme
