module

public import CriticalNS.Iteration.PriorBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 对单个完整旋转轨道，振幅在窗外为零。将求值中心夹到闭窗上即可证明逐点的全时间连续性，无需约束窗外路径。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {Q b l t : ℝ}

namespace SavedWave
variable {w : SavedWave} {i : GridIndex w.cells}

def stroke (w : SavedWave) (Q b l : ℝ) (i : GridIndex w.cells) (t : ℝ) :=
  pulseOrbit (periodVelocity (l*w.radius Q b i) w.K) (gridDir w.z i)
    (scaledWrap l (w.path i t)) (w.amp Q b i t)

theorem stroke_zero (h : w.amp Q b i t = 0) (l : ℝ) : w.stroke Q b l i t = 0 := by
  funext x
  simp [stroke,pulseOrbit,h]

theorem stroke_inactive (hb : 0 < b)
    (hi : i ∉ activeOrbits Q w.d b w.m₀ w.e w.G w.z t) (l : ℝ) :
    w.stroke Q b l i t = 0 := by
  apply stroke_zero
  by_cases h : i ∈ openOrbits b w.z t
  · exact by_contra fun h' => hi (mem_activeOrbits.mpr ⟨h,h'⟩)
  exact gridAmplitude_off hb h

theorem stroke_clamp (w : SavedWave) (Q : ℝ) (hb : 0 < b) (l : ℝ) (i : GridIndex w.cells)
    (t : ℝ) :
    w.stroke Q b l i t =
      pulseOrbit (periodVelocity (l*w.radius Q b i) w.K) (gridDir w.z i)
        (scaledWrap l (w.path i (projIcc (gridStart b i) (gridStop b i) (gridEdge_order hb i) t)))
        (w.amp Q b i t) := by
  by_cases ht : t ∈ gridWindow b i
  · rw [projIcc_of_mem (gridEdge_order hb i) ht]
    rfl
  have ha : w.amp Q b i t = 0 :=
    gridAmplitude_off hb (fun h => ht (mem_openOrbits.mp h).2)
  funext x
  simp [stroke,pulseOrbit,ha]

theorem Valid.stroke_continuous (h : w.Valid Q b l) (hb : 0 < b) (hl : 0 < l)
    (hi : i ∈ w.reps) (x : Torus) : Continuous (fun t => w.stroke Q b l i t x) := by
  let c := projIcc (gridStart b i) (gridStop b i) (gridEdge_order hb i)
  have hp : Continuous (fun t => w.path i (c t)) :=
    (h.speed i hi).continuousOn.comp_continuous
      (continuous_subtype_val.comp (LipschitzWith.projIcc (gridEdge_order hb i)).continuous)
      (fun t => (c t).property)
  have hpos : Continuous (fun t => scaledWrap l (w.path i (c t))) :=
    wrap_continuous.comp (hp.const_smul l)
  simp only [stroke_clamp w Q hb l i,pulseOrbit]
  refine continuous_finsetSum _ (fun a _ => (h.continuous i hi).smul ?_)
  exact (smooth_periodVelocity (mul_pos hl (h.radius_pos hb hi)) (h.support hb hl hi)
    (rotate a (gridDir w.z i))).continuous.comp
      (continuous_const.sub ((continuous_act a).comp hpos))

end SavedWave


end CriticalNS.Scheme
