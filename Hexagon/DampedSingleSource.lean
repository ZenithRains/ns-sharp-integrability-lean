module

public import Hexagon.DampedSingleOption
public import Hexagon.DampedSingleRadius
public import Hexagon.GridImpulseSum
import Mathlib.Tactic.Ring

/-!
# 同一个选项的全窗点力

把单格的两项原子转为每时刻的开窗和。零点处振幅导数恒为零，
所以左开右闭的时间积分窗与用于安放的闭窗给出相同的点力。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Chart Rotations Hexagon.Fourier Damped Pulse Scale Directions ChoiceSpace
open scoped Real RealInnerProductSpace

variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ} {i : GridIndex J}

def singlePointSource (D Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (t : ℝ) (i : GridIndex J) : RawForce :=
  (2*π*(singleRadius Q d b z i)^3 * deriv (gridAmplitude Q d b m e G z i) t) •
    forceAt (scaledWrap D⁻¹ (gridCenter D Q d b m e G z i t)) (gridDir z i)

theorem singlePointSource_apply (D Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (t : ℝ) (i : GridIndex J) (f : Slice) :
    singlePointSource D Q d b m e G z t i f =
      2*π*(singleRadius Q d b z i)^3 * deriv (gridAmplitude Q d b m e G z i) t *
        ⟪gridDir z i, f (scaledWrap D⁻¹ (gridCenter D Q d b m e G z i t))⟫ := rfl

theorem singlePointSource_eq (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k) :
    singlePointSource D Q d b m e G z t i = (24:ℝ) • gridRawPulse D Q d b m e G z i t := by
  rw [singlePointSource,singleRadius_cube,gridCenter_wrapped hD,gridRawPulse]
  by_cases ht : t ∈ Ioc (gridStart b i) (gridStop b i)
  · rw [pointImpulse,ite_eq_left ht,smul_smul]
    congr 1
    ring
  · simp only [mem_Ioc,not_and_or,not_lt,not_le] at ht
    have ha : deriv (gridAmplitude Q d b m e G z i) t = 0 :=
      gridAmplitude_deriv_zero hb hd (gridAmplitude_outside hb (ht.imp_right le_of_lt))
    simp [pointImpulse,ha]

theorem singleRaw_gridRawPulse (j : ↥J) :
    singleRaw D b Q m d e G j (z j) t =
      (24:ℝ) • gridRawPulse D Q d b m e G z (j,false) t +
      (24:ℝ) • gridRawPulse D Q d b m e G z (j,true) t := by
  rw [gridRawPulse_primary,← smul_add]
  rfl

theorem singleRawImpulseSum (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k) :
    rawImpulseSum (fun j : ↥J => singleRaw D b Q m d e G j) z t =
      ∑ i ∈ openOrbits b z t, singlePointSource D Q d b m e G z t i := by
  simp_rw [singlePointSource_eq hD hb hd]
  rw [rawImpulseSum,sum_openOrbits (Q := Q) (d := d) (m := m) (e := e) (G := G) hb]
  · exact Finset.sum_congr rfl fun j _ => singleRaw_gridRawPulse j
  · intro i hi
    rw [gridRawPulse_zero hb hd hi,smul_zero]

theorem singleImpulseSum (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k) :
    impulseSum (fun j : ↥J => singleRaw D b Q m d e G j) z t =
      ∑ i ∈ openOrbits b z t, projectForce (singlePointSource D Q d b m e G z t i) := by
  rw [← rawImpulse_project,singleRawImpulseSum hD hb hd]
  ext φ
  rw [projectForce_apply,LinearMap.sum_apply,LinearMap.sum_apply]
  rfl

theorem singleImpulseSum_zero (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hz : ∀ i, gridAmplitude Q d b m e G z i t = 0) :
    impulseSum (fun j : ↥J => singleRaw D b Q m d e G j) z t = 0 := by
  rw [singleImpulseSum hD hb hd]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [singlePointSource_eq hD hb hd,gridRawPulse_zero hb hd (hz i),smul_zero]
  rfl

theorem singleImpulseSum_low (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (hm : 0 < m) {s : ℝ} (he : e s ≤ 6*m)
    (hn : (∑ i ∈ openOrbits b z (τ b*s), nominal orbitCount CV (gridRadius Q d b z i)
      (gridAmplitude Q d b m e G z i (τ b*s))) = Energy.target m (e s) (G s)^2) :
    impulseSum (fun j : ↥J => singleRaw D b Q m d e G j) z (τ b*s) = 0 := by
  rw [Energy.target_zero hm he, sq,zero_mul] at hn
  exact singleImpulseSum_zero hD hb hd (gridAmplitude_of_zero_nominal hb hd hn)

end Hexagon.Positive
