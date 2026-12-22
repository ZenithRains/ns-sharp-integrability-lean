module

public import CriticalNS.Iteration.GridWave
public import CriticalNS.Iteration.DampedRawAverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 把真实单元的点力展开至全窗内的旋转副本。非负振幅在零点处导数为零，因而半开时间窗可在本恒等式中去掉。 -/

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

open scoped RealInnerProductSpace

abbrev GridCopy (J : Finset ℤ) := GridIndex J × Gamma

def gridCopyDir (z : ↥J → OptionSpace ι) (p : GridCopy J) :=
  rotate p.2 (gridDir z p.1)

def gridCopyPos (l : ℝ) (X : GridIndex J → ℝ → Vec) (t : ℝ) (p : GridCopy J) :=
  act p.2 (scaledWrap l (X p.1 t))

def gridRawPulse (D Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (i : GridIndex J) : ℝ → RawForce :=
  pointImpulse (gridStart b i) (gridStop b i) D (gridRadius Q d b z i)
    (gridBase z i) (gridDir z i) (gridPath Q d b m e G z i) (gridAmplitude Q d b m e G z i)

def gridPointSource (D Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (t : ℝ) (p : GridCopy J) : RawForce :=
  (2*π*(gridRadius Q d b z p.1)^3 * deriv (gridAmplitude Q d b m e G z p.1) t) •
    forceAt (gridCopyPos D⁻¹ (gridCenter D Q d b m e G z) t p) (gridCopyDir z p)

theorem gridCopyDir_norm (z : ↥J → OptionSpace ι) (p : GridCopy J) :
    ‖gridCopyDir z p‖ = 1 := ((rotate _).norm_map _).trans (gridDir_norm z p.1)

theorem gridAmplitude_deriv_zero (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (h : gridAmplitude Q d b m e G z i t = 0) :
    deriv (gridAmplitude Q d b m e G z i) t = 0 := by
  have hmin : IsLocalMin (gridAmplitude Q d b m e G z i) t :=
    Filter.Eventually.of_forall fun s => h.le.trans (gridAmplitude_nonneg hb hd _ _ _ _ _ i s)
  exact hmin.deriv_eq_zero

theorem gridRawPulse_zero (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (h : gridAmplitude Q d b m e G z i t = 0) :
    gridRawPulse D Q d b m e G z i t = 0 := by
  simp [gridRawPulse,pointImpulse,gridAmplitude_deriv_zero hb hd h]

theorem gridRawPulse_primary (j : ↥J) :
    gridRawPulse D Q d b m e G z (j,false) t =
    rawPrimary (gridStart b (j,false)) (gridStop b (j,false)) (midpoint b j)
      D amplitudeFactor Q (τ b) d (z j).1 t := by
  rcases ho : (z j).1 with ⟨⟩ | ⟨⟨k,dir⟩,p⟩
  · have hi : (j,false) ∉ selectedOrbits z := by simp [mem_selectedOrbits,ho,kind,ChoiceSpace.value]
    have ha : gridAmplitude Q d b m e G z (j,false) = 0 := gridAmplitude_not_selected hi
    change gridRawPulse _ _ _ _ _ _ _ _ _ _ = 0
    simp [gridRawPulse,pointImpulse,ha]
  · simp only [gridRawPulse,gridBase,gridDir,gridPrimaryDir,gridLength,gridAmplitude,
      gridRadius,gridPath,ho]
    rfl

theorem rawCell_gridRawPulse (j : ↥J) :
    rawCell D b Q m d e G j (z j) t =
      rawOrbit (gridRawPulse D Q d b m e G z (j,false) t) +
      rawOrbit (gridRawPulse D Q d b m e G z (j,true) t) := by
  rw [gridRawPulse_primary]
  ext f
  rw [rawCell,rawOption,rawOrbit_apply,LinearMap.add_apply,rawOrbit_apply,rawOrbit_apply]
  simp only [LinearMap.add_apply,Finset.sum_add_distrib]
  rfl

theorem rawImpulseSum_openOrbits (hb : 0 < b) (hd : ∀ k, 0 < d k) :
    rawImpulseSum (fun j : ↥J => rawCell D b Q m d e G j) z t =
      ∑ i ∈ openOrbits b z t, rawOrbit (gridRawPulse D Q d b m e G z i t) := by
  rw [rawImpulseSum,sum_openOrbits (Q := Q) (d := d) (m := m) (e := e) (G := G) hb]
  · exact Finset.sum_congr rfl fun j _ => rawCell_gridRawPulse j
  · intro i hi
    rw [gridRawPulse_zero hb hd hi]
    ext f
    simp [rawOrbit_apply]

theorem rawPush_gridRawPulse (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k)
    (p : GridCopy J) :
    rawPush p.2 (gridRawPulse D Q d b m e G z p.1 t) =
      gridPointSource D Q d b m e G z t p := by
  rw [gridRawPulse,rawPush_pointImpulse,gridPointSource,gridCopyPos,
    gridCenter_wrapped hD,act_add]
  by_cases ht : t ∈ Ioc (gridStart b p.1) (gridStop b p.1)
  · rw [pointImpulse,ite_eq_left ht,scaledWrap_rotate]
    rfl
  · simp only [mem_Ioc,not_and_or,not_lt,not_le] at ht
    have ha : deriv (gridAmplitude Q d b m e G z p.1) t = 0 :=
      gridAmplitude_deriv_zero hb hd (gridAmplitude_outside hb (ht.imp_right le_of_lt))
    simp [pointImpulse,ha]

theorem rawImpulseSum_copies (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k) :
    rawImpulseSum (fun j : ↥J => rawCell D b Q m d e G j) z t =
      ∑ p ∈ copies (openOrbits b z t), gridPointSource D Q d b m e G z t p := by
  rw [rawImpulseSum_openOrbits hb hd,copies,Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun g _ => rawPush_gridRawPulse hD hb hd (i,g)

theorem impulseSum_copies (hD : 0 < D) (hb : 0 < b) (hd : ∀ k, 0 < d k) :
    impulseSum (fun j : ↥J => rawCell D b Q m d e G j) z t =
      ∑ p ∈ copies (openOrbits b z t), projectForce (gridPointSource D Q d b m e G z t p) := by
  rw [← rawImpulse_project,rawImpulseSum_copies hD hb hd]
  ext φ
  rw [projectForce_apply,LinearMap.sum_apply,LinearMap.sum_apply]
  rfl

theorem gridPointSource_apply (D Q : ℝ) (d : ι → ℝ) (b m : ℝ) (e G : ℝ → ℝ)
    (z : ↥J → OptionSpace ι) (t : ℝ) (p : GridCopy J) (f : Slice) :
    gridPointSource D Q d b m e G z t p f =
      2*π*(gridRadius Q d b z p.1)^3 * deriv (gridAmplitude Q d b m e G z p.1) t *
        ⟪gridCopyDir z p, f (gridCopyPos D⁻¹ (gridCenter D Q d b m e G z) t p)⟫ := rfl

end CriticalNS.Scheme
