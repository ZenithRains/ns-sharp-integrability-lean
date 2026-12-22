module

public import CriticalNS.Iteration.GridWaveInput
public import CriticalNS.Iteration.GridOrbitBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 实际网格中的轨道微分。对时间窗外的斜率从邻域零值直接推出零，窗边界保留在开窗族中。 -/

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

theorem gridAmplitude_deriv_outside (hb : 0 < b) {i : GridIndex J} (ht : t ∉ gridWindow b i) :
    deriv (gridAmplitude Q d b m e G z i) t = 0 := by
  have hc : IsClosed (gridWindow b i) := isClosed_Icc
  refine ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [hc.isOpen_compl.mem_nhds ht] with s hs
  exact gridAmplitude_off hb (fun h => hs (mem_openOrbits.mp h).2)

theorem gridWaveInput_moving :
    gridWaveInput l Q d b m e G z K X =
      ∑ p ∈ copies (selectedOrbits z), movingInput l (gridRadius Q d b z p.1) K
        (rotate p.2 (gridDir z p.1)) (gridAmplitude Q d b m e G z p.1)
        (fun t => rotate p.2 (X p.1 t)) := by
  funext t
  simp only [gridWaveInput_copies,Finset.sum_apply,movingInput,scaledWrap_rotate]

theorem gridWaveRate_moving (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ selectedOrbits z, l*gridRadius Q d b z i*K.rOut < 1/2) :
    gridWaveRate l Q d b m e G z K X V =
      ∑ p ∈ copies (selectedOrbits z), movingRate l (gridRadius Q d b z p.1) K
        (rotate p.2 (gridDir z p.1)) (gridAmplitude Q d b m e G z p.1)
        (fun t => rotate p.2 (X p.1 t)) V := by
  funext t
  rw [Finset.sum_apply]
  let f (p : GridIndex J × Gamma) := movingRate l (gridRadius Q d b z p.1) K
    (rotate p.2 (gridDir z p.1)) (gridAmplitude Q d b m e G z p.1)
    (fun t => rotate p.2 (X p.1 t)) V t
  have he : gridWaveRate l Q d b m e G z K X V t = ∑ p ∈ copies (openOrbits b z t), f p := by
    simp only [gridWaveRate,f,movingRate,scaledWrap_rotate]
  rw [he]
  refine Finset.sum_subset (fun p hp => copies_mem.mpr (mem_openOrbits.mp (copies_mem.mp hp)).1) ?_
  intro p hp h
  have hi := copies_mem.mp hp
  have hh := mt copies_mem.mpr h
  have ht : t ∉ gridWindow b p.1 := fun ht => hh (mem_openOrbits.mpr ⟨hi,ht⟩)
  exact movingRate_zero hl (gridRadius_pos hb hd Q hi) (hk _ hi) _ _ _ (gridAmplitude_off hb hh)
    (gridAmplitude_deriv_outside hb ht)

theorem gridWaveInput_trace (hb : 0 < b) (hl : 0 < l) (hd : ∀ k, 0 < d k)
    (hk : ∀ i ∈ selectedOrbits z, l*gridRadius Q d b z i*K.rOut < 1/2)
    (hV : ∀ t, Equivariant (V t))
    (hX : ∀ i ∈ selectedOrbits z, CenterMotion l (gridWindow b i) V
      (gridAmplitude Q d b m e G z i) (gridDir z i) (X i))
    (hL : ∀ i ∈ selectedOrbits z, ∃ L, LipschitzOnWith L (X i) (gridWindow b i))
    (hA : ∀ i ∈ selectedOrbits z, ∃ C, LipschitzWith C (gridAmplitude Q d b m e G z i)) :
    GlobalTrace (gridWaveInput l Q d b m e G z K X) (gridWaveRate l Q d b m e G z K X V) := by
  rw [gridWaveInput_moving,gridWaveRate_moving hb hl hd hk]
  refine GlobalTrace.sum _ fun p hp => ?_
  have hi := copies_mem.mp hp
  obtain ⟨L,hL⟩ := hL _ hi
  obtain ⟨C,hA⟩ := hA _ hi
  have hr : LipschitzOnWith L (fun t => rotate p.2 (X p.1 t)) (gridWindow b p.1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [(rotate p.2).isometry.dist_eq]
    exact hL.dist_le_mul s hs t ht
  exact fun s t _ => movingInput_trace hl (gridRadius_pos hb hd Q hi) (hk _ hi)
    (gridEdge_order hb _) ((hX _ hi).rotated (fun t _ => hV t) p.2) hr hA
    (fun _ ht => gridAmplitude_outside hb ht) s t


end CriticalNS.Scheme
