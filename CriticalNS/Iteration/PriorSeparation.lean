module

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.PriorBroad
public import CriticalNS.Iteration.GridAdvance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 将轨道避让限制到每个时刻真正参与远场估计的旧脉冲。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}
variable {ι : Type} {z : ↥J → OptionSpace ι} {e G E : ℝ → ℝ}
    {D a c ℓ M : ℝ} {u : ι → ℝ} {V : Velocity} {w : Fin n → SavedWave}

variable {X : GridIndex J → ℝ → Vec}

namespace Prior

theorem Motion.clear_active {pace : Pace} (h : Motion pace w d g N Q u M e G z V ℓ X)
    (hd : 0 < d) {p : GridCopy J} (hp : p ∈ copies (openOrbits (pace.B N n) z t))
    {j : Copy w} (hj : j ∈ active pace w Q d g N t) :
    pace.L d g N n * separation (pace.B N n) ≤
      flatDist (gridCopyPos (pace.L d g N n) X t p) (currentCenter pace w d g N t j) := by
  obtain ⟨_,_,_,hc⟩ := h
  obtain ⟨hi,ht⟩ := mem_openOrbits.mp (copies_mem.mp hp)
  obtain ⟨hrep,hwin⟩ := active_mem (pace := pace) hj
  have ha : repOf j ∈ all w := mem_all.mpr hrep
  have ho : t ∈ tickWindow (space pace d g N n j.1) j.2.1.1.val :=
    (priorWindow_iff (j := j.2.1) (pace.B_pos N j.1) (pace.B_pos N n)
      (pace.L_pos hd g N j.1) (pace.L_pos hd g N n)).mpr hwin
  obtain ⟨hmem,hI⟩ := mem_meetings (pace := pace) (N := N) (d := d) (g := g) ha ht ho
  exact hc.2.2 p.1 hi (repOf j) hmem t hI p.2 j.2.2

theorem Motion.prior_separated {pace : Pace} (h : Motion pace w d γ₁ N Q u M e G z V ℓ X)
    (hw : Valid pace w Q d γ₁ N) (hd : 0 < d) {v : Slice}
    (he : v = V t + smallField pace w Q d γ₁ N t) :
    PriorSeparatedAt pace d Q N n z X t v (V t) :=
  ⟨Copy w, narrow pace w Q d γ₁ N t, Sigma.fst, currentRadius pace w Q d γ₁ N,
    currentAmplitude pace w Q d γ₁ N t, currentKernel w, currentAxis w,
    currentCenter pace w d γ₁ N t, hw.small hd t, he,
    fun _ hp _ hi => h.clear_active hd hp (Finset.mem_filter.mp hi).1⟩

end Prior

end CriticalNS.Scheme
