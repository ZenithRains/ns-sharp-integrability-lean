module

public import Hexagon.PriorBroad
public import Hexagon.GridAdvance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 将轨道避让限制到每个时刻真正参与远场估计的旧脉冲。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}
variable {ι : Type} {z : ↥J → OptionSpace ι} {e G E : ℝ → ℝ}
    {D a c ℓ M : ℝ} {u : ι → ℝ} {V : Velocity} {w : Fin n → SavedWave}

variable {X : GridIndex J → ℝ → Vec}

namespace Prior

theorem Motion.clear_active (h : Motion w d g N Q u M e G z V ℓ X)
    (hd : 0 < d) {p : GridCopy J} (hp : p ∈ copies (openOrbits (B N n) z t))
    {j : Copy w} (hj : j ∈ active w Q d g N t) :
    L d g N n * separation (B N n) ≤
      flatDist (gridCopyPos (L d g N n) X t p) (currentCenter w d g N t j) := by
  obtain ⟨_,_,_,hc⟩ := h
  obtain ⟨hi,ht⟩ := mem_openOrbits.mp (copies_mem.mp hp)
  obtain ⟨hrep,hwin⟩ := active_mem hj
  have ha : repOf j ∈ all w := mem_all.mpr hrep
  have ho : t ∈ tickWindow (space d g N n j.1) j.2.1.1.val :=
    (oldWindow_iff (j := j.2.1) (B_pos N j.1) (B_pos N n)
      (L_pos hd g N j.1) (L_pos hd g N n)).mpr hwin
  obtain ⟨hmem,hI⟩ := mem_meetings (N := N) (d := d) (g := g) ha ht ho
  exact hc.2.2 p.1 hi (repOf j) hmem t hI p.2 j.2.2

theorem Motion.old_separated (h : Motion w d γ₁ N Q u M e G z V ℓ X)
    (hw : Valid w Q d γ₁ N) (hd : 0 < d) {v : Slice}
    (he : v = V t + smallField w Q d γ₁ N t) :
    OldSeparatedAt d Q N n z X t v (V t) :=
  ⟨Copy w, narrow w Q d γ₁ N t, Sigma.fst, currentRadius w Q d γ₁ N,
    currentAmplitude w Q d γ₁ N t, currentKernel w, currentAxis w,
    currentCenter w d γ₁ N t, hw.small hd t, he,
    fun _ hp _ hi => h.clear_active hd hp (Finset.mem_filter.mp hi).1⟩

end Prior

end Hexagon.Positive
