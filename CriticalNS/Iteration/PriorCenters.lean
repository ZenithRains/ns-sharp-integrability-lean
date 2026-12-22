module

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.PriorAnchor
public import CriticalNS.Iteration.GridModulation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 在同时安放之后解中心方程。以旧场的速度控制漂移，空间梯度只用于解的存在唯一性。 -/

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

theorem lift_gradient_lipschitz {v : Slice} {C : ℝ} (hl : 0 < l) (hs : SmoothSlice v)
    (h : ∀ x, ‖spatialGradient (1/l) v x‖ ≤ C) :
    LipschitzWith (((1/l)*C).toNNReal * l.toNNReal) (fun x => v (scaledWrap l x)) := by
  refine Rotations.scaled_lipschitz hl ?_
  intro p q
  have hC := (norm_nonneg _).trans (h 0)
  rw [Real.coe_toNNReal _ (by positivity),dist_comm,dist_eq_norm]
  exact gradient_lipschitz (one_div_pos.mpr hl) hs h p q

def Prior.Motion (w : Fin n → SavedWave) (d g : ℝ) (N : ℕ)
    (Q : ℝ) (u : ι → ℝ) (M : ℝ) (e G : ℝ → ℝ) (z : ↥J → OptionSpace ι)
    (V : Velocity) (ℓ : ℝ) (X : GridIndex J → ℝ → Vec) :=
  let b := pace.B N n
  let l := pace.L d g N n
  ∃ y : GridIndex J → Vec, (∀ i ∈ selectedOrbits z, ‖y i‖ ≤ ℓ) ∧
    (∀ i ∈ selectedOrbits z,
      X i (gridStart b i) = gridCenter l⁻¹ Q u b M e G z i (gridStart b i) + y i ∧
      CenterMotion l (gridWindow b i) V (gridAmplitude Q u b M e G z i) (gridDir z i) (X i)) ∧
    Prior.Cleared pace w d g N (selectedOrbits z) (separation b) X

namespace Prior

variable {X : GridIndex J → ℝ → Vec} {F H : ℝ}

theorem CanPlace.flow {pace : Pace} (hd : 0 < d)
    (h : CanPlace pace w d g N (selectedOrbits z) ℓ (3*separation (pace.B N n))
      (gridCenter (pace.L d g N n)⁻¹ Q u (pace.B N n) M e G z))
    (hA : ∀ i, ContinuousOn (gridAmplitude Q u (pace.B N n) M e G z i) (gridWindow (pace.B N n) i))
    (hV : ∀ p, Continuous (fun t => V t p)) (hs : ∀ t, SmoothSlice (V t))
    (hF : ∀ t x, ‖V t x‖ ≤ F)
    (hH : ∀ t x, ‖spatialGradient (1/pace.L d g N n) (V t) x‖ ≤ H)
    (herr : 4*τ (pace.B N n)/3*F ≤ separation (pace.B N n)) :
    ∃ X, Motion pace w d g N Q u M e G z V ℓ X := by
  let b := pace.B N n
  let l := pace.L d g N n
  have hb : 0 < b := pace.B_pos N n
  have hl : 0 < l := pace.L_pos hd g N n
  have hp := separation_pos hb
  obtain ⟨y,hy,hclear⟩ := h
  unfold Cleared at hclear
  dsimp only at hclear
  obtain ⟨X,hX,ha⟩ := FamilyApart.exists_centers (V := V)
    (X₀ := gridCenter l⁻¹ Q u b M e G z) (y := y) (a := gridStart b) (b := gridStop b)
    (A := gridAmplitude Q u b M e G z) (ξ := gridDir z)
    (M := fun _ => F) (K := fun _ => ((1/l)*H).toNNReal * l.toNNReal)
    (Dnew := 3*separation b) (Dold := 3*separation b)
    (dnew := separation b) (dold := separation b) (e := separation b)
    hclear hl (fun i _ => gridEdge_order hb i)
    (fun _ _ _ _ _ ht => ((mem_meeting pace).mp ht).1)
    (fun i _ => gridCenter_motion (hA i) l⁻¹) (fun i _ => hA i)
    (fun _ _ p => (hV p).continuousOn) (fun _ _ t _ => hF t)
    (fun _ _ t _ => lift_gradient_lipschitz hl (hs t) (hH t))
    (fun i _ => by unfold gridStop gridStart lowerEdge upperEdge; unfold b; linarith)
    (by linarith) (by linarith)
  exact ⟨X,y,hy,hX,ha⟩

theorem Motion.separated {pace : Pace} (h : Motion pace w d g N Q u M e G z V ℓ X) (t : ℝ) :
    GridSeparated (pace.L d g N n) (pace.B N n) z X t := by
  obtain ⟨_,_,_,hc⟩ := h
  exact gridSeparated_of_placement hc t

theorem Motion.displacement {pace : Pace} (h : Motion pace w d g N Q u M e G z V ℓ X)
    (hA : ∀ i, ContinuousOn (gridAmplitude Q u (pace.B N n) M e G z i) (gridWindow (pace.B N n) i))
    (hF : ∀ t x, ‖V t x‖ ≤ F) {i : GridIndex J} (hi : i ∈ openOrbits (pace.B N n) z t) :
    dist (gridCenter (1/pace.L d g N n) Q u (pace.B N n) M e G z i t) (X i t) ≤
      ℓ + 4*τ (pace.B N n)/3*F := by
  obtain ⟨y,hy,hX,_⟩ := h
  obtain ⟨hi',ht⟩ := mem_openOrbits.mp hi
  obtain ⟨h₀,hx⟩ := hX i hi'
  rw [one_div]
  exact (gridCenter_displacement hx (hA i) h₀ (fun t _ => hF t _) ht).trans
    (add_le_add_left (hy i hi') _)

end Prior


end CriticalNS.Scheme
