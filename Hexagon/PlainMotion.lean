module

public import Hexagon.PlainPlacement
public import Hexagon.GridWaveLayer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 普通网格实际运动。新旧之间保留两倍分离尺度，再按单倍间距调用旧核估计。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

open scoped NNReal Classical

variable {n N : ℕ} {c C d b l t : ℝ} {w : Fin n → SavedWave}
    {Z : Fin n → Velocity} {V : Velocity}
variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q M ℓ F H : ℝ} {u : ι → ℝ} {e G : ℝ → ℝ}
    {X X' : GridIndex J → ℝ → Vec}

def Motion (w : Fin n → SavedWave) (d : ℝ) (N : ℕ)
    (Q : ℝ) (u : ι → ℝ) (M : ℝ) (e G : ℝ → ℝ) (z : ↥J → OptionSpace ι)
    (V : Velocity) (ℓ : ℝ) (X : GridIndex J → ℝ → Vec) :=
  let b := B N n
  let l := L d γ₁ N n
  ∃ y : GridIndex J → Vec, (∀ i ∈ selectedOrbits z, ‖y i‖ ≤ ℓ) ∧
    (∀ i ∈ selectedOrbits z,
      X i (gridStart b i) = gridCenter l⁻¹ Q u b M e G z i (gridStart b i) + y i ∧
      CenterMotion l (gridWindow b i) V (gridAmplitude Q u b M e G z i) (gridDir z i) (X i)) ∧
    Cleared w d N z (separation b) (2*separation b) X ∧ (∀ t x, ‖V t x‖ ≤ b^(3/2:ℝ))

theorem Cleared.flow {y : GridIndex J → Vec} (hd : 0 < d)
    (h : Cleared w d N z (3*separation (B N n)) (3*separation (B N n))
      (fun i t => gridCenter (L d γ₁ N n)⁻¹ Q u (B N n) M e G z i t + y i))
    (hy : ∀ i ∈ selectedOrbits z, ‖y i‖ ≤ ℓ)
    (hA : ∀ i, ContinuousOn (gridAmplitude Q u (B N n) M e G z i) (gridWindow (B N n) i))
    (hV : ∀ p, Continuous (fun t => V t p)) (hs : ∀ t, SmoothSlice (V t))
    (hF : ∀ t x, ‖V t x‖ ≤ F) (hH : ∀ t x, ‖spatialGradient (1/L d γ₁ N n) (V t) x‖ ≤ H)
    (herr : 4*τ (B N n)/3*F ≤ separation (B N n)) :
    ∃ X, Motion w d N Q u M e G z V ℓ X := by
  let b := B N n
  let l := L d γ₁ N n
  have hb : 0 < b := B_pos N n
  have hl : 0 < l := L_pos hd γ₁ N n
  have hsolve (i : GridIndex J) :=
    exists_center_motion (V := V) (M := F) (K := ((1/l)*H).toNNReal * l.toNNReal)
      (gridEdge_order hb i) (hA i) (fun p => (hV p).continuousOn) (fun t _ => hF t)
      (fun t _ => lift_gradient_lipschitz hl (hs t) (hH t))
      (gridCenter l⁻¹ Q u b M e G z i (gridStart b i) + y i) (gridDir z i)
  choose X hinit hm using hsolve
  refine ⟨X,y,hy,fun i _ => ⟨hinit i,hm i⟩,h.perturb (D := separation b) hd ?_
    (by unfold b; linarith) (by unfold b; linarith),fun t x =>
      (hF t x).trans (grid_drift_speed (B_ge_one N n) herr)⟩
  intro t i hi
  exact ((hm i).drift_le (gridCenter_motion (hA i) l⁻¹) (hinit i)
    (fun s _ => hF s _) (mem_openOrbits.mp hi).2).trans
      (by unfold gridStop gridStart lowerEdge upperEdge b; linarith only [herr])

theorem Motion.motion (h : Motion w d N Q u M e G z V ℓ X) (i : GridIndex J)
    (hi : i ∈ selectedOrbits z) :
    CenterMotion (L d γ₁ N n) (gridWindow (B N n) i) V
      (gridAmplitude Q u (B N n) M e G z i) (gridDir z i) (X i) := by
  obtain ⟨_,_,hX,_⟩ := h
  exact (hX i hi).2

theorem Motion.speed (h : Motion w d N Q u M e G z V ℓ X) :
    ∀ t x, ‖V t x‖ ≤ (B N n)^(3/2:ℝ) := by
  obtain ⟨_,_,_,_,hV⟩ := h
  exact hV

theorem Motion.separated (h : Motion w d N Q u M e G z V ℓ X) (t : ℝ) :
    GridSeparated (L d γ₁ N n) (B N n) z X t := by
  obtain ⟨_,_,_,hc,_⟩ := h
  exact hc.1 t

theorem Motion.old_gap (h : Motion w d N Q u M e G z V ℓ X) (t : ℝ) :
    ∀ i ∈ openOrbits (B N n) z t, ∀ p ∈ active w d N t,
      L d γ₁ N n * (2*separation (B N n)) ≤
        flatDist (scaledWrap (L d γ₁ N n) (X i t)) (center w d N p t) := by
  obtain ⟨_,_,_,hc,_⟩ := h
  exact hc.2 t

theorem Motion.old_separated (h : Motion w d N Q u M e G z V ℓ X)
    (hvalid : Valid w d c C N) (hd : 0 < d) (hc : 0 < c) (hs : Short d C N)
    {v : Slice} (he : v = V t + smallField w d N t) :
    OldSeparatedAt d c C N n z X t v (V t) := by
  refine ⟨Rep w,narrow w d N t,Sigma.fst,radius w d N,amplitude w d N t,
    smoothing w,axis w,fun p => center w d N p t,hvalid.small hd hc hs t,he,?_⟩
  intro i hi p hp
  exact (mul_le_mul_of_nonneg_left (by linarith [separation_pos (B_pos N n)] :
    separation (B N n) ≤ 2*separation (B N n)) (L_pos hd γ₁ N n).le).trans
      (h.old_gap t i hi p (Finset.mem_filter.mp hp).1)

theorem Motion.displacement (h : Motion w d N Q u M e G z V ℓ X)
    (hA : ∀ i, ContinuousOn (gridAmplitude Q u (B N n) M e G z i) (gridWindow (B N n) i))
    (hF : ∀ t x, ‖V t x‖ ≤ F) {i : GridIndex J} (hi : i ∈ openOrbits (B N n) z t) :
    dist (gridCenter (1/L d γ₁ N n) Q u (B N n) M e G z i t) (X i t) ≤
      ℓ + 4*τ (B N n)/3*F := by
  obtain ⟨y,hy,hX,_⟩ := h
  obtain ⟨hi',ht⟩ := mem_openOrbits.mp hi
  obtain ⟨h₀,hx⟩ := hX i hi'
  rw [one_div]
  exact (gridCenter_displacement hx (hA i) h₀ (fun t _ => hF t _) ht).trans
    (add_le_add_left (hy i hi') _)

theorem eventual_motion (hd : 0 < d) (hc : 0 < c) (hC : 0 < C) (Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
      {u : ι → ℝ} {M ℓ : ℝ} {e G : ℝ → ℝ} {V : Velocity}
      {w : Fin n → SavedWave} {Z : Fin n → Velocity},
    let b := B N n
    History w Z d c C N V →
    Continuous (Function.uncurry V) → (∀ t, SmoothSlice (V t)) → (∀ t, divergenceX (V t) = 0) →
    η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ → (∀ k, 0 < u k) → 0 < M → (∀ s, G s ≤ 10) →
    (∀ i, ContinuousOn (gridAmplitude Q u b M e G z i) (gridWindow b i)) →
    ∃ X, Motion w d N Q u M e G z (drift w Z d N) ℓ X := by
  have hv := wideValue_pos hc hC
  filter_upwards [eventual_place (c := c) hd hC Q, eventual_short hd hC,
    eventual_grid_drift Pace.cubic (by positivity : 0 ≤ 1 + wideValue c C)] with N hp hs hd'
  intro n ι J z u M ℓ e G V w Z b hh hcont hsm hdiv hℓ hℓ' hu hm hG hA
  obtain ⟨y,hy,hclear⟩ := hp n hh.valid hℓ hℓ' hu hm hG hA
  obtain ⟨ht,hv,hF,hH⟩ := hh.drift_good hd hc hC hs hcont hsm hdiv
  exact hclear.flow hd hy hA ht (fun t => (hv t).1) hF hH (hd' n)

end Hexagon.Positive.Plain
