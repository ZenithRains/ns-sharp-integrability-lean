module

public import Hexagon.PriorCenters
public import Hexagon.OldGridInteraction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 统一保留先前各代在当前归一化坐标中的半径、振幅和副本。分核用固定半径，逐时估计只对活跃副本计数。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}

namespace Prior
variable {w : Fin n → SavedWave} {p : Copy w}

def repOf (p : Copy w) : Rep w := ⟨p.1,p.2.1⟩

def ratio (d g : ℝ) (N n j : ℕ) :=
  clockRatio (B N j) (B N n) (L d g N j) (L d g N n)

def factor (d g : ℝ) (N n j : ℕ) :=
  U (B N j) (L d g N j) / U (B N n) (L d g N n)

def currentRadius (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (p : Copy w) :=
  L d g N p.1 / L d g N n * (w p.1).radius Q (B N p.1) p.2.1

def currentAmplitude (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) (p : Copy w) :=
  factor d g N n p.1 * (w p.1).amp Q (B N p.1) p.2.1 (ratio d g N n p.1*t)

def currentAxis (w : Fin n → SavedWave) (p : Copy w) :=
  gridCopyDir (w p.1).z p.2

def currentKernel (w : Fin n → SavedWave) (p : Copy w) := (w p.1).K

def currentCenter (w : Fin n → SavedWave) (d g : ℝ) (N : ℕ) (t : ℝ) (p : Copy w) :=
  act p.2.2 (centers w d g N (repOf p) t)

def contribution (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) (p : Copy w) :=
  currentAmplitude w Q d g N t p • profile (L d g N n) (currentRadius w Q d g N p)
    (currentKernel w p) (currentAxis w p) (currentCenter w d g N t p)

def live (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) (j : Fin n) :=
  let v := w j
  copies (activeOrbits Q v.d (B N j) v.m₀ v.e v.G v.z (ratio d g N n j*t))

def active (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) :=
  Finset.univ.sigma (live w Q d g N t)

def narrow (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) :=
  (active w Q d g N t).filter (fun p => currentRadius w Q d g N p < B N n ^ (-(9/20:ℝ)))

def wide (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) :=
  (active w Q d g N t).filter (fun p => B N n ^ (-(9/20:ℝ)) ≤ currentRadius w Q d g N p)

def smallField (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) : Slice :=
  ∑ p ∈ narrow w Q d g N t, contribution w Q d g N t p

def broadField (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) : Slice :=
  ∑ p ∈ wide w Q d g N t, contribution w Q d g N t p

theorem mem_active : p ∈ active w Q d g N t ↔ p.2 ∈ live w Q d g N t p.1 :=
  Finset.mem_sigma.trans (and_iff_right (Finset.mem_univ _))

theorem active_mem (hp : p ∈ active w Q d g N t) :
    p.2.1 ∈ (w p.1).reps ∧ ratio d g N n p.1*t ∈ gridWindow (B N p.1) p.2.1 :=
  mem_openOrbits.mp (mem_activeOrbits.mp (copies_mem.mp (mem_active.mp hp))).1

theorem sigma_fiber_bound {ι : Type} [DecidableEq ι] [Fintype ι] {κ : ι → Type} {v : ∀ j, Finset (κ j)}
    {I : Finset (Sigma κ)} (h : I ⊆ Finset.univ.sigma v) (j : ι) :
    (I.filter (fun p => p.1 = j)).card ≤ (v j).card := by
  let f : κ j ↪ Sigma κ := ⟨fun p => ⟨j,p⟩,fun a b => by simp⟩
  have hs : I.filter (fun p => p.1 = j) ⊆ (v j).map f := by
    rintro ⟨k,p⟩ hp
    obtain ⟨hp,hk⟩ := Finset.mem_filter.mp hp
    change k = j at hk
    subst k
    exact Finset.mem_map.mpr ⟨p,(Finset.mem_sigma.mp (h hp)).2,rfl⟩
  exact (Finset.card_le_card hs).trans_eq (Finset.card_map _)

theorem active_level_card {I : Finset (Copy w)} (h : I ⊆ active w Q d g N t) (j : Fin n) :
    (I.filter (fun p => p.1 = j)).card ≤ 48 :=
  (sigma_fiber_bound (v := live w Q d g N t) h j).trans (activeCopies_card (B_pos N j))

theorem wave_split (w : Fin n → SavedWave) (Q : ℝ) (hd : 0 < d) (g : ℝ) (N : ℕ) (t : ℝ) :
    (∑ j : Fin n, factor d g N n j • (w j).wave Q (B N j) (L d g N j)
      (ratio d g N n j*t)) = broadField w Q d g N t + smallField w Q d g N t := by
  have hs : (∑ p ∈ active w Q d g N t, contribution w Q d g N t p) =
      broadField w Q d g N t + smallField w Q d g N t := by
    rw [broadField,smallField,wide,narrow,← Finset.sum_filter_add_sum_filter_not
      (active w Q d g N t) (fun p => B N n ^ (-(9/20:ℝ)) ≤ currentRadius w Q d g N p)
      (contribution w Q d g N t)]
    simp only [not_le]
  rw [← hs,active,Finset.sum_sigma]
  exact Finset.sum_congr rfl (fun j _ => old_gridWave (L_pos hd g N n) (B_pos N j) _)

end Prior


end Hexagon.Positive
