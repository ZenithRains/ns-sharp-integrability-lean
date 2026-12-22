module

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.PriorCenters
public import CriticalNS.Iteration.PriorGridInteraction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 统一保留先前各代在当前归一化坐标中的半径、振幅和副本。分核用固定半径，逐时估计只对活跃副本计数。 -/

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

namespace Prior
variable {w : Fin n → SavedWave} {p : Copy w}

def repOf (p : Copy w) : Rep w := ⟨p.1,p.2.1⟩

def ratio (d g : ℝ) (N n j : ℕ) :=
  clockRatio (pace.B N j) (pace.B N n) (pace.L d g N j) (pace.L d g N n)

def factor (d g : ℝ) (N n j : ℕ) :=
  U (pace.B N j) (pace.L d g N j) / U (pace.B N n) (pace.L d g N n)

def currentRadius (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (p : Copy w) :=
  pace.L d g N p.1 / pace.L d g N n * (w p.1).radius Q (pace.B N p.1) p.2.1

def currentAmplitude (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) (p : Copy w) :=
  factor pace d g N n p.1 * (w p.1).amp Q (pace.B N p.1) p.2.1 (ratio pace d g N n p.1*t)

def currentAxis (w : Fin n → SavedWave) (p : Copy w) :=
  gridCopyDir (w p.1).z p.2

def currentKernel (w : Fin n → SavedWave) (p : Copy w) := (w p.1).K

def currentCenter (w : Fin n → SavedWave) (d g : ℝ) (N : ℕ) (t : ℝ) (p : Copy w) :=
  act p.2.2 (centers pace w d g N (repOf p) t)

def contribution (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) (p : Copy w) :=
  currentAmplitude pace w Q d g N t p • profile (pace.L d g N n) (currentRadius pace w Q d g N p)
    (currentKernel w p) (currentAxis w p) (currentCenter pace w d g N t p)

def live (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) (j : Fin n) :=
  let v := w j
  copies (activeOrbits Q v.d (pace.B N j) v.m₀ v.e v.G v.z (ratio pace d g N n j*t))

def active (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) :=
  Finset.univ.sigma (live pace w Q d g N t)

def narrow (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) :=
  (active pace w Q d g N t).filter (fun p => currentRadius pace w Q d g N p < pace.B N n ^ (-(9/20:ℝ)))

def wide (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) :=
  (active pace w Q d g N t).filter (fun p => pace.B N n ^ (-(9/20:ℝ)) ≤ currentRadius pace w Q d g N p)

def smallField (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) : Slice :=
  ∑ p ∈ narrow pace w Q d g N t, contribution pace w Q d g N t p

def broadField (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) : Slice :=
  ∑ p ∈ wide pace w Q d g N t, contribution pace w Q d g N t p

theorem mem_active : p ∈ active pace w Q d g N t ↔ p.2 ∈ live pace w Q d g N t p.1 :=
  Finset.mem_sigma.trans (and_iff_right (Finset.mem_univ _))

theorem active_mem (hp : p ∈ active pace w Q d g N t) :
    p.2.1 ∈ (w p.1).reps ∧ ratio pace d g N n p.1*t ∈ gridWindow (pace.B N p.1) p.2.1 :=
  mem_openOrbits.mp (mem_activeOrbits.mp (copies_mem.mp ((mem_active pace).mp hp))).1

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

theorem active_level_card {I : Finset (Copy w)} (h : I ⊆ active pace w Q d g N t) (j : Fin n) :
    (I.filter (fun p => p.1 = j)).card ≤ 48 :=
  (sigma_fiber_bound (v := live pace w Q d g N t) h j).trans (activeCopies_card (pace.B_pos N j))

theorem wave_split (w : Fin n → SavedWave) (Q : ℝ) (hd : 0 < d) (g : ℝ) (N : ℕ) (t : ℝ) :
    (∑ j : Fin n, factor pace d g N n j • (w j).wave Q (pace.B N j) (pace.L d g N j)
      (ratio pace d g N n j*t)) = broadField pace w Q d g N t + smallField pace w Q d g N t := by
  have hs : (∑ p ∈ active pace w Q d g N t, contribution pace w Q d g N t p) =
      broadField pace w Q d g N t + smallField pace w Q d g N t := by
    rw [broadField,smallField,wide,narrow,← Finset.sum_filter_add_sum_filter_not
      (active pace w Q d g N t) (fun p => pace.B N n ^ (-(9/20:ℝ)) ≤ currentRadius pace w Q d g N p)
      (contribution pace w Q d g N t)]
    simp only [not_le]
  rw [← hs,active,Finset.sum_sigma]
  exact Finset.sum_congr rfl (fun j _ => prior_gridWave (pace.L_pos hd g N n) (pace.B_pos N j) _)

end Prior


end CriticalNS.Scheme
