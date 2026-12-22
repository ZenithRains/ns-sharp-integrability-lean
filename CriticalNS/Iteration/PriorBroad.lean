module

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.SavedOrbit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 宽核按整窗选取，以不随时间变化的轨道族表示。每个代表与完整旋转副本同时纳入，从而保持漂移的等变性。 -/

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

def broadReps (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) :=
  (all w).filter (fun j => pace.B N n ^ (-(9/20:ℝ)) ≤
    pace.L d g N j.1 / pace.L d g N n * (w j.1).radius Q (pace.B N j.1) j.2)

def orbitValue (w : Fin n → SavedWave) (Q d g : ℝ) (N : ℕ) (t : ℝ) (j : Rep w) :=
  factor pace d g N n j.1 • (w j.1).stroke Q (pace.B N j.1) (pace.L d g N j.1) j.2
    (ratio pace d g N n j.1 * t)

theorem orbit_expand (w : Fin n → SavedWave) (Q : ℝ) (hd : 0 < d) (g : ℝ)
    (N : ℕ) (t : ℝ) (j : Fin n) (i : GridIndex (w j).cells) :
    (∑ a : Gamma, contribution pace w Q d g N t ⟨j,i,a⟩) = orbitValue pace w Q d g N t ⟨j,i⟩ := by
  funext x
  simp only [contribution,currentAmplitude,currentRadius,currentKernel,currentAxis,currentCenter,
    orbitValue,repOf,centers,SavedWave.position,SavedWave.stroke,Pi.smul_apply,pulseOrbit,
    Finset.sum_apply,Finset.smul_sum,smul_smul,prior_profile (pace.L_pos hd g N n)]
  rfl

theorem broad_eq (w : Fin n → SavedWave) (Q : ℝ) (hd : 0 < d) (g : ℝ) (N : ℕ) (t : ℝ) :
    broadField pace w Q d g N t = ∑ j ∈ broadReps pace w Q d g N, orbitValue pace w Q d g N t j := by
  classical
  rw [broadField,wide,Finset.sum_filter,active,Finset.sum_sigma,broadReps,Finset.sum_filter,
    all,Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [live,copies,Finset.sum_product]
  let S := fun i : GridIndex (w j).cells => pace.B N n ^ (-(9/20:ℝ)) ≤
    pace.L d g N j / pace.L d g N n * (w j).radius Q (pace.B N j) i
  let I := activeOrbits Q (w j).d (pace.B N j) (w j).m₀ (w j).e (w j).G (w j).z (ratio pace d g N n j*t)
  have hI : I ⊆ (w j).reps := fun i hi => (mem_openOrbits.mp (activeOrbits_subset hi)).1
  rw [← Finset.sum_subset hI (f := fun i => if S i then orbitValue pace w Q d g N t ⟨j,i⟩ else 0)
    (fun i _ hi => by simp [orbitValue,SavedWave.stroke_inactive (pace.B_pos N j) hi])]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : S i
  · have hh (a : Gamma) : pace.B N n ^ (-(9/20:ℝ)) ≤ currentRadius pace w Q d g N ⟨j,i,a⟩ := h
    simp only [hh,ite_true,ite_eq_left h]
    exact orbit_expand (pace := pace) w Q hd g N t j i
  have hh (a : Gamma) : ¬pace.B N n ^ (-(9/20:ℝ)) ≤ currentRadius pace w Q d g N ⟨j,i,a⟩ := h
  simp only [hh,ite_false,ite_eq_right h,Finset.sum_const_zero]

end Prior


namespace Prior
variable {w : Fin n → SavedWave}

theorem Valid.broad_continuous {pace : Pace} (h : Valid pace w Q d g N) (hd : 0 < d) (x : Torus) :
    Continuous (fun t => broadField pace w Q d g N t x) := by
  simp only [broad_eq (pace := pace) w Q hd g N,Finset.sum_apply]
  refine continuous_finsetSum _ (fun j hj => ?_)
  have hs := mem_all.mp (Finset.mem_filter.mp hj).1
  have hc := (h j.1).stroke_continuous (pace.B_pos N _) (pace.L_pos hd g N _) hs x
  exact (hc.comp (continuous_const.mul continuous_id)).const_smul _

theorem Valid.broad_equivariant {pace : Pace} (h : Valid pace w Q d g N) (hd : 0 < d) (t : ℝ) :
    Equivariant (broadField pace w Q d g N t) := by
  rw [broad_eq (pace := pace) w Q hd g N,equivariant_iff_push]
  intro a
  rw [push_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hs := mem_all.mp (Finset.mem_filter.mp hj).1
  exact (equivariant_iff_push _).mp (equivariant_scale
    ((h j.1).representative (pace.B_pos N _) (pace.L_pos hd g N _) hs _) _) a

end Prior


end CriticalNS.Scheme
