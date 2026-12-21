module

public import Hexagon.PlainHistory
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 历史波在当前单位中的实际振幅、半径和路径。窄核与宽核按当前物理半径分组。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

open scoped NNReal Classical

variable {n N : ℕ} {c C d b l t : ℝ} {w : Fin n → SavedWave}
    {Z : Fin n → Velocity} {V : Velocity}

abbrev Rep (w : Fin n → SavedWave) := Σ j : Fin n, (w j).Index

def scaledTime (d : ℝ) (N n j : ℕ) (t : ℝ) := Prior.ratio Pace.cubic d γ₁ N n j * t

def radius (w : Fin n → SavedWave) (d : ℝ) (N : ℕ) (p : Rep w) :=
  L d γ₁ N p.1 / L d γ₁ N n * (w p.1).radius p.2

def amplitude (w : Fin n → SavedWave) (d : ℝ) (N : ℕ) (t : ℝ) (p : Rep w) :=
  Prior.factor Pace.cubic d γ₁ N n p.1 * (w p.1).amp p.2 (scaledTime d N n p.1 t)

def center (w : Fin n → SavedWave) (d : ℝ) (N : ℕ) (p : Rep w) (t : ℝ) :=
  (w p.1).path p.2 (scaledTime d N n p.1 t)

def axis (w : Fin n → SavedWave) (p : Rep w) := (w p.1).axis p.2

def smoothing (w : Fin n → SavedWave) (p : Rep w) := (w p.1).K p.2

def contribution (w : Fin n → SavedWave) (d : ℝ) (N : ℕ) (t : ℝ) (p : Rep w) :=
  amplitude w d N t p • profile (L d γ₁ N n) (radius w d N p)
    (smoothing w p) (axis w p) (center w d N p t)

def active (w : Fin n → SavedWave) (d : ℝ) (N : ℕ) (t : ℝ) :=
  Finset.univ.sigma fun j : Fin n => (w j).live (B N j) (scaledTime d N n j t)

def narrow (w : Fin n → SavedWave) (d : ℝ) (N : ℕ) (t : ℝ) :=
  (active w d N t).filter (fun p => radius w d N p < B N n ^ (-(9/20:ℝ)))

def wide (w : Fin n → SavedWave) (d : ℝ) (N : ℕ) (t : ℝ) :=
  (active w d N t).filter (fun p => B N n ^ (-(9/20:ℝ)) ≤ radius w d N p)

def smallField (w : Fin n → SavedWave) (d : ℝ) (N : ℕ) (t : ℝ) : Slice :=
  ∑ p ∈ narrow w d N t, contribution w d N t p

def broadField (w : Fin n → SavedWave) (d : ℝ) (N : ℕ) (t : ℝ) : Slice :=
  ∑ p ∈ wide w d N t, contribution w d N t p

theorem mem_active {p : Rep w} :
    p ∈ active w d N t ↔ scaledTime d N n p.1 t ∈ (w p.1).window (B N p.1) p.2 := by
  rw [active,Finset.mem_sigma,and_iff_right (Finset.mem_univ _),SavedWave.mem_live (B_pos N _)]

theorem level_card {I : Finset (Rep w)} (h : I ⊆ active w d N t) (j : Fin n) :
    (I.filter (fun p => p.1 = j)).card ≤ 96 :=
  (Prior.sigma_fiber_bound (v := fun j => (w j).live (B N j) (scaledTime d N n j t))
    h j).trans ((w j).live_card _ _)

theorem contribution_eq (w : Fin n → SavedWave) (hd : 0 < d) (N : ℕ) (t : ℝ) (p : Rep w) :
    contribution w d N t p = Prior.factor Pace.cubic d γ₁ N n p.1 •
      (w p.1).stroke (L d γ₁ N p.1) p.2 (scaledTime d N n p.1 t) := by
  rw [contribution,amplitude,radius,old_profile (L_pos hd γ₁ N n),SavedWave.stroke,smul_smul]
  rfl

theorem wave_split (w : Fin n → SavedWave) (hd : 0 < d) (N : ℕ) (t : ℝ) :
    (∑ j : Fin n, Prior.factor Pace.cubic d γ₁ N n j • (w j).wave (B N j) (L d γ₁ N j)
      (scaledTime d N n j t)) = broadField w d N t + smallField w d N t := by
  have h := Finset.sum_filter_add_sum_filter_not (active w d N t)
    (fun p => B N n ^ (-(9/20:ℝ)) ≤ radius w d N p) (contribution w d N t)
  simp only [not_le] at h
  rw [broadField,smallField,wide,narrow,h,active,Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [SavedWave.wave,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (contribution_eq w hd N t ⟨j,i⟩).symm

theorem Valid.small_continuous (h : Valid w d c C N) (hd : 0 < d)
    (hc : 0 < c) (hC : 0 < C) (hs : Short d C N) (x : Torus) :
    Continuous (fun t => smallField w d N t x) := by
  let P (p : Rep w) := radius w d N p < B N n ^ (-(9/20:ℝ))
  have he (t : ℝ) : smallField w d N t x =
      ∑ j : Fin n, Prior.factor Pace.cubic d γ₁ N n j •
        ∑ i ∈ ((w j).live (B N j) (scaledTime d N n j t)).filter (fun i => P ⟨j,i⟩),
          (w j).stroke (L d γ₁ N j) i (scaledTime d N n j t) x := by
    rw [smallField,narrow,Finset.sum_apply,Finset.sum_filter,active,Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum,Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [contribution_eq w hd]
    rfl
  simp_rw [he]
  refine continuous_finsetSum _ fun j _ => ?_
  have ht : Continuous (scaledTime d N n j) := continuous_const.mul continuous_id
  have hw := (h j).live_continuous (B_ge_one N j) (L_pos hd _ _ _) hc hC (hs j) x
    (fun i => P ⟨j,i⟩)
  exact (hw.comp ht).const_smul (Prior.factor Pace.cubic d γ₁ N n j)

end Hexagon.Positive.Plain
