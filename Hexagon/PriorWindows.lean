module

public import Hexagon.OldWindow
public import Hexagon.OrbitFlow
public import Hexagon.PlacementScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 每一层每格至多两个代表。对新窗只数相交的旧全窗，无需事先按半径或振幅筛选。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale Pulse Radial Hill Directions ChoiceSpace
open scoped NNReal ENNReal
variable {n N : ℕ} {Q d g b l t : ℝ} {J : Finset ℤ}

theorem cell_multiplicity (I : Finset (GridIndex J)) (v : ℤ) :
    (I.filter (fun j => j.1.val = v)).card ≤ 2 := by
  classical
  rw [show 2 = (Finset.univ : Finset Bool).card by simp]
  apply Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _)
  intro i hi j hj hij
  exact Prod.ext (Subtype.ext ((Finset.mem_filter.mp hi).2.trans
    (Finset.mem_filter.mp hj).2.symm)) hij

theorem grid_neighbors (I : Finset (GridIndex J)) (hb : 0 < b) {i} (hi : i ∈ I) :
    (neighbors I (gridWindow b) i).card ≤ 5 := by
  refine neighbors_card_le_five (fun j => j.1.val) (base := 0) (τ_pos hb)
    (cell_multiplicity I) ?_ hi
  intro j _ t ht
  rw [zero_add]
  exact mem_tickWindow.mp ht

namespace Prior

variable (w : Fin n → SavedWave)

abbrev Rep := Σ j : Fin n, GridIndex (w j).cells
abbrev Copy := Σ j : Fin n, GridCopy (w j).cells

def all : Finset (Rep w) := Finset.univ.sigma (fun j => (w j).reps)

def space (d g : ℝ) (N n j : ℕ) :=
  oldSpacing (B N j) (B N n) (L d g N j) (L d g N n)

def centers (d g : ℝ) (N : ℕ) (j : Rep w) :=
  (w j.1).position (B N j.1) (B N n) (L d g N j.1) (L d g N n) j.2

def start (d g : ℝ) (N : ℕ) (j : Rep w) :=
  space d g N n j.1 * j.2.1.val - 2*space d g N n j.1 / 3

def stop (d g : ℝ) (N : ℕ) (j : Rep w) :=
  space d g N n j.1 * j.2.1.val + 2*space d g N n j.1 / 3

def lower (d g : ℝ) (N : ℕ) (i : GridIndex J) (j : Rep w) :=
  max (gridStart (B N n) i) (start w d g N j)

def upper (d g : ℝ) (N : ℕ) (i : GridIndex J) (j : Rep w) :=
  min (gridStop (B N n) i) (stop w d g N j)

def meetings (d g : ℝ) (N : ℕ) (i : GridIndex J) :=
  (all w).filter (fun j => lower w d g N i j ≤ upper w d g N i j)

def Valid (Q d g : ℝ) (N : ℕ) : Prop :=
  ∀ j, (w j).Valid Q (B N j) (L d g N j)

variable {w} {i : GridIndex J} {j : Rep w}

theorem mem_all : j ∈ all w ↔ j.2 ∈ (w j.1).reps := by simp [all]

theorem space_ge (hd : 0 < d) (hg : 0 ≤ g) {j : ℕ} (hj : j ≤ n) :
    τ (B N n) ≤ space d g N n j :=
  (oldSpacing_exact (B_pos N j) (B_monotone N hj) (L_pos hd g N n)
    (L_antitone hd hg N hj)).2

theorem meeting_edges (hj : j ∈ meetings w d g N i) :
    lower w d g N i j ≤ upper w d g N i j := (Finset.mem_filter.mp hj).2

theorem mem_meeting :
    t ∈ Icc (lower w d g N i j) (upper w d g N i j) ↔
      t ∈ gridWindow (B N n) i ∧ t ∈ tickWindow (space d g N n j.1) j.2.1.val := by
  change t ∈ Icc (max _ (start w d g N j)) (min _ (stop w d g N j)) ↔
    _ ∧ t ∈ Icc (start w d g N j) (stop w d g N j)
  rw [← Icc_inter_Icc]
  rfl

theorem mem_meetings (hj : j ∈ all w) (hi : t ∈ gridWindow (B N n) i)
    (ht : t ∈ tickWindow (space d g N n j.1) j.2.1.val) :
    j ∈ meetings w d g N i ∧ t ∈ Icc (lower w d g N i j) (upper w d g N i j) := by
  have hm := (mem_meeting (j := j) (i := i)).mpr ⟨hi,ht⟩
  exact ⟨Finset.mem_filter.mpr ⟨hj,hm.1.trans hm.2⟩,hm⟩

end Prior


namespace Prior
variable {w : Fin n → SavedWave} {i : GridIndex J} {j : Rep w}

theorem level_cell_card (A : Finset (Rep w)) (k : ℕ) (v : ℤ) :
    ((A.filter (fun j => j.1.val = k)).filter (fun j => j.2.1.val = v)).card ≤ 2 := by
  classical
  rw [show 2 = (Finset.univ : Finset Bool).card by simp]
  apply Finset.card_le_card_of_injOn (fun j => j.2.2) (fun _ _ => Finset.mem_univ _)
  rintro ⟨i,x,p⟩ hi ⟨j,y,q⟩ hj hij
  obtain ⟨hi',hx⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj',hy⟩ := Finset.mem_filter.mp hj
  have he : i = j := Fin.ext ((Finset.mem_filter.mp hi').2.trans
    (Finset.mem_filter.mp hj').2.symm)
  subst j
  have : x = y := Subtype.ext (hx.trans hy.symm)
  subst y
  change p = q at hij
  rw [hij]

theorem meetings_card (hd : 0 < d) (hg : 0 ≤ g) (w : Fin n → SavedWave) (N : ℕ)
    (i : GridIndex J) : (meetings w d g N i).card ≤ 6*n := by
  refine old_neighbors_card_le (fun j => j.1.val) (fun j => j.2.1.val)
    (fun _ => 0) (space d g N n) (p := τ (B N n)*i.1.val) (τ_pos (B_pos N n))
    (fun k hk => space_ge hd hg hk.le) (fun j _ => j.1.isLt)
    (fun k _ => level_cell_card _ k) ?_
  intro j hj
  obtain ⟨hn,ho⟩ := mem_meeting.mp (left_mem_Icc.mpr (meeting_edges hj))
  rw [zero_add]
  exact ⟨_,mem_tickWindow.mp hn,mem_tickWindow.mp ho⟩

theorem Valid.moving (h : Valid w Q d g N) (hd : 0 < d) (hg : 0 ≤ g)
    (hj : j ∈ meetings w d g N i) :
    TorusLipschitzOn (L d g N n) ((gridHeight Q+1)/τ (B N n))
      (Icc (lower w d g N i j) (upper w d g N i j)) (centers w d g N j) := by
  have h' := (h j.1).moving (mem_all.mp (Finset.mem_filter.mp hj).1)
    (B_pos N j.1) (B_monotone N j.1.isLt.le) (L_pos hd g N n)
    (L_antitone hd hg N j.1.isLt.le)
  exact fun s hs t ht => h' s (mem_meeting.mp hs).2 t (mem_meeting.mp ht).2

end Prior


end Hexagon.Positive
