module

public import CriticalNS.Scales.RatePeaks
public import CriticalNS.Iteration.PriorWindows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 对全部旧代表同时安放新中心。避碰用三倍分离距离，之后按两条轨道的漂移分别扣除。 -/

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
open Metric
namespace Prior
variable {w : Fin n → SavedWave} {I : Finset (GridIndex J)} {ℓ r : ℝ}

def Cleared (w : Fin n → SavedWave) (d g : ℝ) (N : ℕ) (I : Finset (GridIndex J))
    (r : ℝ) (X : GridIndex J → ℝ → Vec) :=
  let l := pace.L d g N n
  FamilyApart I (meetings pace w d g N) (gridWindow (pace.B N n)) (lower pace w d g N) (upper pace w d g N)
    (l*r) (l*r) (fun i t => scaledWrap l (X i t)) (centers pace w d g N)

def CanPlace (w : Fin n → SavedWave) (d g : ℝ) (N : ℕ)
    (I : Finset (GridIndex J)) (ℓ r : ℝ) (X : GridIndex J → ℝ → Vec) :=
  ∃ y : GridIndex J → Vec, (∀ i ∈ I, ‖y i‖ ≤ ℓ) ∧
    Cleared pace w d g N I r (fun i t => X i t + y i)


theorem eventual_place (hd : 0 < d) (hg : 0 ≤ g) (Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ w : Fin n → SavedWave, Valid pace w Q d g N →
      ∀ {J : Finset ℤ} (I : Finset (GridIndex J)) (ℓ : ℝ) (X : GridIndex J → ℝ → Vec),
      let l := pace.L d g N n
      let b := pace.B N n
      let T := gridWindow (J := J) b
      b^(-γ₂) ≤ ℓ → l * ℓ < 1/2 →
      (∀ i ∈ I, StraightOn (X i) (T i)) →
      (∀ i ∈ I, ∀ t ∈ T i, l * (‖X i t‖ + ℓ) ≤ 1/4) →
      (∀ i ∈ I, ∀ s ∈ T i, ∀ t ∈ T i, dist (X i s) (X i t) ≤ gridHeight Q/τ b * |s-t|) →
      CanPlace pace w d g N I ℓ (3*separation b) X := by
  obtain ⟨C,hC,hplace⟩ := exists_family_placement.{0,0}
  have hQ := gridHeight_pos Q
  have hH : 0 ≤ 2*gridHeight Q + 1 := by positivity
  filter_upwards [window_cost_small (pace := pace) hC.le hH] with N hcost
  intro n w hw J I ℓ X l b T hℓ hs hline hpos hvel
  have hb : 0 < b := pace.B_pos N n
  have hl : 0 < l := pace.L_pos hd g N n
  have hp := (Real.rpow_pos_of_pos hb _).trans_le hℓ
  have hτ := τ_pos hb
  have hr := mul_pos (by norm_num : (0:ℝ)<3) (separation_pos hb)
  have hpath (i : GridIndex J) (j) (_ : j ∈ meetings pace w d g N i)
      (s : ℝ) (hs : s ∈ Icc (lower pace w d g N i j) (upper pace w d g N i j)) :
      s ∈ T i := ((mem_meeting pace).mp hs).1
  have hspeed : 0 ≤ gridHeight Q/τ b + (gridHeight Q+1)/τ b := by positivity
  have hspeed' : (gridHeight Q/τ b + (gridHeight Q+1)/τ b)*τ b ≤ 2*gridHeight Q+1 :=
    le_of_eq (by field_simp; ring)
  obtain ⟨y,hy,hY⟩ := hplace I (meetings pace w d g N) T X (centers pace w d g N)
    (lower pace w d g N) (upper pace w d g N) (fun _ _ => gridHeight Q/τ b)
    (fun _ _ => (gridHeight Q+1)/τ b) l ℓ _ _ hl hp hs hr hr hline hpos
    (fun _ _ _ hj => meeting_edges (pace := pace) hj) (fun _ _ _ _ => hspeed)
    (fun i hi j hj s hs t ht => hvel i hi _ (hpath i j hj s hs) _ (hpath i j hj t ht))
    (fun _ _ _ hj => hw.moving hd hg hj)
    (fun i hi => (placementCost_le_windows (p := τ b*i.1.val)
      hp.le hr.le hr.le hH (grid_neighbors I hb hi) (meetings_card (pace := pace) hd hg w N i)
      (fun _ hj => meeting_edges (pace := pace) hj)
      (fun j hj s hs => mem_tickWindow.mp (hpath i j hj s hs))
      (fun _ _ => hspeed) (fun _ _ => hspeed')).trans_lt (hcost n ℓ hℓ))
  exact ⟨y,fun i hi => by simpa using hy i hi,hY⟩

end Prior


end CriticalNS.Scheme
