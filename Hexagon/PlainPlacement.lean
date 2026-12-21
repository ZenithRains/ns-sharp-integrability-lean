module

public import Hexagon.PlainMeet
public import Hexagon.PlainTubeScale
public import Hexagon.PriorCenters
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 普通网格安放。新轨迹间扣除两次漂移，新旧之间只扣除一次。 -/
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

def Cleared (w : Fin n → SavedWave) (d : ℝ) (N : ℕ) (z : ↥J → OptionSpace ι)
    (r r₀ : ℝ) (X : GridIndex J → ℝ → Vec) :=
  let b := B N n
  let l := L d γ₁ N n
  (∀ t, ∀ i ∈ openOrbits b z t, ∀ j ∈ openOrbits b z t, j ≠ i →
    l*r ≤ flatDist (scaledWrap l (X i t)) (scaledWrap l (X j t))) ∧
  (∀ t, ∀ i ∈ openOrbits b z t, ∀ p ∈ active w d N t,
    l*r₀ ≤ flatDist (scaledWrap l (X i t)) (center w d N p t))

theorem Cleared.perturb {r r₀ s s₀ D : ℝ}
    (h : Cleared w d N z r r₀ X) (hd : 0 < d)
    (hm : ∀ t, ∀ i ∈ openOrbits (B N n) z t, dist (X i t) (X' i t) ≤ D)
    (hr : s + D + D ≤ r) (hr₀ : s₀ + D ≤ r₀) :
    Cleared w d N z s s₀ X' := by
  let l := L d γ₁ N n
  have hl : 0 < l := L_pos hd γ₁ N n
  have hdist (t : ℝ) (i) (hi : i ∈ openOrbits (B N n) z t) :
      flatDist (scaledWrap l (X i t)) (scaledWrap l (X' i t)) ≤ l*D :=
    (flatDist_scaledWrap_le hl _ _).trans (mul_le_mul_of_nonneg_left (hm t i hi) hl.le)
  constructor
  · intro t i hi j hj hji
    have he := (h.1 t i hi j hj hji).trans
      (flatDist_triangle _ (scaledWrap l (X' i t)) _)
    have he' := flatDist_triangle (scaledWrap l (X' i t)) (scaledWrap l (X' j t))
      (scaledWrap l (X j t))
    rw [flatDist_comm (scaledWrap l (X' j t)) (scaledWrap l (X j t))] at he'
    change l*s ≤ flatDist (scaledWrap l _) (scaledWrap l _)
    linarith only [he,he',hdist t i hi,hdist t j hj,mul_le_mul_of_nonneg_left hr hl.le]
  · intro t i hi p hp
    have he := (h.2 t i hi p hp).trans (flatDist_triangle _ (scaledWrap l (X' i t)) _)
    change l*s₀ ≤ flatDist (scaledWrap l _) _
    linarith only [he,hdist t i hi,mul_le_mul_of_nonneg_left hr₀ hl.le]

theorem relative_height (hb : 0 < b) (A C : ℝ) (i : GridIndex J) :
    (A/τ b + C/τ b) * (gridStop b i - gridStart b i) = 4*(A+C)/3 := by
  unfold gridStop gridStart lowerEdge upperEdge
  have hτ := τ_pos hb
  field_simp
  ring

theorem eventual_place (hd : 0 < d) (hC : 0 < C) (Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
      {u : ι → ℝ} {M ℓ : ℝ} {e G : ℝ → ℝ} {w : Fin n → SavedWave},
    let b := B N n
    let l := L d γ₁ N n
    Valid w d c C N → η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ →
    (∀ k, 0 < u k) → 0 < M → (∀ s, G s ≤ 10) →
    (∀ i, ContinuousOn (gridAmplitude Q u b M e G z i) (gridWindow b i)) →
    ∃ y : GridIndex J → Vec, (∀ i ∈ selectedOrbits z, ‖y i‖ ≤ ℓ) ∧
      Cleared w d N z (3*separation b) (3*separation b)
        (fun i t => gridCenter l⁻¹ Q u b M e G z i t + y i) := by
  have hg := gridHeight_pos Q
  filter_upwards [placement_budget Pace.cubic
      (by positivity : 0 ≤ 4*(gridHeight Q+gridHeight Q)/3)
      (by positivity : 0 ≤ 4*(gridHeight Q+C)/3),
    eventual_length Pace.cubic hd γ₁_pos.le zero_lt_two (by norm_num : (0:ℝ)<1/2)] with N hcost hlen
  intro n ι J z u M ℓ e G w b l hw hℓ hℓ' hu hm hG hA
  have hb : 0 < b := B_pos N n
  have hl : 0 < l := L_pos hd γ₁ N n
  have hτ := τ_pos hb
  have hδ := separation_pos hb
  have hsmall : l*ℓ < 1/2 := by
    have h₂ := η_le_one (B_ge_one N n) (by norm_num [γ₂] : 0 ≤ γ₂)
    have h : ℓ ≤ 2 := hℓ'.trans (by change 2*η (B N n) γ₂ ≤ 2; linarith)
    exact (mul_le_mul_of_nonneg_left h hl.le).trans_lt (hlen n)
  obtain ⟨y,hy,hn,ho⟩ := simultaneous
    (I := selectedOrbits z) (J := meetings w d N)
    (a := gridStart b) (b := gridStop b) (Y := frozen w d N)
    (X := gridCenter l⁻¹ Q u b M e G z)
    (K := gridHeight Q/τ b) (M := C/τ b)
    (H := 4*(gridHeight Q+gridHeight Q)/3) (H₀ := 4*(gridHeight Q+C)/3)
    hl ((η_pos hb _).trans_le hℓ) hsmall (by positivity : 0 < 3*separation b)
    (fun i _ => gridEdge_order hb i) (by positivity) (by positivity) (by positivity)
    (fun i _ => (relative_height hb _ _ i).le) (fun i _ => (relative_height hb _ _ i).le)
    (fun i _ => (gridCenter_motion (hA i) l⁻¹).speed_bound
      (fun t _ => by rw [gridDir_norm,mul_one]; exact gridAmplitude_height hb hu hm hG))
    (fun _ _ j _ => hw.moving hd hC j)
    (fun i hi => hcost n ℓ hℓ _ _ (grid_neighbors _ hb hi) (meetings_card w d N i))
  refine ⟨y,hy,?_,?_⟩
  · intro t i hi j hj hji
    obtain ⟨hi',hit⟩ := mem_openOrbits.mp hi
    obtain ⟨hj',hjt⟩ := mem_openOrbits.mp hj
    exact hn i hi' j hj' hji t hit hjt
  · intro t i hi p hp
    obtain ⟨hi',hit⟩ := mem_openOrbits.mp hi
    rw [← frozen_center hp]
    exact ho i hi' p (mem_meetings hd hit hp) t hit

end Hexagon.Positive.Plain
