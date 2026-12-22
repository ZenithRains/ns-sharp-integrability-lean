module

public import CriticalNS.Iteration.GridTravel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 活动窗中点到当前时刻的半径变化最多消耗 3/40 个层宽。保留从第 7 层到第 10 层可用的 117/40 个层宽。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Hill Pulse Scale Directions ChoiceSpace
open scoped NNReal
variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s l : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {V : Velocity}

open Radial
variable {i : GridIndex J} {n : ℕ} {E : ℝ → ℝ} {a c : ℝ} {H : ℝ≥0}

theorem window_clearance {R S : ℝ} (hs : 0 < S)
    (hr : |R-S| / S < zeta n/10) :
    layer n R 7 + 117/40 * (zeta n * S) < layer n S 10 := by
  have h := layer_moving hs (by norm_num : (0:ℝ) ≤ 7) (by norm_num) hr
  unfold layer at h ⊢
  linarith

theorem grid_window_clearance (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith H E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a)
    (hw : windowRate H b a γ₁ < zeta n/20)
    (ht : t ∈ gridWindow b i) (hact : 6 * η b γ₁ ≤ energyTime E b a t) :
    let R := shellRadius E c b a
    layer n (R (midpoint b i.1)) 7 + 117/40 * (zeta n * R t) < layer n (R t) 10 := by
  have hτ := τ_pos hb
  have h := active_window he hK hc hb ha hw (I := wide b i.1)
    (fun s hs u hu => (wide_diam _ s hs u hu).trans (by linarith)) ⟨t,ht,hact⟩
  exact window_clearance (shellRadius_pos he hc hb ha (h.1 t ht).le)
    (h.2 _ (midpoint_mem_wide hb i.1) _ ht)

theorem gridPoint_layer (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith H E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hD : 0 < D)
    (hw : windowRate H b a γ₁ < zeta n/20)
    (ht : t ∈ gridWindow b i) (hact : 6 * η b γ₁ ≤ energyTime E b a t)
    (hd : ∀ k, 0 < d k) (hm : 0 < m) (hG : ∀ s, G s ≤ 10)
    (hA : ContinuousOn (gridAmplitude Q d b m e G z i) (gridWindow b i))
    (hbase : D * flatDist (anchor (z i.1).1) 0 ≤ layer n (shellRadius E c b a (midpoint b i.1)) 7)
    (hbudget : 4*gridHeight Q/3 ≤ 117/40 * (zeta n * shellRadius E c b a t)) :
    flatDist (scaledWrap D⁻¹ (gridCenter D Q d b m e G z i t)) 0 <
      layer n (shellRadius E c b a t) 10 / D := by
  rw [lt_div_iff₀ hD,mul_comm]
  exact ((gridPoint_travel hD hb hd hm hG hA ht).trans (add_le_add hbase hbudget)).trans_lt
    (grid_window_clearance he hK hc hb ha hw ht hact)

theorem gridInput_layer {y : Vec} {M : ℝ} (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith H E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hD : 0 < D)
    (hw : windowRate H b a γ₁ < zeta n/20)
    (ht : t ∈ gridWindow b i) (hact : 6 * η b γ₁ ≤ energyTime E b a t)
    (hd : ∀ k, 0 < d k) (hm : 0 < m) (hG : ∀ s, G s ≤ 10)
    (hA : ContinuousOn (gridAmplitude Q d b m e G z i) (gridWindow b i))
    (hX : CenterMotion D⁻¹ (gridWindow b i) V (gridAmplitude Q d b m e G z i) (gridDir z i) (X i))
    (hi : X i (gridStart b i) = gridCenter D Q d b m e G z i (gridStart b i) + y)
    (hv : ∀ u ∈ gridWindow b i, ‖V u (scaledWrap D⁻¹ (X i u))‖ ≤ M)
    (hbase : D * flatDist (anchor (z i.1).1) 0 ≤ layer n (shellRadius E c b a (midpoint b i.1)) 7)
    (hbudget : 4*gridHeight Q/3 + ‖y‖ + M*(t-gridStart b i) + gridRadius Q d b z i*(1+K.rOut)
      ≤ 117/40 * (zeta n * shellRadius E c b a t)) :
    flatDist (scaledWrap D⁻¹ (X i t)) 0 + D⁻¹*gridRadius Q d b z i*(1+K.rOut) <
      layer n (shellRadius E c b a t) 10 / D := by
  rw [lt_div_iff₀ hD,mul_comm,mul_add,← mul_assoc D,← mul_assoc D,mul_inv_cancel₀ hD.ne',one_mul]
  have h := gridActual_travel hD hb hd hm hG hA hX hi hv ht
  have hwin := grid_window_clearance he hK hc hb ha hw ht hact
  dsimp only at hwin
  linarith only [hbase,hbudget,h,hwin]


end CriticalNS.Scheme
