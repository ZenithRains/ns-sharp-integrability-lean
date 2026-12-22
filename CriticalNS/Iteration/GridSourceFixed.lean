module

public import CriticalNS.Iteration.GridWindowLayer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 把实际振幅与支撑控制接入点力恒等式。能量过低时全部振幅为零，非零时第 10 层内的点力经第 13 层测试保持原值。 -/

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

variable {C : ℝ} {v : Velocity}

theorem gridAmplitude_uniform (hb : 0 < b) (ha : 0 < a) (hd : ∀ i, 0 < d i)
    (hη : η b γ₁ ≤ 1/16) (hg : ∀ s, gap (E s) a (energy v s))
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ √(η b γ₁) * |s-t|)
    (h₀ : ∀ s t, |gapAt E v b a s - gapAt E v b a t| ≤ (1/4+4*C) * |s-t|)
    (Q : ℝ) (z : ↥J → OptionSpace ι) (i : GridIndex J) :
    LipschitzWith (max primaryPeak (amplitudePrice C) / τ b ^ 2).toNNReal
      (gridAmplitude Q d b (η b γ₁) (energyAt E b a) (gapAt E v b a) z i) := by
  refine gridAmplitude_lip hb hd (le_max_left _ _) (fun j => ?_) i
  exact (cellAmp_uniform hd hb ha hη hg he h₀ Q j (kind (z j).1)).weaken
    (Real.toNNReal_mono (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

theorem grid_source_fixed (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith H E)
    (hc : 0 < c) (hb : 0 < b) (ha : 0 < a) (hD : 0 < D)
    (hw : windowRate H b a γ₁ < zeta n/20)
    (hd : ∀ k, 0 < d k) (hG : ∀ s, G s ≤ 10)
    (hA : ∀ i, ContinuousOn (gridAmplitude Q d b (η b γ₁) e G z i) (gridWindow b i))
    (hlow : energyTime E b a t ≤ 6*η b γ₁ →
      ∀ i, gridAmplitude Q d b (η b γ₁) e G z i t = 0)
    (hbase : ∀ j : ↥J, D * flatDist (anchor (z j).1) 0 ≤
      layer n (shellRadius E c b a (midpoint b j)) 7)
    (hbudget : 2*η b γ₁ ≤ energyTime E b a t →
      travelBudget Q ≤ 117/40 * (zeta n * shellRadius E c b a t))
    (hR : 0 < extendedRadius E c b a (η b γ₁) t)
    (hr : extendedRadius E c b a (η b γ₁) t ≤ D/40) :
    let μ := impulseSum (fun j : ↥J => rawCell D b Q (η b γ₁) d e G j) z t
    gatedLayer n hR hr (gateTime E b a (η b γ₁) t) μ = μ := by
  refine impulseSum_fixed hb hd hR hr fun i hi hne => ?_
  have hη := η_pos hb γ₁
  have hact : 6*η b γ₁ < energyTime E b a t := lt_of_not_ge fun h => hne (hlow h i)
  refine ⟨switch_one hη (by linarith),?_⟩
  rw [extendedRadius_eq ha (by linarith : η b γ₁ ≤ energyTime E b a t)]
  exact (gridPoint_layer he hK hc hb ha hD hw (mem_openOrbits.mp hi).2 hact.le hd hη hG
    (hA i) (hbase i.1) ((travelBudget_path Q).trans (hbudget (by linarith)))).le

theorem gridWaveInput_zero (h : ∀ i, gridAmplitude Q d b m e G z i t = 0) :
    gridWaveInput l Q d b m e G z K X t = 0 := by
  funext x
  simp [gridWaveInput,pulseOrbit,h]


theorem grid_input_local {y : GridIndex J → Vec} {M ℓ : ℝ}
    (he : ∀ s, 0 ≤ E s) (hK : LipschitzWith H E)
    (hc : 0 < c) (hb : 1 ≤ b) (ha : 0 < a) (hD : 0 < D)
    (hw : windowRate H b a γ₁ < zeta n/20)
    (hd : ∀ k, b^(-γ₂) ≤ d k) (hG : ∀ s, G s ≤ 10)
    (hA : ∀ i, ContinuousOn (gridAmplitude Q d b (η b γ₁) e G z i) (gridWindow b i))
    (hlow : energyTime E b a t ≤ 6*η b γ₁ →
      ∀ i, gridAmplitude Q d b (η b γ₁) e G z i t = 0)
    (hbase : ∀ j : ↥J, D * flatDist (anchor (z j).1) 0 ≤
      layer n (shellRadius E c b a (midpoint b j)) 7)
    (hbudget : 2*η b γ₁ ≤ energyTime E b a t →
      travelBudget Q ≤ 117/40 * (zeta n * shellRadius E c b a t))
    (hk : K.rOut ≤ 1)
    (hinv : ∀ g y, K.normed volume (rotate g y) = K.normed volume y)
    (hℓ : ℓ ≤ 2*η b γ₂) (hy : ∀ i ∈ selectedOrbits z, ‖y i‖ ≤ ℓ)
    (hm : 0 ≤ M) (hM : 4 * τ b / 3 * M ≤ separation b)
    (hX : ∀ i ∈ selectedOrbits z,
      X i (gridStart b i) = gridCenter D Q d b (η b γ₁) e G z i (gridStart b i) + y i ∧
      CenterMotion D⁻¹ (gridWindow b i) V (gridAmplitude Q d b (η b γ₁) e G z i) (gridDir z i) (X i))
    (hv : ∀ i ∈ selectedOrbits z, ∀ u ∈ gridWindow b i, ‖V u (scaledWrap D⁻¹ (X i u))‖ ≤ M) :
    let w := gridWaveInput D⁻¹ Q d b (η b γ₁) e G z K X t
    (energyTime E b a t ≤ 6*η b γ₁ → w = 0) ∧ Equivariant w ∧
      ∀ x, layer n (shellRadius E c b a t) 10 / D < flatDist x 0 → w x = 0 := by
  have hb₀ := zero_lt_one.trans_le hb
  have hη := η_pos hb₀ γ₁
  have hd₀ : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb₀ _).trans_le (hd k)
  refine ⟨fun ht => gridWaveInput_zero (hlow ht),gridWaveInput_equivariant hinv,
    gridWaveInput_outside hb₀ (inv_pos.mpr hD) hd₀ hinv ?_⟩
  intro i hi hne
  obtain ⟨hs,ht⟩ := mem_openOrbits.mp hi
  have hact : 6*η b γ₁ < energyTime E b a t := lt_of_not_ge fun h => hne (hlow h i)
  exact (gridInput_layer he hK hc hb₀ ha hD hw ht hact.le hd₀ hη hG (hA i)
    (hX i hs).2 (hX i hs).1 (hv i hs) (hbase i.1)
    ((travelBudget_bound hb hd hk hs ht hℓ (hy i hs) hm hM).trans (hbudget (by linarith)))).le


end CriticalNS.Scheme
