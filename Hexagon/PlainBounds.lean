module

public import Hexagon.PlainCarried
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! 旧核经重标度的精确半径与振幅。大小核共用来源层计数。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal

open scoped NNReal Classical

variable {n N : ℕ} {c C d b l t : ℝ} {w : Fin n → SavedWave}
    {Z : Fin n → Velocity} {V : Velocity}

theorem Valid.packet (h : Valid w d c C N) (hd : 0 < d) (hc : 0 < c) (hs : Short d C N)
    (t : ℝ) (p : Rep w) :
    let r := radius w d N p
    let l := L d γ₁ N n
    0 < r ∧ l*r ≤ 1/100 ∧
      |amplitude w d N t p| * r ≤ ampFactor c C * (B N p.1 / B N n) * √(B N n) ∧
      profileLog (l*r) ≤ oldLog (L d γ₁ N p.1) (B N p.1) c := by
  have hl := L_pos hd γ₁ N n
  have hj := L_pos hd γ₁ N p.1
  have h₀ := B_pos N p.1
  have hr := (h p.1).radius_pos h₀ hc p.2
  have h₁ := (h p.1).small (B_ge_one N p.1) hj (hs _) p.2
  have h₂ := (h p.1).lower p.2
  have h₃ := (h p.1).energy p.2 (scaledTime d N n p.1 t)
  refine ⟨mul_pos (div_pos hj hl) hr,?_,?_,oldLog_rescale hl hj hc hr h₂ h₁⟩
  · rw [radius,old_radius_unit hl]; exact h₁
  exact (earlier_amplitude hr hc h₀ (B_pos N n) hj hl h₂ h₃).2.2

theorem Valid.small (h : Valid w d c C N) (hd : 0 < d) (hc : 0 < c) (hs : Short d C N)
    (t : ℝ) : OldSmallAt d c C N n (narrow w d N t) Sigma.fst (radius w d N)
      (amplitude w d N t) (smoothing w) (axis w) := by
  have hi : narrow w d N t ⊆ active w d N t := Finset.filter_subset _ _
  refine ⟨level_card hi,?_,fun p _ => (h p.1).kernel p.2,
    fun p _ => (h p.1).direction p.2,fun p _ => (h.packet hd hc hs t p).2.2.1,
    fun p _ => (h.packet hd hc hs t p).2.2.2⟩
  intro p hp
  have hh := h.packet hd hc hs t p
  exact ⟨hh.1,hh.2.1,(Finset.mem_filter.mp hp).2.le⟩

theorem Valid.narrow (h : Valid w d c C N) (hd : 0 < d) (hc : 0 < c) (hs : Short d C N)
    (t : ℝ) : SmoothSlice (smallField w d N t) ∧ divergenceX (smallField w d N t) = 0 := by
  let Y := fun p => center w d N p t
  exact ⟨(h.small hd hc hs t).smooth hd Y,(h.small hd hc hs t).solenoidal hd Y⟩

def wideValue (c C : ℝ) := valueTailCost greenCost * (96 * ampFactor c C)

def wideGradient (c C : ℝ) := gradientTailCost greenCost * (96 * ampFactor c C)

theorem wideValue_pos (hc : 0 < c) (hC : 0 < C) : 0 < wideValue c C :=
  mul_pos value_cost_pos (mul_pos (by norm_num) (ampFactor_pos hc hC))

theorem wideGradient_pos (hc : 0 < c) (hC : 0 < C) : 0 < wideGradient c C :=
  mul_pos gradient_cost_pos (mul_pos (by norm_num) (ampFactor_pos hc hC))

theorem Valid.broad (h : Valid w d c C N) (hd : 0 < d) (hc : 0 < c) (hs : Short d C N)
    (t : ℝ) :
    let v := broadField w d N t
    SmoothSlice v ∧ divergenceX v = 0 ∧
    ∀ x, ‖v x‖ ≤ wideValue c C * B N n^((19/20:ℝ)) ∧
      ‖spatialGradient (1/L d γ₁ N n) v x‖ ≤ wideGradient c C * B N n^((7/5:ℝ)) := by
  have hi : wide w d N t ⊆ active w d N t := Finset.filter_subset _ _
  have hl := L_pos hd γ₁ N n
  have hr (p : Rep w) (_ : p ∈ wide w d N t) := (h.packet hd hc hs t p).1
  have ht (p : Rep w) (_ : p ∈ wide w d N t) := (h.packet hd hc hs t p).2.1
  have hk : ∀ p ∈ wide w d N t, (smoothing w p).rOut ≤ 1 := fun p _ => (h p.1).kernel _
  let Y := fun p => center w d N p t
  refine ⟨smoothSlice_sum _ (smooth_wave_family hl hr ht hk (axis w) Y),
    waves_solenoidal hl hr ht hk _ _ _,?_⟩
  intro x
  rw [one_div]
  exact broad_sum (A := amplitude w d N t) hl (B_pos N n)
    (fun p hp => (Finset.mem_filter.mp hp).2) ht hk
    (fun p _ => (h p.1).direction p.2)
    (fun p _ => (h.packet hd hc hs t p).2.2.1)
    (weight_96 (level := Sigma.fst) (level_card hi) N c C) Y x

end Hexagon.Positive.Plain
