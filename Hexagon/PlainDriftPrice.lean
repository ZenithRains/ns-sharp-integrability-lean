module

public import Hexagon.PlainMotion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 分别保留旧修正与宽涡导致的位移。相对于分离距离的两个幂次为 −7/5 和 −9/20。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Positive.Plain

open MeasureTheory Set Filter Chart Rotations Hexagon.Fourier Damped Pulse Scale Hill Directions ChoiceSpace
open scoped Real Topology ENNReal NNReal Classical

variable {n N : ℕ} {c C d b l t : ℝ} {w : Fin n → SavedWave}
    {Z : Fin n → Velocity} {V : Velocity}
variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q M ℓ : ℝ} {u : ι → ℝ} {e G : ℝ → ℝ}
    {X : GridIndex J → ℝ → Vec}

theorem History.speed_fine (h : History w Z d c C N V)
    (hd : 0 < d) (hc : 0 < c) (hs : Short d C N) (t : ℝ) (x : Torus) :
    ‖drift w Z d N t x‖ ≤
      (1 - B N 0 / B N n) + wideValue c C * (B N n)^(19/20:ℝ) := by
  rw [drift,Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add
    (le_trans (le_add_of_nonneg_right (norm_nonneg _)) (h.correction_tail hd t x x))
    ((h.valid.broad hd hc hs t).2.2 x).1)

def driftDistance (N n : ℕ) (c C : ℝ) :=
  let b := B N n
  4/3 * ((1-B N 0/b)*b^(-(3/2:ℝ)) + wideValue c C*b^(-(11/20:ℝ)))

theorem driftDistance_eq (N n : ℕ) (c C : ℝ) :
    let b := B N n
    driftDistance N n c C =
      ((1-B N 0/b) + wideValue c C*b^(19/20:ℝ)) * (4*τ b/3) := by
  have hb := B_pos N n
  dsimp only [driftDistance]
  rw [← τ_rpow hb,← (drift_exponents hb).1]
  ring

theorem driftDistance_relative (N n : ℕ) (c C : ℝ) :
    let b := B N n
    driftDistance N n c C / separation b =
      4/3 * ((1-B N 0/b)*b^(-(7/5:ℝ)) + wideValue c C*b^(-(9/20:ℝ))) := by
  have hb := B_pos N n
  dsimp only [driftDistance,separation]
  rw [mul_div_assoc,add_div,mul_div_assoc,mul_div_assoc,
    ← Real.rpow_sub hb,← Real.rpow_sub hb]
  norm_num

theorem lemma41 (hd : 0 < d) (hc : 0 < c) (hC : 0 < C) (Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ, ∀ {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
      {u : ι → ℝ} {M ℓ : ℝ} {e G : ℝ → ℝ} {V : Velocity}
      {w : Fin n → SavedWave} {Z : Fin n → Velocity},
    let b := B N n
    let l := L d γ₁ N n
    let X₀ := gridCenter l⁻¹ Q u b M e G z
    History w Z d c C N V →
    Continuous (Function.uncurry V) → (∀ t, SmoothSlice (V t)) → (∀ t, divergenceX (V t) = 0) →
    η b γ₂ ≤ ℓ → ℓ ≤ 2*η b γ₂ → (∀ k, 0 < u k) → 0 < M → (∀ s, G s ≤ 10) →
    (∀ i, ContinuousOn (gridAmplitude Q u b M e G z i) (gridWindow b i)) →
    ∃ (y : GridIndex J → Vec) (X : GridIndex J → ℝ → Vec),
      (∀ i ∈ selectedOrbits z, ‖y i‖ ≤ ℓ ∧
        X i (gridStart b i) = X₀ i (gridStart b i) + y i ∧
        CenterMotion l (gridWindow b i) (drift w Z d N)
          (gridAmplitude Q u b M e G z i) (gridDir z i) (X i) ∧
        ∀ t ∈ gridWindow b i, dist (X₀ i t + y i) (X i t) ≤ driftDistance N n c C) ∧
      (∀ i ∈ selectedOrbits z, ∀ t ∈ gridWindow b i,
        (∀ j ∈ selectedOrbits z, j ≠ i → t ∈ gridWindow b j →
          l*separation b ≤ flatDist (scaledWrap l (X i t)) (scaledWrap l (X j t))) ∧
        (∀ p : Rep w, scaledTime d N n p.1 t ∈ (w p.1).window (B N p.1) p.2 →
          l*(2*separation b) ≤ flatDist (scaledWrap l (X i t)) (center w d N p t))) := by
  filter_upwards [eventual_motion hd hc hC Q,eventual_short hd hC] with N hm hs
  intro n ι J z u M ℓ e G V w Z b l X₀ hh hcont hsm hdiv hℓ hℓ' hu hM hG hA
  obtain ⟨X,y,hy,hX,hclear,_⟩ := hm n hh hcont hsm hdiv hℓ hℓ' hu hM hG hA
  refine ⟨y,X,?_,?_⟩
  · intro i hi
    obtain ⟨h₀,hx⟩ := hX i hi
    refine ⟨hy i hi,h₀,hx,fun t ht => ?_⟩
    have h := hx.drift_le (gridCenter_motion (hA i) l⁻¹) h₀
      (fun s _ => hh.speed_fine hd hc hs s _) ht
    rw [driftDistance_eq]
    convert h using 2
    unfold gridStop gridStart upperEdge lowerEdge
    ring
  intro i hi t ht
  have hi' := mem_openOrbits.mpr ⟨hi,ht⟩
  exact ⟨fun j hj hji hjt => hclear.1 t i hi' j (mem_openOrbits.mpr ⟨hj,hjt⟩) hji,
    fun p hp => hclear.2 t i hi' p (mem_active.mpr hp)⟩

end Hexagon.Positive.Plain
