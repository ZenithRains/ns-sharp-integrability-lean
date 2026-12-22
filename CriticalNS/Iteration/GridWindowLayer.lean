module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Iteration.GridLayer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 由实际名义能量推出低能时刻全部振幅为零，按移动时间窗核算半径余量与位移。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

variable (pace : Pace)

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Hill Pulse Scale Directions ChoiceSpace
open scoped NNReal
variable {ι : Type} {J : Finset ℤ} {z : ↥J → OptionSpace ι}
    {Q b m D t s l : ℝ} {e G : ℝ → ℝ} {d : ι → ℝ}
    {K : Hill.Kernel} {X : GridIndex J → ℝ → Vec} {V : Velocity}

open Radial
variable {i : GridIndex J} {n : ℕ} {E : ℝ → ℝ} {a c : ℝ} {H : ℝ≥0}
variable {k : ℕ} {T : ℝ} {v : Velocity}

theorem SupportedOptions.low_amplitude
    {d : Fin (k+1) → ℝ} {z : ↥(timeCells (T/spacing b a)) → OptionSpace (Fin (k+1))}
    (hz : SupportedOptions (energyAt E b a) z) (hb : 0 < b) (ha : 0 < a) (hd : ∀ i, 0 < d i)
    (hT : ∀ t, E t ≠ 0 → |t| ≤ T-1) (hη : η b γ₁ ≤ 1/16)
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ (1/4) * |s-t|)
    (hg : ∀ s, gap (E s) a (energy v s))
    (ht : energyTime E b a t ≤ 6 * η b γ₁) (Q : ℝ) (i : GridIndex (timeCells (T/spacing b a))) :
    gridAmplitude Q d b (η b γ₁) (energyAt E b a) (gapAt E v b a) z i t = 0 := by
  rw [energyTime_eq E hb ha] at ht
  have hh := hz.nominal (s := t / τ b) hb ha hd Q hT hη he (hg _)
  rw [Energy.target_zero (η_pos hb _) ht, sq, zero_mul, mul_div_cancel₀ _ (τ_pos hb).ne'] at hh
  exact gridAmplitude_of_zero_nominal hb hd hh i

def travelBudget (Q : ℝ) := 4*gridHeight Q/3 + 3 + 2*gridRadiusUpper Q

theorem travelBudget_path (Q : ℝ) : 4*gridHeight Q/3 ≤ travelBudget Q := by
  unfold travelBudget
  linarith [gridRadiusUpper_pos Q]

theorem travelBudget_pos (Q : ℝ) : 0 < travelBudget Q :=
  lt_of_lt_of_le (by have := gridHeight_pos Q; positivity) (travelBudget_path Q)

theorem travelBudget_bound {y : Vec} {M ℓ : ℝ} (hb : 1 ≤ b)
    (hd : ∀ k, b^(-γ₂) ≤ d k) (hk : K.rOut ≤ 1)
    (hi : i ∈ selectedOrbits z) (ht : t ∈ gridWindow b i)
    (hℓ : ℓ ≤ 2*η b γ₂) (hy : ‖y‖ ≤ ℓ) (hm : 0 ≤ M)
    (hM : 4 * τ b / 3 * M ≤ separation b) :
    4*gridHeight Q/3 + ‖y‖ + M*(t-gridStart b i) + gridRadius Q d b z i*(1+K.rOut)
      ≤ travelBudget Q := by
  have hb₀ := zero_lt_one.trans_le hb
  have hγ := γ₁_pos.le.trans γ₁_lt_γ₂.le
  have hd₀ : ∀ k, 0 < d k := fun k => (Real.rpow_pos_of_pos hb₀ _).trans_le (hd k)
  have h₁ : gridRadius Q d b z i ≤ gridRadiusUpper Q :=
    (gridRadius_upper hb hγ hd hi).trans (mul_le_of_le_one_right (gridRadiusUpper_pos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos hb (by linarith [γ₂_lt_one_fifteenth])))
  have h₂ := mul_le_mul_of_nonneg_left (show 1 + K.rOut ≤ 2 by linarith)
    (gridRadius_pos hb₀ hd₀ Q hi).le
  have h₃ : M * (t - gridStart b i) ≤ separation b := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (wide_diam _ _ ht _ (left_mem_Icc.mpr (gridEdge_order hb₀ i)))) hm).trans hM
  have h₄ : separation b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num)
  unfold travelBudget
  linarith only [h₁,h₂,h₃,h₄,hy,hℓ,η_le_one hb hγ]

theorem travelBudget_eventual {d₀ : ℝ} (he : ∀ t, 0 ≤ E t) (H : ℝ≥0)
    (hc : 0 < c) (hd : 0 < d₀) (Q : ℝ) :
    ∀ᶠ N in atTop, ∀ n : ℕ,
      let b := pace.B N n
      let a := pace.δ d₀ γ₁ N n
      windowRate H b a γ₁ < zeta n/20 ∧
      ∀ t, 2 * η b γ₁ ≤ energyTime E b a t →
        travelBudget Q ≤ 117/40 * (zeta n * shellRadius E c b a t) := by
  filter_upwards [eventually_window_rate (pace := pace) H hd γ₁_pos.le (by linarith [γ₁_lt_one_fifteenth]),
    eventually_radius_gain (pace := pace) he hc hd γ₁_pos.le radiusExp_pos
      (travelBudget_pos Q).le] with N hw hr
  intro n b a
  refine ⟨hw n,fun t ht => ?_⟩
  have h := hr n t ht
  rw [Real.rpow_zero,mul_one] at h
  exact h.le.trans (le_mul_of_one_le_left ((travelBudget_pos Q).trans h).le (by norm_num))


end CriticalNS.Scheme
