module

public import CriticalNS.Iteration.GridEnergy
public import CriticalNS.Iteration.GapRate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 在格长为一的时间变量上计算真实能量差商。把低能区的平方根损失与能量的慢变化相消，再选择与迭代步无关的振幅常数。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale Pulse
open scoped NNReal

variable {D b a l γ C r : ℝ} {E : ℝ → ℝ} {v u : Velocity}

def gapAt (E : ℝ → ℝ) (u : Velocity) (b a s : ℝ) :=
  (E (spacing b a * s) - energy u (spacing b a * s)) / a

theorem gapAt_eq (E : ℝ → ℝ) (u : Velocity) (hb : 0 < b) (hl : 0 < l) (s : ℝ) :
    gapAt E u b (b*l) s = energyAt E b (b*l) s -
      physicalEnergy (1/l) (rescaledVelocity b l u (τ b*s)) := by
  rw [gapAt,energyAt,sub_div,rescaledVelocity_energy hb hl,← time_spacing hb hl,
    ← mul_assoc, mul_comm (timeUnit b l) (τ b)]
  rfl

theorem gapAt_mem (ha : 0 < a) (hg : ∀ t, gap (E t) a (energy u t)) (s : ℝ) :
    min (energyAt E b a s) 1 ≤ gapAt E u b a s ∧ gapAt E u b a s ≤ 10 ∧
      (energyAt E b a s ≤ 1 → gapAt E u b a s = energyAt E b a s) := by
  have h := gap_scaled ha (hg (spacing b a*s))
  exact ⟨h.1,h.2.1,fun h' => h.2.2 (h'.trans one_le_two)⟩

theorem gapAt_rate {L M : ℝ} (hb : 0 < b) (hl : 0 < l)
    (he : ∀ s t, |energyAt E b (b*l) s - energyAt E b (b*l) t| ≤ L * |s-t|)
    (hv : ∀ s t, |physicalEnergy (1/l) (rescaledVelocity b l u s) -
      physicalEnergy (1/l) (rescaledVelocity b l u t)| ≤ M * |s-t|) (s t : ℝ) :
    |gapAt E u b (b*l) s - gapAt E u b (b*l) t| ≤ (L + M * τ b) * |s-t| := by
  rw [gapAt_eq E u hb hl, gapAt_eq E u hb hl, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (he s t) (hv (τ b*s) (τ b*t))).trans_eq ?_)
  rw [← mul_sub,abs_mul,abs_of_pos (τ_pos hb),add_mul,mul_assoc]

theorem small_sqrt {q : ℝ} (hs : q ≤ 1/16) : √q ≤ 1/4 := by
  rw [Real.sqrt_le_iff]
  exact ⟨by norm_num,by linarith⟩

theorem gapAt_uniform (hb : 0 < b) (hl : 0 < l) (hC : 0 ≤ C)
    (hs : η b γ ≤ 1/16) (hr : r ≤ 1)
    (he : ∀ s t, |energyAt E b (b*l) s - energyAt E b (b*l) t| ≤ √(η b γ) * |s-t|)
    (hv : ∀ s t, |physicalEnergy (1/l) (rescaledVelocity b l u s) -
      physicalEnergy (1/l) (rescaledVelocity b l u t)| ≤ 2*(r+1)*(C/τ b) * |s-t|) (s t : ℝ) :
    |gapAt E u b (b*l) s - gapAt E u b (b*l) t| ≤ (1/4 + 4*C) * |s-t| := by
  refine (gapAt_rate hb hl he hv s t).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [mul_assoc (2*(r+1)),div_mul_cancel₀ _ (τ_pos hb).ne']
  exact add_le_add (small_sqrt hs) (mul_le_mul_of_nonneg_right (by linarith) hC)


def amplitudePrice (C : ℝ) :=
  orbitLip window_lipschitz.choose Energy.transition_lip.choose 1 (1/4 + 4*C) 1
    primaryWindow_sq_lipschitz.choose

theorem amplitudePrice_nonneg (hC : 0 ≤ C) : 0 ≤ amplitudePrice C := by
  have hp := Pulse.coefficient_pos orbitCount_pos CV_pos
  have hk := Energy.transition_lip.choose_spec.1
  unfold amplitudePrice orbitLip ampCost fillCost
  positivity

theorem orbitLip_cancel {q T K L L₀ : ℝ} (hq : 0 < q) :
    orbitLip T K (√q) L₀ q L = orbitLip T K 1 L₀ 1 L := by
  unfold orbitLip ampCost fillCost
  have h := Real.sqrt_pos.mpr hq
  rw [Real.sqrt_one,mul_one,mul_one]
  field_simp

theorem cellAmp_uniform {ι : Type} {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hb : 0 < b) (ha : 0 < a) (hs : η b γ ≤ 1/16)
    (hg : ∀ t, gap (E t) a (energy u t))
    (he : ∀ s t, |energyAt E b a s - energyAt E b a t| ≤ √(η b γ) * |s-t|)
    (h₀ : ∀ s t, |gapAt E u b a s - gapAt E u b a t| ≤ (1/4+4*C) * |s-t|)
    (Q : ℝ) (j : ℤ) (i : Unit ⊕ ι) :
    LipschitzWith (amplitudePrice C / (τ b)^2).toNNReal
      (cellAmp Q d (τ b) (η b γ) (energyAt E b a) (gapAt E u b a) j i) := by
  have hk := Energy.transition_lip.choose_spec
  have h := cellAmp_lip (τ_pos hb) (η_pos hb γ) hs hk.1 hk.2 primaryWindow_sq_lipschitz.choose_spec
    window_lipschitz.choose_spec hd (gapAt_mem ha hg) he (small_sqrt hs) h₀ Q j i
  rw [orbitLip_cancel (η_pos hb γ)] at h
  exact h


end CriticalNS.Scheme
