module

public import CriticalNS.Correction.LocalFill
public import CriticalNS.Correction.DampedOption
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 补偿轨道的归一化振幅满足 |A| ≤ H/τ，Lip(A) ≤ U/τ²。力界使用 U，
应力界使用 H²。两者分别以窗口长度 4τ/3 积分，逐时原子界则没有窗口长度。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Pulse Directions
open scoped NNReal ENNReal

variable {τ γ Q r a b H U : ℝ} {A : ℝ → ℝ}

def orbitForce (γ U : ℝ) := 24 * (2*π*γ*primaryVariation + 2*π*(4/3)*U)
def orbitStress (γ Q H : ℝ) := 24 * (2*π*γ*travel Q*c₂ + 2*π*(4/3)*H^2)

theorem orbitForce_nonneg (hg : 0 ≤ γ) (hU : 0 ≤ U) : 0 ≤ orbitForce γ U := by
  have h := primaryVariation_nonneg
  unfold orbitForce
  positivity

theorem orbitStress_nonneg (hg : 0 ≤ γ) (Q H : ℝ) : 0 ≤ orbitStress γ Q H := by
  have h := travel_pos Q
  have h' := c₂_pos
  unfold orbitStress
  positivity

theorem radius_rate_eq (ht : 0 < τ) (hr : r^3 = τ^2) (hU : 0 ≤ U) :
    r^3 * (↑(U / τ^2).toNNReal : ℝ) = U := by
  rw [hr,Real.coe_toNNReal _ (by positivity),mul_div_cancel₀ _ (by positivity)]

theorem window_price (ht : 0 < τ) (hab : a ≤ b) (hwidth : b-a ≤ 4*τ/3)
    (hr : r^3 = τ^2) (hU : 0 ≤ U)
    (hA : LipschitzWith (U/τ^2).toNNReal A) (hb : ∀ t ∈ Ioc a b, |A t| ≤ H/τ)
    (γ Q : ℝ) :
    forcePrice γ τ r a b A ≤ orbitForce γ U * τ ∧
    stressPrice γ Q τ r a b A ≤ orbitStress γ Q H * τ := by
  obtain ⟨hf,hs⟩ := scaled_window_integrals ht hab hwidth hr hA hb
  rw [Real.coe_toNNReal _ (by positivity),
      show 4/3*τ^3*(U/τ^2) = 4/3*τ*U by field_simp] at hf
  unfold forcePrice stressPrice orbitForce orbitStress
  constructor
  · linarith [mul_le_mul_of_nonneg_left hf Real.pi_pos.le]
  · linarith [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]


end CriticalNS.Scheme
