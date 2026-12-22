module

public import CriticalNS.Foundation.LowKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# 欧氏再生核与下包络的比较

物理频带在单位环面上的半径记为 h。低通符号取 h/2，因而在逆变换的
欧氏尺度中出现 πh。与尺度 h 的正核比较时体积因子是 π 的三次幂。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.Fourier
open scoped Real FourierTransform SchwartzMap

def lowSchwartz : 𝓢(Vec, ℂ) := 𝓕⁻ (compactSupport_lowProfile.toSchwartzMap smooth_lowProfile)

def lowDecay (p : ℕ) : ℝ :=
  2 ^ p * (Finset.Iic (p, 0)).sup (fun n => SchwartzMap.seminorm ℝ n.1 n.2) lowSchwartz

theorem low_decay (p : ℕ) (z : Vec) :
    (1 + ‖z‖) ^ p * ‖𝓕⁻ lowProfile z‖ ≤ lowDecay p := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (p, 0))
    (k := p) (n := 0) le_rfl le_rfl lowSchwartz z
  rw [norm_iteratedFDeriv_zero] at h
  have he : (lowSchwartz : Vec → ℂ) = 𝓕⁻ lowProfile := by
    unfold lowSchwartz
    rw [SchwartzMap.fourierInv_coe]
    rfl
  rw [he] at h
  exact h

theorem lowDecay_nonneg (p : ℕ) : 0 ≤ lowDecay p :=
  (show 0 ≤ (1 + ‖(0 : Vec)‖) ^ p * ‖𝓕⁻ lowProfile 0‖ by positivity).trans (low_decay p 0)

/-- c 是空间正核的代数下界常数。 -/
def comparisonCost (p : ℕ) (c : ℝ) : ℝ := π ^ p * lowDecay p / (π ^ 3 * c)

theorem comparisonCost_nonneg (p : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ comparisonCost p c :=
  div_nonneg (mul_nonneg (by positivity) (lowDecay_nonneg _)) (by positivity)

theorem low_dominated {p : ℕ} {c : ℝ} {W : Vec → ℝ} (hc : 0 < c)
    (hW : ∀ z, c / (1 + ‖z‖) ^ p ≤ W z) (z : Vec) :
    ‖𝓕⁻ lowProfile z‖ ≤ comparisonCost p c * (π ^ 3 * W (π • z)) := by
  have hπ : 1 ≤ π := by linarith [Real.two_le_pi]
  have hs : 1 + ‖π • z‖ ≤ π * (1 + ‖z‖) := by
    rw [norm_smul, Real.norm_of_nonneg Real.pi_pos.le]
    linarith
  calc
    _ ≤ (π ^ p * lowDecay p) / (1 + ‖π • z‖) ^ p := by
      rw [le_div_iff₀' (by positivity)]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs p)
        (norm_nonneg _)).trans ?_
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (low_decay p z) (by positivity)
    _ = comparisonCost p c * (π ^ 3 * (c / (1 + ‖π • z‖) ^ p)) := by
      unfold comparisonCost
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hW _) (by positivity)) (comparisonCost_nonneg p hc.le)

end CriticalNS.Damped
