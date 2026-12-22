module

public import CriticalNS.Scales.Grid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 主脉冲与补偿脉冲的能量。一次处理单份和按轨道计重数的情形。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff


open Energy

variable {m : ℕ} {C τ r A u ℓ γ η e d p s : ℝ} {J : Finset ℤ} {ψ : ℝ → ℝ}

/-- 一个窗口携带 m 个等幅副本，允许按重数计。 -/
def coefficient (m : ℕ) (C : ℝ) : ℝ := (√(m * C))⁻¹

def compAmp (m : ℕ) (C τ u : ℝ) (ψ : ℝ → ℝ) (s : ℝ) (j : ℤ) : ℝ :=
  coefficient m C / τ * ψ (s-j) * u

def primaryAmp (ℓ τ z : ℝ) := ℓ / τ * z
def primaryRadius (γ τ ℓ : ℝ) := (γ * τ^2 / ℓ) ^ (1/3 : ℝ)
def nominal (m : ℕ) (C r A : ℝ) : ℝ := m * C * r^3 * A^2

theorem coefficient_pos (hm : 0 < m) (hC : 0 < C) : 0 < coefficient m C := by
  unfold coefficient
  positivity

theorem coefficient_identity (hm : 0 < m) (hC : 0 < C) :
    (m:ℝ) * C * (coefficient m C)^2 = 1 := by
  rw [coefficient, inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]

theorem compAmp_nonneg (hm : 0 < m) (hC : 0 < C) (ht : 0 < τ) (hu : 0 ≤ u)
    (hn : ∀ t : ℝ, 0 ≤ ψ t) (s : ℝ) (j : ℤ) : 0 ≤ compAmp m C τ u ψ s j :=
  mul_nonneg (mul_nonneg (div_nonneg (coefficient_pos hm hC).le ht.le) (hn _)) hu

theorem comp_nominal (hm : 0 < m) (hC : 0 < C) (ht : 0 < τ) (hr : r^3 = τ^2)
    (u : ℝ) (ψ : ℝ → ℝ) (s : ℝ) (j : ℤ) :
    nominal m C r (compAmp m C τ u ψ s j) = ψ (s-j)^2 * u^2 := by
  rw [nominal, compAmp, hr]
  calc
    _ = m * C * (coefficient m C)^2 * (ψ (s-j)^2 * u^2) := by field_simp
    _ = _ := by rw [coefficient_identity hm hC, one_mul]

theorem sum_comp (hm : 0 < m) (hC : 0 < C) (ht : 0 < τ) (hr : r^3 = τ^2)
    (hz : ∀ t : ℝ, 1 ≤ |t| → ψ t = 0)
    (hp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ψ t^2 + ψ (t-1)^2 = 1)
    (hg : u ≠ 0 → adjacent s ⊆ J) :
    ∑ j ∈ J, nominal m C r (compAmp m C τ u ψ s j) = u^2 := by
  simp_rw [comp_nominal hm hC ht hr]
  rw [← Finset.sum_mul]
  by_cases hu : u = 0
  · simp [hu]
  have hs := shift_finite (fun t => ψ t^2) (fun t h => by simp [hz t h]) hp (hg hu)
  rw [hs, one_mul]

theorem total_nominal (hm : 0 < m) (hC : 0 < C) (ht : 0 < τ) (hr : r^3 = τ^2)
    (hz : ∀ t : ℝ, 1 ≤ |t| → ψ t = 0)
    (hp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ψ t^2 + ψ (t-1)^2 = 1)
    (hη : 0 < η) (hs : η ≤ 1/16) (hl : min e 1 ≤ d)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1/16) (hP : p = 0 ∨ 1 ≤ e)
    (hg : 6*η < e → adjacent s ⊆ J) :
    p + ∑ j ∈ J, nominal m C r (compAmp m C τ (fill η e d p) ψ s j) =
      target η e d ^ 2 := by
  have h : fill η e d p ≠ 0 → adjacent s ⊆ J :=
    fun hn => hg (lt_of_not_ge (fun he => hn (fill_zero hp₀ hη he d)))
  rw [sum_comp hm hC ht hr hz hp h, fill_balance hη hs hl hp₁ hP]

theorem comp_large (hm : 0 < m) (hC : 0 < C) (ht : 0 < τ)
    (hn : ∀ t : ℝ, 0 ≤ ψ t)
    (hp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ψ t^2 + ψ (t-1)^2 = 1)
    (hη : 0 < η) (hs : η ≤ 1/16) (hl : min e 1 ≤ d)
    (he : 1 ≤ e) (hp₁ : p ≤ 1/16) (hg : adjacent s ⊆ J) :
    ∃ j ∈ J, coefficient m C / 4 * τ⁻¹ ≤ compAmp m C τ (fill η e d p) ψ s j := by
  obtain ⟨j, hj, hu⟩ := adjacent_lower hn hp s
  have hf : 1/2 ≤ fill η e d p := by
    have h₁ : 0 ≤ fill η e d p := Real.sqrt_nonneg _
    nlinarith [fill_large hη hs hl he hp₁]
  have hc := coefficient_pos hm hC
  refine ⟨j, hg hj, ?_⟩
  rw [compAmp, show coefficient m C / 4 * τ⁻¹ =
    coefficient m C / τ * (1/2) * (1/2) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) hf (by norm_num)
    (mul_nonneg (by positivity) (hn _))

theorem primary_cube (hγ : 0 < γ) (ht : 0 < τ) (hl : 0 < ℓ) :
    primaryRadius γ τ ℓ ^ 3 = γ * τ^2 / ℓ := by
  rw [primaryRadius, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem primary_nominal (hγ : 0 < γ) (ht : 0 < τ) (hl : 0 < ℓ)
    (m : ℕ) (C z : ℝ) :
    nominal m C (primaryRadius γ τ ℓ) (primaryAmp ℓ τ z) =
      m * C * γ * ℓ * z^2 := by
  rw [nominal, primary_cube hγ ht hl, primaryAmp]
  field_simp

theorem primary_mass (hγ : 0 < γ) (ht : 0 < τ) (hl : 0 < ℓ) (z : ℝ) :
    primaryAmp ℓ τ z * primaryRadius γ τ ℓ ^ 3 = γ * τ * z := by
  rw [primaryAmp, primary_cube hγ ht hl]
  field_simp


end CriticalNS.Pulse
