module

public import CriticalNS.Iteration.StepRescale
public import CriticalNS.Scales.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 单步两个对偶范数的物理预算，恢复时分别保留相邻大参数的比值和应力小尺度。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff


open Scale
open scoped ENNReal
variable {b l a β : ℝ} {F : Residual}

def residualBudget (b a : ℝ) (F : Residual) :=
  ENNReal.ofReal b⁻¹ * forceNorm F + ENNReal.ofReal a⁻¹ * stressNorm 1 F

/-- Real-valued dual force-norm bound `‖F‖_{force} ≤ C` hiding `ENNReal.ofReal` coercion noise. -/
abbrev ForceBound (F : Residual) (C : ℝ) : Prop :=
  forceNorm F ≤ ENNReal.ofReal C

/-- Real-valued dual stress-norm bound `‖F‖_{stress, D} ≤ S` hiding `ENNReal.ofReal` coercion noise. -/
abbrev StressBound (D : ℝ) (F : Residual) (S : ℝ) : Prop :=
  stressNorm D F ≤ ENNReal.ofReal S

/-- Real-valued weighted slice-norm bound `‖f‖_{L, d, k, p} ≤ C` hiding `ENNReal.ofReal` coercion noise. -/
abbrev SliceBound (L d : ℝ) (k : ℕ) (p : ℝ≥0∞) (f : Slice) (C : ℝ) : Prop :=
  sliceNorm L d k p f ≤ ENNReal.ofReal C

@[gcongr]
theorem ForceBound.mono {C₁ C₂ : ℝ} (h : ForceBound F C₁) (hle : C₁ ≤ C₂) :
    ForceBound F C₂ :=
  h.trans (ENNReal.ofReal_le_ofReal hle)

@[gcongr]
theorem StressBound.mono {D S₁ S₂ : ℝ} (h : StressBound D F S₁) (hle : S₁ ≤ S₂) :
    StressBound D F S₂ :=
  h.trans (ENNReal.ofReal_le_ofReal hle)

@[gcongr]
theorem SliceBound.mono {L d C₁ C₂ : ℝ} {k : ℕ} {p : ℝ≥0∞} {f : Slice}
    (h : SliceBound L d k p f C₁) (hle : C₁ ≤ C₂) :
    SliceBound L d k p f C₂ :=
  h.trans (ENNReal.ofReal_le_ofReal hle)

theorem budget_scaled (hb : 0 < b) (hl : 0 < l) (F : Residual) :
    forceNorm (b⁻¹ • F) + stressNorm (1/l) (b⁻¹ • F) =
      residualBudget b (b*l) F := by
  rw [forceNorm_smul,stressNorm_rescale (one_div_pos.mpr hl),abs_of_pos (inv_pos.mpr hb),
    one_div,← mul_inv,residualBudget]

theorem budget_restored (hb : 0 < b) (hl : 0 < l) (hβ : 0 < β) (ha : 0 < a) (F : Residual) :
    residualBudget β a (b • F) =
      ENNReal.ofReal (b/β) * forceNorm F +
      ENNReal.ofReal (b*l/a) * stressNorm (1/l) F := by
  rw [residualBudget,forceNorm_smul,stressNorm_restore (one_div_pos.mpr hl),abs_of_pos hb,
    ← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ β⁻¹),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ a⁻¹),inv_mul_eq_div,inv_mul_eq_div,one_div,div_inv_eq_mul]

theorem budget_restored_le {C S : ℝ} (hb : 0 < b) (hl : 0 < l) (hβ : 0 < β) (ha : 0 < a)
    (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hf : forceNorm F ≤ ENNReal.ofReal C) (hs : stressNorm (1/l) F ≤ ENNReal.ofReal S) :
    residualBudget β a (b • F) ≤ ENNReal.ofReal (C*b/β + S*(b*l)/a) := by
  rw [budget_restored hb hl hβ ha]
  refine (add_le_add (mul_le_mul_right hf _) (mul_le_mul_right hs _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ b/β),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ b*l/a),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  ring

theorem budget_next {d C g h : ℝ} {N n : ℕ} (hd : 0 < d) (hC : 0 ≤ C)
    (hf : forceNorm F ≤ ENNReal.ofReal C)
    (hs : stressNorm (1/L d g N n) F ≤ ENNReal.ofReal (C * η (B N n) h))
    (hab : C * (B N n / B N (n+1) + B N n ^ (-h+g)) ≤ ρ N (n+1)) :
    residualBudget (B N (n+1)) (δ d g N (n+1)) (B N n • F) ≤ ENNReal.ofReal (ρ N (n+1)) := by
  refine (budget_restored_le (B_pos N n) (L_pos hd g N n) (B_pos N (n+1)) (δ_pos hd g N (n+1))
    hC (mul_nonneg hC (η_pos (B_pos N n) h).le) hf hs).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [B_mul_L]
  exact next_residual hd le_rfl (by unfold η; exact le_of_eq (by ring)) hab


end CriticalNS.Scheme
