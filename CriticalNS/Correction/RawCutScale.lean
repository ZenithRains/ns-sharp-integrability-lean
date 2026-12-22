module

public import CriticalNS.Correction.RawCut
import Mathlib.Tactic.Positivity

/-! 投影价格可以延后统一到最低波长，导数尺度仍用每一带自己的 h。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open scoped Real

variable {D h ℓ P M : ℝ} {u : Slice}

theorem lerayJetLog_antitone (hD : 0 < D) (hℓ : 0 < ℓ) (hℓh : ℓ ≤ h) (c : ℝ) :
    lerayJetLog D h c ≤ lerayJetLog D ℓ c := by
  have hh := hℓ.trans_le hℓh
  have he := Real.log_le_log (div_pos hD hh) (div_le_div_of_nonneg_left hD.le hℓ hℓh)
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (add_le_add_right (div_le_div_of_nonneg_right he (Real.log_nonneg (by norm_num))) _)
    lerayBandCost_nonneg) _

theorem rawPeakCost_antitone (hD : 0 < D) (hℓ : 0 < ℓ) (hℓh : ℓ ≤ h) :
    rawPeakCost D h ≤ rawPeakCost D ℓ :=
  mul_le_mul_of_nonneg_left (lerayJetLog_antitone hD hℓ hℓh _) (Real.sqrt_nonneg _)

theorem rawMassCost_antitone (hD : 0 < D) (hℓ : 0 < ℓ) (hℓh : ℓ ≤ h) :
    rawMassCost D h ≤ rawMassCost D ℓ :=
  max_le_max le_rfl (mul_le_mul_of_nonneg_left (lerayJetLog_antitone hD hℓ hℓh _) (by norm_num))

theorem RawCut.project_minimum (H : RawCut D h P M u)
    (hℓ : 0 < ℓ) (hℓh : ℓ ≤ h) (hhD : h ≤ D) :
    LocalizedBounds D h (rawPeakCost D ℓ * P) (rawMassCost D ℓ * M) (leray u) := by
  have hh := hℓ.trans_le hℓh
  have hD := hh.trans_le hhD
  exact (H.project hh hhD).mono hh
    (mul_le_mul_of_nonneg_right (rawPeakCost_antitone hD hℓ hℓh) H.peak_nonneg)
    (mul_le_mul_of_nonneg_right (rawMassCost_antitone hD hℓ hℓh) (H.mass_nonneg hD))

theorem RawCut.project_minimum_smul (H : RawCut D h P M u)
    (hℓ : 0 < ℓ) (hℓh : ℓ ≤ h) (hhD : h ≤ D) {a : ℝ} (ha : |a| ≤ 1) :
    LocalizedBounds D h (rawPeakCost D ℓ * P) (rawMassCost D ℓ * M) (a • leray u) :=
  (H.project_minimum hℓ hℓh hhD).smul ((hℓ.trans_le hℓh).trans_le hhD) (hℓ.trans_le hℓh) ha

end CriticalNS.Fourier
