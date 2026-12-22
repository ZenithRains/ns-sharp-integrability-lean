module

public import CriticalNS.Scales.RateUnits
public import CriticalNS.Vortex.DampedPrefixNorm
public import CriticalNS.Correction.DampedWeight
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public import CriticalNS.Correction.DampedChosen
public import CriticalNS.Correction.PrefixGain
import Mathlib.Tactic.Positivity

/-!
# 时间截断误差前缀上确界常数
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open scoped ENNReal

def prefixTopConstant (n k : ℕ) (K W : ℝ) : ℝ :=
  W * (n+1 : ℝ) * (normCost k).toReal * K

theorem prefixTopConstant_nonneg {K W : ℝ} (hK : 0 ≤ K) (hW : 0 ≤ W) (n k : ℕ) :
    0 ≤ prefixTopConstant n k K W := by
  unfold prefixTopConstant
  positivity

end CriticalNS.Damped
