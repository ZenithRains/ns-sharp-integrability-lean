module

public import Hexagon.Scales.RateUnits
public import Hexagon.Vortex.DampedPrefixNorm
public import Hexagon.Correction.DampedWeight
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public import Hexagon.Correction.DampedChosen
public import Hexagon.Correction.PrefixGain
import Mathlib.Tactic.Positivity

/-!
# 时间截断误差前缀上确界常数
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open scoped ENNReal

def prefixTopConstant (n k : ℕ) (K W : ℝ) : ℝ :=
  W * (n+1 : ℝ) * (normCost k).toReal * K

theorem prefixTopConstant_nonneg {K W : ℝ} (hK : 0 ≤ K) (hW : 0 ≤ W) (n k : ℕ) :
    0 ≤ prefixTopConstant n k K W := by
  unfold prefixTopConstant
  positivity

end Hexagon.Damped
