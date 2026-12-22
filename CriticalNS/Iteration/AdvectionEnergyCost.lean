module

public import CriticalNS.Iteration.AdvectionMix

/-! 能量误差的两条独立价格，都不含残差范数的对偶代价。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

def energyShortCost (n : ℕ) (C Q Q' : ℝ) :=
  innerOldCost C * advVelocity n * Q + (Q'+Q) * outerOldCost n C

def energyLongCost (D R P P' : ℝ) := localVelocityCost D R * (P'+P)

theorem energyShortCost_nonneg (n : ℕ) (C : ℝ) {Q Q' : ℝ} (hQ : 0 ≤ Q) (hQ' : 0 ≤ Q') :
    0 ≤ energyShortCost n C Q Q' :=
  add_nonneg (mul_nonneg (mul_nonneg (innerOldCost_nonneg _) (advVelocity_nonneg _)) hQ)
    (mul_nonneg (add_nonneg hQ' hQ) (outerOldCost_nonneg _ _))

theorem energyLongCost_nonneg {D R P P' : ℝ} (hR : 0 < R) (hr : R ≤ D)
    (hP : 0 ≤ P) (hP' : 0 ≤ P') : 0 ≤ energyLongCost D R P P' :=
  mul_nonneg (localVelocityCost_nonneg hR hr) (add_nonneg hP' hP)

end CriticalNS.Fourier
