module

public import CriticalNS.Iteration.PulsePairing

/-!
单个脉冲在给定时刻的导数。A' 只作用于振幅，平移速度还包括中心的宽漂移。
l 是物理周期的倒数。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale

def inputSlope (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (p : Torus)
    (A A' : ℝ) (V : Slice) :=
  A' • inputProfile l r K ξ p - l • along (A • ξ + V p) (A • inputProfile l r K ξ p)

variable {l r : ℝ} {K : Hill.Kernel}

theorem smooth_inputSlope (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (p : Torus) (A A' : ℝ) (V : Slice) :
    SmoothSlice (inputSlope l r K ξ p A A' V) := by
  have hi := inputProfile_smooth hl hr hk ξ p
  exact (hi.smul A').sub ((smooth_along (hi.smul A) _).smul l)

theorem leray_inputSlope (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (p : Torus) (A A' : ℝ) (V : Slice) :
    leray (inputSlope l r K ξ p A A' V) =
      A' • profile l r K ξ p - l • along (A • ξ + V p) (A • profile l r K ξ p) := by
  have hi := inputProfile_smooth hl hr hk ξ p
  rw [inputSlope, leray_sub (hi.smul A') ((smooth_along (hi.smul A) _).smul l),
    leray_smul hi, leray_smul (smooth_along (hi.smul A) _), leray_along (hi.smul A),
    leray_smul hi, inputProfile_leray hl hr hk]

end CriticalNS.Pulse
