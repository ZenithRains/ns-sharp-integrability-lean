module

public import CriticalNS.Iteration.DampedDefectMargin
public import CriticalNS.Iteration.AdvectionSum
public import CriticalNS.Iteration.DampedAverage
public import CriticalNS.Iteration.DampedLocalStep
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# 分离局域方程的两个主源

低通始终在门函数内侧。完整旧源 A 与实际用于校正的 F 可以不同。
对流交换子先按带求和，静止时直接消失，不用在小半径上取对流价格。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS

open Damped CriticalNS.Fourier Chart Radial Pulse Rotations Scale MeasureTheory Set
open scoped Real ENNReal

variable {D R b ℓ C g P Q : ℝ} {z w y : Slice}

namespace Fourier

variable {v : Slice}

def localRemainder (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40) (g : ℝ)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) (hy : SmoothSlice y)
    (T : Residual) : Residual :=
  sliceResidual D hy + advectionCommutator n hR hr hv hz hw + localDefect n hR hr g T hz hw

theorem localResidual_source (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40) (hℓ : 0 < ℓ) (g : ℝ)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) (hy : SmoothSlice y)
    (A F G T : Residual) :
    let C := gatedLayer n hR hr g
    A + localResidual n hR hr hℓ g hv hz hw hy F G T + lowResidual hℓ G =
      (A - C (lowResidual hℓ F)) + (lowResidual hℓ G - C (lowResidual hℓ G)) +
        localRemainder n hR hr g hv hz hw hy T := by
  intro C
  rw [localResidual_defect]
  unfold localRemainder C
  abel

theorem DualPrice.zero (D : ℝ) : DualPrice D 0 0 0 := by
  refine ⟨?_,?_,le_rfl,le_rfl⟩ <;> simp [forceNorm,stressNorm,dualSize]

theorem LinearBounds.dual {s A T : ℝ} (h : LinearBounds D s A T y)
    (hD : 0 < D) (ht : 0 ≤ T) : DualPrice D (sliceResidual D h.smooth) A T :=
  ⟨h.force hD,h.stress,(physicalL1_nonneg hD _).trans h.mass,ht⟩

theorem advectionCommutator_quiet (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40)
    (hv : SmoothSlice v) (hz : SmoothSlice z) (hw : SmoothSlice w) (h : v = 0) :
    advectionCommutator n hR hr hv hz hw = 0 := by
  have hD : 0 < D := by linarith
  rw [advectionCommutator,advectiveResidual_zero hD hv hw h,advectiveResidual_zero hD hv hz h,
    map_zero,sub_zero]

def activeAdvPrice (n : ℕ) (D ℓ b R C P Q : ℝ) :=
  let K := layerCutCost n 13 17
  let p := loczPeakCost D ℓ P K
  let q := loczMassCost D ℓ P Q K
  advCost b R (advInnerCost n C Q) (advOuterCost n C Q q) (advLargeCost n D R P p)

theorem activeAdvPrice_nonneg (n : ℕ) (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D)
    (hb : 0 < b) (hR : 0 < R) (hr : R ≤ D) (C : ℝ) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    0 ≤ activeAdvPrice n D ℓ b R C P Q := by
  have h₀ := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hf := advFactor_nonneg hb hR (advInnerCost_nonneg n C hq)
    (advOuterCost_nonneg n C hq (loczMassCost_nonneg D ℓ P hq h₀))
    (advLargeCost_nonneg n hR hr hp (loczPeakCost_nonneg hℓ hℓD hp h₀))
  exact mul_nonneg hf (by positivity)

theorem AdvectionBase.total {Z : Bands D ℓ → Slice} {n : ℕ} (V : AdvectionBase n D R b C v)
    (hb : 1 ≤ b) (hx : 2*√b ≤ R) (hR : 0 < R) (hr : R ≤ D/40)
    (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (h : ∀ i : Bands D ℓ, VelocityBounds D (wavelength D i) b P Q (Z i))
    (hev : Equivariant v) (hez : ∀ i, Equivariant (Z i))
    (hz : SmoothSlice (∑ i, Z i)) (hw : SmoothSlice w)
    (hw' : w = leray (unitLocal (div_pos hR (by linarith : 0 < D))
      (layerCut n D R 13 17) (∑ i, Z i))) :
    let A := activeAdvPrice n D ℓ b R C P Q
    DualPrice D (advectionCommutator n hR hr V.smooth hz hw) A A := by
  intro A
  have hD : 0 < D := by linarith
  have hb₀ := zero_lt_one.trans_le hb
  have hRD : R ≤ D := by linarith
  have hℓD := hℓR.trans hRD
  have h₀ := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  let W i := leray (unitLocal (div_pos hR hD) (layerCut n D R 13 17) (Z i))
  have hu (i : Bands D ℓ) : LocalizedBand D R b (wavelength D i)
      (loczPeakCost D ℓ P (layerCutCost n 13 17)) (loczMassCost D ℓ P Q (layerCutCost n 13 17))
      (W i) := by
    simpa only [one_smul] using loczd_bands n (by norm_num : (0:ℝ) ≤ 13)
      (by norm_num : (13:ℝ) < 17) (by norm_num) hR hr hℓ hℓR hb₀ hp hq h
      (by norm_num : |(1:ℝ)| ≤ 1) i
  have he : w = ∑ i, W i := hw'.trans (by
    simpa only [one_smul] using projected_active_sum n hD hR hr (fun i => (h i).smooth) 1)
  have ha := V.sum hb hx hR hr hp hq (loczPeakCost_nonneg hℓ hℓD hp h₀)
    (loczMassCost_nonneg D ℓ P hq h₀) h hu hev hez (fun _ => rfl)
  have hn := activeAdvPrice_nonneg n hℓ hℓD hb₀ hR hRD C hp hq
  clear hw'
  subst w
  rw [advectionCommutator_sum n hR hr V.smooth (fun i => (h i).smooth) (fun i => (hu i).smooth)]
  exact ⟨ha.1,ha.2,hn,hn⟩

end Fourier
end CriticalNS
