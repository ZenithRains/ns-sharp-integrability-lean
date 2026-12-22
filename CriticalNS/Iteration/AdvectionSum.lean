module

public import CriticalNS.Iteration.AdvectionDyadic
public import CriticalNS.Iteration.AdvectionBand
public import CriticalNS.Iteration.ResidualSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 对流交换子采用同一分界控制两个对偶范数。按波长先求和再代入活动半径。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus Rotations Chart Set Filter
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate


open Scale Damped Radial
open scoped ENNReal
variable {b d D R C P Q P' Q' ℓ : ℝ} {n : ℕ} {v z w : Slice}

theorem AdvectionBase.band_switch (V : AdvectionBase n D R b C v)
    (hb : 1 ≤ b) (hR : 2*√b ≤ R) (hr₀ : 0 < R) (hr : R ≤ D/40) (hd : 0 < d)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hp' : 0 ≤ P') (hq' : 0 ≤ Q')
    (Z : VelocityBounds D d b P Q z) (W : LocalizedBand D R b d P' Q' w)
    (hev : Equivariant v) (hez : Equivariant z)
    (he : w = leray (unitLocal (div_pos hr₀ (by linarith : 0 < D)) (layerCut n D R 13 17) z)) :
    let A := advectionCommutator n hr₀ hr V.smooth Z.smooth W.smooth
    let E := switchCost b R (advInnerCost n C Q) (advOuterCost n C Q Q')
      (advLargeCost n D R P P') (advSwitch b R) d
    forceNorm A ≤ ENNReal.ofReal E ∧ stressNorm D A ≤ ENNReal.ofReal E := by
  have hb₀ := zero_lt_one.trans_le hb
  have ⟨h₁,h₂,_⟩ := crossing_in_window hb hR
  have hR₁ := h₁.trans h₂
  dsimp only [switchCost]
  split
  next h => exact V.band_short hR₁ hr hb₀ hd (h.trans h₂) hp hq hq' Z W hev hez he
  next h => exact V.band_long (le_min (h₁.trans (le_of_not_ge h)) hR₁) hr hb₀ hp hq hp' Z W hev hez

theorem AdvectionBase.sum (V : AdvectionBase n D R b C v)
    (hb : 1 ≤ b) (hx : 2*√b ≤ R) (hR : 0 < R) (hr : R ≤ D/40)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hp' : 0 ≤ P') (hq' : 0 ≤ Q')
    {Z W : Bands D ℓ → Slice}
    (hz : ∀ w : Bands D ℓ, VelocityBounds D (wavelength D w) b P Q (Z w))
    (hw : ∀ w : Bands D ℓ, LocalizedBand D R b (wavelength D w) P' Q' (W w))
    (hev : Equivariant v) (hez : ∀ w, Equivariant (Z w))
    (he : ∀ w, W w = leray (unitLocal (div_pos hR (by linarith : 0 < D))
      (layerCut n D R 13 17) (Z w))) :
    let A := ∑ w, advectionCommutator n hR hr V.smooth (hz w).smooth (hw w).smooth
    let E := advCost b R (advInnerCost n C Q) (advOuterCost n C Q Q')
      (advLargeCost n D R P P')
    forceNorm A ≤ ENNReal.ofReal E ∧ stressNorm D A ≤ ENNReal.ofReal E := by
  have hD : 0 < D := by linarith
  have hb₀ := zero_lt_one.trans_le hb
  have hi := advInnerCost_nonneg n C hq
  have ho := advOuterCost_nonneg n C hq hq'
  have hg := advLargeCost_nonneg n hR (by linarith : R ≤ D) hp hp'
  have hcost := switch_bands (ℓ := ℓ) hb₀ hR hD hi ho hg
  have hn (w : Bands D ℓ) := switchCost_nonneg hb₀ hR (wavelength_pos hD w) hi ho hg (advSwitch b R)
  have ht (w : Bands D ℓ) := V.band_switch hb hx hR hr (wavelength_pos hD w)
    hp hq hp' hq' (hz w) (hw w) hev (hez w) (he w)
  exact ⟨dualSize_sum_bound (fun i _ => hn i) (fun i _ => (ht i).1) hcost,
    dualSize_sum_bound (fun i _ => hn i) (fun i _ => (ht i).2) hcost⟩


end CriticalNS.Fourier
