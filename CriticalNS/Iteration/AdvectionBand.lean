module

public import CriticalNS.Iteration.AdvectionPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 对每个真实频带给出两种对流交换界。在 1 ≤ d ≤ R 的重叠区可自由选用。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Radial Damped Scale Rotations
open scoped Real ENNReal

variable {D R B C d P Q P' Q' : ℝ} {n : ℕ} {v w z : Slice}

theorem AdvectionBase.band_short (V : AdvectionBase n D R B C v)
    (hR : 1 ≤ R) (hr : R ≤ D/40) (hb : 0 < B) (hd : 0 < d) (hdr : d ≤ R)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hQ' : 0 ≤ Q')
    (Z : VelocityBounds D d B P Q z) (W : LocalizedBand D R B d P' Q' w)
    (hev : Equivariant v) (hez : Equivariant z)
    (he : w = leray (unitLocal (div_pos (zero_lt_one.trans_le hR)
      (by linarith : 0 < D)) (layerCut n D R 13 17) z)) :
    let A := advectionCommutator n (zero_lt_one.trans_le hR) hr V.smooth Z.smooth W.smooth
    let E := advInnerCost n C Q * advShort B R d + advOuterCost n C Q Q' * advFar B R d
    forceNorm A ≤ ENNReal.ofReal E ∧ stressNorm D A ≤ ENNReal.ofReal E := by
  intro A E
  have hD : 0 < D := by linarith
  have hR₀ := zero_lt_one.trans_le hR
  have Z' := band_unprojected hD hd hb hP hQ Z
  have W' := band_localized_small W hd hdr hQ'
  obtain ⟨hi,hi'⟩ := V.inner_pair hR hr hb hd hQ Z' W.smooth he
  obtain ⟨ha,ha'⟩ := V.outer_pair hD hR hb hd hQ Z'
  obtain ⟨hb₀,hb'⟩ := V.outer_pair hD hR hb hd hQ' W'
  have hf := activeForce_pos n
  have hs := activeStress_pos n
  have hc := layerCutCost_nonneg n (by norm_num : (3:ℝ) < 7) 1
  have hcl := div_le_self hc hR
  have hfar := advFar_nonneg hb hR₀ hd
  have ho := outerOldCost_nonneg n C
  constructor
  · refine (advection_small_force n hR₀ hr V.smooth Z.smooth W.smooth V.div
      Z.solenoidal W.solenoidal).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ advInnerCost n C Q * advShort B R d + outerOldCost n C * Q' * advFar B R d +
          (2 + layerForceCost n 13 17) * (outerOldCost n C * Q * advFar B R d) +
          2 * (1 + layerForceCost n 13 17) * layerCutCost n 3 7 1 *
            (outerOldCost n C * Q * advFar B R d) := by
        have hmass := mixMass_nonneg D (mixExterior n D R) v z
        gcongr
      _ ≤ E := by
        refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (le_max_right _ _) hfar))
        exact le_of_eq (by ring)
  · refine (advection_small_stress n hR₀ hr V.smooth Z.smooth W.smooth hev hez).trans
      (ENNReal.ofReal_le_ofReal (add_le_add hi ?_))
    refine le_trans (mul_le_mul_of_nonneg_left
      (add_le_add hb₀ (mul_le_mul_of_nonneg_left ha (by positivity))) (by norm_num)) ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (le_max_left _ _) hfar)

theorem AdvectionBase.band_long (V : AdvectionBase n D R B C v)
    (hh : 1 ≤ min d R) (hr : R ≤ D/40) (hb : 0 < B)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hP' : 0 ≤ P')
    (Z : VelocityBounds D d B P Q z) (W : LocalizedBand D R B d P' Q' w)
    (hev : Equivariant v) (hez : Equivariant z) :
    let A := advectionCommutator n (zero_lt_one.trans_le (le_min_iff.mp hh).2)
      hr V.smooth Z.smooth W.smooth
    let E := advLargeCost n D R P P' * advLong B R d
    forceNorm A ≤ ENNReal.ofReal E ∧ stressNorm D A ≤ ENNReal.ofReal E := by
  intro A E
  obtain ⟨hd,hR⟩ := le_min_iff.mp hh
  have hd₀ := zero_lt_one.trans_le hd
  have hR₀ := zero_lt_one.trans_le hR
  have hD : 0 < D := by linarith
  have hRD : R ≤ D := by linarith
  have Z' := band_unprojected hD hd₀ hb hP hQ Z
  obtain ⟨ha,ha'⟩ := V.large_pair hD hR hRD hb hd₀ hP hd Z'
  obtain ⟨hb₀,hb'⟩ := V.large_pair hD hR hRD hb hd₀ hP' hh W
  have hf := activeForce_pos n
  have hs := activeStress_pos n
  have hl := advLong_nonneg hb R hd₀
  constructor
  · refine (advection_large_force n hR₀ hr V.smooth Z.smooth W.smooth V.div
      Z.solenoidal W.solenoidal).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans (add_le_add hb' (mul_le_mul_of_nonneg_left ha' hf.le)) ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (le_max_right _ _) hl)
  · refine (advection_large_stress n hR₀ hr V.smooth Z.smooth W.smooth hev hez).trans
      (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans (mul_le_mul_of_nonneg_left
      (add_le_add hb₀ (mul_le_mul_of_nonneg_left ha hs.le)) (by norm_num)) ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (le_max_left _ _) hl)

end CriticalNS.Fourier
