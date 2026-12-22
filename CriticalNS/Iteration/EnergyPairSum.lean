module

public import CriticalNS.Iteration.EnergyDyadic
public import CriticalNS.Iteration.AdvectionEnergy
public import CriticalNS.Iteration.AdvectionScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 真实局域化前后的能量配对。以速度差控制新增误差，对整个频带族使用加权的两种价格。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus Rotations Chart Set Filter
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate


open Scale Damped Radial
variable {b d D R C P Q P' Q' ℓ : ℝ} {n : ℕ} {v z w : Slice}

theorem AdvectionBase.pair_profile (V : AdvectionBase n D R b C v)
    (hb : 0 < b) (hR : 0 < R) (hr : R ≤ D/40) (hd : 0 < d)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hq' : 0 ≤ Q')
    (Z : VelocityBounds D d b P Q z) (W : LocalizedBand D R b d P' Q' w)
    (he : w = leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R 13 17) z)) :
    mixMass D univ v (w-z) ≤ pairProfile b R
      (energyShortCost n C Q Q') (energyLongCost D R P P') d := by
  have hD : 0 < D := by linarith
  have hz := band_unprojected hD hd hb hp hq Z
  have hw := LocalizedBounds.mono W (lt_min hd hR) le_rfl
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hq')
  have hf : advLocal b R d ≤ d/R := by
    have h := Real.sqrt_pos.mpr hb
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (bandMass_le hb hd) (inv_pos.mpr h).le)
      hR.le).trans_eq (by field_simp)
  refine le_min ((V.energy_short_exact hR hr hz hw he).trans
    (mul_le_mul_of_nonneg_left hf (energyShortCost_nonneg n C hq hq'))) ?_
  rw [← advection_large hb hd]
  exact V.energy_long_exact hD hR hz W

theorem AdvectionBase.pair_sum (V : AdvectionBase n D R b C v)
    (hb : 0 < b) (hR : 0 < R) (hr : R ≤ D/40)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hp' : 0 ≤ P') (hq' : 0 ≤ Q')
    {Z W : Bands D ℓ → Slice}
    (hz : ∀ w : Bands D ℓ, VelocityBounds D (wavelength D w) b P Q (Z w))
    (hw : ∀ w : Bands D ℓ, LocalizedBand D R b (wavelength D w) P' Q' (W w))
    (he : ∀ w, W w = leray (unitLocal (div_pos hR (by linarith : 0 < D))
      (layerCut n D R 13 17) (Z w))) :
    |∫ x, ⟪v x,(∑ i, W i) x⟫ ∂boxVolume D⁻¹| ≤
      |∫ x, ⟪v x,(∑ i, Z i) x⟫ ∂boxVolume D⁻¹| +
        pairPrice b R (energyShortCost n C Q Q') (energyLongCost D R P P') := by
  have hD : 0 < D := by linarith
  have hp₀ := energyLongCost_nonneg hR (by linarith : R ≤ D) hp hp'
  have hq₀ := energyShortCost_nonneg n C hq hq'
  refine (locen D V.smooth (fun i => (hz i).smooth) (fun i => (hw i).smooth)).trans
    (add_le_add le_rfl ?_)
  exact (Finset.sum_le_sum fun (i : Bands D ℓ) _ => V.pair_profile hb hR hr (wavelength_pos hD i)
    hp hq hq' (hz i) (hw i) (he i)).trans (sum_pairProfile hb hR hD hq₀ hp₀)


theorem localized_pair_price {N : ℕ} {κ A : ℝ}
    (hN : 2 ≤ N) (hb : 0 < b) (hk : 0 < κ) (hr : κ*b ≤ R) (hRD : R ≤ D)
    (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R) (ha : 0 ≤ A)
    (hA : lerayDepth D ℓ ≤ A * m N n ^ 4) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (C : ℝ) :
    let H := layerCutCost n 13 17
    let I := energyShortCost n C Q (loczMassCost D ℓ P Q H)
    let G := energyLongCost D R P (loczPeakCost D ℓ P H)
    let I₀ := energyShortScale A C * max Q (π*4/3*P)
    let G₀ := energyLongScale A * P
    pairPrice b R I G ≤ 22/7 * ((I₀^3 * G₀ / κ)^((1:ℝ)/4) *
      m N n^((59:ℝ)/4) * (√b)⁻¹) := by
  intro H I G I₀ G₀
  have hm := zero_lt_one.trans_le (adv_m_ge_one hN n)
  have hR := (mul_pos hk hb).trans_le hr
  have hd := hℓR.trans hRD
  have hH : ∀ k, 0 ≤ H k := layerCutCost_nonneg n (by norm_num : (13:ℝ) < 17)
  have hi : 0 ≤ I := energyShortCost_nonneg n C hQ (loczMassCost_nonneg D ℓ P hQ hH)
  have hg : 0 ≤ G := energyLongCost_nonneg hR hRD hP (loczPeakCost_nonneg hℓ hd hP hH)
  have hi₀ : 0 ≤ I₀ := mul_nonneg (energyShortScale_nonneg ha C) (le_max_of_le_left hQ)
  have hg₀ : 0 ≤ G₀ := mul_nonneg (energyLongScale_nonneg ha) hP
  have hi' : I ≤ I₀ * m N n ^ 15 := (energyShortCost_scale hN hℓ hd hA C P hQ).trans_eq
    (by unfold I₀; ring)
  have hg' : G ≤ G₀ * m N n ^ 14 := (energyLongCost_scale hN hR hRD hℓ hℓR hA hP).trans_eq
    (by unfold G₀; ring)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 22/7)
  have he := energy_cost_scaled hb hk hr hm hi hg hi₀ hg₀ hi' hg'
  rw [show ((3:ℝ)*(↑(15:ℕ)) + (↑(14:ℕ)))/4 = 59/4 by norm_num] at he
  exact he


end CriticalNS.Fourier
