module

public import CriticalNS.Correction.RawJetFactor
public import CriticalNS.Correction.PhysicalLocalJet
public import CriticalNS.Correction.RawCutScale
public import CriticalNS.Correction.LocalizedSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! 从局部输入偏导到每带的投影界。完整保留峰值、总质量与闭球质量三个来源。 -/
@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open MeasureTheory Damped Bogovskii Chart Scale Radial
open scoped Real

variable {χ : Torus → ℝ} {u : Slice} {D R d B P Q ℓ a : ℝ} {K : ℕ → ℝ}

theorem CutJet.nonneg {r : ℝ} (H : CutJet r K χ) (hr : 0 < r) (n : ℕ) : 0 ≤ K n := by
  have h := (abs_nonneg _).trans (H.value (List.replicate n (0:Axis)) 0)
  rw [List.length_replicate] at h
  simpa only [zero_mul] using (le_div_iff₀ (pow_pos hr n)).mp h

theorem CutJet.raw (H : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R) (hd : 0 < d)
    (hr' : R/D < 1/2) (hu : SmoothSlice u)
    (hp : ∀ l : List Axis, l.length ≤ 2 → ∀ x, ‖physicalPartial D l u x‖ ≤ P / d^l.length)
    (hq : ∀ l : List Axis, l.length ≤ 2 →
      localBoxMass D (R/D) (physicalPartial D l u) ≤ Q / d^l.length) :
    RawCut D (min d R) (rawJetMax K curlTopFactor * P) (rawJetMax K curlMassFactor * Q)
      (unitLocal (div_pos hR hD) χ u) := by
  have ht : 0 ≤ P := by simpa only [List.length_nil,pow_zero,div_one] using
    (norm_nonneg _).trans (hp [] (by simp) 0)
  have hm : 0 ≤ Q := by simpa only [List.length_nil,pow_zero,div_one] using
    (localBoxMass_nonneg _ _ _).trans (hq [] (by simp))
  have hK := H.nonneg (div_pos hR hD)
  have hh := lt_min hd hR
  refine ⟨H.smooth_local (div_pos hR hD) hr' hu,?_,?_⟩
  · intro l hl x
    exact (H.physical_point hD hR hr' hu l (fun j => P/d^j)
      (fun b hb => hp b (hb.trans hl)) x).trans
        (unitLocalCost_uniform hh (min_le_right _ _) (min_le_left _ _)
          hK curlTopFactor_nonneg ht hl)
  · intro l hl
    exact (H.physical_mass hD hR hr' hu l (fun j => Q/d^j)
      (fun b hb => hq b (hb.trans hl))).trans
        (unitLocalCost_uniform hh (min_le_right _ _) (min_le_left _ _)
          hK curlMassFactor_nonneg hm hl)

theorem CutJet.raw_exact (H : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R) (hd : 0 < d)
    (hr' : R/D < 1/2) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : VelocityBounds D d B P Q u) :
    RawCut D (min d R) (rawJetMax K curlTopFactor * (P * bandPeak B d))
      (rawJetMax K curlMassFactor *
        min (Q * bandMass B d) (π*4/3*P * (R^3 * bandPeak B d)))
      (unitLocal (div_pos hR hD) χ u) :=
  H.raw hD hR hd hr' hu.smooth (hu.physicalPartial_point hD hd hB hP)
    (hu.localBox_exact hD hd hB hP hQ hR hr')

theorem CutJet.raw_band (H : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R) (hd : 0 < d)
    (hr' : R/D < 1/2) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : VelocityBounds D d B P Q u) :
    RawCut D (min d R) (rawJetMax K curlTopFactor * (P * bandPeak B d))
      (rawJetMax K curlMassFactor * (max Q (π*4/3*P) * localMass B R d))
      (unitLocal (div_pos hR hD) χ u) :=
  H.raw hD hR hd hr' hu.smooth (hu.physicalPartial_point hD hd hB hP)
    (hu.localBox hD hd hB hP hQ hR hr')

def loczPeakCost (D ℓ P : ℝ) (K : ℕ → ℝ) := rawPeakCost D ℓ * rawJetMax K curlTopFactor * P

def loczMassCost (D ℓ P Q : ℝ) (K : ℕ → ℝ) :=
  rawMassCost D ℓ * rawJetMax K curlMassFactor * max Q (π*4/3*P)

theorem loczPeakCost_nonneg (hℓ : 0 < ℓ) (hℓD : ℓ ≤ D) (hP : 0 ≤ P) (hK : ∀ k, 0 ≤ K k) :
    0 ≤ loczPeakCost D ℓ P K :=
  mul_nonneg (mul_nonneg (rawPeakCost_nonneg hℓ hℓD)
    (rawJetMax_nonneg hK curlTopFactor_nonneg)) hP

theorem loczMassCost_nonneg (D ℓ P : ℝ) (hQ : 0 ≤ Q) (hK : ∀ k, 0 ≤ K k) :
    0 ≤ loczMassCost D ℓ P Q K :=
  mul_nonneg (mul_nonneg (rawMassCost_nonneg _ _) (rawJetMax_nonneg hK curlMassFactor_nonneg))
    (le_max_of_le_left hQ)

theorem CutJet.loczd (H : CutJet (R/D) K χ) (hD : 0 < D) (hR : 0 < R) (hr' : R/D < 1/2)
    (hℓ : 0 < ℓ) (hℓd : ℓ ≤ d) (hℓR : ℓ ≤ R) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : VelocityBounds D d B P Q u) (ha : |a| ≤ 1) :
    LocalizedBand D R B d (loczPeakCost D ℓ P K) (loczMassCost D ℓ P Q K)
      (a • leray (unitLocal (div_pos hR hD) χ u)) := by
  have hRD : R ≤ D := ((div_le_one hD).mp (hr'.le.trans (by norm_num)))
  have h := H.raw_band hD hR (hℓ.trans_le hℓd) hr' hB hP hQ hu
  simpa only [LocalizedBand,loczPeakCost,loczMassCost,mul_assoc] using
    h.project_minimum_smul hℓ (le_min hℓd hℓR) ((min_le_right _ _).trans hRD) ha

theorem loczd_layer (n : ℕ) {i j : ℝ} (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hR : 0 < R) (hr : R ≤ D/40) (hℓ : 0 < ℓ) (hℓd : ℓ ≤ d) (hℓR : ℓ ≤ R)
    (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hu : VelocityBounds D d B P Q u)
    (ha : |a| ≤ 1) :
    LocalizedBand D R B d (loczPeakCost D ℓ P (layerCutCost n i j))
      (loczMassCost D ℓ P Q (layerCutCost n i j))
      (a • leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R i j) u)) := by
  have hD : 0 < D := by linarith
  have hs : R/D < 1/2 := (div_lt_iff₀ hD).mpr (by linarith)
  exact (layerCut_jet n hR hr hi hij hj).loczd hD hR hs hℓ hℓd hℓR hB hP hQ hu ha

theorem loczd_bands (n : ℕ) {i j : ℝ} (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (hR : 0 < R) (hr : R ≤ D/40) (hℓ : 0 < ℓ) (hℓR : ℓ ≤ R)
    (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) {U : Bands D ℓ → Slice}
    (hu : ∀ w : Bands D ℓ, VelocityBounds D (wavelength D w) B P Q (U w)) (ha : |a| ≤ 1)
    (w : Bands D ℓ) :
    LocalizedBand D R B (wavelength D w) (loczPeakCost D ℓ P (layerCutCost n i j))
      (loczMassCost D ℓ P Q (layerCutCost n i j))
      (a • leray (unitLocal (div_pos hR (by linarith : 0 < D)) (layerCut n D R i j) (U w))) :=
  loczd_layer n hi hij hj hR hr hℓ ((mem_retained hℓ).mp w.property) hℓR hB hP hQ (hu w) ha

end CriticalNS.Fourier
