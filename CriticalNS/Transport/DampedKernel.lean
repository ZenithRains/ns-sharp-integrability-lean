module

public import CriticalNS.Transport.DampedConvolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 欧氏正核到实际漂移包络

同一实核 W 用于所有波长。频率半径 R 依照 Mathlib 的 Fourier 约定，
核矩使用相位包含 2π 的 scaledFrequency。慢变系数取一。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Chart CriticalNS.Fourier Set MeasureTheory UnitAddTorus Rotations
open scoped Real FourierTransform ComplexConjugate

/-- 应用需要的欧氏正核性质。未要求 W 可微。 -/
structure EuclideanEnvelope (W : Vec → ℝ) (p : ℕ) (c R : ℝ) : Prop where
  pos : 0 < c
  integrable : Integrable W
  lower : ∀ z, c / (1 + ‖z‖) ^ p ≤ W z
  slow : ∀ z w, W (z-w) ≤ (1 + ‖w‖) ^ p * W z
  band : ∀ ξ, R < ‖ξ‖ → 𝓕 (fun y => (W y : ℂ)) ξ = 0

def envelopeSymbol (W : Vec → ℝ) (h : ℝ) (k : Axis → ℤ) : ℂ :=
  𝓕 (fun y => (W y : ℂ)) (h • frequency k)

def envelopeRadius (R : ℝ) : ℝ := max 1 (2 * π * R)

theorem one_le_radius (R : ℝ) : 1 ≤ envelopeRadius R := le_max_left _ _

variable {h L r c R a b : ℝ} {p : ℕ} {W : Vec → ℝ}

theorem envelopeSymbol_conj (W : Vec → ℝ) (h : ℝ) (k : Axis → ℤ) :
    envelopeSymbol W h (-k) = conj (envelopeSymbol W h k) := by
  unfold envelopeSymbol
  rw [← fourier_scaled_wrap, ← fourier_scaled_wrap, ← integral_conj]
  simp only [neg_neg, map_mul, Complex.conj_ofReal, mFourier_neg, starRingEnd_self_apply]

namespace EuclideanEnvelope

theorem nonneg (hw : EuclideanEnvelope W p c R) (z : Vec) : 0 ≤ W z :=
  le_trans (div_nonneg hw.pos.le (by positivity)) (hw.lower z)

theorem support (hw : EuclideanEnvelope W p c R) (h : ℝ)
    (k : Axis → ℤ) (hk : envelopeRadius R < ‖scaledFrequency h k‖) :
    envelopeSymbol W h k = 0 := by
  have he : ‖scaledFrequency h k‖ = 2 * π * ‖h • frequency k‖ := by
    rw [scaledFrequency, ← smul_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * π)]
  rw [he] at hk
  exact hw.band _ ((mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * π)).mp
    ((le_max_right _ _).trans_lt hk))

theorem finite (hw : EuclideanEnvelope W p c R) (hh : 0 < h) :
    FiniteSymbol (envelopeSymbol W h) :=
  FiniteSymbol.of_radius (R := envelopeRadius R) hh
    (fun k hk => le_of_not_gt (fun h' => hk (hw.support _ k h'))) (envelopeSymbol_conj W h)

theorem kernel_nonneg (hw : EuclideanEnvelope W p c R) (hh : 0 < h) (x : Torus) :
    0 ≤ kernel (envelopeSymbol W h) x :=
  (hw.finite hh).nonneg_transfer hw.integrable (a := h) (fun _ => rfl) hw.nonneg x

theorem kernel_slow (hw : EuclideanEnvelope W p c R) (hh : 0 < h) (x y : Torus) :
    kernel (envelopeSymbol W h) y ≤
      (1 + flatDist x y / h) ^ p * (1 * kernel (envelopeSymbol W h) x) := by
  have hs := (hw.finite hh).slow_transfer hw.integrable hh (fun _ => rfl) hw.slow x (x-y)
  have he : flatDist (x-y) 0 = flatDist x y := by
    simpa only [sub_self] using flatDist_sub x y y
  rw [sub_sub_cancel, he] at hs
  rwa [one_mul]

theorem kernel_mass (hw : EuclideanEnvelope W p c R) (hh : 0 < h) :
    (∫ x, kernel (envelopeSymbol W h) x ∂dx) = ∫ z, W z := by
  simpa only [mul_one] using (hw.finite hh).real_transfer hw.integrable (a := h)
    (fun _ => rfl) (w := fun _ => 1) continuous_const

theorem kernel_comparison (hw : EuclideanEnvelope W p c R) (hh : 0 < h) (x : Torus) :
    |kernel (lowSymbol (h/2)) x| ≤ comparisonCost p c * kernel (envelopeSymbol W h) x :=
  low_compare_scaled (hw.finite hh) hh hw.integrable (fun _ => rfl) hw.pos hw.lower x

end EuclideanEnvelope


def velocityBand (L r : ℝ) (v : Velocity) (t : ℝ) : Slice :=
  vectorMultiplier (bandSymbol (r / L)) (v t)

def physicalEnvelope (W : Vec → ℝ) (L r : ℝ) (v : Velocity) (t : ℝ) : Torus → ℝ :=
  envelope (envelopeSymbol W (r / L)) r (velocityBand L r v t)

variable {v : Velocity} {t : ℝ}

namespace EuclideanEnvelope

theorem mass (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (hr : 0 < r) (v : Velocity)
    (t : ℝ) :
    (∫ x, physicalEnvelope W L r v t x ∂dx) =
      (∫ z, W z) * (r⁻¹ * ∫ y, ‖velocityBand L r v t y‖ ∂dx) := by
  rw [physicalEnvelope, envelope_mass (hw.finite (div_pos hr hL)), hw.kernel_mass (div_pos hr hL)]

theorem sup_le (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (hr : 0 < r) {B : ℝ}
    (hb : ∀ᵐ y ∂dx, ‖velocityBand L r v t y‖ ≤ B) (x : Torus) :
    |physicalEnvelope W L r v t x| ≤ (∫ z, W z) * (r⁻¹ * B) := by
  have hh := div_pos hr hL
  have h := envelope_sup_le (hw.finite hh) hr ((finite_bandSymbol hh).smooth_vector _).integrable
    hb x
  simp_rw [abs_of_nonneg (hw.kernel_nonneg hh _), hw.kernel_mass hh] at h
  exact h

theorem band_smooth (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (hr : 0 < r)
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ)) :
    SpatiallySmooth (fun t => physicalEnvelope W L r v t ∘ wrap) (Icc a b) :=
  smooth_envelope_band (hw.finite (div_pos hr hL)) (div_pos hr hL) r
    (fun k _ i => continuousOn_coeff_vector hv k i)

theorem band_nonneg (hw : EuclideanEnvelope W p c R) (hL : 0 < L) (hr : 0 < r)
    (v : Velocity) (t : ℝ) (x : Torus) : 0 ≤ physicalEnvelope W L r v t x :=
  envelope_nonneg (hw.finite (div_pos hr hL)) (hw.kernel_nonneg (div_pos hr hL)) hr
    ((finite_bandSymbol (div_pos hr hL)).smooth_vector _).integrable x

end EuclideanEnvelope

end CriticalNS.Damped
