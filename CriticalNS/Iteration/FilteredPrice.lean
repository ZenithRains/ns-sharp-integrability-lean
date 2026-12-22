module

public import CriticalNS.Iteration.LayerSources
public import CriticalNS.Iteration.DampedDefect
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 移动局域化与两类源。先以旧残差的高频和单元误差的低频分解第一项，第二项只对完整等变点源使用截断。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus Rotations Chart Set Filter
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate


open Damped CriticalNS.Scheme
open scoped ENNReal
variable {D r R g P S A : ℝ} {F F₀ G : Residual}

theorem DualPrice.low (h : DualPrice D F P S) (hr : 0 < r) :
    DualPrice D (lowResidual hr F) (lowMass * P) (lowMass * S) := by
  refine ⟨?_,?_,mul_nonneg lowMass_pos.le h.force_nonneg,mul_nonneg lowMass_pos.le h.stress_nonneg⟩
  · rw [ENNReal.ofReal_mul lowMass_pos.le]
    exact (lowResidual_force hr F).trans (mul_le_mul_of_nonneg_left h.force (by positivity))
  rw [ENNReal.ofReal_mul lowMass_pos.le]
  exact (lowResidual_stress hr D F).trans (mul_le_mul_of_nonneg_left h.stress (by positivity))

theorem DualPrice.high_of_force (hD : 0 < D) (hr : 0 < r) (hA : 0 ≤ A)
    (h : forceNorm F ≤ ENNReal.ofReal A) :
    DualPrice D (highResidual hr F) ((1+lowMass)*A) (lowMoment*r*D*A) := by
  have h₁ := add_pos zero_lt_one lowMass_pos
  have h₂ := mul_pos (mul_pos lowMoment_pos hr) hD
  refine ⟨?_,?_,mul_nonneg h₁.le hA,mul_nonneg h₂.le hA⟩
  · rw [ENNReal.ofReal_mul h₁.le]
    exact (highResidual_force hr F).trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [ENNReal.ofReal_mul h₂.le]
  exact (highResidual_stress hr hD F).trans (mul_le_mul_of_nonneg_left h (by positivity))

theorem prior_filter_split (hr : 0 < r) (F F₀ : Residual) :
    F - lowResidual hr F₀ = highResidual hr F + lowResidual hr (F - F₀) := by
  rw [highResidual_eq]
  have he : lowResidual hr (F - F₀) = lowResidual hr F - lowResidual hr F₀ := rfl
  rw [he]
  abel

theorem DualPrice.prior_filtered (hD : 0 < D) (hr : 0 < r) (hA : 0 ≤ A)
    (hf : forceNorm F ≤ ENNReal.ofReal A) (hd : DualPrice D (F-F₀) P S) :
    DualPrice D (F - lowResidual hr F₀)
      ((1+lowMass)*A + lowMass*P) (lowMoment*r*D*A + lowMass*S) := by
  rw [prior_filter_split]
  exact (high_of_force hD hr hA hf).add (hd.low hr)

theorem DualPrice.prior_gated (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hr : 0 < r) (hA : 0 ≤ A) (hg : |g| ≤ 1) (he : EquivariantResidual F)
    (he₀ : EquivariantResidual F₀) (hfix : gatedLayer n hR hD g F = F)
    (hf : forceNorm F ≤ ENNReal.ofReal A) (hd : DualPrice D (F-F₀) P S) :
    DualPrice D (F - gatedLayer n hR hD g (lowResidual hr F₀))
      (layerForceCost n 13 17 * ((1+lowMass)*A + lowMass*P))
      (layerStressCost n 13 17 * (lowMoment*r*D*A + lowMass*S)) := by
  have h := prior_filtered (by linarith : 0 < D) hr hA hf hd
  have k := h.gated_le n hR hD (he.sub (he₀.low hr)) hg
  rwa [map_sub,hfix] at k

theorem DualPrice.impulse_gated (n : ℕ) (hR : 0 < R) (hD : R ≤ D/40)
    (hr : 0 < r) (hA : 0 ≤ A) (hg : |g| ≤ 1) (he : EquivariantResidual G)
    (hfix : gatedLayer n hR hD g G = G) (hf : forceNorm G ≤ ENNReal.ofReal A) :
    DualPrice D (lowResidual hr G - gatedLayer n hR hD g (lowResidual hr G))
      ((1+layerForceCost n 13 17) * ((1+lowMass)*A))
      ((1+layerStressCost n 13 17) * (lowMoment*r*D*A)) := by
  have h := high_of_force (by linarith : 0 < D) hr hA hf
  have k := h.gated_le n hR hD (he.high hr) hg
  rw [(filtered_sources (F₀ := G) hr _ hfix hfix).2]
  exact (k.sub h).mono (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl)


end CriticalNS.Fourier
