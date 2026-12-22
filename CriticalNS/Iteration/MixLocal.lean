module

public import CriticalNS.Iteration.MixOuter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! 将局部 L¹ 与逐点界代入混合积。梯度落在两个因子上的代价分别保留。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open Set MeasureTheory Chart Radial Damped
open scoped Real

variable {D R M H U G : ℝ} {v z : Slice} {s : Set Torus}

theorem mix_of_bounds (D : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z) (hs : MeasurableSet s)
    (hM : (∫ x in s, ‖v x‖ ∂boxVolume D⁻¹) ≤ M)
    (hH : (∫ x in s, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹) ≤ H)
    (hU : 0 ≤ U) (hG : 0 ≤ G)
    (hu : ∀ x ∈ s, ‖z x‖ ≤ U) (hg : ∀ x ∈ s, ‖spatialGradient D z x‖ ≤ G) :
    mixMass D s v z ≤ M * U ∧ mixSlope D s v z ≤ M * G + H * U := by
  have h₀ : IntegrableOn (fun x => ‖v x‖) s (boxVolume D⁻¹) :=
    (smooth_integrable_finite hv).norm.integrableOn
  have h₁ : IntegrableOn (fun x => ‖spatialGradient D v x‖) s (boxVolume D⁻¹) :=
    ((continuous_spatialGradient D hv).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)).integrableOn
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hM hU)
    rw [← integral_mul_const]
    refine setIntegral_mono_on (integrable_mixValue D hv hz).integrableOn
      (h₀.mul_const U) hs fun x hx => ?_
    exact mul_le_mul_of_nonneg_left (hu x hx) (norm_nonneg _)
  · refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hM hG)
      (mul_le_mul_of_nonneg_right hH hU))
    rw [← integral_mul_const,← integral_mul_const,← integral_add (h₀.mul_const G) (h₁.mul_const U)]
    refine setIntegral_mono_on (integrable_mixDerivative D hv hz).integrableOn
      ((h₀.mul_const G).add (h₁.mul_const U)) hs fun x hx => ?_
    refine add_le_add (mul_le_mul_of_nonneg_left (hg x hx) (norm_nonneg _)) ?_
    exact (mul_le_mul_of_nonneg_right (hu x hx) (norm_nonneg _)).trans_eq (mul_comm _ _)

theorem mix_of_peak (hD : 0 < D) (hv : SmoothSlice v) (hz : SmoothSlice z) (hs : MeasurableSet s)
    (hM : physicalL1 D v ≤ M) (hH : (∫ x, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹) ≤ H)
    (hU : 0 ≤ U) (hG : 0 ≤ G)
    (hu : ∀ x ∈ s, ‖z x‖ ≤ U) (hg : ∀ x ∈ s, ‖spatialGradient D z x‖ ≤ G) :
    mixMass D s v z ≤ M * U ∧ mixSlope D s v z ≤ M * G + H * U := by
  rw [physicalL1_boxVolume hD] at hM
  exact mix_of_bounds D hv hz hs
    ((setIntegral_le_integral (smooth_integrable_finite hv).norm
      (ae_of_all _ fun _ => norm_nonneg _)).trans hM)
    ((setIntegral_le_integral ((continuous_spatialGradient D hv).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)) (ae_of_all _ fun _ => norm_nonneg _)).trans hH)
    hU hG hu hg

theorem mixInterior_subset (n : ℕ) (hD : 0 < D) (hR : 0 < R) :
    mixInterior n D R ⊆ {x | flatDist x 0 ≤ R/D} := by
  intro x hx
  apply (le_div_iff₀' hD).mpr
  exact (show D * flatDist x 0 ≤ layer n R 8 from hx).trans (by
    linarith [(layer_range n hR (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).2])

theorem mix_inner (n : ℕ) (hD : 0 < D) (hR : 0 < R) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hM : (∫ x in {x | flatDist x 0 ≤ R/D}, ‖v x‖ ∂boxVolume D⁻¹) ≤ M)
    (hH : (∫ x, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹) ≤ H)
    (hU : 0 ≤ U) (hG : 0 ≤ G)
    (hu : ∀ x, D * flatDist x 0 ≤ layer n R 8 → ‖z x‖ ≤ U)
    (hg : ∀ x, D * flatDist x 0 ≤ layer n R 8 → ‖spatialGradient D z x‖ ≤ G) :
    mixMass D (mixInterior n D R) v z ≤ M * U ∧
      mixSlope D (mixInterior n D R) v z ≤ M * G + H * U :=
  mix_of_bounds D hv hz (measurable_mixInterior n D R)
    ((setIntegral_mono_set (smooth_integrable_finite hv).norm.integrableOn
      (ae_of_all _ fun _ => norm_nonneg _) (Filter.Eventually.of_forall
        (mixInterior_subset n hD hR))).trans hM)
    ((setIntegral_le_integral ((continuous_spatialGradient D hv).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)) (ae_of_all _ fun _ => norm_nonneg _)).trans hH)
    hU hG hu hg

theorem mix_outer (n : ℕ) (hD : 0 < D) (R : ℝ) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hM : physicalL1 D z ≤ M) (hH : (∫ x, ‖spatialGradient D z x‖ ∂boxVolume D⁻¹) ≤ H)
    (hU : 0 ≤ U) (hG : 0 ≤ G)
    (hu : ∀ x, layer n R 2 ≤ D * flatDist x 0 → ‖v x‖ ≤ U)
    (hg : ∀ x, layer n R 2 ≤ D * flatDist x 0 → ‖spatialGradient D v x‖ ≤ G) :
    mixMass D (mixExterior n D R) v z ≤ M * U ∧
      mixSlope D (mixExterior n D R) v z ≤ M * G + H * U := by
  rw [mixMass_comm,mixSlope_comm]
  exact mix_of_peak hD hz hv (measurable_mixExterior n D R) hM hH hU hG hu hg

theorem mix_large (hD : 0 < D) (hv : SmoothSlice v) (hz : SmoothSlice z)
    (hM : physicalL1 D v ≤ M) (hH : (∫ x, ‖spatialGradient D v x‖ ∂boxVolume D⁻¹) ≤ H)
    (hu : ∀ x, ‖z x‖ ≤ U) (hg : ∀ x, ‖spatialGradient D z x‖ ≤ G) :
    mixMass D univ v z ≤ M * U ∧ mixSlope D univ v z ≤ M * G + H * U :=
  mix_of_peak hD hv hz MeasurableSet.univ hM hH ((norm_nonneg _).trans (hu 0))
    ((norm_nonneg _).trans (hg 0)) (fun x _ => hu x) (fun x _ => hg x)
end CriticalNS.Fourier
