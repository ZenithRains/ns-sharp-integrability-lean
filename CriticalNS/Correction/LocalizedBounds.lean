module

public import CriticalNS.Correction.DampedEnergy
import CriticalNS.Correction.PulseNorms
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 一条局域化频带所需的估计。h 为物理尺度，P 和 M 分别为峰值和质量，
无需假定局域化后频谱仍受限。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier
open MeasureTheory Damped Chart
open scoped Real

structure LocalizedBounds (D h P M : ℝ) (u : Slice) : Prop where
  smooth : SmoothSlice u
  mean : (∫ x, u x ∂dx) = 0
  solenoidal : divergenceX u = 0
  value : ∀ x, ‖u x‖ ≤ P
  gradient : ∀ x, ‖spatialGradient D u x‖ ≤ P/h
  mass : physicalL1 D u ≤ M
  gradientMass : (∫ x, ‖spatialGradient D u x‖ ∂boxVolume D⁻¹) ≤ M/h
  laplace : physicalL1 D (physicalLaplace D u) ≤ M/h^2

variable {D h P M : ℝ} {u : Slice}

theorem LocalizedBounds.peak_nonneg (H : LocalizedBounds D h P M u) : 0 ≤ P :=
  (norm_nonneg _).trans (H.value 0)

theorem LocalizedBounds.mass_nonneg (H : LocalizedBounds D h P M u) (hD : 0 < D) : 0 ≤ M :=
  (physicalL1_nonneg hD _).trans H.mass

theorem LocalizedBounds.mono (H : LocalizedBounds D h P M u) (hh : 0 < h)
    {P' M' : ℝ} (hp : P ≤ P') (hm : M ≤ M') : LocalizedBounds D h P' M' u where
  smooth := H.smooth
  mean := H.mean
  solenoidal := H.solenoidal
  value x := (H.value x).trans hp
  gradient x := (H.gradient x).trans (div_le_div_of_nonneg_right hp hh.le)
  mass := H.mass.trans hm
  gradientMass := H.gradientMass.trans (div_le_div_of_nonneg_right hm hh.le)
  laplace := H.laplace.trans (div_le_div_of_nonneg_right hm (sq_nonneg _))

theorem LocalizedBounds.smul_scaled (H : LocalizedBounds D h P M u) (a : ℝ) :
    LocalizedBounds D h (|a| * P) (|a| * M) (a • u) where
  smooth := H.smooth.smul _
  mean := by simp only [Pi.smul_apply,integral_smul,H.mean,smul_zero]
  solenoidal := by
    ext x
    rw [divergenceX_smul H.smooth,H.solenoidal]
    exact mul_zero _
  value x := by
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (H.value x) (abs_nonneg _)
  gradient x := by
    rw [Pulse.spatialGradient_smul H.smooth,norm_smul,Real.norm_eq_abs,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (H.gradient x) (abs_nonneg _)
  mass := by
    rw [physicalL1_smul,mul_comm (D^3) |a|,mul_assoc,← physicalL1]
    exact mul_le_mul_of_nonneg_left H.mass (abs_nonneg _)
  gradientMass := by
    simp only [Pulse.spatialGradient_smul H.smooth,norm_smul,Real.norm_eq_abs,integral_const_mul]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left H.gradientMass (abs_nonneg _)
  laplace := by
    have he : physicalLaplace D (a • u) = a • physicalLaplace D u := by
      rw [physicalLaplace,laplacianSlice_smul H.smooth,smul_comm,physicalLaplace]
    rw [he,physicalL1_smul,mul_comm (D^3) |a|,mul_assoc,← physicalL1,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left H.laplace (abs_nonneg _)

theorem LocalizedBounds.smul (H : LocalizedBounds D h P M u) (hD : 0 < D) (hh : 0 < h)
    {a : ℝ} (ha : |a| ≤ 1) : LocalizedBounds D h P M (a • u) :=
  (H.smul_scaled a).mono hh (mul_le_of_le_one_left H.peak_nonneg ha)
    (mul_le_of_le_one_left (H.mass_nonneg hD) ha)

theorem physicalEnergy_le_peak_mass {E : Type*} [NormedAddCommGroup E] {v : Torus → E}
    (hv : Continuous v) (hp : ∀ x, ‖v x‖ ≤ P) (hm : (∫ x, ‖v x‖ ∂boxVolume D⁻¹) ≤ M) :
    physicalEnergy D v ≤ P * M := by
  have hP := (norm_nonneg _).trans (hp 0)
  have hi : Integrable (fun x => ‖v x‖) (boxVolume D⁻¹) :=
    hv.norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hP)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hi.const_mul _) ?_
  exact ae_of_all _ fun x => (sq _).le.trans (mul_le_mul_of_nonneg_right (hp x) (norm_nonneg _))

theorem LocalizedBounds.energy (H : LocalizedBounds D h P M u) (hD : 0 < D) :
    physicalEnergy D u ≤ P * M :=
  physicalEnergy_le_peak_mass H.smooth.continuous H.value ((physicalL1_boxVolume hD _).symm.le.trans
    H.mass)

theorem LocalizedBounds.gradientEnergy (H : LocalizedBounds D h P M u) :
    physicalEnergy D (spatialGradient D u) ≤ P * M / h^2 := by
  refine (physicalEnergy_le_peak_mass (continuous_spatialGradient D H.smooth)
    H.gradient H.gradientMass).trans_eq ?_
  rw [div_mul_div_comm,sq]
end CriticalNS.Fourier
