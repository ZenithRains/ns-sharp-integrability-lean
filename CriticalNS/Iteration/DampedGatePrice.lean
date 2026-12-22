module

public import CriticalNS.Iteration.DampedLocalResidual
public import CriticalNS.Iteration.AdvectionBounds
public import CriticalNS.Iteration.ResidualScaling
public import CriticalNS.Correction.OrbitImpulse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# 门函数和投影二次项的两种对偶范数

分别记录力和应力。门函数的绝对值只乘一次，取值为零时不需另作分类。
二次项只需速度与物理梯度的平方积分。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open Damped Rotations CriticalNS.Scheme
open scoped ENNReal Real

variable {D R A S A' S' b ℓ P Q g : ℝ} {F G : Residual} {T : TensorField} {z : Slice}

structure DualPrice (D : ℝ) (F : Residual) (A S : ℝ) : Prop where
  force : forceNorm F ≤ ENNReal.ofReal A
  stress : stressNorm D F ≤ ENNReal.ofReal S
  force_nonneg : 0 ≤ A
  stress_nonneg : 0 ≤ S

theorem stressNorm_smul (D c : ℝ) (G : Residual) :
    stressNorm D (c • G) = ENNReal.ofReal |c| * stressNorm D G := by
  simpa [stressNorm] using dualSize_scaled (stressTest D) G zero_lt_one c

theorem equivariant_square (he : Equivariant z) : EquivariantTensor (outerTensor z z) := by
  intro γ
  rw [outerTensor_push,(equivariant_iff_push _).mp he γ]

namespace DualPrice

theorem of_stress (hD : 0 < D) (h : StressPrice D T S A) :
    DualPrice D (stressResidual D h.smooth) A S :=
  ⟨(h.project hD).2,(h.project hD).1,(physicalL1_nonneg hD _).trans h.div,
    (tensorMass_nonneg _ _).trans h.mass⟩

theorem add (h : DualPrice D F A S) (k : DualPrice D G A' S') :
    DualPrice D (F+G) (A+A') (S+S') :=
  ⟨dual_add h.force_nonneg k.force_nonneg h.force k.force,
    dual_add h.stress_nonneg k.stress_nonneg h.stress k.stress,
    add_nonneg h.force_nonneg k.force_nonneg,add_nonneg h.stress_nonneg k.stress_nonneg⟩

theorem sub (h : DualPrice D F A S) (k : DualPrice D G A' S') :
    DualPrice D (F-G) (A+A') (S+S') :=
  ⟨dual_sub h.force_nonneg k.force_nonneg h.force k.force,
    dual_sub h.stress_nonneg k.stress_nonneg h.stress k.stress,
    add_nonneg h.force_nonneg k.force_nonneg,add_nonneg h.stress_nonneg k.stress_nonneg⟩

theorem mono (h : DualPrice D F A S) (ha : A ≤ A') (hs : S ≤ S') :
    DualPrice D F A' S' :=
  ⟨h.force.trans (ENNReal.ofReal_le_ofReal ha),h.stress.trans (ENNReal.ofReal_le_ofReal hs),
    h.force_nonneg.trans ha,h.stress_nonneg.trans hs⟩

theorem budget (h : DualPrice D F A S) :
    forceNorm F + stressNorm D F ≤ ENNReal.ofReal (A+S) := by
  rw [ENNReal.ofReal_add h.force_nonneg h.stress_nonneg]
  exact add_le_add h.force h.stress

theorem smul (h : DualPrice D F A S) (g : ℝ) :
    DualPrice D (g • F) (|g| * A) (|g| * S) := by
  refine ⟨?_,?_,mul_nonneg (abs_nonneg g) h.force_nonneg,
    mul_nonneg (abs_nonneg g) h.stress_nonneg⟩
  · rw [forceNorm_smul,ENNReal.ofReal_mul (abs_nonneg g)]
    exact mul_le_mul_of_nonneg_left h.force (by positivity)
  rw [stressNorm_smul,ENNReal.ofReal_mul (abs_nonneg g)]
  exact mul_le_mul_of_nonneg_left h.stress (by positivity)

theorem gated (h : DualPrice D F A S) (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40)
    (he : EquivariantResidual F) (g : ℝ) :
    DualPrice D (gatedLayer n hR hr g F)
      (|g| * (layerForceCost n 13 17 * A)) (|g| * (layerStressCost n 13 17 * S)) := by
  have ha : DualPrice D (activeLayer n hR hr F)
      (layerForceCost n 13 17 * A) (layerStressCost n 13 17 * S) :=
    ⟨forceNorm_activeLayer n hR hr h.force,stressNorm_activeLayer n hR hr he h.stress,
      mul_nonneg (activeForce_pos n).le h.force_nonneg,
      mul_nonneg (activeStress_pos n).le h.stress_nonneg⟩
  exact ha.smul g

theorem gated_le (h : DualPrice D F A S) (n : ℕ) (hR : 0 < R) (hr : R ≤ D/40)
    (he : EquivariantResidual F) (hg : |g| ≤ 1) :
    DualPrice D (gatedLayer n hR hr g F)
      (layerForceCost n 13 17 * A) (layerStressCost n 13 17 * S) :=
  (h.gated n hR hr he g).mono
    (mul_le_of_le_one_left (mul_nonneg (activeForce_pos n).le h.force_nonneg) hg)
    (mul_le_of_le_one_left (mul_nonneg (activeStress_pos n).le h.stress_nonneg) hg)

theorem square (hD : 0 < D) (hb : 0 < b) (hℓ : 0 < ℓ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hz : SmoothSlice z) (hd : divergenceX z = 0)
    (he : physicalEnergy D z ≤ squareMass b ℓ P Q)
    (hg : physicalEnergy D (spatialGradient D z) ≤ P*Q*(sqrtBandFactor 1)^2*(1/(b*ℓ^3))) :
    DualPrice D (stressResidual D (smooth_outerTensor hz hz))
      (squareForce b ℓ P Q) (squareMass b ℓ P Q) := by
  have ht : StressPrice D (outerTensor z z) (squareMass b ℓ P Q) (squareForce b ℓ P Q) := by
    refine ⟨smooth_outerTensor hz hz,(physicalEnergy_square D z).trans_le he,
      (physicalEnergy_div hD hz hd).trans ?_⟩
    have h₀ := sqrtBandFactor_pos 0
    have h₁ := sqrtBandFactor_pos 1
    unfold squareMass at he
    unfold squareForce
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (physicalEnergy_nonneg _ _),Real.sq_sqrt (physicalEnergy_nonneg _ _)]
    exact (mul_le_mul he hg (physicalEnergy_nonneg _ _) (by positivity)).trans_eq (by field_simp)
  exact of_stress hD ht

end DualPrice
end CriticalNS.Fourier
