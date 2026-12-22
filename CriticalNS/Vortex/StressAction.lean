module

public import CriticalNS.Vortex.ResidualHeat
public import CriticalNS.Transport.TorusTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 分量形式的负物理梯度。各向同性项对每个投影测试场逐点为零。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus Rotations Chart Set Filter
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate

variable {D : ℝ} {H : TensorField} {p : Torus → ℝ}

def stressEntry (D : ℝ) (φ : SpatialTest) (i j : Axis) (x : Torus) : ℝ :=
  -D⁻¹ * partialX j (fun y => φ.val y i) x

theorem stressEntry_eq (D : ℝ) (φ : SpatialTest) (i j : Axis) (x : Torus) :
    stressEntry D φ i j x = stressTest D φ x j i := by
  simp [stressEntry, stressTest_apply, spatialGradient, partialSlice]

theorem stressEntry_smooth (D : ℝ) (φ : SpatialTest) (i j : Axis) :
    SmoothScalar (stressEntry D φ i j) :=
  ContDiff.mul contDiff_const (((test_smooth φ) i).partialX j)

theorem stressEntry_trace (D : ℝ) (φ : SpatialTest) (x : Torus) :
    ∑ i, stressEntry D φ i i x = 0 := by
  simp only [stressEntry, ← Finset.mul_sum]
  change -D⁻¹ * divergenceX φ.val x = 0
  rw [test_divergence_zero, Pi.zero_apply, mul_zero]

theorem stressEntry_cancel (D : ℝ) (φ : SpatialTest) (H : TensorField) (p : Torus → ℝ) (x : Torus) :
    (∑ i, ∑ j, (H i j x + p x * Hill.axis i j) * stressEntry D φ i j x) =
      ∑ i, ∑ j, H i j x * stressEntry D φ i j x := by
  simp only [add_mul, Finset.sum_add_distrib, Hill.axis_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum,
    stressEntry_trace, add_zero]

theorem matrixIntegral_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : Axis → Axis → X → ℝ} (hi : ∀ i j, Integrable (F i j) μ) :
    (∑ i, ∑ j, ∫ x, F i j x ∂μ) = ∫ x, ∑ i, ∑ j, F i j x ∂μ := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hi i j).symm

theorem stressEntry_ibp (hD : 0 < D) (hH : SmoothTensor H) (φ : SpatialTest) (i j : Axis) :
    (∫ x, H i j x * stressEntry D φ i j x ∂boxVolume D⁻¹) =
      ∫ x, D⁻¹ * (partialX j (H i j) x * φ.val x i) ∂boxVolume D⁻¹ := by
  rw [integral_boxVolume (inv_pos.mpr hD), integral_boxVolume (inv_pos.mpr hD)]
  simp_rw [stressEntry, mul_left_comm (H i j _) (-D⁻¹)]
  rw [integral_const_mul, integral_const_mul, integral_partialX_mul (hH i j) (test_smooth φ i)]
  ring

theorem stressAction (hD : 0 < D) (hH : SmoothTensor H) (hp : SmoothScalar p) (φ : SpatialTest) :
    (∑ i, ∑ j, ∫ x, (H i j x + p x * Hill.axis i j) * stressEntry D φ i j x ∂boxVolume D⁻¹) =
      ∫ x, ⟪φ.val x, D⁻¹ • tensorDiv H x⟫ ∂boxVolume D⁻¹ := by
  have ha (i j : Axis) : Integrable (fun x =>
      (H i j x + p x * Hill.axis i j) * stressEntry D φ i j x) (boxVolume D⁻¹) :=
    (((hH i j).continuous.add (hp.continuous.mul continuous_const)).mul
      (stressEntry_smooth D φ i j).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb (i j : Axis) : Integrable (fun x => H i j x * stressEntry D φ i j x) (boxVolume D⁻¹) :=
    ((hH i j).continuous.mul (stressEntry_smooth D φ i j).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc (i j : Axis) : Integrable (fun x => D⁻¹ * (partialX j (H i j) x * φ.val x i))
      (boxVolume D⁻¹) :=
    (continuous_const.mul (((hH i j).partialX j).continuous.mul
      (test_smooth φ i).continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [matrixIntegral_sum ha]
  simp_rw [stressEntry_cancel]
  rw [← matrixIntegral_sum hb]
  simp_rw [stressEntry_ibp hD hH φ]
  rw [matrixIntegral_sum hc]
  simp_rw [real_inner_smul_right, real_inner_comm _ (φ.val _), Hill.inner_sum,
    tensorDiv_apply, Finset.sum_mul, Finset.mul_sum]

end CriticalNS.Fourier
