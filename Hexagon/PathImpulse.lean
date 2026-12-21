module

public import Hexagon.PathMeasure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! 轨道冲量和秩一应力的实际向量测度。保留任意非负质量因子 m。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Pulse

open MeasureTheory Set Filter Hexagon.Fourier Chart Rotations
open scoped ENNReal RealInnerProductSpace ContDiff Topology Real

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {a b m : ℝ} {A : ℝ → ℝ} {X : ℝ → Y} {ξ : Vec}

def rankTensor (ξ : Vec) : StressSpace := WithLp.toLp 2 (fun j : Axis => ξ j • ξ)

theorem rankTensor_inner (ξ v : Vec) :
    ⟪rankTensor ξ,rankTensor v⟫ = ⟪ξ,v⟫^2 := by
  rw [PiLp.inner_apply,sq, Hill.inner_sum ξ v,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ⟪ξ j • ξ,v j • v⟫ = _
  rw [real_inner_smul_left,real_inner_smul_right,Hill.inner_sum]
  ring

theorem rankTensor_norm (ξ : Vec) : ‖rankTensor ξ‖ = ‖ξ‖^2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,rankTensor_inner,real_inner_self_eq_norm_sq]

theorem rankTensor_test (ξ : Vec) (D : ℝ) (φ : SpatialTest) (x : Torus) :
    ⟪stressTest D φ x,rankTensor ξ⟫ = rankPair D ξ φ x := by
  rw [PiLp.inner_apply,rankPair,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ⟪stressTest D φ x j,ξ j • ξ⟫ = _
  rw [real_inner_smul_right,Hill.inner_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stressEntry_eq]
  ring

def impulseMeasure (hab : a ≤ b) (X : ℝ → Y) (A : ℝ → ℝ) (ξ : Vec) (m : ℝ) :=
  pathMeasure hab X (fun t => (m*deriv A t) • ξ)

def pathStress (hab : a ≤ b) (X : ℝ → Y) (A : ℝ → ℝ) (ξ : Vec) (m : ℝ) :=
  pathMeasure hab X (fun t => (m*A t^2) • rankTensor ξ)

theorem impulse_density_int (hA : AbsolutelyContinuousOnInterval A a b) (ξ : Vec) (m : ℝ) :
    IntegrableOn (fun t => (m*deriv A t) • ξ) (Ioc a b) :=
  (hA.intervalIntegrable_deriv.1.const_mul m).smul_const ξ

theorem pathStress_density_int (hA : AbsolutelyContinuousOnInterval A a b) (ξ : Vec) (m : ℝ) :
    IntegrableOn (fun t => (m*A t^2) • rankTensor ξ) (Ioc a b) := by
  have hi : IntervalIntegrable (fun t => A t ^ 2) volume a b :=
    (hA.continuousOn.pow 2).intervalIntegrable
  exact (hi.1.const_mul m).smul_const _

theorem impulseMeasure_tv (hab : a ≤ b) (hX : ContinuousOn X (Icc a b))
    (hA : AbsolutelyContinuousOnInterval A a b) (hξ : ‖ξ‖ = 1) (hm : 0 ≤ m) :
    (impulseMeasure hab X A ξ m).variation univ ≤
      ENNReal.ofReal (m * ∫ t in Ioc a b, |deriv A t|) := by
  refine (pathMeasure_tv hab hX (impulse_density_int hA ξ m)).trans_eq ?_
  simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hm,hξ,mul_one,integral_const_mul]

theorem pathStress_tv (hab : a ≤ b) (hX : ContinuousOn X (Icc a b))
    (hA : AbsolutelyContinuousOnInterval A a b) (hξ : ‖ξ‖ = 1) (hm : 0 ≤ m) :
    (pathStress hab X A ξ m).variation univ ≤
      ENNReal.ofReal (m * ∫ t in Ioc a b, A t^2) := by
  refine (pathMeasure_tv hab hX (pathStress_density_int hA ξ m)).trans_eq ?_
  simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hm,abs_of_nonneg (sq_nonneg (_ : ℝ)),
    rankTensor_norm,hξ,one_pow,mul_one,integral_const_mul]

theorem pathStress_set (hab : a ≤ b) (hX : ContinuousOn X (Icc a b))
    (hA : AbsolutelyContinuousOnInterval A a b) (ξ : Vec) (m : ℝ)
    {S : Set Y} (hS : MeasurableSet S) :
    pathStress hab X A ξ m S =
      (∫ t in (track hab X ⁻¹' S), m*A t^2 ∂volume.restrict (Ioc a b)) • rankTensor ξ := by
  rw [pathStress,pathMeasure,VectorMeasure.map_apply _ (continuous_track hab hX).measurable hS,
    withDensityᵥ_apply (pathStress_density_int hA ξ m)
      ((continuous_track hab hX).measurable hS),integral_smul_const]

theorem pathStress_positive (hab : a ≤ b) (hX : ContinuousOn X (Icc a b))
    (hA : AbsolutelyContinuousOnInterval A a b) (ξ : Vec) (hm : 0 ≤ m)
    {S : Set Y} (hS : MeasurableSet S) (v : Vec) :
    0 ≤ ⟪pathStress hab X A ξ m S,rankTensor v⟫ := by
  rw [pathStress_set hab hX hA ξ m hS,real_inner_smul_left,rankTensor_inner]
  exact mul_nonneg (integral_nonneg fun _ => mul_nonneg hm (sq_nonneg _)) (sq_nonneg _)

theorem pathStress_tv_eq (hab : a ≤ b) (hX : ContinuousOn X (Icc a b))
    (hA : AbsolutelyContinuousOnInterval A a b) (hξ : ‖ξ‖ = 1) (hm : 0 ≤ m) :
    (pathStress hab X A ξ m).variation univ =
      ENNReal.ofReal (m * ∫ t in Ioc a b, A t^2) := by
  refine le_antisymm (pathStress_tv hab hX hA hξ hm)
    (le_trans ?_ (VectorMeasure.eNorm_measure_le_variation _ _))
  rw [pathStress_set hab hX hA ξ m MeasurableSet.univ,preimage_univ,Measure.restrict_univ,
    integral_const_mul,← ofReal_norm,norm_smul,rankTensor_norm,hξ,one_pow,mul_one,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hm (integral_nonneg fun _ => sq_nonneg _))]

theorem impulseMeasure_pair [SecondCountableTopology Y] (hab : a ≤ b)
    (hX : ContinuousOn X (Icc a b)) (hA : AbsolutelyContinuousOnInterval A a b)
    (ξ : Vec) (m : ℝ) {f : Y → Vec} (hf : Continuous f) :
    vectorPairing (impulseMeasure hab X A ξ m) f =
      m * ∫ t in Ioc a b, deriv A t * ⟪ξ,f (X t)⟫ := by
  rw [impulseMeasure,pathMeasure_pair hab hX (impulse_density_int hA ξ m) hf,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by dsimp only; rw [real_inner_smul_right,real_inner_comm ξ,mul_assoc]

theorem pathStress_pair [SecondCountableTopology Y] (hab : a ≤ b)
    (hX : ContinuousOn X (Icc a b)) (hA : AbsolutelyContinuousOnInterval A a b)
    (ξ : Vec) (m : ℝ) {f : Y → StressSpace} (hf : Continuous f) :
    vectorPairing (pathStress hab X A ξ m) f =
      m * ∫ t in Ioc a b, A t^2 * ⟪f (X t),rankTensor ξ⟫ := by
  rw [pathStress,pathMeasure_pair hab hX (pathStress_density_int hA ξ m) hf,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by dsimp only; rw [real_inner_smul_right,mul_assoc]

end Hexagon.Pulse
