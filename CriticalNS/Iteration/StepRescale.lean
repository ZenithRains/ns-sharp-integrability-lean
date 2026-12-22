module

public import CriticalNS.Iteration.TraceMeasurable
public import CriticalNS.Iteration.ResidualScaling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 局部单步方程的双向单位换算。物理体积因子在测试配对中保留，速度与时间斜率各自换元。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open MeasureTheory Set Filter CriticalNS.Fourier Chart Rotations Damped
open scoped Real FourierTransform Topology ContDiff

open Scale
open scoped ENNReal RealInnerProductSpace
variable {b l D : ℝ} {u X : Slice} {F : Residual}

theorem boxPair_scale (hl : 0 < l) (φ : SpatialTest) (u : Slice) :
    boxPair (1/l) φ u = (l^3)⁻¹ * boxPair 1 φ u := by
  unfold boxPair
  rw [one_div,inv_inv,integral_boxVolume hl,inv_one,integral_boxVolume zero_lt_one]
  simp

theorem selfAdvection_scale (hu : SmoothSlice u) (D c : ℝ) :
    physicalAdvection D (c • u) (c • u) =
      (c^2 * D⁻¹) • physicalAdvection 1 u u := by
  rw [physicalAdvection_smul hu]
  funext x
  simp only [Pi.smul_apply,physicalAdvection_apply,PiLp.smul_apply,
    physicalDiff,inv_one,one_smul,smul_eq_mul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_smul]
  ring_nf

theorem momentum_rescale (hb : 0 < b) (hl : 0 < l)
    (hu : SmoothSlice u) (hd : divergenceX u = 0) (X : Slice) :
    momentum (1/l) (√b)⁻¹ ((U b l)⁻¹ • u) (((U b l)⁻¹ * timeUnit b l) • X) =
      ((U b l)⁻¹ * timeUnit b l) • momentum 1 1 u X := by
  have hd' : divergenceX ((U b l)⁻¹ • u) = 0 := by
    rw [divergenceX_smul hu,hd]
    funext x
    simp
  have hν : (√b)⁻¹ * ((1/l)^2)⁻¹ * (U b l)⁻¹ = (U b l)⁻¹ * timeUnit b l := by
    unfold timeUnit U
    field_simp
  have hq : (U b l)⁻¹ ^ 2 * (1/l)⁻¹ = (U b l)⁻¹ * timeUnit b l := by
    rw [one_div,inv_inv,timeUnit]
    ring
  rw [momentum, momentum, physicalDiv_outer (hu.smul _) (hu.smul _) hd',
    physicalDiv_outer hu hu hd, selfAdvection_scale hu, hq, physicalLaplace,
    laplacianSlice_smul hu, smul_smul, smul_smul, hν, physicalLaplace]
  simp only [one_pow,inv_one,one_smul,smul_add,smul_sub]

theorem scaled_pair (hb : 0 < b) (hl : 0 < l)
    (hu : SmoothSlice u) (hd : divergenceX u = 0) (X : Slice) (φ : SpatialTest) :
    boxPair (1/l) φ
      (momentum (1/l) (√b)⁻¹ ((U b l)⁻¹ • u) (((U b l)⁻¹ * timeUnit b l) • X)) =
      b⁻¹ * boxPair 1 φ (momentum 1 1 u X) := by
  rw [momentum_rescale hb hl hu hd,boxPair_smul,boxPair_scale hl,← mul_assoc]
  congr 1
  unfold timeUnit U
  have hs := Real.sq_sqrt hb.le
  field_simp
  nlinarith

theorem StepEquation.rescale_iff (hb : 0 < b) (hl : 0 < l)
    (hu : SmoothSlice u) (hd : divergenceX u = 0) :
    StepEquation (1/l) (√b)⁻¹ ((U b l)⁻¹ • u)
      (((U b l)⁻¹ * timeUnit b l) • X) (b⁻¹ • F) ↔ StepEquation 1 1 u X F := by
  unfold StepEquation
  simp only [LinearMap.smul_apply,smul_eq_mul,scaled_pair hb hl hu hd,
    mul_right_inj' (inv_pos.mpr hb).ne']

end CriticalNS.Scheme
