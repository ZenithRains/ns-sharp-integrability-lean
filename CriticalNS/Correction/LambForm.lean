module

public import CriticalNS.Correction.DampedAdvection
public import CriticalNS.Correction.UnitTestDual
public import CriticalNS.Correction.TorusMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 输运项的涡量表示。使用任意两个场的逐分量公式，同时得到平方项和混合项。恒等式本身无需散度约束。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus Rotations Chart Set Filter
open scoped Real FourierTransform RealInnerProductSpace Topology ContDiff ComplexConjugate

open Damped Bogovskii

variable {u v : Slice} {D : ℝ}

def lamb (D : ℝ) (u v : Slice) : Slice := fun x => D⁻¹ • crossVec (curlX u x) (v x)

theorem lamb_smooth (hu : SmoothSlice u) (hv : SmoothSlice v) (D : ℝ) :
    SmoothSlice (lamb D u v) := by
  intro i
  simp only [lamb,PiLp.smul_apply,smul_eq_mul,cross_coord]
  exact ContDiff.mul contDiff_const
    (ContDiff.sub (ContDiff.mul (smooth_curlX hu _) (hv _))
      (ContDiff.mul (smooth_curlX hu _) (hv _)))

theorem lamb_orthogonal (D : ℝ) (u v : Slice) (x : Torus) : ⟪v x,lamb D u v x⟫ = 0 := by
  rw [lamb,real_inner_smul_right,real_inner_comm,cross_inner_cyclic]
  have hz : crossVec (v x) (v x) = 0 := by
    ext i
    rw [cross_coord,mul_comm,sub_self,PiLp.zero_apply]
  rw [hz,inner_zero_right,mul_zero]

theorem lamb_coord (D : ℝ) (u v : Slice) (x : Torus) (i : Axis) :
    physicalAdvection D v u x i = lamb D u v x i +
      D⁻¹ * ∑ j, v x j * partialX i (fun z => u z j) x := by
  have h₁ : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
  have h₂ : i + 1 + 2 = i := by rw [add_assoc, show (1+2 : Axis) = 0 from rfl, add_zero]
  have h₃ : i + 2 + 1 = i := by rw [add_assoc, show (2+1 : Axis) = 0 from rfl, add_zero]
  have h₄ : i + 2 + 2 = i + 1 := by rw [add_assoc]; rfl
  simp only [physicalAdvection_coord,lamb,PiLp.smul_apply,smul_eq_mul,cross_coord,
    curlX_apply,sum_cyclic i,h₁,h₂,h₃,h₄]
  ring

def scalarProduct (u v : Slice) (x : Torus) := ∑ j, u x j * v x j

theorem scalarProduct_smooth (hu : SmoothSlice u) (hv : SmoothSlice v) :
    SmoothScalar (scalarProduct u v) :=
  ContDiff.sum (fun j _ => ContDiff.mul (hu j) (hv j))

theorem scalarProduct_partial (hu : SmoothSlice u) (hv : SmoothSlice v) (i : Axis) (x : Torus) :
    partialX i (scalarProduct u v) x =
      ∑ j, (partialX i (fun z => u z j) x * v x j + u x j * partialX i (fun z => v z j) x) := by
  unfold scalarProduct
  rw [partialX_sum _ (g := fun j x => u x j * v x j)
    (fun j _ => ContDiff.mul (hu j) (hv j))]
  exact Finset.sum_congr rfl fun j _ => partialX_mul (hu j) (hv j) i x

theorem mixed_lamb (hu : SmoothSlice u) (hv : SmoothSlice v) (D : ℝ) :
    physicalAdvection D u v + physicalAdvection D v u =
      lamb D u v + lamb D v u + D⁻¹ • gradientX (scalarProduct u v) := by
  ext x i
  simp only [Pi.add_apply,PiLp.add_apply,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,
    lamb_coord,gradientX,scalarProduct_partial hu hv,Finset.sum_add_distrib]
  rw [show (∑ j, partialX i (fun z => u z j) x * v x j) =
    ∑ j, v x j * partialX i (fun z => u z j) x from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  ring

theorem advection_lamb (hu : SmoothSlice u) (D : ℝ) :
    physicalAdvection D u u = lamb D u u + (D⁻¹/2) • gradientX (scalarProduct u u) := by
  have h := mixed_lamb hu hu D
  ext x i
  have he := congrArg (fun f : Slice => f x i) h
  simp only [Pi.add_apply,PiLp.add_apply,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul] at he ⊢
  linarith


end CriticalNS.Fourier
