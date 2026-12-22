module

public import CriticalNS.Correction.DampedVelocity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# 旋度交换项的逐点 Frobenius 界

对每行使用三维叉积，再对行取平方和。势的导数与偏导字共用同一份质量。
势误差的反对称矩阵具有恰好 √2 的范数因子。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier MeasureTheory
open scoped RealInnerProductSpace

variable {L d : ℝ} {u f : Slice} {x : Torus}

def gradRow (L : ℝ) (u : Slice) (x : Torus) (i : Axis) : Vec :=
  WithLp.toLp 2 fun j => physicalDiff L j u x i

theorem gradRow_apply (L : ℝ) (u : Slice) (x : Torus) (i j : Axis) :
    gradRow L u x i j = physicalDiff L j u x i := rfl

theorem gradient_norm_sq (L : ℝ) (u : Slice) (x : Torus) :
    ‖spatialGradient L u x‖^2 = ∑ i, ‖gradRow L u x i‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [EuclideanSpace.norm_sq_eq,gradRow_apply]
  rw [Finset.sum_comm]
  rfl

theorem norm_gradRow_le (L : ℝ) (u : Slice) (x : Torus) (i : Axis) :
    ‖gradRow L u x i‖ ≤ ‖spatialGradient L u x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [gradient_norm_sq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖gradRow L u x j‖) (Finset.mem_univ i)

theorem norm_diff_le_gradient (L : ℝ) (u : Slice) (x : Torus) (i : Axis) :
    ‖physicalDiff L i u x‖ ≤ ‖spatialGradient L u x‖ := PiLp.norm_apply_le (spatialGradient L u x) i

theorem norm_gradient_le_sum (L : ℝ) (u : Slice) (x : Torus) :
    ‖spatialGradient L u x‖ ≤ ∑ i, ‖physicalDiff L i u x‖ := by
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg (physicalDiff L j u x)

theorem advect_inner (L : ℝ) (u f : Slice) (x : Torus) (i : Axis) :
    physicalAdvection L u f x i = ⟪u x,gradRow L f x i⟫ := by
  rw [physicalAdvection_coord,Hill.inner_sum]
  rfl

theorem norm_advection (L : ℝ) (u f : Slice) (x : Torus) :
    ‖physicalAdvection L u f x‖ ≤ ‖u x‖ * ‖spatialGradient L f x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,mul_pow,gradient_norm_sq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [advect_inner,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

theorem skewMatrix_norm (f : Slice) (x : Torus) :
    ‖tensorValue (skewMatrix f) x‖ = √2 * ‖f x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [tensorValue_norm_sq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs,Fin.sum_univ_three]
  norm_num [skewMatrix]
  simp only [show (0:Axis)+1=1 from rfl, show (0:Axis)+2=2 from rfl,
    show (1:Axis)+1=2 from rfl, show (1:Axis)+2=0 from rfl,
    show (2:Axis)+1=0 from rfl, show (2:Axis)+2=1 from rfl]
  ring

theorem skewMatrix_gradient (L : ℝ) (u f : Slice) (x : Torus) :
    ⟪-spatialGradient L u x,tensorValue (skewMatrix f) x⟫ =
      ⟪physicalCurl L u x,f x⟫ := by
  rw [inner_neg_left,PiLp.inner_apply]
  have he (i j : Axis) : tensorValue (skewMatrix f) x j i = skewMatrix f i j x := rfl
  have hg (i j : Axis) : spatialGradient L u x j i = physicalDiff L j u x i := rfl
  simp only [Hill.inner_sum,physicalCurl_apply,hg,he,Fin.sum_univ_three]
  norm_num [skewMatrix]
  simp only [show (0:Axis)+1=1 from rfl, show (0:Axis)+2=2 from rfl,
    show (1:Axis)+1=2 from rfl, show (1:Axis)+2=0 from rfl,
    show (2:Axis)+1=0 from rfl, show (2:Axis)+2=1 from rfl]
  ring

theorem curl_inner_le (L : ℝ) (u f : Slice) (x : Torus) :
    |⟪physicalCurl L u x, f x⟫| ≤ √2 * ‖spatialGradient L u x‖ * ‖f x‖ := by
  rw [← skewMatrix_gradient]
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [norm_neg,skewMatrix_norm]
  ring

theorem norm_curlRow_le (L : ℝ) (u f : Slice) (x : Torus) :
    ‖tensorValue (curlRow L u f) x‖ ≤ ‖f x‖ * ‖spatialGradient L u x‖ := by
  let B := curlRow L u f
  have he (i : Axis) : column (fun j k => B k j) i x = crossVec (f x) (gradRow L u x i) := by
    ext j
    exact (cross_apply_cyclic (f x).ofLp (gradRow L u x i).ofLp j).symm
  rw [← norm_tensorValue_transpose B]
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,gradient_norm_sq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change ‖column (fun j k => B k j) i x‖^2 ≤ _
  rw [he,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_crossVec_le _ _) _

theorem norm_symmetric_sum (B : TensorField) (x : Torus) :
    ‖tensorValue (B + (fun i j => B j i)) x‖ ≤ 2 * ‖tensorValue B x‖ := by
  have he : tensorValue (B + (fun i j => B j i)) x =
      tensorValue B x + tensorValue (fun i j => B j i) x := rfl
  rw [he]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_tensorValue_transpose B x, two_mul]

theorem norm_curlStress_le (L : ℝ) (u f : Slice) (x : Torus) :
    ‖tensorValue (curlStress L u f) x‖ ≤ 2 * ‖spatialGradient L u x‖ * ‖f x‖ := by
  rw [curlStress,mul_assoc,mul_comm ‖spatialGradient L u x‖]
  exact (norm_symmetric_sum (curlRow L u f) x).trans
    (mul_le_mul_of_nonneg_left (norm_curlRow_le L u f x) zero_le_two)

theorem curlDefect_cross (L : ℝ) (u f : Slice) (x : Torus) :
    curlDefect L u f x =
      physicalAdvection L (physicalCurl L f) u x -
        ∑ j, crossVec (gradRow L u x j) (physicalDiff L j f x) := by
  ext i
  let P := (EuclideanSpace.proj i : Vec →L[ℝ] ℝ)
  have hs : (∑ j, crossVec (gradRow L u x j) (physicalDiff L j f x)) i =
      ∑ j, crossVec (gradRow L u x j) (physicalDiff L j f x) i :=
    map_sum P (fun j => crossVec (gradRow L u x j) (physicalDiff L j f x)) Finset.univ
  rw [PiLp.sub_apply,hs,physicalAdvection_coord,← Finset.sum_sub_distrib]
  unfold curlDefect
  simp only
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : crossVec (gradRow L u x j) (physicalDiff L j f x) i =
      physicalDiff L (i+1) u x j * physicalDiff L j f x (i+2) -
      physicalDiff L (i+2) u x j * physicalDiff L j f x (i+1) :=
    cross_apply_cyclic (gradRow L u x j).ofLp (physicalDiff L j f x).ofLp i
  rw [he,← physicalDiff_apply L j u]
  ring

theorem norm_curlDefect_le (L : ℝ) (u f : Slice) (x : Torus) :
    ‖curlDefect L u f x‖ ≤
      2 * ‖spatialGradient L u x‖ * ∑ j, ‖physicalDiff L j f x‖ := by
  rw [curlDefect_cross,two_mul,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_advection L _ _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_physicalCurl_le _ _ _) (norm_nonneg _)
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
    (norm_crossVec_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_gradRow_le _ _ _ _) (norm_nonneg _)))

theorem jetMass_physical (L : ℝ) (hd : 0 ≤ d) (f : Slice) (x : Torus) :
    jetMass (d/L) 1 (fun j => partialsSlice j f) x =
      ‖f x‖ + d * ∑ j, ‖physicalDiff L j f x‖ := by
  rw [jetMass_one,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by
    rw [physicalDiff,Pi.smul_apply,div_eq_mul_inv,mul_smul,norm_smul d,Real.norm_of_nonneg hd]

theorem norm_curlStress_defect (hd : 0 ≤ d) (L : ℝ) (u f : Slice) (x : Torus) :
    ‖tensorValue (curlStress L u f) x‖ + d * ‖curlDefect L u f x‖ ≤
      2 * ‖spatialGradient L u x‖ * jetMass (d/L) 1 (fun j => partialsSlice j f) x := by
  rw [jetMass_physical _ hd,mul_add,mul_left_comm (2*_) d]
  exact add_le_add (norm_curlStress_le _ _ _ _)
    (mul_le_mul_of_nonneg_left (norm_curlDefect_le _ _ _ _) hd)

theorem norm_outerTensor (u f : Slice) (x : Torus) :
    ‖tensorValue (outerTensor u f) x‖ = ‖u x‖ * ‖f x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [tensorValue_norm_sq,outerTensor,mul_pow,EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs,sq_abs,← Finset.sum_mul,← Finset.mul_sum]

theorem norm_advectiveStress (u f : Slice) (x : Torus) :
    ‖tensorValue (advectiveStress u f) x‖ ≤ 2 * ‖u x‖ * ‖f x‖ := by
  have he : outerTensor f u = fun i j => outerTensor u f j i := by
    ext i j y
    exact mul_comm _ _
  rw [advectiveStress,he,mul_assoc,← norm_outerTensor]
  exact norm_symmetric_sum (outerTensor u f) x

end CriticalNS.Damped
