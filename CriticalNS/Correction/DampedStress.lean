module

public import CriticalNS.Correction.DampedError
public import CriticalNS.Vortex.TensorSums
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# 旋度与物理输运的交换张量

使用循环坐标写出一个矩阵 B，完整交换张量是 B 与其转置之和。
B 的散度中二阶项由混合偏导交换消失，转置部分则用漂移的零散度。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Damped

open CriticalNS.Fourier MeasureTheory

variable {u f g : Slice} {L : ℝ} {R S : TensorField}

def physicalDiv (L : ℝ) (R : TensorField) : Slice := L⁻¹ • tensorDiv R

theorem physicalDiv_apply (L : ℝ) (R : TensorField) (x : Torus) (i : Axis) :
    physicalDiv L R x i = ∑ j, L⁻¹ * partialX j (R i j) x := by
  simp only [physicalDiv,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,tensorDiv_apply,Finset.mul_sum]

theorem physicalDiv_add (hR : SmoothTensor R) (hS : SmoothTensor S) (L : ℝ) :
    physicalDiv L (R+S) = physicalDiv L R + physicalDiv L S := by
  rw [physicalDiv, tensorDiv_add hR hS, smul_add]
  rfl

theorem physicalDiv_sum {ι : Type} [Fintype ι] {V : ι → TensorField}
    (hV : ∀ i, SmoothTensor (V i)) (L : ℝ) :
    physicalDiv L (∑ i, V i) = ∑ i, physicalDiv L (V i) := by
  simp only [physicalDiv,tensorDiv_sum hV,Finset.smul_sum]

theorem physicalDiff_apply (L : ℝ) (j : Axis) (f : Slice) (x : Torus) (i : Axis) :
    physicalDiff L j f x i = L⁻¹ * partialX j (fun y => f y i) x := rfl

theorem physicalDiff_comm (hf : SmoothSlice f) (L : ℝ) (i j : Axis) :
    physicalDiff L i (physicalDiff L j f) = physicalDiff L j (physicalDiff L i f) := by
  ext x k
  simp only [physicalDiff_apply,partialX_const_mul ((hf k).partialX _),partialX_comm (hf k) i j]

theorem physicalCurl_apply (L : ℝ) (f : Slice) (x : Torus) (i : Axis) :
    physicalCurl L f x i =
      physicalDiff L (i+1) f x (i+2) - physicalDiff L (i+2) f x (i+1) := by
  simp only [physicalCurl,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,curlX_apply,
    physicalDiff_apply,mul_sub]

theorem physicalDiff_div_zero (hf : divergenceX f = 0) (L : ℝ) (x : Torus) :
    (∑ j, physicalDiff L j f x j) = 0 := by
  simp only [physicalDiff_apply, ← Finset.mul_sum]
  exact (congrArg (fun a => L⁻¹ * a) (congrFun hf x)).trans (mul_zero _)

theorem physicalDiff_solenoidal (hf : SmoothSlice f) (hz : divergenceX f = 0)
    (L : ℝ) (i : Axis) : divergenceX (physicalDiff L i f) = 0 := by
  funext x
  rw [physicalDiff,divergenceX_smul (smooth_partialSlice hf i),divergenceX_partialSlice hf,hz]
  simp [partialX]

def outerTensor (u f : Slice) : TensorField := fun i j x => u x i * f x j

theorem smooth_outerTensor (hu : SmoothSlice u) (hf : SmoothSlice f) :
    SmoothTensor (outerTensor u f) := fun i j => ContDiff.mul (hu i) (hf j)

theorem physicalDiv_outer (hu : SmoothSlice u) (hf : SmoothSlice f) (hz : divergenceX f = 0)
    (L : ℝ) : physicalDiv L (outerTensor u f) = physicalAdvection L f u := by
  ext x i
  rw [physicalDiv_apply,physicalAdvection_coord]
  unfold outerTensor
  simp only [partialX_mul (hu _) (hf _),mul_add,Finset.sum_add_distrib]
  have h : (∑ j, L⁻¹ * (u x i * partialX j (fun y => f y j) x)) = 0 := by
    rw [← Finset.mul_sum,← Finset.mul_sum,show (∑ j, partialX j (fun y => f y j) x) = 0
      from congrFun hz x,mul_zero,mul_zero]
  rw [h,add_zero]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem physicalDiff_advect (hu : SmoothSlice u) (hf : SmoothSlice f) (L : ℝ)
    (k i : Axis) (x : Torus) :
    physicalDiff L k (physicalAdvection L u f) x i =
      ∑ j, (physicalDiff L k u x j * physicalDiff L j f x i +
        u x j * physicalDiff L j (physicalDiff L k f) x i) := by
  have he : (fun y => physicalAdvection L u f y i) =
      fun y => ∑ j, u y j * physicalDiff L j f y i :=
    funext fun y => physicalAdvection_coord L u f y i
  rw [physicalDiff_apply,he,partialX_sum _ (g := fun j y => u y j * physicalDiff L j f y i)
    (fun j _ => ContDiff.mul (hu j) (smooth_physicalDiff hf L j i)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partialX_mul (hu j) (smooth_physicalDiff hf L j i),physicalDiff_comm hf L j k,
    physicalDiff_apply L k u, physicalDiff_apply L k (physicalDiff L j f)]
  ring

/-- 只含一阶偏导的旋度交换向量。 -/
def curlDefect (L : ℝ) (u f : Slice) : Slice := fun x => WithLp.toLp 2 fun i =>
  ∑ j, (physicalCurl L f x j * physicalDiff L j u x i +
    (physicalDiff L (i+2) u x j * physicalDiff L j f x (i+1) -
      physicalDiff L (i+1) u x j * physicalDiff L j f x (i+2)))

theorem curlDefect_eq (hu : SmoothSlice u) (hf : SmoothSlice f) (L : ℝ) :
    curlDefect L u f =
      physicalAdvection L u (physicalCurl L f) + physicalAdvection L (physicalCurl L f) u -
        physicalCurl L (physicalAdvection L u f) := by
  have he (j : Axis) :
      physicalDiff L j (physicalCurl L f) = physicalCurl L (physicalDiff L j f) := by
    simp only [physicalDiff,physicalCurl,partialSlice_smul (smooth_curlX hf),
      curlX_smul (smooth_partialSlice hf j),curlX_partialSlice hf]
  ext x i
  change _ = physicalAdvection L u (physicalCurl L f) x i +
    physicalAdvection L (physicalCurl L f) u x i - physicalCurl L (physicalAdvection L u f) x i
  have ha (u f : Slice) : physicalAdvection L u f x i =
      ∑ j, u x j * physicalDiff L j f x i := physicalAdvection_coord _ _ _ _ _
  rw [ha,ha,physicalCurl_apply L (physicalAdvection L u f),physicalDiff_advect hu hf,
    physicalDiff_advect hu hf,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  unfold curlDefect
  simp only
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [he,physicalCurl_apply L (physicalDiff L j f),physicalDiff_comm hf L j (i+2),
    physicalDiff_comm hf L j (i+1)]
  ring

def curlRow (L : ℝ) (u f : Slice) : TensorField := fun i j x =>
  f x (j+1) * physicalDiff L (j+2) u x i - f x (j+2) * physicalDiff L (j+1) u x i

def curlStress (L : ℝ) (u f : Slice) : TensorField :=
  curlRow L u f + (fun i j => curlRow L u f j i)

theorem smooth_curlRow (hu : SmoothSlice u) (hf : SmoothSlice f) (L : ℝ) :
    SmoothTensor (curlRow L u f) := fun i _ =>
  ContDiff.sub (ContDiff.mul (hf _) (smooth_physicalDiff hu L _ i))
    (ContDiff.mul (hf _) (smooth_physicalDiff hu L _ i))

theorem smooth_curlStress (hu : SmoothSlice u) (hf : SmoothSlice f) (L : ℝ) :
    SmoothTensor (curlStress L u f) :=
  smoothTensor_add (smooth_curlRow hu hf L) (fun i j => smooth_curlRow hu hf L j i)

theorem curlStress_symmetric (L : ℝ) (u f : Slice) (i j : Axis) :
    curlStress L u f i j = curlStress L u f j i := add_comm _ _

theorem curlRow_diff (hu : SmoothSlice u) (hf : SmoothSlice f) (L : ℝ)
    (x : Torus) (i j k : Axis) :
    L⁻¹ * partialX k (curlRow L u f i j) x =
      (physicalDiff L k f x (j+1) * physicalDiff L (j+2) u x i -
       physicalDiff L k f x (j+2) * physicalDiff L (j+1) u x i) +
      (f x (j+1) * physicalDiff L k (physicalDiff L (j+2) u) x i -
       f x (j+2) * physicalDiff L k (physicalDiff L (j+1) u) x i) := by
  unfold curlRow
  have h (a b : Axis) : SmoothScalar (fun z => f z a * physicalDiff L b u z i) :=
    ContDiff.mul (hf a) (smooth_physicalDiff hu L b i)
  simp only [partialX_sub (h _ _) (h _ _),partialX_mul (hf _) (smooth_physicalDiff hu L _ i)]
  simp only [physicalDiff_apply]
  ring

theorem cyclic_product (A : Axis → Axis → ℝ) (B : Axis → ℝ) :
    (∑ j, A j (j+1) * B (j+2) - ∑ j, A j (j+2) * B (j+1)) =
    ∑ j, (A (j+1) (j+2) - A (j+2) (j+1)) * B j := by
  simp only [Fin.sum_univ_three]
  norm_num
  ring

theorem cyclic_mixed (A : Axis → Axis → ℝ) (hA : ∀ i j, A i j = A j i)
    (B : Axis → ℝ) :
    (∑ j, B (j+1) * A j (j+2) - ∑ j, B (j+2) * A j (j+1)) = 0 := by
  simp only [Fin.sum_univ_three]
  norm_num
  rw [hA 0 1,hA 0 2,hA 1 2]
  ring

theorem div_curlRow (hu : SmoothSlice u) (hf : SmoothSlice f) (L : ℝ)
    (x : Torus) (i : Axis) :
    physicalDiv L (curlRow L u f) x i =
      ∑ j, physicalCurl L f x j * physicalDiff L j u x i := by
  rw [physicalDiv_apply]
  simp only [curlRow_diff hu hf, Finset.sum_add_distrib, Finset.sum_sub_distrib,physicalCurl_apply]
  have hm := cyclic_mixed (fun j k => physicalDiff L j (physicalDiff L k u) x i)
    (fun j k => by rw [physicalDiff_comm hu L j k]) (fun j => f x j)
  rw [hm,add_zero]
  exact cyclic_product (fun j k => physicalDiff L j f x k) (fun j => physicalDiff L j u x i)

theorem div_curlRow_transpose (hu : SmoothSlice u) (hf : SmoothSlice f) (hz : divergenceX u = 0)
    (L : ℝ) (x : Torus) (i : Axis) :
    physicalDiv L (fun j k => curlRow L u f k j) x i =
      ∑ j, (physicalDiff L (i+2) u x j * physicalDiff L j f x (i+1) -
        physicalDiff L (i+1) u x j * physicalDiff L j f x (i+2)) := by
  rw [physicalDiv_apply]
  have h (k : Axis) := physicalDiff_div_zero (physicalDiff_solenoidal hu hz L k) L x
  simp only [curlRow_diff hu hf,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,h,mul_zero,sub_zero,add_zero]
  congr 1
  all_goals exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem div_curlStress (hu : SmoothSlice u) (hf : SmoothSlice f) (hz : divergenceX u = 0)
    (L : ℝ) : physicalDiv L (curlStress L u f) = curlDefect L u f := by
  rw [curlStress,physicalDiv_add (smooth_curlRow hu hf L) (fun i j => smooth_curlRow hu hf L j i)]
  ext x i
  rw [Pi.add_apply,PiLp.add_apply,div_curlRow hu hf,div_curlRow_transpose hu hf hz,
    ← Finset.sum_add_distrib]
  rfl

end CriticalNS.Damped
