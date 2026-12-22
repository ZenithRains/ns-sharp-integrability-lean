module

public import CriticalNS.Correction.RawEquation
import Mathlib.Tactic.Ring

/-!
# 物理坐标下的空间分部积分

保留时间斜率与非线性项的分量次序。无散测试场允许携带常数向量，
用斜率均值为零消去该向量，无需对测试预加均值限制。
-/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Scheme

open CriticalNS.Fourier Damped Chart MeasureTheory
open scoped RealInnerProductSpace

variable {u X ψ : Slice} {f g : Torus → ℝ} {R : TensorField} {F : Residual}

theorem solenoidal_spatial_test (hu : SmoothSlice u) (hd : divergenceX u = 0)
    {ψ : Torus → ℝ} (hψ : SmoothScalar ψ) :
    (∫ x, ∑ i, u x i * partialX i ψ x ∂dx) = 0 := by
  have hi := integral_inner_gradientX hψ hu
  rw [hd] at hi
  simp only [Pi.zero_apply,mul_zero,integral_zero,neg_zero] at hi
  simp_rw [real_inner_comm _ (gradientX ψ _),Hill.inner_sum] at hi
  exact hi

private theorem spatialProduct_integrable (hf : SmoothScalar f) (hg : SmoothScalar g) :
    Integrable (fun x => f x * g x) dx :=
  (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem laplacianX_pair (hf : SmoothScalar f) (hg : SmoothScalar g) :
    (∫ x, laplacianX f x * g x ∂dx) = ∫ x, f x * laplacianX g x ∂dx := by
  simp only [laplacianX,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => spatialProduct_integrable ((hf.partialX j).partialX j) hg,
    integral_finsetSum _ fun j _ => spatialProduct_integrable hf ((hg.partialX j).partialX j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_partialX_mul (hf.partialX j) hg,integral_partialX_mul hf (hg.partialX j),neg_neg]

theorem tensorDiv_pair (hR : SmoothTensor R) (hs : SmoothSlice ψ) :
    (∫ x, ⟪ψ x,tensorDiv R x⟫ ∂dx) =
      -(∫ x, ∑ i, ∑ j, R i j x * partialX j (fun y => ψ y i) x ∂dx) := by
  have hf (i j) := spatialProduct_integrable ((hR i j).partialX j) (hs i)
  have hg (i j) := spatialProduct_integrable (hR i j) ((hs i).partialX j)
  simp_rw [real_inner_comm _ (ψ _),Hill.inner_sum,tensorDiv_apply,Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hf i j,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hg i j,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hf i j,integral_finsetSum _ fun j _ => hg i j,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => integral_partialX_mul (hR i j) (hs i) j

theorem diffusion_pair (hu : SmoothSlice u) (hs : SmoothSlice ψ) :
    (∫ x, ⟪ψ x,laplacianSlice u x⟫ ∂dx) =
      ∫ x, ∑ i, u x i * laplacianX (fun y => ψ y i) x ∂dx := by
  simp_rw [real_inner_comm _ (ψ _),Hill.inner_sum,laplacianSlice_apply]
  rw [integral_finsetSum _ fun i _ => spatialProduct_integrable (smooth_laplacianX (hu i)) (hs i),
    integral_finsetSum _ fun i _ => spatialProduct_integrable (hu i) (smooth_laplacianX (hs i))]
  exact Finset.sum_congr rfl fun i _ => laplacianX_pair (hu i) (hs i)

theorem spatial_test_integrable (hu : SmoothSlice u) (hs : SmoothSlice ψ) :
    Integrable (fun x => ∑ i, (u x i * laplacianX (fun y => ψ y i) x +
      ∑ j, u x i * u x j * partialX j (fun y => ψ y i) x)) dx :=
  integrable_finsetSum _ fun i _ =>
    (spatialProduct_integrable (hu i) (smooth_laplacianX (hs i))).add
      (integrable_finsetSum _ fun j _ =>
        spatialProduct_integrable (smooth_outerTensor hu hu i j) ((hs i).partialX j))

theorem StepEquation.spatial_test (h : StepEquation 1 1 u X F)
    (hu : SmoothSlice u) (hX : SmoothSlice X) (φ : SpatialTest) :
    F φ = (∫ x, ∑ i, X x i * φ.val x i ∂dx) -
      ∫ x, ∑ i, (u x i * laplacianX (fun y => φ.val y i) x +
        ∑ j, u x i * u x j * partialX j (fun y => φ.val y i) x) ∂dx := by
  have hs := test_smooth φ
  have hi := smooth_outerTensor hu hu
  rw [h φ,momentum,physicalLaplace,physicalDiv,one_pow,inv_one,one_smul,one_smul,one_smul,
    boxPair_add _ _ (hX.sub (smooth_laplacianSlice hu)) hi.div,
    boxPair_sub _ _ hX (smooth_laplacianSlice hu)]
  simp only [boxPair,inv_one,integral_boxVolume zero_lt_one,one_pow,one_mul]
  rw [diffusion_pair hu hs,tensorDiv_pair hi hs]
  simp_rw [Finset.sum_add_distrib]
  have hij (i j : Axis) : Integrable (fun x => u x i * u x j * partialX j (fun y => φ.val y i) x) dx :=
    spatialProduct_integrable (hi i j) ((hs i).partialX j)
  rw [integral_add
    (integrable_finsetSum _ fun i _ => spatialProduct_integrable (hu i) (smooth_laplacianX (hs i)))
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j)]
  simp_rw [real_inner_comm _ (φ.val _),Hill.inner_sum,outerTensor]
  ring

theorem project_solenoidal (hs : SmoothSlice ψ) (hd : divergenceX ψ = 0) :
    (projectTest ψ hs).val = fun x => ψ x - ∫ y, ψ y ∂dx := by
  change leray ψ = _
  funext x
  simp only [leray,hd,solvePoisson_zero,gradientX_zero,Pi.zero_apply,sub_zero]

theorem spatialGradient_project_solenoidal (hs : SmoothSlice ψ) (hd : divergenceX ψ = 0) :
    spatialGradient 1 (projectTest ψ hs).val = spatialGradient 1 ψ := by
  ext x i j
  simp only [spatialGradient,inv_one,one_smul,partialSlice,project_solenoidal hs hd,
    PiLp.sub_apply,partialX_sub_const]

theorem pair_project_solenoidal (hX : SmoothSlice X) (hXm : (∫ x, X x ∂dx) = 0)
    (hs : SmoothSlice ψ) (hd : divergenceX ψ = 0) :
    (∫ x, ∑ i, X x i * (projectTest ψ hs).val x i ∂dx) =
      ∫ x, ∑ i, X x i * ψ x i ∂dx := by
  have hc : SmoothSlice (fun _ => ∫ y, ψ y ∂dx) := fun _ => contDiff_const
  simp_rw [← Hill.inner_sum,real_inner_comm _ (X _),project_solenoidal hs hd,inner_sub_left]
  rw [integral_sub (integrable_inner_slice hs hX) (integrable_inner_slice hc hX),
    integral_inner hX.integrable,hXm,inner_zero_right,sub_zero]

theorem StepEquation.solenoidal_test (h : StepEquation 1 1 u X F)
    (hu : SmoothSlice u) (hX : SmoothSlice X) (hXm : (∫ x, X x ∂dx) = 0)
    (hs : SmoothSlice ψ) (hd : divergenceX ψ = 0) :
    F (projectTest ψ hs) = (∫ x, ∑ i, X x i * ψ x i ∂dx) -
      ∫ x, ∑ i, (u x i * laplacianX (fun y => ψ y i) x +
        ∑ j, u x i * u x j * partialX j (fun y => ψ y i) x) ∂dx := by
  rw [h.spatial_test hu hX, pair_project_solenoidal hX hXm hs hd]
  simp only [project_solenoidal hs hd,PiLp.sub_apply,laplacianX,partialX_sub_const]

end CriticalNS.Scheme
