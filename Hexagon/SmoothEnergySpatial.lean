module

public import Hexagon.DampedSpatialTest
import Mathlib.Tactic.Ring

/-! 将光滑无散速度本身用作空间测试。输运项以分量平方为测试函数逐项消去，
扩散项给出完整的梯度平方，由同一个归一化 Haar 测度计算。 -/

@[expose] public section
noncomputable section
namespace Hexagon.SmoothEnergy

open MeasureTheory Hexagon.Fourier Hexagon.Positive Damped

variable {w : Slice} {f g : Torus → ℝ}

def dissipation (u : Velocity) (t : ℝ) := ∫ x, ‖spatialGradient 1 (u t) x‖^2 ∂dx

theorem dissipation_nonneg (u : Velocity) (t : ℝ) : 0 ≤ dissipation u t :=
  integral_nonneg fun _ => sq_nonneg _

theorem ltwo_sq {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {v : Torus → F} (h : MemLp v 2 dx) :
    (∫ x, ‖v x‖^2 ∂dx) = (eLpNorm v 2 dx).toReal^2 := by
  rw [← Lp.norm_toLp _ h,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

theorem dissipation_eq {u : Velocity} {t : ℝ} (h : SmoothSlice (u t)) :
    dissipation u t = (eLpNorm (spatialGradient 1 (u t)) 2 dx).toReal^2 :=
  ltwo_sq ((continuous_spatialGradient 1 h).memLp_of_hasCompactSupport (.of_compactSpace _))

def spatialValue (w : Slice) (x : Torus) : ℝ :=
  ∑ i, (w x i * laplacianX (fun y => w y i) x +
    ∑ j, w x i * w x j * partialX j (fun y => w y i) x)

private theorem scalar_mul (hf : SmoothScalar f) (hg : SmoothScalar g) :
    Integrable (fun x => f x * g x) dx :=
  (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- 标量沿无散场的自输运积分为零。 -/
theorem flux_zero (hw : SmoothSlice w) (hd : divergenceX w = 0) (hf : SmoothScalar f) :
    (∫ x, ∑ j, f x * w x j * partialX j f x ∂dx) = 0 := by
  have hs : SmoothScalar (fun y => f y * f y) := ContDiff.mul hf hf
  apply (mul_eq_zero.mp (show 2 * (∫ x, ∑ j, f x * w x j * partialX j f x ∂dx) = 0 from ?_)).resolve_left
    (by norm_num)
  rw [← integral_const_mul]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (solenoidal_spatial_test hw hd hs)
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [partialX_mul hf hf]
  ring

theorem diffusion_energy (hw : SmoothSlice w) :
    (∫ x, ∑ i, w x i * laplacianX (fun y => w y i) x ∂dx) =
      -(∫ x, ‖spatialGradient 1 w x‖^2 ∂dx) := by
  have hnorm (x : Torus) : ‖spatialGradient 1 w x‖^2 =
      ∑ i, ∑ j, partialX j (fun y => w y i) x * partialX j (fun y => w y i) x := by
    simp only [spatialGradient_norm_sq,inv_one,one_pow,one_mul,EuclideanSpace.real_norm_sq_eq,
      partialSlice_apply]
    simp only [sq]
    rw [Finset.sum_comm]
  have h₁ i j := scalar_mul (hw i) (((hw i).partialX j).partialX j)
  have h₂ i j := scalar_mul ((hw i).partialX j) ((hw i).partialX j)
  simp only [hnorm,laplacianX,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h₁ i j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h₂ i j),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => h₁ i j),integral_finsetSum _ (fun j _ => h₂ i j),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_partialX_mul (hw i) ((hw i).partialX j),neg_neg]

theorem spatial_energy (hw : SmoothSlice w) (hd : divergenceX w = 0) :
    (∫ x, spatialValue w x ∂dx) = -(∫ x, ‖spatialGradient 1 w x‖^2 ∂dx) := by
  have hi (i j : Axis) :
      Integrable (fun x => w x i * w x j * partialX j (fun y => w y i) x) dx :=
    scalar_mul (smooth_outerTensor hw hw i j) ((hw i).partialX j)
  simp only [spatialValue,Finset.sum_add_distrib]
  rw [integral_add (integrable_finsetSum _ fun i _ =>
      scalar_mul (hw i) (smooth_laplacianX (hw i)))
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j),
    Finset.sum_eq_zero (fun i _ => flux_zero hw hd (hw i)),add_zero,diffusion_energy hw]

end Hexagon.SmoothEnergy
