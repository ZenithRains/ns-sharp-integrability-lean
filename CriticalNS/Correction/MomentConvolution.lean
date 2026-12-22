module

public import CriticalNS.Correction.TorusMoments
public import CriticalNS.Correction.TorusTaylor
import Mathlib.Tactic.Ring

/-!
消去常数与线性矩后的卷积 L¹ 估计。先保留源的实际二阶矩，
再对球内支撑的 Laplacian 代入半径。只要求坐标与密度的乘积连续。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Torus → E} {v : Slice} {b : ℝ} {K : Torus → ℝ}

theorem torusTaylor_smul (K : Torus → ℝ) (u : Torus → E) (x y : Torus) :
    torusTaylor K x y • u y =
      K (x-y) • u y - K x • u y + ∑ j, partialX j K x • (rep y j • u y) := by
  simp only [torusTaylor, Hill.inner_sum, add_smul, sub_smul, Finset.sum_smul, mul_smul]
  rfl

theorem continuous_torusTaylor_smul (hK : SmoothScalar K) (hu : Continuous u)
    (hc : ∀ j : Axis, Continuous (fun y => rep y j • u y)) :
    Continuous (fun z : Torus × Torus => torusTaylor K z.1 z.2 • u z.2) := by
  simp_rw [torusTaylor_smul]
  exact (((hK.continuous.comp (continuous_fst.sub continuous_snd)).smul
    (hu.comp continuous_snd)).sub ((hK.continuous.comp continuous_fst).smul
      (hu.comp continuous_snd))).add (continuous_finsetSum _ fun j _ =>
        ((hK.partialX j).continuous.comp continuous_fst).smul ((hc j).comp continuous_snd))

theorem convolution_eq_torusTaylor (hK : Continuous K) (hu : Continuous u)
    (hc : ∀ j : Axis, Continuous (fun y => rep y j • u y))
    (hz : (∫ y, u y ∂dx) = 0) (hm : ∀ j : Axis, (∫ y, rep y j • u y ∂dx) = 0) (x : Torus) :
    (∫ y, K (x-y) • u y ∂dx) = ∫ y, torusTaylor K x y • u y ∂dx := by
  have hi : Integrable (fun y => K (x-y) • u y) dx :=
    ((hK.comp (continuous_const.sub continuous_id)).smul hu).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj : Integrable (fun y => K x • u y) dx :=
    (continuous_const.smul hu).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hk (j : Axis) : Integrable (fun y => partialX j K x • (rep y j • u y)) dx :=
    (continuous_const.smul (hc j)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [torusTaylor_smul]
  have hij : Integrable (fun y => K (x-y) • u y - K x • u y) dx := hi.sub hj
  rw [integral_add hij (integrable_finsetSum _ (fun j _ => hk j)),
    integral_sub hi hj, integral_smul, hz, smul_zero, sub_zero,
    integral_finsetSum _ (fun j _ => hk j)]
  simp_rw [integral_smul, hm, smul_zero, Finset.sum_const_zero, add_zero]

theorem integral_norm_convolution_moment [CompleteSpace E] (hK : SmoothScalar K) (hu : Continuous u)
    (hc : ∀ j : Axis, Continuous (fun y => rep y j • u y))
    (hz : (∫ y, u y ∂dx) = 0) (hm : ∀ j : Axis, (∫ y, rep y j • u y ∂dx) = 0) :
    (∫ x, ‖∫ y, K (x-y) • u y ∂dx‖ ∂dx) ≤
      (∫ y, ‖u y‖ * flatDist y 0 ^ 2 ∂dx) *
        ((∫ x, ‖spatialGradient 1 (gradientX K) x‖ ∂dx) / 2) := by
  have hi := (continuous_torusTaylor_smul hK hu hc).integrable_of_hasCompactSupport
    (μ := dx.prod dx) (.of_compactSpace _)
  have hj := (hu.norm.mul ((continuous_flatDist 0).pow 2)).integrable_of_hasCompactSupport
    (μ := dx) (.of_compactSpace _)
  simp_rw [convolution_eq_torusTaylor hK.continuous hu hc hz hm]
  refine (integral_mono hi.integral_prod_left.norm hi.norm.integral_prod_left
    (fun _ => norm_integral_le_integral_norm _)).trans ?_
  rw [integral_integral_swap hi.norm, ← integral_mul_const]
  refine integral_mono hi.norm.integral_prod_right (hj.mul_const _) (fun y => ?_)
  simp only [norm_smul, integral_mul_const]
  exact (mul_le_mul_of_nonneg_right (integral_torusTaylor_hessian hK y)
    (norm_nonneg (u y))).trans_eq (by ring)

omit [NormedSpace ℝ E] in
theorem integral_dist_sq_le (hu : Continuous u) (hs : ∀ x, b < flatDist x 0 → u x = 0) :
    (∫ y, ‖u y‖ * flatDist y 0 ^ 2 ∂dx) ≤ b^2 * ∫ y, ‖u y‖ ∂dx := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (norm_nonneg _) (sq_nonneg _))
    ((hu.norm.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
    (ae_of_all _ fun y => ?_)
  change ‖u y‖ * flatDist y 0 ^ 2 ≤ b^2 * ‖u y‖
  rcases lt_or_ge b (flatDist y 0) with h | h
  · rw [hs y h, norm_zero, zero_mul, mul_zero]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by rw [← rep_norm]; exact norm_nonneg _) h 2) (norm_nonneg _)

theorem FiniteSymbol.vector_laplacian_moment {m : (Axis → ℤ) → ℂ} (hm : FiniteSymbol m)
    (hb : b < 1/2) (hv : SmoothSlice v) (hd : divergenceX v = 0)
    (hs : ∀ x, b < flatDist x 0 → curlX v x = 0) :
    (∫ x, ‖vectorMultiplier m (laplacianSlice v) x‖ ∂dx) ≤
      (b^2 * ∫ y, ‖laplacianSlice v y‖ ∂dx) *
        ((∫ x, ‖spatialGradient 1 (gradientX (kernel m)) x‖ ∂dx) / 2) := by
  have hu := smooth_laplacianSlice hv
  have ht := laplacianSlice_outside hv hd hs
  simp_rw [hm.vector_eq_integral hu.integrable]
  refine (integral_norm_convolution_moment hm.smooth_kernel hu.continuous
    (fun j => (smooth_coord_slice hb hu ht j).continuous) (integral_laplacianSlice hv)
    (integral_coord_laplacianSlice hb hv hd hs)).trans ?_
  exact mul_le_mul_of_nonneg_right (integral_dist_sq_le hu.continuous ht)
    (div_nonneg (integral_nonneg fun _ => norm_nonneg _) (by norm_num))

end CriticalNS.Fourier
