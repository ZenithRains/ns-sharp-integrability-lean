module

public import CriticalNS.Foundation.KernelYoung
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 在三维环面，Δ 的二次逆有绝对可和的符号。让该连续核作用于测试函数的 Δ，
可在不微分核的条件下处理压力的全部时空测试。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier

open MeasureTheory UnitAddTorus
open scoped Real Topology ContDiff ComplexConjugate

variable {f : Torus → ℝ} {m : (Axis → ℤ) → ℂ}

theorem scalar_eq_integral_of_summable (hm : Summable m) (hc : ∀ k, m (-k) = conj (m k))
    (hf : Integrable f dx) (x : Torus) :
    scalarMultiplier m f x = ∫ y, kernel m (x-y) * f y ∂dx := by
  let F := fun (k : Axis → ℤ) y => (m k * mFourier k x) * ((f y : ℂ) * mFourier (-k) y)
  have hi (k) : Integrable (F k) dx := (integrable_mul_mFourier hf (-k)).const_mul _
  have hs : Summable (fun k => ∫ y, ‖F k y‖ ∂dx) := by
    simpa only [F,norm_mul,norm_mFourier_apply,mul_one,integral_const_mul] using
      hm.norm.mul_right (∫ y, ‖(f y : ℂ)‖ ∂dx)
  have he (y) : ((kernel m (x-y) * f y : ℝ) : ℂ) = ∑' k, F k y := by
    rw [Complex.ofReal_mul,kernel,ofReal_realSynthesis hc,synthesis,← tsum_mul_right]
    refine tsum_congr fun k => ?_
    unfold F
    rw [mFourier_sub]
    ring
  have ha : ∀ k, (m (-k) * mFourierCoeff (fun x => (f x : ℂ)) (-k)) =
      conj (m k * mFourierCoeff (fun x => (f x : ℂ)) k) :=
    fun k => by rw [hc,mFourierCoeff_real_neg,map_mul]
  apply Complex.ofReal_inj.mp
  rw [scalarMultiplier,ofReal_realSynthesis ha,← integral_complex_ofReal]
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hi hs,synthesis]
  refine tsum_congr fun k => ?_
  rw [mFourierCoeff_eq_integral_dx]
  unfold F
  rw [integral_const_mul]
  ring

theorem poisson_sq_bound (k : Axis → ℤ) :
    ‖poissonSymbol k ^ 2‖ ≤ ((π ^ 2)⁻¹)^2 * (1 / (1 + ‖k‖) ^ 4) := by
  have h := pow_le_pow_left₀ (by positivity) (weighted_poissonSymbol_le k) 2
  rw [mul_pow,← pow_mul,mul_comm] at h
  rw [norm_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact h

theorem summable_poisson_sq : Summable (fun k => poissonSymbol k ^ 2) :=
  Summable.of_norm_bounded (summable_inv_pow_four.mul_left (((π:ℝ)^2)⁻¹^2)) poisson_sq_bound

def biharmonicKernel := kernel (fun k => poissonSymbol k ^ 2)

theorem continuous_biharmonicKernel : Continuous biharmonicKernel :=
  Complex.continuous_re.comp (continuous_synthesis summable_poisson_sq)

theorem biharmonicKernel_bound (x : Torus) :
    |biharmonicKernel x| ≤ ((π ^ 2)⁻¹)^2 * 25 := by
  have h : ∀ k, poissonSymbol (-k)^2 = conj (poissonSymbol k^2) :=
    fun k => by rw [poissonSymbol_conj,map_pow]
  rw [← Real.norm_eq_abs,← Complex.norm_real,biharmonicKernel,kernel,ofReal_realSynthesis h]
  refine (norm_tsum_le_tsum_norm (summable_synthesis summable_poisson_sq x).norm).trans ?_
  simp only [norm_mul,norm_mFourier_apply,mul_one]
  refine (summable_poisson_sq.norm.tsum_le_tsum poisson_sq_bound
    (summable_inv_pow_four.mul_left (((π:ℝ)^2)⁻¹^2))).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left
    (summable_inv_pow_four.tsum_le_of_sum_le sum_inv_pow_four_le) (sq_nonneg _)

theorem biharmonic_laplacian (hf : SmoothScalar f) :
    scalarMultiplier (fun k => poissonSymbol k^2) (laplacianX f) = solvePoisson f := by
  unfold scalarMultiplier solvePoisson
  apply congrArg realSynthesis
  funext k
  rw [mFourierCoeff_laplacianX hf]
  change poissonSymbol k ^ 2 * (-(frequencySquare k : ℂ) * _) = _
  by_cases hk : k = 0
  · simp [hk,poissonSymbol_zero]
  have h : -(frequencySquare k : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (frequencySquare_pos hk).ne')
  rw [poissonSymbol,← mul_assoc,sq,inv_mul_cancel_right₀ h]

theorem solvePoisson_kernel (hf : SmoothScalar f) (x : Torus) :
    solvePoisson f x = ∫ y, biharmonicKernel y * laplacianX f (x-y) ∂dx := by
  rw [← biharmonic_laplacian hf,scalar_eq_integral_of_summable summable_poisson_sq
    (fun k => by rw [poissonSymbol_conj,map_pow]) (((smooth_laplacianX hf).memLp 1).integrable le_rfl)]
  rw [← integral_reflect (fun y => biharmonicKernel y * laplacianX f (x-y)) x]
  simp only [biharmonicKernel,sub_sub_cancel]

theorem solvePoisson_abs {A : ℝ} (hf : SmoothScalar f)
    (h : ∀ y, |laplacianX f y| ≤ A) (x : Torus) :
    |solvePoisson f x| ≤ ((π ^ 2)⁻¹)^2 * 25 * A := by
  rw [solvePoisson_kernel hf,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ((π ^ 2)⁻¹)^2 * 25 * A) ?_).trans_eq ?_
  · refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (biharmonicKernel_bound y) (h _) (abs_nonneg _) (by positivity)
  · simp only [volume_one,mul_one]

theorem solvePoisson_hessian_abs {A : ℝ} (hf : SmoothScalar f) (i j : Axis)
    (h : ∀ y, |laplacianX (partialX j (partialX i f)) y| ≤ A) (x : Torus) :
    |partialX j (partialX i (solvePoisson f)) x| ≤ ((π ^ 2)⁻¹)^2 * 25 * A := by
  rw [← solvePoisson_partialX hf,← solvePoisson_partialX (hf.partialX i)]
  exact solvePoisson_abs ((hf.partialX i).partialX j) h x

end CriticalNS.Fourier
