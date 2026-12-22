module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity

/-! 把非负、总质量一的时间测试函数给出的分布估计转为逐时刻估计。
不需要引入分布导数的额外代表元。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Regularity

open MeasureTheory ContinuousLinearMap Set Filter
open scoped Topology ContDiff Convolution

variable {A : ℝ → ℝ} {M : ℝ}

def average (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ t, 0 ≤ ψ t) ∧ (∫ t, ψ t) = 1

theorem bump_average (φ : ContDiffBump (0:ℝ)) (x : ℝ) :
    average (fun y => φ.normed volume (x-y)) := by
  refine ⟨φ.contDiff_normed.comp (contDiff_const.sub contDiff_id),
    φ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x),
    fun y => φ.nonneg_normed _,?_⟩
  rw [integral_sub_left_eq_self]
  exact φ.integral_normed

def bumpSeq (n : ℕ) : ContDiffBump (0:ℝ) :=
  ⟨(1/((n:ℝ)+1))/2,1/((n:ℝ)+1),by positivity,half_lt_self (by positivity)⟩

theorem tendsto_bump (hA : Continuous A) (x : ℝ) :
    Tendsto (fun n => ((bumpSeq n).normed volume ⋆[lsmul ℝ ℝ, volume] A) x)
      atTop (𝓝 (A x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous
    (show Tendsto (fun n => (bumpSeq n).rOut) atTop (𝓝 0) from
      tendsto_one_div_add_atTop_nhds_zero_nat) hA x

theorem bump_value (φ : ContDiffBump (0:ℝ)) (A : ℝ → ℝ) (x : ℝ) :
    (φ.normed volume ⋆[lsmul ℝ ℝ, volume] A) x =
      ∫ y, φ.normed volume (x-y) * A y := by
  rw [← convolution_flip,convolution_def]
  rfl

theorem bump_derivative (φ : ContDiffBump (0:ℝ)) (hA : Continuous A) (x : ℝ) :
    HasDerivAt (φ.normed volume ⋆[lsmul ℝ ℝ, volume] A)
      (-(∫ y, deriv (fun t => φ.normed volume (x-t)) y * A y)) x := by
  have hd := (φ.hasCompactSupport_normed (μ:=volume)).hasDerivAt_convolution_left
    (μ:=volume) (lsmul ℝ ℝ)
    φ.contDiff_normed hA.locallyIntegrable x
  simp_rw [deriv_comp_const_sub,neg_mul,integral_neg,neg_neg]
  rw [← convolution_flip (L:=lsmul ℝ ℝ) (f:=deriv (φ.normed volume)) (g:=A),
    convolution_def] at hd
  exact hd

theorem tested_zero (hA : Continuous A)
    (h : ∀ ψ, average ψ → (∫ x, ψ x * A x) = 0) (x : ℝ) :
    A x = 0 := by
  refine tendsto_nhds_unique (tendsto_bump hA x) ?_
  simp_rw [bump_value,fun n => h _ (bump_average (bumpSeq n) x)]
  exact tendsto_const_nhds

theorem tested_lip (hA : Continuous A)
    (h : ∀ ψ, average ψ → |∫ x, deriv ψ x * A x| ≤ M) (x y : ℝ) :
    |A y - A x| ≤ M * |y - x| := by
  refine le_of_tendsto (((tendsto_bump hA y).sub (tendsto_bump hA x)).abs) ?_
  filter_upwards with n
  simp only [← Real.norm_eq_abs]
  refine (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (bump_derivative (bumpSeq n) hA z).differentiableAt) ?_ (mem_univ x) (mem_univ y)
  intro z _
  rw [(bump_derivative (bumpSeq n) hA z).deriv, norm_neg,Real.norm_eq_abs]
  exact h _ (bump_average (bumpSeq n) z)

end CriticalNS.Regularity
