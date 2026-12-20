module

public import Hexagon.ShellScale
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 第 5 节只在正半径处求时间导数。自变量 r 是归一化空间的距离，
不依赖于时间。常数显式保留外层比例和两层的间隙。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Radial

open MeasureTheory Set Filter Metric
open scoped Real Topology ContDiff

theorem moving_shell {α β r C t v : ℝ} {R θ : ℝ → ℝ}
    (hα : 0 ≤ α) (hw : α < β) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hR : HasDerivAt R v t) (ht : 0 < R t) (hθ : Differentiable ℝ θ)
    (hd : ∀ u, |deriv θ u| ≤ C) (hz : ∀ u, 1 < u → deriv θ u = 0) :
    let f := fun s => θ ((r / R s - α) / (β-α))
    HasDerivAt f (deriv θ ((r / R t - α) / (β-α)) * (-r*v/(R t)^2/(β-α))) t ∧
    |deriv f t| ≤ C * β / (β-α) * (|v| / R t) := by
  intro f
  have hβ : 0 < β := by linarith
  have hβα : 0 < β - α := by linarith
  have hg : HasDerivAt (fun s => (r / R s - α) / (β - α)) (-r * v / (R t) ^ 2 / (β - α)) t := by
    simpa only [zero_mul, zero_sub, neg_mul] using
      ((((hasDerivAt_const t r).fun_div hR ht.ne').sub_const α).div_const (β-α))
  have hf : HasDerivAt f (deriv θ ((r / R t - α) / (β - α)) * (-r * v / (R t) ^ 2 / (β - α))) t :=
    ((hθ ((r / R t - α) / (β - α))).hasDerivAt).comp t hg
  refine ⟨hf, ?_⟩
  rw [hf.deriv]
  by_cases hu : 1 < (r / R t - α) / (β - α)
  · rw [hz _ hu, zero_mul, abs_zero]
    positivity
  · have hu' : (r / R t - α) / (β - α) ≤ 1 := not_lt.mp hu
    have hrR : r / R t ≤ β := by
      have h1 := (div_le_iff₀ hβα).mp hu'
      linarith
    rw [abs_mul, abs_div, abs_div, abs_mul, abs_neg, abs_of_nonneg hr,
      abs_of_pos (sq_pos_of_pos ht), abs_of_pos hβα]
    calc
      _ = |deriv θ ((r/R t-α)/(β-α))| * (r/R t) / (β-α) * (|v|/R t) := by ring
      _ ≤ _ := by gcongr; exact hd _


theorem profile_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |deriv profile u| ≤ C := by
  obtain ⟨C,hC,h⟩ := profile_derivatives 0
  exact ⟨C,hC, fun u => by simpa using h u⟩

theorem profile_flat {u : ℝ} (hu : 1 < u) : deriv profile u = 0 := by
  have he : profile =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
    filter_upwards [lt_mem_nhds hu] with y hy
    simp [profile,Real.smoothTransition.one_of_one_le hy.le]
  rw [he.deriv_eq, deriv_const]

theorem layerCut_time {i j D C t v : ℝ} {R : ℝ → ℝ} (n : ℕ)
    (hi : 0 ≤ i) (hij : i < j) (hD : 0 ≤ D)
    (hC : 0 ≤ C) (hd : ∀ u, |deriv profile u| ≤ C)
    (hR : HasDerivAt R v t) (ht : 0 < R t) (x : Torus) :
    let f := fun s => layerCut n D (R s) i j x
    DifferentiableAt ℝ f t ∧
    |deriv f t| ≤ C * (beta n + j*zeta n) / ((j-i)*zeta n) * (|v| / R t) := by
  intro f
  have ha : 0 ≤ beta n + i*zeta n :=
    add_nonneg (by linarith [(beta_mem n).1]) (mul_nonneg hi (zeta_pos n).le)
  have hw := add_lt_add_right (mul_lt_mul_of_pos_right hij (zeta_pos n)) (beta n)
  have h := moving_shell ha hw (mul_nonneg hD (flatDist_nonneg x 0)) hC hR ht
    (profile_smooth.differentiable (by simp)) hd (fun _ hu => profile_flat hu)
  dsimp only at h
  rw [show beta n + j*zeta n - (beta n + i*zeta n) = (j-i)*zeta n by ring] at h
  have he : f =ᶠ[𝓝 t] fun s => profile ((D*flatDist x 0 / R s -
      (beta n + i*zeta n)) / ((j-i)*zeta n)) := by
    filter_upwards [hR.continuousAt.eventually (lt_mem_nhds ht)] with s hs
    change 0 < R s at hs
    unfold f layerCut cutoff layer
    congr 1
    rw [mul_comm ((j-i)*zeta n), ← div_div, sub_div, mul_div_cancel_right₀ _ hs.ne']
  rw [he.deriv_eq]
  exact ⟨h.1.differentiableAt.congr_of_eventuallyEq he,h.2⟩


end Hexagon.Radial
