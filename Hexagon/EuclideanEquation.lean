module

public import Hexagon.EuclideanScale
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! 欧氏缩放在经典方程上的作用。逐分量列出散度和动量算子的缩放因子。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Euclidean

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real ContDiff

def spatialDeriv (j : Axis) (f : Vec → ℝ) (x : Vec) :=
  deriv (fun s : ℝ => f (x + s • EuclideanSpace.single j (1:ℝ))) 0

def divergence (u : Field) (t : ℝ) (x : Vec) :=
  ∑ j, spatialDeriv j (fun y => u t y j) x

def equation (u : Field) (p : ℝ → Vec → ℝ) (t : ℝ) (x : Vec) (i : Axis) :=
  deriv (fun s => u s x i) t + spatialDeriv i (p t) x +
    ∑ j, (u t x j * spatialDeriv j (fun y => u t y i) x -
      spatialDeriv j (spatialDeriv j (fun y => u t y i)) x)

theorem partial_rescale (r A : ℝ) (j : Axis) (f : Vec → ℝ) (x : Vec) :
    spatialDeriv j (fun y => A * f (r • y)) x = A*r * spatialDeriv j f (r • x) := by
  let g (s : ℝ) := f (r • x + s • EuclideanSpace.single j (1:ℝ))
  unfold spatialDeriv
  simp only [smul_add,smul_smul]
  change deriv (fun s => A * g (r*s)) 0 = A*r * deriv g 0
  rw [deriv_const_mul_field,deriv_comp_mul_left,mul_zero,smul_eq_mul,mul_assoc]

theorem velocity_apply (u : Field) (r t : ℝ) (x : Vec) (j : Axis) :
    velocity r u t x j = r * u (r^2*t) (r • x) j := rfl

theorem velocity_gradient (u : Field) (r t : ℝ) (x : Vec) (i j : Axis) :
    spatialDeriv j (fun y => velocity r u t y i) x =
      r*r * spatialDeriv j (fun y => u (r^2*t) y i) (r • x) :=
  partial_rescale r r j (fun y => u (r^2*t) y i) x

theorem divergence_scale (r : ℝ) (u : Field) (t : ℝ) (x : Vec) :
    divergence (velocity r u) t x = r^2 * divergence u (r^2*t) (r • x) := by
  unfold divergence
  simp_rw [velocity_gradient,← sq,Finset.mul_sum]

theorem equation_scale (r : ℝ) (u : Field) (p : ℝ → Vec → ℝ) (t : ℝ) (x : Vec) (i : Axis) :
    equation (velocity r u) (pressure r p) t x i =
      r^3 * equation u p (r^2*t) (r • x) i := by
  have ht : deriv (fun s => velocity r u s x i) t =
      r^3 * deriv (fun s => u s (r • x) i) (r^2*t) := by
    let f (s : ℝ) := u s (r • x) i
    change deriv (fun s => r*f (r^2*s)) t = r^3 * deriv f (r^2*t)
    rw [deriv_const_mul_field,deriv_comp_mul_left,smul_eq_mul]
    ring
  unfold equation
  rw [ht,mul_add,mul_add,Finset.mul_sum]
  congr 1
  · unfold pressure
    rw [partial_rescale]
    ring
  apply Finset.sum_congr rfl
  intro j _
  have hu : spatialDeriv j (fun y => velocity r u t y i) =
      fun y => r*r * spatialDeriv j (fun z => u (r^2*t) z i) (r • y) :=
    funext fun y => velocity_gradient u r t y i j
  rw [hu,velocity_apply,partial_rescale r (r*r) j (spatialDeriv j (fun y => u (r^2*t) y i)) x]
  ring

theorem scaled_equations {I : Set ℝ} {u : Field} {p : ℝ → Vec → ℝ}
    (h : ∀ t ∈ I, ∀ x, divergence u t x = 0 ∧ ∀ i, equation u p t x i = 0)
    (r : ℝ) : ∀ t ∈ {s | r^2*s ∈ I}, ∀ x, divergence (velocity r u) t x = 0 ∧
      ∀ i, equation (velocity r u) (pressure r p) t x i = 0 := by
  intro t ht x
  obtain ⟨hd,he⟩ := h (r^2*t) ht (r • x)
  exact ⟨by rw [divergence_scale,hd,mul_zero],fun i => by rw [equation_scale,he,mul_zero]⟩

end Hexagon.Euclidean
