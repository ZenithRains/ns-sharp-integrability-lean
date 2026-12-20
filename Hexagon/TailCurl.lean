module

public import Hexagon.TailStandard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 弱梯度按偏导列组装，旋度取其反对称部分。
常数 √3 和 √6 只缩放阈值。 -/
@[expose] public section
noncomputable section
namespace Hexagon.Tail

open MeasureTheory Filter
open scoped ENNReal Real Topology

variable {f : Slice} {g : Axis → Slice} {R : ℝ}

def gradient (g : Axis → Slice) (x : Torus) : PiLp 2 (fun _ : Axis => Vec) :=
  WithLp.toLp 2 fun i => g i x

def vorticity (g : Axis → Slice) (x : Torus) : Vec :=
  WithLp.toLp 2 fun i => g (i+1) x (i+2) - g (i+2) x (i+1)

theorem vorticity_test (hg : ∀ i, MemLp (g i) 1 dx) (hw : ∀ i, WeakPartial i f (g i))
    (i : Axis) {ψ : Torus → ℝ} (hψ : SmoothScalar ψ) :
    (∫ x, vorticity g x i * ψ x ∂dx) =
      (∫ x, f x (i+1) * partialX (i+2) ψ x ∂dx) -
      (∫ x, f x (i+2) * partialX (i+1) ψ x ∂dx) := by
  have hi (j k : Axis) : Integrable (fun x => g j x k * ψ x) dx :=
    (memLp_component (hg j) k).integrable_mul (hψ.memLp ∞)
  change (∫ x, (g (i+1) x (i+2) - g (i+2) x (i+1)) * ψ x ∂dx) = _
  simp_rw [sub_mul]
  rw [integral_sub (hi _ _) (hi _ _),hw _ _ _ hψ,hw _ _ _ hψ]
  ring

theorem gradient_eq (g : Axis → Slice) (x : Torus) :
    ‖gradient g x‖^2 = ∑ j, ‖g j x‖^2 := by rw [PiLp.norm_sq_eq_of_L2]; rfl

theorem vorticity_eq (g : Axis → Slice) (x : Torus) :
    ‖vorticity g x‖^2 + ∑ i : Axis, ((g (i+1) x (i+2) + g (i+2) x (i+1))^2 +
      2*(g i x i)^2) = 2 * ‖gradient g x‖^2 := by
  rw [gradient_eq,EuclideanSpace.norm_sq_eq]
  simp only [vorticity, WithLp.ofLp_toLp,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,
    Real.norm_eq_abs,sq_abs]
  norm_num [show (1:Axis)+2 = 0 by decide,show (2:Axis)+1 = 0 by decide,
    show (1:Axis)+1 = 2 by decide, show (2:Axis)+2 = 1 by decide]
  ring

theorem gradient_norm (x : Torus) (h : ∀ i, ‖g i x‖ ≤ R) :
    ‖gradient g x‖ ≤ √3 * R := by
  have hr := (norm_nonneg _).trans (h 0)
  apply le_of_sq_le_sq _ (by positivity)
  rw [gradient_eq,mul_pow,Real.sq_sqrt (by norm_num)]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans_eq (by simp [Axis])

theorem vorticity_norm (x : Torus) (h : ∀ i, ‖g i x‖ ≤ R) :
    ‖vorticity g x‖ ≤ √6 * R := by
  have hr := (norm_nonneg _).trans (h 0)
  apply le_of_sq_le_sq _ (by positivity)
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (gradient_norm x h) 2
  rw [mul_pow,Real.sq_sqrt (by norm_num)] at h₁
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  have h₂ := (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by positivity)).trans_eq
    (vorticity_eq g x)
  linarith

theorem level_columns {V : Type*} [NormedAddCommGroup V] {a : ℝ} (ha : 0 < a)
    (u : Torus → V) (h : ∀ x, (∀ j, ‖g j x‖ ≤ R/a) → ‖u x‖ ≤ a*(R/a)) :
    dx.real {x | R < ‖u x‖} ≤ ∑ j, superlevel (g j) (R/a) := by
  have he : {x | R < ‖u x‖} ⊆ ⋃ j, {x | R/a < ‖g j x‖} := by
    intro x hx
    by_contra hn
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq,not_exists,not_lt] at hn
    exact (not_lt.mpr ((h x hn).trans_eq (mul_div_cancel₀ R ha.ne'))) hx
  exact (measureReal_mono he).trans (measureReal_iUnion_fintype_le _)

theorem level_gradient (g : Axis → Slice) (R : ℝ) :
    dx.real {x | R < ‖gradient g x‖} ≤ ∑ j, superlevel (g j) (R/√3) :=
  level_columns (by positivity) _ gradient_norm

theorem level_vorticity (g : Axis → Slice) (R : ℝ) :
    superlevel (vorticity g) R ≤ ∑ j, superlevel (g j) (R/√6) :=
  level_columns (by positivity) _ vorticity_norm

end Hexagon.Tail
