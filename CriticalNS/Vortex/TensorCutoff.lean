module

public import CriticalNS.Vortex.CompactScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
空间截断与张量行散度。乘积梯度的第二项是梯度向量与原张量的外积，
其 Frobenius 范数精确等于两范数之积。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Rotations
open scoped Real

variable {χ : Torus → ℝ} {F H : TensorField} {u : Slice} {D A B b : ℝ}

def tensorApply (F : TensorField) (u : Slice) : Slice :=
  fun x => WithLp.toLp 2 fun i => ∑ j, F i j x * u x j

def cutoffTensor (χ : Torus → ℝ) (F : TensorField) : TensorField :=
  fun i j x => χ x * F i j x

theorem smooth_tensorApply (hF : SmoothTensor F) (hu : SmoothSlice u) :
    SmoothSlice (tensorApply F u) := by
  intro i
  change SmoothScalar (fun x => ∑ j, F i j x * u x j)
  exact ContDiff.sum (fun j _ => ContDiff.mul (hF i j) (hu j))

theorem smooth_cutoffTensor (hχ : SmoothScalar χ) (hF : SmoothTensor F) :
    SmoothTensor (cutoffTensor χ F) := fun i j => ContDiff.mul hχ (hF i j)

theorem cutoffTensor_symmetric (χ : Torus → ℝ) (hs : ∀ x i j, F i j x = F j i x)
    (x : Torus) (i j : Axis) :
    cutoffTensor χ F i j x = cutoffTensor χ F j i x := by
  rw [cutoffTensor, cutoffTensor, hs x i j]

theorem cutoffTensor_outside (hχ : ∀ x, b < flatDist x 0 → χ x = 0) (F : TensorField)
    (x : Torus) (hx : b < flatDist x 0) (i j : Axis) : cutoffTensor χ F i j x = 0 := by
  rw [cutoffTensor, hχ x hx, zero_mul]

theorem tensorDiv_cutoff (hχ : SmoothScalar χ) (hF : SmoothTensor F) :
    tensorDiv (cutoffTensor χ F) =
      fun x => χ x • tensorDiv F x + tensorApply F (gradientX χ) x := by
  ext x i
  rw [tensorDiv_apply]
  change (∑ j, partialX j (fun y => χ y * F i j y) x) =
    χ x * tensorDiv F x i + ∑ j, F i j x * partialX j χ x
  rw [tensorDiv_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partialX_mul hχ (hF i j)]
  ring

theorem tensorValue_cutoff (χ : Torus → ℝ) (F : TensorField) (x : Torus) :
    tensorValue (cutoffTensor χ F) x = χ x • tensorValue F x := rfl

def gradientOuter (v : Vec) (M : StressSpace) : TensorGradientSpace :=
  WithLp.toLp 2 fun j => v j • M

theorem norm_gradientOuter (v : Vec) (M : StressSpace) : ‖gradientOuter v M‖ = ‖v‖ * ‖M‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ‖v j • M‖^2 = _
  rw [norm_smul, mul_pow]

theorem tensorGradient_cutoff (hχ : SmoothScalar χ) (hF : SmoothTensor F) (D : ℝ) (x : Torus) :
    tensorGradient D (cutoffTensor χ F) x =
      χ x • tensorGradient D F x + gradientOuter (D⁻¹ • gradientX χ x) (tensorValue F x) := by
  ext l j i
  change (D^1)⁻¹ * partialX l (fun y => χ y * F i j y) x =
    χ x * ((D^1)⁻¹ * partialX l (F i j) x) + D⁻¹ * partialX l χ x * F i j x
  rw [partialX_mul hχ (hF i j)]
  ring

theorem norm_tensorGradient_cutoff (hχ : SmoothScalar χ) (hF : SmoothTensor F)
    (D : ℝ) (x : Torus) :
    ‖tensorGradient D (cutoffTensor χ F) x‖ ≤ |χ x| * ‖tensorGradient D F x‖ +
      ‖D⁻¹ • gradientX χ x‖ * ‖tensorValue F x‖ := by
  rw [tensorGradient_cutoff hχ hF]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, norm_gradientOuter])

theorem tensorMass_cutoff_le (hF : SmoothTensor F) (D : ℝ) (h : ∀ x, |χ x| ≤ A) :
    tensorMass (boxVolume D⁻¹) (cutoffTensor χ F) ≤ A * tensorMass (boxVolume D⁻¹) F := by
  have hi := (continuous_tensorValue hF).norm.integrable_of_hasCompactSupport
    (μ := boxVolume D⁻¹) (.of_compactSpace _)
  rw [tensorMass, tensorMass, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.const_mul _)
    (ae_of_all _ fun x => ?_)
  change ‖tensorValue (cutoffTensor χ F) x‖ ≤ _
  rw [tensorValue_cutoff, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

theorem tensorGradientMass_cutoff_le (hχ : SmoothScalar χ) (hF : SmoothTensor F)
    (ha : ∀ x, |χ x| ≤ A) (hb : ∀ x, ‖D⁻¹ • gradientX χ x‖ ≤ B) :
    tensorGradientMass D (cutoffTensor χ F) ≤
      A * tensorGradientMass D F + B * tensorMass (boxVolume D⁻¹) F := by
  have hi := (continuous_tensorGradient hF D).norm.integrable_of_hasCompactSupport
    (μ := boxVolume D⁻¹) (.of_compactSpace _)
  have hj := (continuous_tensorValue hF).norm.integrable_of_hasCompactSupport
    (μ := boxVolume D⁻¹) (.of_compactSpace _)
  rw [tensorGradientMass, tensorGradientMass, tensorMass, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (hi.const_mul A) (hj.const_mul B)]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((hi.const_mul _).add (hj.const_mul _)) (ae_of_all _ fun x =>
      (norm_tensorGradient_cutoff hχ hF D x).trans (add_le_add
        (mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))))

theorem physicalGradient_le_of_partials (hD : 0 < D) (hB : 0 ≤ B)
    (h : ∀ i x, |partialX i χ x| ≤ B * D) (x : Torus) :
    ‖D⁻¹ • gradientX χ x‖ ≤ Real.sqrt 3 * B := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  refine le_trans (b := ∑ _ : Axis, B^2) (Finset.sum_le_sum fun i _ => ?_) (by simp [Axis])
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  change ‖D⁻¹ * partialX i χ x‖ ≤ B
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hD), inv_mul_le_iff₀ hD, mul_comm]
  exact h i x

theorem cutoffTensor_push (χ : Torus → ℝ) (F : TensorField) (g : Gamma) :
    pushTensor g (cutoffTensor χ F) = cutoffTensor (fun x => χ (act g⁻¹ x)) (pushTensor g F) := by
  funext i j x
  rw [pushTensor_apply, cutoffTensor, cutoffTensor, pushTensor_apply]
  ring

theorem tensorApply_push (F : TensorField) (u : Slice) (g : Gamma) :
    tensorApply (pushTensor g F) (push g u) = push g (tensorApply F u) := by
  ext x i
  rw [push, rotate_apply]
  change (∑ j, pushTensor g F i j x * push g u x j) =
    ((g.ε i : ℤ) : ℝ) * ∑ j, F (g.perm i) j (act g⁻¹ x) * u (act g⁻¹ x) j
  rw [← Equiv.sum_comp g.perm
    (fun j => F (g.perm i) j (act g⁻¹ x) * u (act g⁻¹ x) j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pushTensor_apply, push, rotate_apply]
  rcases Int.units_eq_one_or (g.ε j) with h | h <;> simp only [h, Units.val_neg,
    Units.val_one, Int.cast_neg, Int.cast_one] <;> ring

theorem EquivariantTensor.cutoff (he : EquivariantTensor F)
    (hχ : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) :
    EquivariantTensor (cutoffTensor χ F) := by
  intro g
  rw [cutoffTensor_push, funext (hχ g⁻¹), he g]

theorem EquivariantTensor.apply (he : EquivariantTensor F) (hu : Equivariant u) :
    Equivariant (tensorApply F u) := by
  rw [equivariant_iff_push] at hu ⊢
  intro g
  rw [← tensorApply_push, he g, hu g]

theorem equivariant_gradient (hχ : SmoothScalar χ) (he : ∀ g : Gamma, ∀ x, χ (act g x) = χ x) :
    Equivariant (gradientX χ) := by
  rw [equivariant_iff_push]
  intro g
  rw [← gradientX_act_inv hχ, funext (he g⁻¹)]

end CriticalNS.Fourier
