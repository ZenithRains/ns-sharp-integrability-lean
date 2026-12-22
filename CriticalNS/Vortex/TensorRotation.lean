module

public import CriticalNS.Vortex.ResidualRotation
public import CriticalNS.Vortex.PositionResidual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
旋转作用于物理张量的两个空间指标。方向符号在行散度的收缩中相消，
对称性、无迹性、球内支撑和两种总量均与旋转相容。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Rotations Chart
open scoped Real ENNReal RealInnerProductSpace

variable {F H : TensorField} {u : Slice} {G : Residual} {D d r : ℝ}
  {m : (Axis → ℤ) → ℂ}

def tensorAt (x : Torus) : TensorField →ₗ[ℝ] StressSpace where
  toFun F := tensorValue F x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tensorValue_sum {ι : Type*} (s : Finset ι) (f : ι → TensorField) (x : Torus) :
    tensorValue (∑ j ∈ s, f j) x = ∑ j ∈ s, tensorValue (f j) x := map_sum (tensorAt x) f s

theorem tensorValue_smul (c : ℝ) (F : TensorField) (x : Torus) :
    tensorValue (c • F) x = c • tensorValue F x := rfl

theorem tensorValue_ext {F H : TensorField} (h : ∀ x, tensorValue F x = tensorValue H x) : F = H :=
  funext fun i => funext fun j => funext fun x =>
    congrArg (fun A : StressSpace => A j i) (h x)

def pushTensor (g : Gamma) : TensorField →ₗ[ℝ] TensorField where
  toFun F := fun i j x => rotateStress g (tensorValue F (act g⁻¹ x)) j i
  map_add' F H := by
    apply tensorValue_ext
    intro x
    exact map_add (rotateStress g) (tensorValue F _) (tensorValue H _)
  map_smul' a F := by
    apply tensorValue_ext
    intro x
    exact map_smul (rotateStress g) a (tensorValue F _)

theorem pushTensor_apply (g : Gamma) (F : TensorField) (i j : Axis) (x : Torus) :
    pushTensor g F i j x = ((g.ε i : ℤ) : ℝ) *
      (((g.ε j : ℤ) : ℝ) * F (g.perm i) (g.perm j) (act g⁻¹ x)) := by
  change rotateStress g (tensorValue F (act g⁻¹ x)) j i = _
  rw [rotateStress_apply, PiLp.smul_apply, smul_eq_mul, rotate_apply, mul_left_comm]
  rfl

theorem tensorValue_push (g : Gamma) (F : TensorField) (x : Torus) :
    tensorValue (pushTensor g F) x = rotateStress g (tensorValue F (act g⁻¹ x)) := rfl

theorem pushTensor_one (F : TensorField) : pushTensor 1 F = F := by
  apply tensorValue_ext
  intro x
  rw [tensorValue_push, inv_one, act_one, rotateStress_one]

theorem pushTensor_mul (g h : Gamma) (F : TensorField) :
    pushTensor (g*h) F = pushTensor g (pushTensor h F) := by
  apply tensorValue_ext
  intro x
  rw [tensorValue_push, tensorValue_push, tensorValue_push, rotateStress_mul, mul_inv_rev, act_mul]

theorem pushTensor_symmetric (g : Gamma) (h : ∀ x i j, F i j x = F j i x)
    (x : Torus) (i j : Axis) : pushTensor g F i j x = pushTensor g F j i x := by
  rw [pushTensor_apply, pushTensor_apply, h _ (g.perm i) (g.perm j), mul_left_comm]

theorem pushTensor_trace (g : Gamma) (F : TensorField) (x : Torus) :
    (∑ i, pushTensor g F i i x) = ∑ i, F i i (act g⁻¹ x) := by
  rw [← Equiv.sum_comp g.perm (fun i => F i i (act g⁻¹ x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Int.units_eq_one_or (g.ε i) with h | h <;> simp [pushTensor_apply, h]

theorem smooth_pushTensor (hF : SmoothTensor F) (g : Gamma) : SmoothTensor (pushTensor g F) := by
  intro i j
  simp only [show pushTensor g F i j = _ from funext (pushTensor_apply g F i j)]
  exact ContDiff.mul contDiff_const (ContDiff.mul contDiff_const
    (smooth_act (hF (g.perm i) (g.perm j)) g⁻¹))

theorem tensorDiv_pushTensor (hF : SmoothTensor F) (g : Gamma) :
    tensorDiv (pushTensor g F) = push g (tensorDiv F) := by
  ext x i
  rw [tensorDiv_apply, push, rotate_apply, tensorDiv_apply, Finset.mul_sum,
    ← Equiv.sum_comp g.perm (fun j => ((g.ε i : ℤ) : ℝ) * partialX j (F (g.perm i) j) (act g⁻¹ x))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs := hF (g.perm i) (g.perm j)
  have ht : SmoothScalar (fun y => ((g.ε j : ℤ) : ℝ) * F (g.perm i) (g.perm j) (act g⁻¹ y)) :=
    ContDiff.mul contDiff_const (smooth_act hs g⁻¹)
  rw [funext (pushTensor_apply g F i j), partialX_const_mul ht, partialX_signed_act_inv hs]

theorem symGradient_push (hu : SmoothSlice u) (g : Gamma) :
    symGradient (push g u) = pushTensor g (symGradient u) := by
  funext i j x
  simp only [symGradient, pushTensor_apply, Pi.add_apply, push, rotate_apply,
    partialX_const_mul (smooth_act (hu _) g⁻¹), partialX_act_inv (hu _)]
  ring

theorem FiniteSymbol.tensor_push (hm : FiniteSymbol m) (g : Gamma)
    (he : ∀ k, m (act g k) = m k) (F : TensorField) :
    tensorMultiplier m (pushTensor g F) = pushTensor g (tensorMultiplier m F) := by
  funext i j x
  rw [tensorMultiplier, funext (pushTensor_apply g F i j), hm.scalar_const_mul, hm.scalar_const_mul,
    hm.scalar_act_inv g he, pushTensor_apply]
  rfl

theorem greenSymbol_act (g : Gamma) (he : ∀ k, m (act g k) = m k) (k : Axis → ℤ) :
    greenSymbol m (act g k) = greenSymbol m k := by
  rw [greenSymbol, greenSymbol, he, frequencySquare_act]

theorem bandStress_push (hd : 0 < d) (hD : 0 < D) (h : forceNorm G ≠ ∞) (g : Gamma) :
    bandStress hd hD (pushResidual g G) = pushTensor g (bandStress hd hD G) := by
  have hm := (finite_bandSymbol (div_pos hd hD)).green
  rw [bandStress, bandStress, hm.residual_push g (greenSymbol_act g (bandSymbol_act _ g)),
    symGradient_push (hm.smooth_residual_of_force (greenSymbol_zero _) h), map_smul]

def EquivariantTensor (F : TensorField) : Prop := ∀ g, pushTensor g F = F

theorem EquivariantResidual.bandStress_eq (h : EquivariantResidual G)
    (hd : 0 < d) (hD : 0 < D) (hf : forceNorm G ≠ ∞) :
    EquivariantTensor (bandStress hd hD G) := by
  intro g
  rw [← bandStress_push hd hD hf, h g]

theorem positionSymbol_act (D d₀ : ℝ) (j : ℕ) (g : Gamma) (k : Axis → ℤ) :
    positionSymbol D d₀ j (act g k) = positionSymbol D d₀ j k := by
  cases j with
  | zero => rw [positionSymbol_zero, lowSymbol_act]
  | succ j => rw [positionSymbol_succ, bandSymbol_act]

theorem positionBand_push (hD : 0 < D) {d₀ : ℝ} (h₀ : 0 < d₀) (j : ℕ) (g : Gamma)
    (F : TensorField) :
    positionBand D d₀ j (pushTensor g F) = pushTensor g (positionBand D d₀ j F) :=
  (finite_positionSymbol hD h₀ j).tensor_push g (positionSymbol_act D d₀ j g) F

theorem EquivariantTensor.position (h : EquivariantTensor F) (hD : 0 < D) {d₀ : ℝ}
    (h₀ : 0 < d₀) (j : ℕ) : EquivariantTensor (positionBand D d₀ j F) := by
  intro g
  rw [← positionBand_push hD h₀, h g]

theorem EquivariantTensor.div (h : EquivariantTensor F) (hF : SmoothTensor F) :
    Equivariant (tensorDiv F) := by
  rw [equivariant_iff_push]
  intro g
  rw [← tensorDiv_pushTensor hF, h g]

theorem physicalTensorPartial_push (hF : SmoothTensor F) (D : ℝ) (g : Gamma) (l : Axis) :
    physicalTensorPartial D [l] (pushTensor g F) =
      ((g.ε l : ℤ) : ℝ) • pushTensor g (physicalTensorPartial D [g.perm l] F) := by
  funext i j x
  let b := ((g.ε j : ℤ) : ℝ)
  have hs := hF (g.perm i) (g.perm j)
  have hb : SmoothScalar (fun y => b * F (g.perm i) (g.perm j) (act g⁻¹ y)) :=
    ContDiff.mul contDiff_const (smooth_act hs g⁻¹)
  simp only [physicalTensorPartial, partialsTensor, Pi.smul_apply, smul_eq_mul, partials_cons,
    partials_nil, pushTensor_apply, funext (pushTensor_apply g F i j)]
  rw [partialX_const_mul hb, partialX_const_mul (smooth_act hs g⁻¹), partialX_act_inv hs]
  simp only [b, List.length_singleton]
  ring

theorem tensorGradient_push_apply (hF : SmoothTensor F) (D : ℝ) (g : Gamma)
    (x : Torus) (l : Axis) :
    tensorGradient D (pushTensor g F) x l = ((g.ε l : ℤ) : ℝ) •
      rotateStress g (tensorGradient D F (act g⁻¹ x) (g.perm l)) := by
  change tensorValue (physicalTensorPartial D [l] (pushTensor g F)) x = _
  rw [physicalTensorPartial_push hF, tensorValue_smul, tensorValue_push]
  rfl

theorem norm_tensorGradient_push (hF : SmoothTensor F) (D : ℝ) (g : Gamma) (x : Torus) :
    ‖tensorGradient D (pushTensor g F) x‖ = ‖tensorGradient D F (act g⁻¹ x)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    ← Equiv.sum_comp g.perm (fun j => ‖tensorGradient D F (act g⁻¹ x) j‖^2)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [tensorGradient_push_apply hF]
  rcases Int.units_eq_one_or (g.ε l) with h | h <;> simp [h]

theorem tensorMass_push (hD : 0 < D) (g : Gamma) (F : TensorField) :
    tensorMass (boxVolume D⁻¹) (pushTensor g F) = tensorMass (boxVolume D⁻¹) F := by
  rw [tensorMass_box hD, tensorMass_box hD]
  simp only [tensorMass, tensorValue_push, LinearIsometry.norm_map]
  rw [integral_act g⁻¹ (fun y => ‖tensorValue F y‖)]

theorem tensorGradientMass_push (hD : 0 < D) (hF : SmoothTensor F) (g : Gamma) :
    tensorGradientMass D (pushTensor g F) = tensorGradientMass D F := by
  rw [tensorGradientMass_box hD, tensorGradientMass_box hD]
  simp only [norm_tensorGradient_push hF]
  rw [integral_act g⁻¹ (fun y => ‖tensorGradient D F y‖)]

theorem inner_rotate_inv (g : Gamma) (x y : Vec) :
    ⟪rotate g⁻¹ x, y⟫ = ⟪x, rotate g y⟫ := by
  rw [← rotate_inner g, rotate_inv, LinearIsometryEquiv.apply_symm_apply]

theorem inner_rotateStress_inv (g : Gamma) (A B : StressSpace) :
    ⟪rotateStress g⁻¹ A, B⟫ = ⟪A, rotateStress g B⟫ := by
  rw [← (rotateStress g).inner_map_map, ← rotateStress_mul, mul_inv_cancel, rotateStress_one]

theorem pushResidual_force_box (hD : 0 < D) (hu : SmoothSlice u) (g : Gamma) :
    pushResidual g (forceAction (boxVolume D⁻¹) u (smooth_integrable_finite hu)) =
      forceAction (boxVolume D⁻¹) (push g u) (smooth_integrable_finite (smooth_push hu g)) := by
  ext φ
  change (∫ x, ⟪push g⁻¹ φ.val x, u x⟫ ∂boxVolume D⁻¹) =
    ∫ x, ⟪φ.val x, push g u x⟫ ∂boxVolume D⁻¹
  rw [integral_boxVolume (inv_pos.mpr hD), integral_boxVolume (inv_pos.mpr hD),
    ← integral_act g (fun x => ⟪φ.val x, push g u x⟫)]
  simp only [push, inv_inv, act_inv_act, inner_rotate_inv]

theorem stressResidual_push (hD : 0 < D) (hF : SmoothTensor F) (g : Gamma) :
    stressResidual D (smooth_pushTensor hF g) = pushResidual g (stressResidual D hF) := by
  rw [stressResidual, stressResidual, pushResidual_force_box hD (hF.div.smul _)]
  ext φ
  change (∫ x, ⟪φ.val x, D⁻¹ • tensorDiv (pushTensor g F) x⟫ ∂boxVolume D⁻¹) =
    ∫ x, ⟪φ.val x, push g (D⁻¹ • tensorDiv F) x⟫ ∂boxVolume D⁻¹
  simp only [tensorDiv_pushTensor hF, push, Pi.smul_apply, map_smul]

theorem EquivariantTensor.residual (h : EquivariantTensor F) (hD : 0 < D)
    (hF : SmoothTensor F) : EquivariantResidual (stressResidual D hF) := by
  intro g
  rw [← stressResidual_push hD hF]
  ext φ
  rw [stressResidual_apply, stressResidual_apply, h g]

end CriticalNS.Fourier
