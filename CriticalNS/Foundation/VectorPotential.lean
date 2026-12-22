module

public import CriticalNS.Foundation.ProjectionSymmetry
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Curl and Biot–Savart vector potential on the three-dimensional unit torus `𝕋³`.
Curl is defined in positively oriented cyclic coordinates, and the zero-mean solenoidal
vector potential is given by `curl (-Δ)⁻¹`, vanishing on the zero frequency mode.
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory UnitAddTorus Rotations
open scoped Real ContDiff RealInnerProductSpace Matrix ComplexConjugate

variable {f : Torus → ℝ} {u v : Slice}

def curlX (u : Slice) : Slice := fun x => WithLp.toLp 2 fun i =>
  partialX (i + 1) (fun y => u y (i + 2)) x - partialX (i + 2) (fun y => u y (i + 1)) x

theorem curlX_apply (u : Slice) (x : Torus) (i : Axis) :
    curlX u x i =
      partialX (i + 1) (fun y => u y (i + 2)) x -
      partialX (i + 2) (fun y => u y (i + 1)) x := rfl

theorem smooth_curlX (hu : SmoothSlice u) : SmoothSlice (curlX u) :=
  fun i => ContDiff.sub ((hu (i + 2)).partialX (i + 1)) ((hu (i + 1)).partialX (i + 2))

theorem integral_curlX (hu : SmoothSlice u) : (∫ x, curlX u x ∂dx) = 0 := by
  ext i
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (∫ x, curlX u x ∂dx) = 0
  rw [← L.integral_comp_comm (smooth_curlX hu).integrable]
  change (∫ x, curlX u x i ∂dx) = 0
  simp_rw [curlX_apply]
  rw [integral_sub ((((hu _).partialX _).memLp 1).integrable le_rfl)
    ((((hu _).partialX _).memLp 1).integrable le_rfl), integral_partialX_zero (hu _),
    integral_partialX_zero (hu _), sub_self]

theorem curlX_gradientX (hf : SmoothScalar f) : curlX (gradientX f) = 0 := by
  ext x i
  exact sub_eq_zero.mpr (congrFun (partialX_comm hf (i + 1) (i + 2)) x)

theorem curlX_sub (hu : SmoothSlice u) (hv : SmoothSlice v) :
    curlX (u - v) = curlX u - curlX v := by
  ext x i
  simp only [curlX_apply, Pi.sub_apply, PiLp.sub_apply, partialX_sub (hu _) (hv _)]
  abel

theorem curlX_smul (hu : SmoothSlice u) (c : ℝ) : curlX (c • u) = c • curlX u := by
  ext x i
  simp only [curlX_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
    partialX_const_mul (hu _), mul_sub]

theorem curlX_sub_const (u : Slice) (c : Vec) : curlX (fun x => u x - c) = curlX u := by
  ext x i
  simp only [curlX_apply, PiLp.sub_apply, partialX_sub_const]

theorem curlX_leray (hu : SmoothSlice u) : curlX (leray u) = curlX u := by
  have hc : SmoothSlice (fun _ => ∫ y, u y ∂dx) := fun _ => contDiff_const
  have hp := smooth_solvePoisson (smooth_divergenceX hu)
  change curlX ((u - fun _ => ∫ y, u y ∂dx) - gradientX (solvePoisson (divergenceX u))) = _
  rw [curlX_sub (hu.sub hc) (smooth_gradientX hp), curlX_gradientX hp, sub_zero]
  exact curlX_sub_const u _

theorem partialX_curlX_apply (hu : SmoothSlice u) (i j : Axis) (x : Torus) :
    partialX j (fun y => curlX u y i) x =
      partialX j (partialX (i + 1) (fun y => u y (i + 2))) x -
      partialX j (partialX (i + 2) (fun y => u y (i + 1))) x :=
  congrFun (partialX_sub ((hu (i + 2)).partialX (i + 1)) ((hu (i + 1)).partialX (i + 2)) j) x

theorem divergenceX_curlX (hu : SmoothSlice u) : divergenceX (curlX u) = 0 := by
  funext x
  simp only [divergenceX, partialX_curlX_apply hu, Pi.zero_apply, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [← Equiv.sum_comp (Equiv.addRight (1 : Axis))
    (fun i => partialX i (partialX (i + 2) (fun y => u y (i + 1))) x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
  have h₂ : i + 1 + 2 = i := by fin_cases i <;> rfl
  simp only [Equiv.coe_addRight, h₁, h₂]
  exact congrFun (partialX_comm (hu (i + 2)) i (i + 1)) x

theorem leray_curlX (hu : SmoothSlice u) : leray (curlX u) = curlX u :=
  leray_eq_self (integral_curlX hu) (divergenceX_curlX hu)

theorem sum_cyclic (i : Axis) (a : Axis → ℝ) : ∑ j, a j = a i + a (i + 1) + a (i + 2) := by
  rw [← Equiv.sum_comp (Equiv.addLeft i) a, Fin.sum_univ_three]
  simp only [Equiv.coe_addLeft, add_zero]

theorem curlX_curlX (hu : SmoothSlice u) :
    curlX (curlX u) = gradientX (divergenceX u) - laplacianSlice u := by
  ext x i
  change curlX (curlX u) x i = partialX i (divergenceX u) x - laplacianSlice u x i
  rw [curlX_apply, partialX_curlX_apply hu, partialX_curlX_apply hu, laplacianSlice_apply]
  unfold divergenceX laplacianX
  rw [partialX_sum _ (g := fun j => partialX j (fun y => u y j))
    (fun j _ => (hu j).partialX j)]
  simp only [sum_cyclic i]
  have h₁ : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
  have h₂ : i + 1 + 2 = i := by fin_cases i <;> rfl
  have h₃ : i + 2 + 1 = i := by fin_cases i <;> rfl
  have h₄ : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl
  rw [h₁, h₂, h₃, h₄, partialX_comm (hu (i + 1)) (i + 1) i,
    partialX_comm (hu (i + 2)) (i + 2) i]
  abel

theorem neg_curlX_curlX (hu : SmoothSlice u) :
    -curlX (curlX u) = laplacianSlice (leray u) := by
  have h := curlX_curlX (smooth_leray hu)
  rw [curlX_leray hu, divergenceX_leray hu, gradientX_zero, zero_sub] at h
  rw [h, neg_neg]

/-- Vector calculus identity `Δ(ℙ u) = Δ u - ∇(div u)` on smooth periodic slices. -/
theorem laplacianSlice_leray (hu : SmoothSlice u) :
    laplacianSlice (leray u) = laplacianSlice u - gradientX (divergenceX u) := by
  rw [← neg_curlX_curlX hu, curlX_curlX hu, neg_sub]

def poissonSlice (u : Slice) : Slice :=
  fun x => WithLp.toLp 2 fun i => solvePoisson (fun y => u y i) x

theorem poissonSlice_apply (u : Slice) (x : Torus) (i : Axis) :
    poissonSlice u x i = solvePoisson (fun y => u y i) x := rfl

theorem smooth_poissonSlice (hu : SmoothSlice u) : SmoothSlice (poissonSlice u) :=
  fun i => smooth_solvePoisson (hu i)

theorem laplacianSlice_poissonSlice (hu : SmoothSlice u) :
    laplacianSlice (poissonSlice u) = u - fun _ => ∫ y, u y ∂dx := by
  ext x i
  rw [laplacianSlice_apply]
  simp only [poissonSlice_apply, laplacianX_solvePoisson (hu i), Pi.sub_apply, PiLp.sub_apply]
  exact congrArg (u x i - ·) ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).integral_comp_comm hu.integrable)

theorem poissonSlice_curlX (hu : SmoothSlice u) :
    poissonSlice (curlX u) = curlX (poissonSlice u) := by
  ext x i
  simp only [poissonSlice_apply, curlX_apply,
    solvePoisson_sub ((hu _).partialX _) ((hu _).partialX _), solvePoisson_partialX (hu _)]

/-- Zero-mean Biot–Savart vector potential `curl (-Δ)⁻¹ u = -curl (Δ⁻¹ u)`. -/
def vectorPotential (u : Slice) : Slice := -curlX (poissonSlice u)

theorem smooth_vectorPotential (hu : SmoothSlice u) : SmoothSlice (vectorPotential u) :=
  fun i => ContDiff.neg (smooth_curlX (smooth_poissonSlice hu) i)

theorem integral_vectorPotential (hu : SmoothSlice u) :
    (∫ x, vectorPotential u x ∂dx) = 0 := by
  simp only [vectorPotential, Pi.neg_apply, integral_neg, integral_curlX (smooth_poissonSlice hu),
    neg_zero]

theorem divergenceX_vectorPotential (hu : SmoothSlice u) : divergenceX (vectorPotential u) = 0 := by
  rw [vectorPotential, ← neg_one_smul ℝ, divergenceX_smul (smooth_curlX (smooth_poissonSlice hu)),
    divergenceX_curlX (smooth_poissonSlice hu)]
  ext x
  simp only [Pi.zero_apply, mul_zero]

theorem leray_vectorPotential (hu : SmoothSlice u) : leray (vectorPotential u) = vectorPotential u :=
  leray_eq_self (integral_vectorPotential hu) (divergenceX_vectorPotential hu)

theorem vectorPotential_leray (hu : SmoothSlice u) : vectorPotential (leray u) = vectorPotential u := by
  rw [vectorPotential, vectorPotential, ← poissonSlice_curlX (smooth_leray hu), curlX_leray hu,
    poissonSlice_curlX hu]

theorem vectorPotential_curlX (hu : SmoothSlice u) : vectorPotential (curlX u) = leray u := by
  have hc : SmoothSlice (fun _ => ∫ y, u y ∂dx) := fun _ => contDiff_const
  rw [vectorPotential, poissonSlice_curlX hu, neg_curlX_curlX (smooth_poissonSlice hu),
    ← leray_laplacianSlice (smooth_poissonSlice hu), laplacianSlice_poissonSlice hu,
    leray_sub hu hc, leray_const, sub_zero]

theorem curlX_vectorPotential (hu : SmoothSlice u) : curlX (vectorPotential u) = leray u := by
  rw [← vectorPotential_curlX hu, vectorPotential, vectorPotential, poissonSlice_curlX hu,
    ← neg_one_smul ℝ, curlX_smul (smooth_curlX (smooth_poissonSlice hu)), neg_one_smul]

theorem vectorPotential_zero : vectorPotential 0 = 0 := by
  have h : poissonSlice 0 = 0 := by
    ext x i
    change solvePoisson 0 x = 0
    rw [solvePoisson_zero]
    rfl
  rw [vectorPotential, h]
  ext x i
  simp [curlX_apply, partialX]

theorem vectorPotential_const (v : Vec) : vectorPotential (fun _ => v) = 0 := by
  have h : SmoothSlice (fun _ => v) := fun _ => contDiff_const
  rw [← vectorPotential_leray h, leray_const, vectorPotential_zero]

theorem vectorPotential_eq_of_curlX (hv : SmoothSlice v) (hm : (∫ x, v x ∂dx) = 0)
    (hd : divergenceX v = 0) (hc : curlX v = u) : vectorPotential u = v := by
  rw [← hc, vectorPotential_curlX hv, leray_eq_self hm hd]

/-- Three-dimensional Euclidean cross product on `Vec = EuclideanSpace ℝ (Fin 3)`. -/
def crossVec (x y : Vec) : Vec := WithLp.toLp 2 (crossProduct x.ofLp y.ofLp)

theorem inner_crossVec (x y z : Vec) :
    ⟪x, crossVec y z⟫ = Matrix.det ![x.ofLp, y.ofLp, z.ofLp] := by
  rw [← triple_product_eq_det]
  simp only [PiLp.inner_apply, Real.inner_apply]
  rfl

/-- Orientation-preserving cube rotations intertwine the three-dimensional cross product. -/
theorem rotate_crossVec (g : Gamma) (y z : Vec) :
    rotate g (crossVec y z) = crossVec (rotate g y) (rotate g z) := by
  apply ext_inner_left ℝ
  intro w
  obtain ⟨x, rfl⟩ := (rotate g).surjective w
  have hr (v : Vec) (j : Axis) : rotate g v j = ∑ k, v k * matrix g j k := by
    rw [← matrix_mulVec g v]
    exact dotProduct_comm _ _
  let M : Matrix Axis Axis ℝ := ![x.ofLp, y.ofLp, z.ofLp]
  have hm : (![(rotate g x).ofLp, (rotate g y).ofLp, (rotate g z).ofLp] :
      Matrix Axis Axis ℝ) = M * (matrix g)ᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    fin_cases i
    · exact hr x j
    · exact hr y j
    · exact hr z j
  rw [rotate_inner, inner_crossVec, inner_crossVec, hm, Matrix.det_mul, Matrix.det_transpose,
    det_matrix, mul_one]

theorem crossVec_smul_swap (x y : Vec) (c : ℝ) : crossVec x (c • y) = crossVec (c • x) y := by
  change WithLp.toLp 2 (crossProduct x.ofLp (c • y.ofLp)) =
    WithLp.toLp 2 (crossProduct (c • x.ofLp) y.ofLp)
  rw [map_smul, LinearMap.map_smul₂]

theorem rotate_single (g : Gamma) (i : Axis) :
    rotate g (EuclideanSpace.single (g.perm i) 1) =
      ((g.ε i : ℤ) : ℝ) • EuclideanSpace.single i 1 := by
  ext j
  rw [rotate_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : j = i <;> simp [h]

theorem curlX_eq_sum (u : Slice) (x : Torus) :
    curlX u x = ∑ j, crossVec (EuclideanSpace.single j 1) (partialSlice j u x) := by
  ext i
  let L : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change curlX u x i = L (∑ j, crossVec (EuclideanSpace.single j 1) (partialSlice j u x))
  rw [map_sum]
  change curlX u x i = ∑ j, crossVec (EuclideanSpace.single j 1) (partialSlice j u x) i
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [curlX_apply, crossVec, cross_apply, partialSlice_apply]
    <;> abel

theorem partialSlice_push (hu : SmoothSlice u) (g : Gamma) (i : Axis) (x : Torus) :
    partialSlice i (push g u) x =
      ((g.ε i : ℤ) : ℝ) • rotate g (partialSlice (g.perm i) u (act g⁻¹ x)) := by
  ext j
  simp only [partialSlice_apply, push, rotate_apply, PiLp.smul_apply, smul_eq_mul]
  rw [partialX_const_mul (smooth_act (hu (g.perm j)) g⁻¹),
    partialX_act_inv (hu (g.perm j)), mul_left_comm]

theorem curlX_push (hu : SmoothSlice u) (g : Gamma) :
    curlX (push g u) = push g (curlX u) := by
  funext x
  rw [curlX_eq_sum, push, curlX_eq_sum, map_sum]
  rw [← Equiv.sum_comp g.perm (fun j =>
    rotate g (crossVec (EuclideanSpace.single j 1) (partialSlice j u (act g⁻¹ x))))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partialSlice_push hu, crossVec_smul_swap, ← rotate_single, rotate_crossVec]

theorem poissonSlice_push (hu : SmoothSlice u) (g : Gamma) :
    poissonSlice (push g u) = push g (poissonSlice u) := by
  ext x i
  simp only [poissonSlice_apply, push, rotate_apply]
  rw [solvePoisson_const_mul (smooth_act (hu (g.perm i)) g⁻¹),
    solvePoisson_act_inv (hu (g.perm i))]

theorem vectorPotential_push (hu : SmoothSlice u) (g : Gamma) :
    vectorPotential (push g u) = push g (vectorPotential u) := by
  rw [vectorPotential, poissonSlice_push hu, curlX_push (smooth_poissonSlice hu), vectorPotential]
  funext x
  simp only [push, Pi.neg_apply, map_neg]

theorem equivariant_curlX (hu : SmoothSlice u) (he : Equivariant u) :
    Equivariant (curlX u) := by
  rw [equivariant_iff_push] at he ⊢
  intro g
  rw [← curlX_push hu, he]

theorem equivariant_vectorPotential (hu : SmoothSlice u) (he : Equivariant u) :
    Equivariant (vectorPotential u) := by
  rw [equivariant_iff_push] at he ⊢
  intro g
  rw [← vectorPotential_push hu, he]

theorem curlX_translate (u : Slice) (a : Torus) :
    curlX (fun x => u (x + a)) = fun x => curlX u (x + a) := by
  ext x i
  exact congrArg₂ (· - ·)
    (congrFun (partialX_translate (fun y => u y (i + 2)) a (i + 1)) x)
    (congrFun (partialX_translate (fun y => u y (i + 1)) a (i + 2)) x)

theorem poissonSlice_translate (hu : SmoothSlice u) (a : Torus) :
    poissonSlice (fun x => u (x + a)) = fun x => poissonSlice u (x + a) := by
  ext x i
  exact congrFun (solvePoisson_translate (hu i) a) x

theorem vectorPotential_translate (hu : SmoothSlice u) (a : Torus) :
    vectorPotential (fun x => u (x + a)) = fun x => vectorPotential u (x + a) := by
  rw [vectorPotential, poissonSlice_translate hu, curlX_translate]
  rfl

theorem curlX_partialSlice (hu : SmoothSlice u) (j : Axis) :
    curlX (partialSlice j u) = partialSlice j (curlX u) := by
  ext x i
  change curlX (partialSlice j u) x i = partialX j (fun y => curlX u y i) x
  rw [partialX_curlX_apply hu]
  simp only [curlX_apply, partialSlice_apply]
  rw [partialX_comm (hu (i + 2)) (i + 1) j, partialX_comm (hu (i + 1)) (i + 2) j]

theorem poissonSlice_partialSlice (hu : SmoothSlice u) (j : Axis) :
    poissonSlice (partialSlice j u) = partialSlice j (poissonSlice u) := by
  ext x i
  exact congrFun (solvePoisson_partialX (hu i) j) x

theorem vectorPotential_partialSlice (hu : SmoothSlice u) (j : Axis) :
    vectorPotential (partialSlice j u) = partialSlice j (vectorPotential u) := by
  have h := smooth_curlX (smooth_poissonSlice hu)
  rw [vectorPotential, poissonSlice_partialSlice hu, curlX_partialSlice (smooth_poissonSlice hu),
    vectorPotential, ← neg_one_smul ℝ (partialSlice j (curlX (poissonSlice u))),
    ← neg_one_smul ℝ (curlX (poissonSlice u))]
  ext x i
  exact (congrFun (partialX_const_mul (h i) (-1) j) x).symm

/-- Vector of complex Fourier coefficients of a velocity slice at frequency `k`. -/
def sliceCoeff (u : Slice) (k : Axis → ℤ) : Axis → ℂ :=
  fun i => mFourierCoeff (fun x => (u x i : ℂ)) k

theorem sliceCoeff_smul (u : Slice) (k : Axis → ℤ) (c : ℝ) :
    sliceCoeff (c • u) k = (c : ℂ) • sliceCoeff u k := by
  funext i
  exact mFourierCoeff_real_const_mul (fun x => u x i) c k

theorem sliceCoeff_poissonSlice (hu : SmoothSlice u) (k : Axis → ℤ) :
    sliceCoeff (poissonSlice u) k = poissonSymbol k • sliceCoeff u k := by
  funext i
  exact mFourierCoeff_solvePoisson (hu i) k

theorem cross_apply_cyclic {R : Type*} [CommRing R] (a b : Axis → R) (i : Axis) :
    crossProduct a b i = a (i + 1) * b (i + 2) - a (i + 2) * b (i + 1) := by
  fin_cases i <;> rfl

theorem sliceCoeff_curlX (hu : SmoothSlice u) (k : Axis → ℤ) :
    sliceCoeff (curlX u) k = (2 * (π : ℂ) * Complex.I) •
      crossProduct (fun i => (k i : ℂ)) (sliceCoeff u k) := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, cross_apply_cyclic]
  simp only [sliceCoeff, curlX_apply, mFourierCoeff_real_sub ((hu _).partialX _)
    ((hu _).partialX _), mFourierCoeff_partialX (hu _), mul_sub, mul_assoc]

theorem sliceCoeff_vectorPotential (hu : SmoothSlice u) (k : Axis → ℤ) :
    sliceCoeff (vectorPotential u) k =
      (2 * (π : ℂ) * Complex.I / frequencySquare k) •
        crossProduct (fun i => (k i : ℂ)) (sliceCoeff u k) := by
  rw [vectorPotential, ← neg_one_smul ℝ, sliceCoeff_smul, sliceCoeff_curlX (smooth_poissonSlice hu),
    sliceCoeff_poissonSlice hu, map_smul, smul_smul, smul_smul]
  congr 1
  rw [poissonSymbol, inv_neg, Complex.ofReal_neg, Complex.ofReal_one, div_eq_mul_inv]
  ring

theorem cross_norm_sq (a b : Axis → ℂ) :
    (∑ i, ‖crossProduct a b i‖ ^ 2) + ‖(conj ∘ a) ⬝ᵥ b‖ ^ 2 =
      (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2 := by
  have h (v : Axis → ℂ) :
      ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = v ⬝ᵥ (conj ∘ v) := by
    simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, dotProduct,
      Function.comp_apply]
  have hc : conj ∘ (crossProduct a b) = crossProduct (conj ∘ a) (conj ∘ b) := by
    funext i
    simp only [Function.comp_apply, cross_apply_cyclic, map_sub, map_mul]
  have hd : conj ((conj ∘ a) ⬝ᵥ b) = a ⬝ᵥ (conj ∘ b) := by
    rw [RingHom.map_dotProduct]
    simp only [Function.comp_def, starRingEnd_self_apply]
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_add, Complex.ofReal_mul, h, h, h, hc, cross_dot_cross, Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self, hd, dotProduct_comm (conj ∘ a), sub_add_cancel]

def modeEnergy (u : Slice) (k : Axis → ℤ) : ℝ := ∑ i, ‖sliceCoeff u k i‖ ^ 2

theorem modeEnergy_nonneg (u : Slice) (k : Axis → ℤ) : 0 ≤ modeEnergy u k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Mode-by-mode Pythagoras identity relating curl energy, divergence energy, and gradient energy. -/
theorem modeEnergy_curlX_add_divergenceX (hu : SmoothSlice u) (k : Axis → ℤ) :
    modeEnergy (curlX u) k +
      ‖mFourierCoeff (fun x => (divergenceX u x : ℂ)) k‖ ^ 2 =
        frequencySquare k * modeEnergy u k := by
  let K : Axis → ℂ := fun i => (k i : ℂ)
  have hk : conj ∘ K = K := by funext i; simp [K]
  have hn : (∑ i, ‖K i‖ ^ 2) = ∑ i, (k i : ℝ) ^ 2 := by
    simp only [K, Complex.norm_intCast, sq_abs]
  have hc : ‖2 * (π : ℂ) * Complex.I‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one]
  have hd : mFourierCoeff (fun x => (divergenceX u x : ℂ)) k =
      (2 * (π : ℂ) * Complex.I) * (K ⬝ᵥ sliceCoeff u k) := mFourierCoeff_divergence hu k
  have h := cross_norm_sq K (sliceCoeff u k)
  rw [hk, hn] at h
  unfold modeEnergy
  rw [sliceCoeff_curlX hu, hd, frequencySquare_eq]
  simp only [Pi.smul_apply, norm_smul, hc, norm_mul, mul_pow]
  rw [← Finset.mul_sum, ← mul_add, mul_assoc (2 ^ 2 * π ^ 2)]
  exact congrArg ((2 ^ 2 * π ^ 2) * ·) h

theorem modeEnergy_curlX_of_div_zero (hu : SmoothSlice u) (hd : divergenceX u = 0)
    (k : Axis → ℤ) : modeEnergy (curlX u) k = frequencySquare k * modeEnergy u k := by
  simpa [hd, mFourierCoeff_eq_integral_dx] using modeEnergy_curlX_add_divergenceX hu k

theorem modeEnergy_leray_identity (hu : SmoothSlice u) (k : Axis → ℤ) :
    frequencySquare k * modeEnergy (leray u) k +
      ‖mFourierCoeff (fun x => (divergenceX u x : ℂ)) k‖ ^ 2 =
        frequencySquare k * modeEnergy u k := by
  rw [← modeEnergy_curlX_of_div_zero (smooth_leray hu) (divergenceX_leray hu), curlX_leray hu]
  exact modeEnergy_curlX_add_divergenceX hu k

theorem modeEnergy_leray_le (hu : SmoothSlice u) (k : Axis → ℤ) :
    modeEnergy (leray u) k ≤ modeEnergy u k := by
  by_cases hk : k = 0
  · have hz : modeEnergy (leray u) 0 = 0 := by
      simp [modeEnergy, sliceCoeff, mFourierCoeff_leray hu]
    rw [hk, hz]
    exact modeEnergy_nonneg u _
  exact (mul_le_mul_iff_right₀ (frequencySquare_pos hk)).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (modeEnergy_leray_identity hu k))

theorem vectorPotential_energy_identity (hu : SmoothSlice u) (k : Axis → ℤ) :
    frequencySquare k * modeEnergy (vectorPotential u) k = modeEnergy (leray u) k := by
  rw [← modeEnergy_curlX_of_div_zero (smooth_vectorPotential hu)
    (divergenceX_vectorPotential hu), curlX_vectorPotential hu]

theorem modeEnergy_vectorPotential (hu : SmoothSlice u) (k : Axis → ℤ) :
    modeEnergy (vectorPotential u) k = ‖poissonSymbol k‖ * modeEnergy (leray u) k := by
  by_cases hk : k = 0
  · simp [hk, modeEnergy, sliceCoeff_vectorPotential hu, frequencySquare_zero, poissonSymbol_zero]
  rw [norm_poissonSymbol, ← vectorPotential_energy_identity hu,
    inv_mul_cancel_left₀ (frequencySquare_pos hk).ne']

theorem modeEnergy_vectorPotential_le (hu : SmoothSlice u) (k : Axis → ℤ) :
    (1 + ‖k‖) ^ 2 * modeEnergy (vectorPotential u) k ≤ (π ^ 2)⁻¹ * modeEnergy u k := by
  rw [modeEnergy_vectorPotential hu, ← mul_assoc]
  exact mul_le_mul (weighted_poissonSymbol_le k) (modeEnergy_leray_le hu k)
    (modeEnergy_nonneg _ _) (inv_nonneg.mpr (sq_nonneg _))

theorem SmoothSlice.memLp (hu : SmoothSlice u) (p : ENNReal) : MemLp u p dx :=
  hu.continuous.memLp_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem hasSum_modeEnergy (hu : MemLp u 2 dx) :
    HasSum (modeEnergy u) (∫ x, ‖u x‖ ^ 2 ∂dx) := by
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [integral_finsetSum _ (fun i _ => (memLp_component hu i).integrable_sq)]
  exact hasSum_sum (f := fun i k => ‖sliceCoeff u k i‖ ^ 2)
    (fun i _ => hasSum_sq_mFourierCoeff_real (memLp_component hu i))

theorem modeEnergy_partialSlice (hu : SmoothSlice u) (j : Axis) (k : Axis → ℤ) :
    modeEnergy (partialSlice j u) k = (2 * π * (k j : ℝ)) ^ 2 * modeEnergy u k := by
  unfold modeEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sliceCoeff, partialSlice_apply, mFourierCoeff_partialX (hu i), norm_mul,
    Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
    mul_one, Complex.norm_intCast, mul_pow, sq_abs]

theorem hasSum_frequencySquare_modeEnergy (hu : SmoothSlice u) :
    HasSum (fun k => frequencySquare k * modeEnergy u k)
      (∑ j, ∫ x, ‖partialSlice j u x‖ ^ 2 ∂dx) := by
  have h := hasSum_sum (s := Finset.univ) (f := fun j => modeEnergy (partialSlice j u))
    (fun j _ => hasSum_modeEnergy ((smooth_partialSlice hu j).memLp 2))
  refine h.congr_fun fun k => ?_
  simp only [frequencySquare, Finset.sum_mul, modeEnergy_partialSlice hu]

theorem integral_curlX_sq_add_divergenceX_sq (hu : SmoothSlice u) :
    (∫ x, ‖curlX u x‖ ^ 2 ∂dx) + (∫ x, divergenceX u x ^ 2 ∂dx) =
      ∑ j, ∫ x, ‖partialSlice j u x‖ ^ 2 ∂dx := by
  have h := (hasSum_modeEnergy ((smooth_curlX hu).memLp 2)).add
    (hasSum_sq_mFourierCoeff_real ((smooth_divergenceX hu).memLp 2))
  exact h.unique ((hasSum_frequencySquare_modeEnergy hu).congr_fun
    (modeEnergy_curlX_add_divergenceX hu))

theorem integral_partialSlice_vectorPotential_sq (hu : SmoothSlice u) :
    (∑ j, ∫ x, ‖partialSlice j (vectorPotential u) x‖ ^ 2 ∂dx) =
      ∫ x, ‖leray u x‖ ^ 2 ∂dx :=
  (hasSum_frequencySquare_modeEnergy (smooth_vectorPotential hu)).unique
    ((hasSum_modeEnergy ((smooth_leray hu).memLp 2)).congr_fun
      (vectorPotential_energy_identity hu))

theorem integral_vectorPotential_sq_le (hu : SmoothSlice u) :
    (∫ x, ‖vectorPotential u x‖ ^ 2 ∂dx) ≤ ((2 * π) ^ 2)⁻¹ * ∫ x, ‖leray u x‖ ^ 2 ∂dx := by
  refine hasSum_le (fun k => ?_) (hasSum_modeEnergy ((smooth_vectorPotential hu).memLp 2))
    ((hasSum_modeEnergy ((smooth_leray hu).memLp 2)).mul_left _)
  rw [modeEnergy_vectorPotential hu]
  exact mul_le_mul_of_nonneg_right (norm_poissonSymbol_le k) (modeEnergy_nonneg _ _)

end CriticalNS.Fourier
