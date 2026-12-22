module

public import CriticalNS.Vortex.TensorAverage
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
紧支撑对称散度逆的两个相容性条件。先求任意逐行散度逆，再作群平均。
平均后的非对角分量分别具有零均值，故第二次散度逆的每个输入也有零均值。
这一步完全在环面上进行，省去坐标力矩的分支选择与局部积分分部。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Rotations Chart

variable {u : Slice} {M : TensorField} {D b : ℝ} {T : (Torus → ℝ) → Slice}

theorem equivariant_component_mean_zero (hu : Integrable u dx) (he : Equivariant u) (i : Axis) :
    (∫ x, u x i ∂dx) = 0 := by
  let P : Vec →L[ℝ] ℝ := EuclideanSpace.proj i
  change (∫ x, P (u x) ∂dx) = 0
  rw [P.integral_comp_comm hu, he.integral_eq_zero, map_zero]

theorem EquivariantTensor.component_integral (he : EquivariantTensor M) (g : Gamma) (i j : Axis) :
    (∫ x, M i j x ∂dx) = ((g.ε i : ℤ) : ℝ) * (((g.ε j : ℤ) : ℝ) *
      ∫ x, M (g.perm i) (g.perm j) x ∂dx) := by
  conv_lhs => rw [← he g]
  simp_rw [pushTensor_apply, integral_const_mul, integral_act]

theorem EquivariantTensor.offDiagonal_zero (he : EquivariantTensor M) {i j : Axis}
    (hij : i ≠ j) : (∫ x, M i j x ∂dx) = 0 := by
  have h₁ := he.component_integral (fromSigns 1 (-1) 1) i j
  have h₂ := he.component_integral (fromSigns 1 1 (-1)) i j
  fin_cases i <;> fin_cases j <;> simp [fromSigns] at hij h₁ h₂ ⊢ <;> linarith

def skewEntry (M : TensorField) (i j : Axis) : Torus → ℝ := M i j - M j i

theorem smooth_skewEntry (hM : SmoothTensor M) (i j : Axis) : SmoothScalar (skewEntry M i j) :=
  (hM i j).sub (hM j i)

theorem skewEntry_swap (M : TensorField) (i j : Axis) : skewEntry M j i = -skewEntry M i j :=
  (neg_sub _ _).symm

theorem EquivariantTensor.skewEntry_zero (he : EquivariantTensor M) (hM : SmoothTensor M)
    (i j : Axis) : (∫ x, skewEntry M i j x ∂dx) = 0 := by
  by_cases h : i = j
  · subst j
    simp [skewEntry]
  simp only [skewEntry, Pi.sub_apply]
  rw [integral_sub (((hM i j).memLp 1).integrable le_rfl) (((hM j i).memLp 1).integrable le_rfl),
    he.offDiagonal_zero h, he.offDiagonal_zero (Ne.symm h), sub_zero]

/-- T 在单位坐标解散度方程，物理周期 D 的行势多一个因子 D。 -/
def rowPotential (D : ℝ) (T : (Torus → ℝ) → Slice) (u : Slice) : TensorField :=
  fun i j x => D * T (fun y => u y i) x j

theorem smooth_rowPotential (D : ℝ) (hs : ∀ i, SmoothSlice (T (fun y => u y i))) :
    SmoothTensor (rowPotential D T u) := fun i j => ContDiff.mul contDiff_const (hs i j)

theorem rowPotential_div (D : ℝ) (hs : ∀ i, SmoothSlice (T (fun y => u y i)))
    (hd : ∀ i, divergenceX (T (fun y => u y i)) = (fun y => u y i)) :
    tensorDiv (rowPotential D T u) = D • u := by
  ext x i
  rw [tensorDiv_apply]
  change (∑ j, partialX j (fun y => D * T (fun z => u z i) y j) x) = D * u x i
  simp only [partialX_const_mul (hs i _), ← Finset.mul_sum]
  exact congrArg (D * ·) (congrFun (hd i) x)

def averagedRows (D : ℝ) (T : (Torus → ℝ) → Slice) (u : Slice) : TensorField :=
  tensorAverage (rowPotential D T u)

theorem smooth_averagedRows (D : ℝ) (hs : ∀ i, SmoothSlice (T (fun y => u y i))) :
    SmoothTensor (averagedRows D T u) := smooth_tensorAverage (smooth_rowPotential D hs)

theorem averagedRows_div (hD : 0 < D) (he : Equivariant u)
    (hs : ∀ i, SmoothSlice (T (fun y => u y i)))
    (hd : ∀ i, divergenceX (T (fun y => u y i)) = (fun y => u y i)) :
    D⁻¹ • tensorDiv (averagedRows D T u) = u := by
  have h : Equivariant (D • u) := by
    intro g x
    rw [Pi.smul_apply, Pi.smul_apply, he g, map_smul]
  rw [averagedRows, tensorDiv_average (smooth_rowPotential D hs), rowPotential_div D hs hd,
    h.average_eq_self, inv_smul_smul₀ hD.ne']

theorem averagedRows_skew_mean (D : ℝ) (hs : ∀ i, SmoothSlice (T (fun y => u y i))) (i j : Axis) :
    (∫ x, skewEntry (averagedRows D T u) i j x ∂dx) = 0 :=
  (tensorAverage_equivariant _).skewEntry_zero (smooth_averagedRows D hs) i j

theorem averagedRows_outside (D : ℝ)
    (ht : ∀ i x, b < flatDist x 0 → T (fun y => u y i) x = 0)
    (x : Torus) (hx : b < flatDist x 0) (i j : Axis) : averagedRows D T u i j x = 0 := by
  have hr (y : Torus) (hy : b < 1 * flatDist y 0) :
      tensorValue (rowPotential D T u) y = 0 := by
    rw [one_mul] at hy
    ext l k
    change D * T (fun z => u z k) y l = 0
    rw [ht k y hy, PiLp.zero_apply, mul_zero]
  exact congrArg (fun A : StressSpace => A j i)
    (tensorAverage_zero_of_radius hr (show b < 1 * flatDist x 0 by rwa [one_mul]))

end CriticalNS.Fourier
