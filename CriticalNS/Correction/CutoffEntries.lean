module

public import CriticalNS.Vortex.BogovskiiLinear
public import CriticalNS.Vortex.BogovskiiCoords
public import CriticalNS.Vortex.SliceMass
import Mathlib.Tactic.Ring

/-!
局域误差中的乘积。将张量条目的一个导数移到乘积外，
其余项只含截断的二阶偏导。界中记录截断与应力各自需要的最高阶数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Bogovskii

variable {χ : Torus → ℝ} {F : TensorField} {r s b t : ℝ} {K B : ℕ → ℝ} {n : ℕ}

def CutoffPartials (r : ℝ) (K : ℕ → ℝ) (n : ℕ) (χ : Torus → ℝ) : Prop :=
  ∀ ks : List Axis, 1 ≤ ks.length → ks.length ≤ n →
    ∀ x, |partials ks χ x| ≤ K ks.length / r^ks.length

def TensorPartials (s t : ℝ) (B : ℕ → ℝ) (n : ℕ) (F : TensorField) : Prop :=
  ∀ i j, ∀ ks : List Axis, ks.length ≤ n →
    partialMass ks (F i j) ≤ B ks.length * (t / s^ks.length)

def cutPiece (χ : Torus → ℝ) (F : TensorField) (i j : Axis) (is : List Axis) (x : Torus) : ℝ :=
  partials is χ x * F i j x

def divProduct (χ : Torus → ℝ) (F : TensorField) (i k : Axis) (x : Torus) : ℝ :=
  tensorDiv F x i * partialX k χ x

def cutoffCost (z : ℝ) (K B : ℕ → ℝ) (m n : ℕ) : ℝ :=
  leibnizSum n (fun a c => z^a * (K (a+m) * B c))

theorem cutPiece_smooth (hχ : SmoothScalar χ) (hF : SmoothTensor F) (i j : Axis) (is : List Axis) :
    SmoothScalar (cutPiece χ F i j is) :=
  ContDiff.mul (hχ.partials is) (hF i j)

theorem cutPiece_outside (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (F : TensorField) (i j : Axis) (is : List Axis) (x : Torus) (hx : b < flatDist x 0) :
    cutPiece χ F i j is x = 0 := by
  rw [cutPiece, partials_outside hc is x hx, zero_mul]

theorem divProduct_smooth (hχ : SmoothScalar χ) (hF : SmoothTensor F) (i k : Axis) :
    SmoothScalar (divProduct χ F i k) :=
  ContDiff.mul (hF.div i) (hχ.partialX k)

theorem divProduct_outside (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (F : TensorField) (i k : Axis) (x : Torus) (hx : b < flatDist x 0) :
    divProduct χ F i k x = 0 := by
  rw [divProduct, partialX_outside hc hx, mul_zero]

theorem divProduct_eq (hχ : SmoothScalar χ) (hF : SmoothTensor F) (i k : Axis) :
    divProduct χ F i k =
      fun x => ∑ j, (partialX j (cutPiece χ F i j [k]) x - cutPiece χ F i j [j,k] x) := by
  funext x
  rw [divProduct, tensorDiv_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change partialX j (F i j) x * partialX k χ x =
    partialX j (fun y => partialX k χ y * F i j y) x - partialX j (partialX k χ) x * F i j x
  rw [partialX_mul (hχ.partialX k) (hF i j)]
  ring

theorem cutPiece_bound (hr : 0 < r) (hp : 0 < s)
    (hχ : SmoothScalar χ) (hF : SmoothTensor F) (i j : Axis) (is js : List Axis)
    (hi : 1 ≤ is.length) {m : ℕ} (hK : CutoffPartials r K m χ)
    (hB : TensorPartials s t B n F) (ha : js.length + is.length ≤ m) (hb : js.length ≤ n) :
    partialMass js (cutPiece χ F i j is) ≤
      cutoffCost (s/r) K B is.length js.length * (t / r^is.length / s^js.length) := by
  refine partialMass_mul_scaled hp hr hχ (hF i j) js is K B t ?_
    (fun ks hk => hB i j ks (hk.trans hb))
  intro ks hk x
  simpa only [List.length_append] using
    hK (ks++is) (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) x

theorem tensorApply_eq_sum (χ : Torus → ℝ) (F : TensorField) (i : Axis) :
    (fun x => tensorApply F (gradientX χ) x i) = (fun x => ∑ j, cutPiece χ F i j [j] x) := by
  funext x
  change (∑ j, F i j x * partialX j χ x) = _
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem sum_axes_le {a : Axis → ℝ} {T : ℝ} (h : ∀ j, a j ≤ T) :
    (∑ j, a j) ≤ 3 * T := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)).trans_eq ?_
  simp [Axis]

theorem sliceMass_tensorApply_le (hr : 0 < r) (hp : 0 < s)
    (hχ : SmoothScalar χ) (hF : SmoothTensor F) (js : List Axis)
    {m : ℕ} (hK : CutoffPartials r K m χ) (hB : TensorPartials s t B n F)
    (ha : js.length + 1 ≤ m) (hb : js.length ≤ n) :
    sliceMass js (tensorApply F (gradientX χ)) ≤
      9 * cutoffCost (s/r) K B 1 js.length * (t / r / s^js.length) := by
  refine (sliceMass_components (smooth_tensorApply hF (smooth_gradientX hχ)) js).trans ?_
  rw [show (9:ℝ) = 3*3 by norm_num, mul_assoc, mul_assoc]
  refine sum_axes_le fun i => ?_
  rw [tensorApply_eq_sum]
  refine (partialMass_sum_le Finset.univ (V := fun j => cutPiece χ F i j [j])
    (fun j _ => cutPiece_smooth hχ hF i j [j]) js).trans (sum_axes_le fun j => ?_)
  simpa only [List.length_singleton, pow_one] using
    cutPiece_bound hr hp hχ hF i j [j] js le_rfl hK hB ha hb

end CriticalNS.Fourier
