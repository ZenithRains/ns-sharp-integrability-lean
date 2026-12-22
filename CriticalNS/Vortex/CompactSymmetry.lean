module

public import CriticalNS.Vortex.CompactMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
交换三阶张量的指标，使其行散度恰好消去第一阶势的斜对称部分。
最后两个指标反对称保证二次散度为零。第二次右逆使用单位坐标，
故它前面的物理周期因子和紧随其后的物理偏导因子恰好抵消。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Rotations Chart Set

abbrev Tensor3 := Axis → Axis → Axis → Torus → ℝ

def SmoothTensor3 (C : Tensor3) : Prop := ∀ i j k, SmoothScalar (C i j k)

def thirdDiv (C : Tensor3) : TensorField := fun i j x => ∑ k, partialX k (C i j k) x

def cyclicTensor (C : Tensor3) : Tensor3 :=
  fun i j k x => (1/2) * (C i j k x - C j k i x + C k i j x)

def correctedStress (M : TensorField) (C : Tensor3) : TensorField := M - thirdDiv (cyclicTensor C)

variable {C : Tensor3} {M : TensorField} {D b : ℝ}

theorem smooth_thirdDiv (hC : SmoothTensor3 C) : SmoothTensor (thirdDiv C) :=
  fun i j => ContDiff.sum (fun k _ => (hC i j k).partialX k)

theorem smooth_cyclicTensor (hC : SmoothTensor3 C) : SmoothTensor3 (cyclicTensor C) :=
  fun i j k => ContDiff.mul contDiff_const
    (ContDiff.add (ContDiff.sub (hC i j k) (hC j k i)) (hC k i j))

theorem smooth_correctedStress (hM : SmoothTensor M) (hC : SmoothTensor3 C) :
    SmoothTensor (correctedStress M C) := hM.sub (smooth_thirdDiv (smooth_cyclicTensor hC))

theorem cyclicTensor_skew (hs : ∀ i j k, C i j k = -C j i k) (i j k : Axis) :
    cyclicTensor C i j k = -cyclicTensor C i k j := by
  funext x
  simp only [cyclicTensor, Pi.neg_apply]
  rw [hs i j k, hs j k i, hs k i j]
  simp only [Pi.neg_apply]
  ring

theorem cyclicTensor_difference (hs : ∀ i j k, C i j k = -C j i k) (i j k : Axis) :
    cyclicTensor C i j k - cyclicTensor C j i k = C i j k := by
  funext x
  simp only [cyclicTensor, Pi.sub_apply]
  rw [hs j i k, hs i k j, hs k j i]
  simp only [Pi.neg_apply]
  ring

theorem partialX_neg {f : Torus → ℝ} (hf : SmoothScalar f) (i : Axis) :
    partialX i (-f) = -partialX i f := by
  rw [← neg_one_smul ℝ f, ← neg_one_smul ℝ (partialX i f)]
  exact partialX_const_mul hf _ _

theorem partialX_thirdDiv (hC : SmoothTensor3 C) (i j l : Axis) (x : Torus) :
    partialX l (thirdDiv C i j) x = ∑ k, partialX l (partialX k (C i j k)) x :=
  congrFun (partialX_sum _ (g := fun k => partialX k (C i j k))
    (fun k _ => (hC i j k).partialX k) l) x

theorem tensorDiv_thirdDiv (hC : SmoothTensor3 C) (hs : ∀ i j k, C i j k = -C i k j) :
    tensorDiv (thirdDiv C) = 0 := by
  ext x i
  rw [tensorDiv_apply]
  simp only [partialX_thirdDiv hC]
  let A (j k : Axis) := partialX j (partialX k (C i j k)) x
  have ha (j k : Axis) : A j k = -A k j := by
    unfold A
    rw [hs i j k, partialX_neg (hC _ _ _), partialX_neg ((hC _ _ _).partialX _),
      Pi.neg_apply, partialX_comm (hC _ _ _) j k]
  change (∑ j, ∑ k, A j k) = 0
  have he : (∑ j, ∑ k, A j k) = -(∑ j, ∑ k, A j k) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => ha k j
  linarith

theorem skew_thirdDiv_cyclic (hC : SmoothTensor3 C) (hs : ∀ i j k, C i j k = -C j i k)
    (i j : Axis) :
    skewEntry (thirdDiv (cyclicTensor C)) i j = thirdDiv C i j := by
  have ht := smooth_cyclicTensor hC
  funext x
  simp only [skewEntry, Pi.sub_apply, thirdDiv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← congrFun (partialX_sub (ht i j k) (ht j i k) k) x]
  change partialX k (cyclicTensor C i j k - cyclicTensor C j i k) x = _
  rw [cyclicTensor_difference hs]

theorem correctedStress_symmetric (hC : SmoothTensor3 C)
    (hs : ∀ i j k, C i j k = -C j i k)
    (hd : ∀ i j, thirdDiv C i j = skewEntry M i j)
    (x : Torus) (i j : Axis) :
    correctedStress M C i j x = correctedStress M C j i x := by
  have he := congrFun ((skew_thirdDiv_cyclic hC hs i j).trans (hd i j)) x
  simp only [skewEntry, correctedStress, Pi.sub_apply] at he ⊢
  linarith

theorem correctedStress_div (hM : SmoothTensor M) (hC : SmoothTensor3 C)
    (hs : ∀ i j k, C i j k = -C j i k) :
    tensorDiv (correctedStress M C) = tensorDiv M := by
  rw [correctedStress, tensorDiv_sub hM (smooth_thirdDiv (smooth_cyclicTensor hC)),
    tensorDiv_thirdDiv (smooth_cyclicTensor hC) (cyclicTensor_skew hs), sub_zero]

theorem partialX_outside {f : Torus → ℝ} (h : ∀ x, b < flatDist x 0 → f x = 0)
    {x : Torus} (hx : b < flatDist x 0) (j : Axis) : partialX j f x = 0 := by
  have hs : tsupport f ⊆ {y | flatDist y 0 ≤ b} :=
    closure_minimal (fun y hy => le_of_not_gt (fun hh => hy (h y hh)))
      (isClosed_le (continuous_flatDist 0) continuous_const)
  exact partialX_of_notMem_tsupport (fun hm => hx.not_ge (hs hm)) j

theorem correctedStress_outside (hM : ∀ x, b < flatDist x 0 → ∀ i j, M i j x = 0)
    (hC : ∀ x, b < flatDist x 0 → ∀ i j k, C i j k x = 0)
    (x : Torus) (hx : b < flatDist x 0) (i j : Axis) : correctedStress M C i j x = 0 := by
  have hb (k : Axis) (y : Torus) (hy : b < flatDist y 0) : cyclicTensor C i j k y = 0 := by
    simp only [cyclicTensor, hC y hy, sub_self, add_zero, mul_zero]
  simp only [correctedStress, Pi.sub_apply, hM x hx, thirdDiv,
    partialX_outside (hb _) hx, Finset.sum_const_zero, sub_zero]

variable {T : (Torus → ℝ) → Slice}

def skewPotential (T : (Torus → ℝ) → Slice) (M : TensorField) : Tensor3 :=
  fun i j k x => T (skewEntry M i j) x k

theorem skewPotential_antisymmetric (ht : ∀ f, T (-f) = -T f) (M : TensorField)
    (i j k : Axis) : skewPotential T M i j k = -skewPotential T M j i k := by
  funext x
  rw [Pi.neg_apply, skewPotential, skewPotential, skewEntry_swap M i j, ht,
    Pi.neg_apply, PiLp.neg_apply, neg_neg]

theorem smooth_skewPotential (hs : ∀ i j, SmoothSlice (T (skewEntry M i j))) :
    SmoothTensor3 (skewPotential T M) := fun i j k => hs i j k

theorem skewPotential_div (hd : ∀ i j, divergenceX (T (skewEntry M i j)) = skewEntry M i j)
    (i j : Axis) : thirdDiv (skewPotential T M) i j = skewEntry M i j := hd i j

theorem skewEntry_outside (hM : ∀ x, b < flatDist x 0 → ∀ i j, M i j x = 0)
    (i j : Axis) (x : Torus) (hx : b < flatDist x 0) : skewEntry M i j x = 0 := by
  rw [skewEntry, Pi.sub_apply, hM x hx, hM x hx, sub_zero]

theorem skewPotential_outside
    (ht : ∀ i j x, b < flatDist x 0 → T (skewEntry M i j) x = 0)
    (x : Torus) (hx : b < flatDist x 0) (i j k : Axis) : skewPotential T M i j k x = 0 := by
  rw [skewPotential, ht i j x hx, PiLp.zero_apply]

end CriticalNS.Fourier
