module

public import CriticalNS.Correction.DampedAxis
public import CriticalNS.Correction.DampedColumn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 四轴角点行与列质量

空间按第 3、第 2、第 1 轴依次取带坐标的二进差分。
热龄直接取两端点之差。每一行是有限线性组合，不需交换期望与积分。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open CriticalNS.Fourier CriticalNS.DyadicIntervals Set MeasureTheory

variable {n m : ℕ} {f : Torus → ℝ} {A B C D r : ℝ} {F : ℝ → Torus → ℝ}

def spatialDiff (n : ℕ) (z y x : Index) (f : Torus → ℝ) :=
  axisDiff 0 n x (axisDiff 1 n y (axisDiff 2 n z f))

theorem axisSet_three (x : Torus) (u v w : ℝ) :
    axisSet 2 (axisSet 1 (axisSet 0 x u) v) w = project ![u,v,w] := by
  funext i; fin_cases i <;> simp [axisSet, project]

theorem spatialDiff_const (n : ℕ) (z y x : Index) (f : Torus → ℝ) (a : Torus) :
    spatialDiff n z y x f a = spatialDiff n z y x f 0 := by
  simp only [spatialDiff, axisDiff, rampDiff, difference, axisSet_three]

theorem spatialDiff_mass (n : ℕ) (z y x : Index) (f : Torus → ℝ) :
    |spatialDiff n z y x f 0| = mass (spatialDiff n z y x f) := by
  have he : spatialDiff n z y x f = fun _ => spatialDiff n z y x f 0 :=
    funext (spatialDiff_const n z y x f)
  rw [mass, he]
  simp

private theorem mass_two (hf : SmoothScalar f) (n : ℕ) (ha : mass f ≤ A)
    (hb : ∀ i, mass (partialX i f) ≤ B) (hc : ∀ i j, mass (partialX j (partialX i f)) ≤ C) :
    (∑ z ∈ indices n, ∑ y ∈ indices n,
      mass (axisDiff 1 n y (axisDiff 2 n z f))) ≤
      ((n+1 : ℝ)*2)^2 * (A + 4*B + 4*C) := by
  let M := ((n+1 : ℝ)*2)
  have hm : 0 ≤ M := by unfold M; positivity
  refine (Finset.sum_le_sum fun z _ => sum_axisDiff_mass (smooth_axisDiff hf 2 n z) 1 n).trans ?_
  simp_rw [partialX_axisDiff hf (by decide : (1 : Axis) ≠ 2)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h₁ := (sum_axisDiff_mass hf 2 n).trans <|
    mul_le_mul_of_nonneg_left (add_le_add ha (mul_le_mul_of_nonneg_left (hb 2) zero_le_two)) hm
  have h₂ := (sum_axisDiff_mass (hf.partialX 1) 2 n).trans <|
    mul_le_mul_of_nonneg_left (add_le_add (hb 1) (mul_le_mul_of_nonneg_left (hc 1 2) zero_le_two)) hm
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁
    (mul_le_mul_of_nonneg_left h₂ zero_le_two)) hm).trans_eq ?_
  unfold M; ring

theorem mass_three (hf : SmoothScalar f) (n : ℕ) (ha : mass f ≤ A)
    (hb : ∀ i, mass (partialX i f) ≤ B) (hc : ∀ i j, mass (partialX j (partialX i f)) ≤ C)
    (hd : ∀ i j k, mass (partialX k (partialX j (partialX i f))) ≤ D) :
    (∑ z ∈ indices n, ∑ y ∈ indices n, ∑ x ∈ indices n, |spatialDiff n z y x f 0|) ≤
      ((n+1 : ℝ)*2)^3 * (A + 6*B + 12*C + 8*D) := by
  let M := ((n+1 : ℝ)*2)
  have hm : 0 ≤ M := by unfold M; positivity
  simp_rw [spatialDiff_mass, spatialDiff]
  refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun y _ =>
    sum_axisDiff_mass (smooth_axisDiff (smooth_axisDiff hf 2 n z) 1 n y) 0 n).trans ?_
  simp_rw [partialX_axisDiff (smooth_axisDiff hf 2 n _) (by decide : (0 : Axis) ≠ 1),
    partialX_axisDiff hf (by decide : (0 : Axis) ≠ 2), ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mass_two hf n ha hb hc)
    (mul_le_mul_of_nonneg_left (mass_two (hf.partialX 0) n (hb 0) (hc 0) (hd 0))
      zero_le_two)) hm).trans_eq ?_
  unfold M; ring

abbrev BoxIndex := Index × Index × Index × Index

def boxIndices (n m : ℕ) : Finset BoxIndex :=
  indices m ×ˢ indices n ×ˢ indices n ×ˢ indices n

def spatialRow (n : ℕ) (z y x : Index) : (Torus → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (0 : Torus)) ∘ₗ axisDiffLinear 0 n x ∘ₗ
    axisDiffLinear 1 n y ∘ₗ axisDiffLinear 2 n z

def boxRow (n m : ℕ) (b : BoxIndex) : (ℝ → Torus → ℝ) →ₗ[ℝ] ℝ :=
  spatialRow n b.2.1 b.2.2.1 b.2.2.2 ∘ₗ
    (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => Torus → ℝ) (hi 1 m b.1) - LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => Torus → ℝ) (lo 1 m b.1))

theorem boxRow_apply (n m : ℕ) (w z y x : Index) (F : ℝ → Torus → ℝ) :
    boxRow n m (w,z,y,x) F = spatialDiff n z y x (F (hi 1 m w) - F (lo 1 m w)) 0 := rfl

theorem ColumnControl.space_mass (h : ColumnControl r C F) (hr : 0 < r)
    (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (∑ z ∈ indices n, ∑ y ∈ indices n, ∑ x ∈ indices n,
      |spatialDiff n z y x (F v - F u) 0|) ≤
      ((n+1 : ℝ)*2)^3 * ((v-u) * C * (r+2)^3) := by
  have hsm : SmoothScalar (F v - F u) :=
    ContDiff.sub (h.smooth v ⟨hu.trans huv,hv⟩) (h.smooth u ⟨hu,huv.trans hv⟩)
  let X (i : ℕ) := (v-u) * C * r^3 / r^i
  refine (mass_three (A := X 0) (B := X 1) (C := X 2) (D := X 3) hsm n
    (h.mixed u v hu huv hv [] (by simp))
    (fun i => h.mixed u v hu huv hv [i] (by simp))
    (fun i j => h.mixed u v hu huv hv [j,i] (by simp))
    (fun i j k => h.mixed u v hu huv hv [k,j,i] (by simp))).trans_eq ?_
  unfold X
  field_simp
  ring

/-- 三个空间层数和一个热龄层数。因子 8 来自每个方向覆盖两周期，
(r+2)^3 展开后保留全部低阶物理积分。 -/
def boxCost (n m : ℕ) (r : ℝ) : ℝ :=
  ((n+1 : ℝ)*2)^3 * (r+2)^3 * (m+1 : ℝ)

theorem boxCost_nonneg (n m : ℕ) (hr : 0 ≤ r) : 0 ≤ boxCost n m r := by
  unfold boxCost; positivity

theorem ColumnControl.box_mass (h : ColumnControl r C F) (hr : 0 < r) (hC : 0 ≤ C)
    (n m : ℕ) :
    (∑ b ∈ boxIndices n m, |boxRow n m b F|) ≤ boxCost n m r * C := by
  simp only [boxIndices, Finset.sum_product, boxRow_apply]
  refine (Finset.sum_le_sum (fun w hw => h.space_mass hr n
    (lo_nonneg zero_le_one m w) (lo_le_hi zero_le_one m w) (hi_le zero_le_one hw))).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sum_length_le zero_le_one m) hC)
      (by positivity)) (by positivity)).trans_eq ?_
  unfold boxCost; ring

end CriticalNS.Damped
