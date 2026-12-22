module

public import CriticalNS.Vortex.CompactCorrection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
任意阶有序偏导的逐项质量。三阶张量的最后两个指标反对称，
故每个散度分量只有两项。积分常数和坐标求和产生的因子分开保留。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart
open scoped Real

variable {f g : Torus → ℝ} {M : TensorField} {C : Tensor3} {A B D : ℝ}

def partialMass (js : List Axis) (f : Torus → ℝ) : ℝ := ∫ x, ‖partials js f x‖ ∂dx

theorem partialMass_nonneg (js : List Axis) (f : Torus → ℝ) : 0 ≤ partialMass js f :=
  integral_nonneg fun _ => norm_nonneg _

theorem partials_append (js ks : List Axis) (f : Torus → ℝ) :
    partials (js ++ ks) f = partials js (partials ks f) := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [List.cons_append, partials_cons, ih, partials_cons]

theorem partials_const_mul (hf : SmoothScalar f) (a : ℝ) (js : List Axis) :
    partials js (fun x => a * f x) = fun x => a * partials js f x := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [partials_cons, ih, partialX_const_mul (hf.partials js), partials_cons]

theorem partials_add (hf : SmoothScalar f) (hg : SmoothScalar g) (js : List Axis) :
    partials js (f+g) = partials js f + partials js g := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [partials_cons, ih, partialX_add (hf.partials js) (hg.partials js)]; rfl

theorem partials_sub (hf : SmoothScalar f) (hg : SmoothScalar g) (js : List Axis) :
    partials js (f-g) = partials js f - partials js g := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [partials_cons, ih]
    exact partialX_sub (hf.partials js) (hg.partials js) j

theorem partials_sum {ι : Type*} (s : Finset ι) {V : ι → Torus → ℝ}
    (hV : ∀ a ∈ s, SmoothScalar (V a)) (js : List Axis) :
    partials js (fun x => ∑ a ∈ s, V a x) = fun x => ∑ a ∈ s, partials js (V a) x := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [partials_cons, ih, partialX_sum _ (g := fun a => partials js (V a))
      (fun a ha => (hV a ha).partials js)]
    rfl

theorem integrable_partialMass (hf : SmoothScalar f) (js : List Axis) :
    Integrable (fun x => ‖partials js f x‖) dx :=
  (hf.partials js).continuous.norm.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem partialMass_const_mul (hf : SmoothScalar f) (a : ℝ) (js : List Axis) :
    partialMass js (fun x => a * f x) = |a| * partialMass js f := by
  simp only [partialMass, partials_const_mul hf, norm_mul, Real.norm_eq_abs, integral_const_mul]

theorem partialMass_add_le (hf : SmoothScalar f) (hg : SmoothScalar g) (js : List Axis) :
    partialMass js (f + g) ≤ partialMass js f + partialMass js g := by
  have hi := integrable_partialMass hf js
  have hj := integrable_partialMass hg js
  simp only [partialMass, partials_add hf hg, Pi.add_apply]
  rw [← integral_add hi hj]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.add hj)
    (ae_of_all _ fun _ => norm_add_le _ _)

theorem partialMass_sub_le (hf : SmoothScalar f) (hg : SmoothScalar g) (js : List Axis) :
    partialMass js (f - g) ≤ partialMass js f + partialMass js g := by
  have hi := integrable_partialMass hf js
  have hj := integrable_partialMass hg js
  simp only [partialMass, partials_sub hf hg, Pi.sub_apply]
  rw [← integral_add hi hj]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi.add hj)
    (ae_of_all _ fun _ => norm_sub_le _ _)

theorem partialMass_sum_le {ι : Type*} (s : Finset ι) {V : ι → Torus → ℝ}
    (hV : ∀ a ∈ s, SmoothScalar (V a)) (js : List Axis) :
    partialMass js (fun x => ∑ a ∈ s, V a x) ≤ ∑ a ∈ s, partialMass js (V a) := by
  have hi (a : ι) (ha : a ∈ s) := integrable_partialMass (hV a ha) js
  simp only [partialMass, partials_sum s hV]
  rw [← integral_finsetSum _ hi]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_finsetSum _ hi)
    (ae_of_all _ fun _ => norm_sum_le _ _)

theorem partialMass_skewEntry (hM : SmoothTensor M) (i j : Axis) (js : List Axis) :
    partialMass js (skewEntry M i j) ≤ partialMass js (M i j) + partialMass js (M j i) :=
  partialMass_sub_le (hM i j) (hM j i) js

theorem partialMass_cyclicTensor (hC : SmoothTensor3 C) (i j k : Axis) (js : List Axis) :
    partialMass js (cyclicTensor C i j k) ≤
      (1/2) * (partialMass js (C i j k) + partialMass js (C j k i) + partialMass js (C k i j)) := by
  have hf : SmoothScalar (C i j k - C j k i) := (hC i j k).sub (hC j k i)
  have hg : SmoothScalar (C i j k - C j k i + C k i j) := ContDiff.add hf (hC k i j)
  change partialMass js (fun x => (1/2) * (C i j k - C j k i + C k i j) x) ≤ _
  rw [partialMass_const_mul hg, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact mul_le_mul_of_nonneg_left ((partialMass_add_le hf (hC k i j) js).trans
    (add_le_add_left (partialMass_sub_le (hC i j k) (hC j k i) js) _)) (by norm_num)

theorem partialMass_zero (js : List Axis) : partialMass js 0 = 0 := by
  have hz : partials js 0 = 0 := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      rw [partials_cons, ih]
      funext x
      simp [partialX]
  simp only [partialMass, hz, Pi.zero_apply, norm_zero, integral_zero]

theorem thirdDiv_erase (hs : ∀ i j k, C i j k = -C i k j) (i j : Axis) :
    thirdDiv C i j = fun x => ∑ k ∈ Finset.univ.erase j, partialX k (C i j k) x := by
  have hz : C i j j = 0 := by
    funext y
    have he := congrFun (hs i j j) y
    rw [Pi.neg_apply] at he
    rw [Pi.zero_apply]
    linarith
  funext x
  rw [thirdDiv, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hz]
  simp [partialX]

theorem partialMass_thirdDiv (hC : SmoothTensor3 C) (hs : ∀ i j k, C i j k = -C i k j)
    (i j : Axis) (js : List Axis) :
    partialMass js (thirdDiv C i j) ≤
      ∑ k ∈ Finset.univ.erase j, partialMass (js ++ [k]) (C i j k) := by
  rw [thirdDiv_erase hs]
  refine (partialMass_sum_le _ (V := fun k => partialX k (C i j k))
    (fun k _ => (hC i j k).partialX k) js).trans_eq ?_
  simp only [partialMass, partials_append, partials_cons, partials_nil]

theorem partialMass_correctedStress (hM : SmoothTensor M) (hC : SmoothTensor3 C)
    (hs : ∀ i j k, C i j k = -C j i k) (i j : Axis) (js : List Axis) :
    partialMass js (correctedStress M C i j) ≤ partialMass js (M i j) +
      ∑ k ∈ Finset.univ.erase j, partialMass (js ++ [k]) (cyclicTensor C i j k) := by
  have ht := smooth_cyclicTensor hC
  exact (partialMass_sub_le (hM i j) (smooth_thirdDiv ht i j) js).trans
    (add_le_add_right (partialMass_thirdDiv ht (cyclicTensor_skew hs) i j js) _)

theorem partialMass_cyclic_sum (hC : SmoothTensor3 C)
    (hs : ∀ i j k, C i j k = -C j i k) (i j : Axis) (js : List Axis)
    (hb : ∀ i j k l, partialMass (js ++ [l]) (C i j k) ≤ B) :
    (∑ k ∈ Finset.univ.erase j, partialMass (js ++ [k]) (cyclicTensor C i j k)) ≤
      (5/2) * B := by
  have hz (a k : Axis) : C a a k = 0 := by
    funext x
    have he := congrFun (hs a a k) x
    rw [Pi.neg_apply] at he
    rw [Pi.zero_apply]
    linarith
  have hB := (partialMass_nonneg _ _).trans (hb i j i i)
  let f (k : Axis) := partialMass (js ++ [k]) (cyclicTensor C i j k)
  have hf (k : Axis) : f k ≤ (3/2) * B := by
    refine (partialMass_cyclicTensor hC i j k _).trans ?_
    linarith [hb i j k k, hb j k i k, hb k i j k]
  have hcard : (Finset.univ.erase j).card = 2 := by simp [Axis]
  change (∑ k ∈ Finset.univ.erase j, f k) ≤ _
  by_cases hij : i = j
  · subst i
    have hg (k : Axis) : f k ≤ B := by
      refine (partialMass_cyclicTensor hC j j k _).trans ?_
      rw [hz, partialMass_zero]
      linarith [hb j k j k, hb k j j k]
    refine (Finset.sum_le_sum (fun k _ => hg k)).trans ?_
    rw [Finset.sum_const, hcard]
    norm_num
    linarith
  · have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
    have hg : f i ≤ B := by
      refine (partialMass_cyclicTensor hC i j i _).trans ?_
      rw [hz i j, partialMass_zero]
      linarith [hb i j i i, hb j i i i]
    rw [← Finset.add_sum_erase _ _ hi]
    refine (add_le_add hg (Finset.sum_le_sum fun k _ => hf k)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem hi, hcard]
    norm_num
    ring

theorem partialMass_correctedStress_le (hM : SmoothTensor M) (hC : SmoothTensor3 C)
    (hs : ∀ i j k, C i j k = -C j i k) (i j : Axis) (js : List Axis)
    (ha : partialMass js (M i j) ≤ A)
    (hb : ∀ i j k l, partialMass (js ++ [l]) (C i j k) ≤ B) :
    partialMass js (correctedStress M C i j) ≤ A + (5/2) * B :=
  (partialMass_correctedStress hM hC hs i j js).trans (add_le_add ha
    (partialMass_cyclic_sum hC hs i j js hb))

end CriticalNS.Fourier
