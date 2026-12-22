module

public import CriticalNS.Vortex.CompactBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
平均一阶势时，有序偏导按排列重排，每一项的 L¹ 范数不变。
从而逐项的共同估计可原样传递到平均后，再传递给第二次散度逆。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Rotations
open scoped Real

variable {f : Torus → ℝ} {u : Slice} {M : TensorField} {A B D b r : ℝ}

theorem partialMass_append_singleton (f : Torus → ℝ) (js : List Axis) (i : Axis) :
    partialMass (js ++ [i]) f = partialMass js (partialX i f) := by
  simp only [partialMass, partials_append, partials_cons, partials_nil]

theorem partialMass_sign (hf : SmoothScalar f) (ε : ℤˣ) (js : List Axis) :
    partialMass js (fun x => ((ε : ℤ) : ℝ) * f x) = partialMass js f := by
  rw [partialMass_const_mul hf]
  rcases Int.units_eq_one_or ε with h | h <;> simp [h]

theorem partialMass_act_inv (hf : SmoothScalar f) (g : Gamma) (js : List Axis) :
    partialMass js (fun x => f (act g⁻¹ x)) = partialMass (js.map g.perm) f := by
  induction js using List.reverseRecOn generalizing f with
  | nil =>
    exact integral_act g⁻¹ (fun x => ‖f x‖)
  | append_singleton js i ih =>
    rw [partialMass_append_singleton, partialX_act_inv hf g,
      partialMass_sign (smooth_act (hf.partialX _) g⁻¹), ih (hf.partialX _)]
    simp only [List.map_append, List.map_cons, List.map_nil, partialMass_append_singleton]

theorem partialMass_pushTensor (hM : SmoothTensor M) (g : Gamma) (js : List Axis) (i j : Axis) :
    partialMass js (pushTensor g M i j) =
      partialMass (js.map g.perm) (M (g.perm i) (g.perm j)) := by
  have hs := smooth_act (hM (g.perm i) (g.perm j)) g⁻¹
  have ht : SmoothScalar (fun y => ((g.ε j : ℤ) : ℝ) * M (g.perm i) (g.perm j) (act g⁻¹ y)) :=
    ContDiff.mul contDiff_const hs
  rw [funext (pushTensor_apply g M i j), partialMass_sign ht, partialMass_sign hs,
    partialMass_act_inv (hM _ _)]

theorem partialMass_tensorAverage (hM : SmoothTensor M) (js : List Axis) (i j : Axis) :
    partialMass js (tensorAverage M i j) ≤ (24:ℝ)⁻¹ *
      ∑ g : Gamma, partialMass (js.map g.perm) (M (g.perm i) (g.perm j)) := by
  have ht (g : Gamma) := smooth_pushTensor hM g i j
  have hs : SmoothScalar (fun x => ∑ g, pushTensor g M i j x) :=
    ContDiff.sum (fun g _ => ht g)
  rw [tensorAverage_apply, Pi.smul_apply, Pi.smul_apply, tensorSum_entry]
  change partialMass js (fun x => (24:ℝ)⁻¹ * ∑ g, pushTensor g M i j x) ≤ _
  rw [partialMass_const_mul hs, abs_of_pos (by positivity : (0:ℝ) < 24⁻¹)]
  refine mul_le_mul_of_nonneg_left ((partialMass_sum_le _ (V := fun g => pushTensor g M i j)
    (fun g _ => ht g) js).trans_eq ?_) (by positivity)
  exact Finset.sum_congr rfl fun g _ => partialMass_pushTensor hM g js i j

theorem partialMass_tensorAverage_le (hM : SmoothTensor M) (js : List Axis)
    (h : ∀ ks : List Axis, ks.length = js.length → ∀ i j, partialMass ks (M i j) ≤ A) (i j : Axis) :
    partialMass js (tensorAverage M i j) ≤ A := by
  refine (partialMass_tensorAverage hM js i j).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun (g : Gamma) _ => h (js.map g.perm) (List.length_map _) (g.perm i) (g.perm j)))
    (by norm_num : 0 ≤ (24:ℝ)⁻¹)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, card_gamma, nsmul_eq_mul, Nat.cast_ofNat,
    inv_mul_cancel_left₀ (by norm_num : (24:ℝ) ≠ 0)]

theorem partialMass_component (hu : SmoothSlice u) (js : List Axis) (i : Axis) :
    partialMass js (fun x => u x i) ≤ ∫ x, ‖partialsSlice js u x‖ ∂dx := by
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (smooth_partialsSlice hu js).integrable.norm (ae_of_all _ fun x => ?_)
  exact (congrArg norm (partialsSlice_apply js u x i).symm).le.trans (PiLp.norm_apply_le _ _)

theorem partialMass_compactRows (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (js : List Axis)
    (ha : ∀ ks : List Axis, ks.length = js.length → ∀ i,
      (∫ x, ‖partialsSlice ks (segmentInverse hr (fun y => u y i)) x‖ ∂dx) ≤ A)
    (i j : Axis) : partialMass js (compactRows D hr u i j) ≤ D * A := by
  have hv := rowInverse_smooth hr h₀ hb hu hs
  refine partialMass_tensorAverage_le (smooth_rowPotential D hv) js ?_ i j
  intro ks hk a c
  change partialMass ks (fun x => D * segmentInverse hr (fun y => u y a) x c) ≤ _
  rw [partialMass_const_mul (hv a c), abs_of_pos hD]
  exact mul_le_mul_of_nonneg_left ((partialMass_component (hv a) ks c).trans (ha ks hk a)) hD.le

theorem partialMass_compactSkew (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (i j k : Axis) (js : List Axis) :
    partialMass js (compactSkew D hr u i j k) ≤
      ∫ x, ‖partialsSlice js (segmentInverse hr (skewEntry (compactRows D hr u) i j)) x‖ ∂dx :=
  partialMass_component (segmentInverse_smooth hr h₀ hb
    (smooth_skewEntry (compactRows_smooth D hr h₀ hb hu hs) i j)
    (skewEntry_outside (compactRows_outside D hr h₀ hb hs) i j)) js k

theorem partialMass_compactCorrection (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0) (js : List Axis)
    (ha : ∀ i j, partialMass js (compactRows D hr u i j) ≤ A)
    (hc : ∀ i j l, (∫ x, ‖partialsSlice (js ++ [l])
      (segmentInverse hr (skewEntry (compactRows D hr u) i j)) x‖ ∂dx) ≤ B)
    (i j : Axis) : partialMass js (compactCorrection D hr u i j) ≤ A + (5/2) * B :=
  partialMass_correctedStress_le (compactRows_smooth D hr h₀ hb hu hs)
    (compactSkew_smooth D hr h₀ hb hu hs) (compactSkew_antisymmetric D hr u) i j js (ha i j)
    (fun i j k l => (partialMass_compactSkew D hr h₀ hb hu hs i j k _).trans (hc i j l))

theorem norm_three_le_sum {E : Type*} [NormedAddCommGroup E]
    (v : PiLp 2 (fun _ : Axis => E)) : ‖v‖ ≤ ∑ j, ‖v j‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg (v j))

theorem norm_tensorValue_entries (M : TensorField) (x : Torus) :
    ‖tensorValue M x‖ ≤ ∑ j, ∑ i, ‖M i j x‖ :=
  (norm_three_le_sum (tensorValue M x)).trans (Finset.sum_le_sum fun j _ =>
    norm_three_le_sum (column M j x))

theorem tensorMass_entries (hM : SmoothTensor M) (js : List Axis) :
    tensorMass dx (partialsTensor js M) ≤ ∑ j, ∑ i, partialMass js (M i j) := by
  have hi (j i : Axis) := integrable_partialMass (hM i j) js
  have hj (j : Axis) := integrable_finsetSum Finset.univ (fun i _ => hi j i)
  simp only [partialMass, ← integral_finsetSum _ (fun i _ => hi _ i), ← integral_finsetSum _ (fun j _ => hj j)]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ (fun j _ => hj j)) (ae_of_all _ (norm_tensorValue_entries _))

theorem physicalTensorMass_entries (hD : 0 < D) (hM : SmoothTensor M) (js : List Axis)
    (h : ∀ i j, partialMass js (M i j) ≤ A) :
    tensorMass (boxVolume D⁻¹) (physicalTensorPartial D js M) ≤ 9 * D^3 / D^js.length * A := by
  rw [physicalTensorPartial, tensorMass_smul, tensorMass_box hD,
    abs_of_pos (inv_pos.mpr (pow_pos hD _))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((tensorMass_entries hM js).trans (Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun i _ => h i j)) (by positivity : 0 ≤ D^3))
    (by positivity : 0 ≤ (D^js.length)⁻¹)).trans_eq ?_
  simp [Axis]
  ring

theorem tensorMass_of_entries (hD : 0 < D) (hM : SmoothTensor M)
    (h : ∀ i j, partialMass [] (M i j) ≤ A) :
    tensorMass (boxVolume D⁻¹) M ≤ 9 * D^3 * A := by
  simpa only [physicalTensorPartial_nil, List.length_nil, pow_zero, div_one] using
    physicalTensorMass_entries hD hM [] h

theorem tensorGradientMass_of_entries (hD : 0 < D) (hM : SmoothTensor M)
    (h : ∀ l i j, partialMass [l] (M i j) ≤ A) :
    tensorGradientMass D M ≤ 27 * D^2 * A := by
  refine (tensorGradientMass_le_sum hM D).trans ?_
  have hb (l : Axis) : tensorMass (boxVolume D⁻¹) (physicalTensorPartial D [l] M) ≤
      9 * D^2 * A := by
    refine (physicalTensorMass_entries hD hM [l] (h l)).trans_eq ?_
    rw [List.length_singleton, pow_one]
    field_simp
  refine (Finset.sum_le_sum (fun l _ => hb l)).trans_eq ?_
  simp [Axis]
  ring

end CriticalNS.Fourier
