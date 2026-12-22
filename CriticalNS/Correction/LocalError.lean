module

public import CriticalNS.Correction.CutoffEntries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
局域应力误差的任意阶质量估计。对带散度的乘积先作分部积分，
只在保留给输入的一个偏导上消耗对数。若直接估计输入散度会损失 r/s。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Bogovskii
open scoped Real

variable {χ f g : Torus → ℝ} {F : TensorField} {r s b t D : ℝ} {K B : ℕ → ℝ}

def divProductCost (z L : ℝ) (K B : ℕ → ℝ) (n : ℕ) : ℝ :=
  logSegmentCost z L (cutoffCost z K B 1) n + rawSegmentCost z (cutoffCost z K B 2) n

def localErrorCost (z L : ℝ) (K B : ℕ → ℝ) (n : ℕ) : ℝ :=
  18 * divProductCost z L K B n + 9 * cutoffCost z K B 1 n

theorem sliceMass_segment_sub_le (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hf : SmoothScalar f) (hg : SmoothScalar g)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (ht : ∀ x, b < flatDist x 0 → g x = 0)
    (js : List Axis) :
    sliceMass js (localSegment hr id (f-g)) ≤
      sliceMass js (localSegment hr id f) + sliceMass js (localSegment hr id g) := by
  rw [localSegment_sub hr h₀ hb contDiff_id hf hg hs ht]
  exact sliceMass_sub_le (localSegment_smooth hr h₀ hb contDiff_id hf hs)
    (localSegment_smooth hr h₀ hb contDiff_id hg ht) js

theorem sliceMass_segment_sum_le (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    {V : Axis → Torus → ℝ} (hV : ∀ j, SmoothScalar (V j))
    (hs : ∀ j, ∀ x, b < flatDist x 0 → V j x = 0) (js : List Axis) {A : ℝ}
    (hA : ∀ j, sliceMass js (localSegment hr id (V j)) ≤ A) :
    sliceMass js (localSegment hr id (fun x => ∑ j, V j x)) ≤ 3 * A := by
  rw [localSegment_sum hr h₀ hb contDiff_id Finset.univ (V := V)
    (fun j _ => hV j) (fun j _ => hs j)]
  exact (sliceMass_sum_le (fun j => localSegment_smooth hr h₀ hb contDiff_id (hV j) (hs j)) js).trans
    (sum_axes_le hA)

theorem divProduct_bound (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hp : 0 < s) (hsr : s ≤ r)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hF : SmoothTensor F) (i k : Axis) (js : List Axis)
    (hK : CutoffPartials r K (js.length+2) χ) (hB : TensorPartials s t B (js.length+1) F) :
    sliceMass js (localSegment hr id (divProduct χ F i k)) ≤
      3 * (divProductCost (s/r) (Real.log (r/s)) K B js.length * (t / r / s^js.length)) := by
  let U (j : Axis) := partialX j (cutPiece χ F i j [k])
  let V (j : Axis) := cutPiece χ F i j [j,k]
  have hu (j) : SmoothScalar (U j) := (cutPiece_smooth hχ hF i j [k]).partialX j
  have hv (j) : SmoothScalar (V j) := cutPiece_smooth hχ hF i j [j,k]
  have hsu (j : Axis) (x : Torus) (hx : b < flatDist x 0) : U j x = 0 :=
    partialX_outside (cutPiece_outside hc F i j [k]) hx j
  have hsv (j : Axis) : ∀ x, b < flatDist x 0 → V j x = 0 := cutPiece_outside hc F i j [j,k]
  rw [divProduct_eq hχ hF]
  refine sliceMass_segment_sum_le hr h₀ hb (V := fun j => U j - V j)
    (fun j => ContDiff.sub (hu j) (hv j))
    (fun j x hx => by rw [Pi.sub_apply, hsu j x hx, hsv j x hx, sub_zero]) js ?_
  intro j
  rw [divProductCost, add_mul]
  refine (sliceMass_segment_sub_le hr h₀ hb (hu j) (hv j) (hsu j) (hsv j) js).trans
    (add_le_add ?_ ?_)
  · refine localSegment_id_input_scaled hr h₀ hb hbr (cutPiece_smooth hχ hF i j [k])
      (cutPiece_outside hc F i j [k]) hp hsr js j (cutoffCost (s/r) K B 1) (t/r) ?_
    intro ks hk
    simpa only [List.length_singleton, pow_one] using
      cutPiece_bound hr hp hχ hF i j [k] ks le_rfl hK hB
        (by rw [List.length_singleton]; omega) hk
  · have ht : t / r = r * (t / r^2) := by field_simp
    rw [ht]
    refine localSegment_id_scaled hr h₀ hb hbr (hv j) (hsv j) hp js
      (cutoffCost (s/r) K B 2) (t/r^2) ?_
    intro ks hk
    exact cutPiece_bound hr hp hχ hF i j [j,k] ks (by simp) hK hB
      (by simp; omega) (by omega)

theorem sliceMass_unitCurlAdj_div_le (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hp : 0 < s) (hsr : s ≤ r)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hF : SmoothTensor F) (js : List Axis)
    (hK : CutoffPartials r K (js.length+2) χ) (hB : TensorPartials s t B (js.length+1) F) :
    sliceMass js (unitCurlAdj hr (cutoffCross χ (tensorDiv F))) ≤
      18 * divProductCost (s/r) (Real.log (r/s)) K B js.length * (t / r / s^js.length) := by
  let T := divProductCost (s/r) (Real.log (r/s)) K B js.length * (t / r / s^js.length)
  have he (j : Axis) : (fun x => cutoffCross χ (tensorDiv F) x j) =
      divProduct χ F (j+1) (j+2) - divProduct χ F (j+2) (j+1) :=
    funext fun x => cutoffCross_apply χ (tensorDiv F) x j
  have h (j : Axis) : sliceMass js (localSegment hr id
      (fun x => cutoffCross χ (tensorDiv F) x j)) ≤ 3*T + 3*T := by
    rw [he]
    refine (sliceMass_segment_sub_le hr h₀ hb (divProduct_smooth hχ hF _ _)
      (divProduct_smooth hχ hF _ _) (divProduct_outside hc F _ _)
      (divProduct_outside hc F _ _) js).trans ?_
    exact add_le_add (divProduct_bound hr h₀ hb hbr hp hsr hχ hc hF _ _ js hK hB)
      (divProduct_bound hr h₀ hb hbr hp hsr hχ hc hF _ _ js hK hB)
  refine ((sliceMass_unitCurlAdj hr h₀ hb (cutoffCross_smooth hχ hF.div)
    (cutoffCross_outside hc _) js).trans (sum_axes_le h)).trans_eq ?_
  unfold T
  ring

/-- 第 k 阶误差只用到截断的 1 至 k+2 阶和张量的 0 至 k+1 阶。 -/
theorem localError_bound (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hp : 0 < s) (hsr : s ≤ r)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hF : SmoothTensor F) (js : List Axis)
    (hK : CutoffPartials r K (js.length+2) χ) (hB : TensorPartials s t B (js.length+1) F) :
    sliceMass js (localError D hr χ F) ≤
      D⁻¹ * (localErrorCost (s/r) (Real.log (r/s)) K B js.length * (t / r / s^js.length)) := by
  have hu := unitCurlAdj_smooth hr h₀ hb (cutoffCross_smooth hχ hF.div) (cutoffCross_outside hc _)
  have hv := smooth_tensorApply hF (smooth_gradientX hχ)
  rw [localError, patchError, sliceMass_smul (hu.sub hv), abs_of_pos (inv_pos.mpr hD),
    localErrorCost, add_mul]
  exact mul_le_mul_of_nonneg_left ((sliceMass_sub_le hu hv js).trans (add_le_add
    (sliceMass_unitCurlAdj_div_le hr h₀ hb hbr hp hsr hχ hc hF js hK hB)
    (sliceMass_tensorApply_le hr hp hχ hF js hK hB (by omega) (by omega)))) (by positivity)

theorem partialMass_le_tensorMass (hF : SmoothTensor F) (js : List Axis) (i j : Axis) :
    partialMass js (F i j) ≤ tensorMass dx (partialsTensor js F) := by
  have hi := (continuous_tensorValue (smooth_partialsTensor hF js)).norm.integrable_of_hasCompactSupport
    (μ := dx) (.of_compactSpace _)
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi
    (ae_of_all _ fun x => ?_)
  exact (PiLp.norm_apply_le (column (partialsTensor js F) j x) i).trans
    (PiLp.norm_apply_le (tensorValue (partialsTensor js F) x) j)

theorem tensorPartials_of_physical {S : ℝ} {n : ℕ} (hD : 0 < D) (hS : 0 < S)
    (hF : SmoothTensor F)
    (hB : ∀ js : List Axis, js.length ≤ n →
      tensorMass (Chart.boxVolume D⁻¹) (physicalTensorPartial D js F) ≤
        B js.length * t / S^js.length) :
    TensorPartials (S/D) (t/D^3) B n F := by
  intro i j js hj
  refine (partialMass_le_tensorMass hF js i j).trans ?_
  have h := hB js hj
  rw [physicalTensorPartial, tensorMass_smul, tensorMass_box hD,
    abs_of_pos (inv_pos.mpr (pow_pos hD _)), inv_mul_le_iff₀ (pow_pos hD _),
    ← le_div_iff₀' (pow_pos hD 3)] at h
  exact h.trans_eq (by rw [div_pow]; field_simp)

theorem localError_physical {R S : ℝ} (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ R/D) (hS : 0 < S) (hsr : S ≤ R)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0) (hF : SmoothTensor F)
    (js : List Axis) (hK : CutoffPartials (R/D) K (js.length+2) χ)
    (hB : ∀ ks : List Axis, ks.length ≤ js.length+1 →
      tensorMass (Chart.boxVolume D⁻¹) (physicalTensorPartial D ks F) ≤
        B ks.length * t / S^ks.length) :
    physicalL1 D (Damped.physicalPartial D js (localError D (div_pos hR hD) χ F)) ≤
      localErrorCost (S/R) (Real.log (R/S)) K B js.length * t / R / S^js.length := by
  have h := localError_bound hD (div_pos hR hD) h₀ hb hbr (div_pos hS hD)
    (div_le_div_of_nonneg_right hsr hD.le) hχ hc hF js hK (tensorPartials_of_physical hD hS hF hB)
  rw [div_div_div_cancel_right₀ hD.ne', div_div_div_cancel_right₀ hD.ne'] at h
  rw [Damped.physicalPartial, physicalL1_smul, abs_of_pos (inv_pos.mpr (pow_pos hD _))]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ D^3 * (D^js.length)⁻¹)).trans_eq ?_
  rw [div_pow]
  field_simp

end CriticalNS.Fourier
