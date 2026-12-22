module

public import CriticalNS.Vortex.CompactDerivatives
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
紧支撑对称散度逆的尺度。r 和 s 是单位环面的两个半径。
对一阶势保留 b/r 与 s/r，不将 s/r 的小量预先替换成一。
统一常数的推论只损失一次 1 + log(r/s)。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii
open scoped Real

variable {u : Slice} {D b r s A B₀ B₁ B₂ : ℝ}

/-- Bₖ 为 M 的第 k 阶逐项质量乘上 sᵏ 后的系数，z = s/r，L = 1 + log(r/s)。 -/
def correctionCost (B₀ B₁ B₂ z L : ℝ) : ℝ :=
  9 * (B₀ + 5 * inverseCost * (L * B₀ + B₁)) +
  27 * (B₁ + 5 * inverseCost * (L * (B₁ + z * B₀) + (B₂ + z * B₁)))

theorem compactRows_scaled (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (hp : 0 < s)
    (hU : ∀ js : List Axis, js.length ≤ 2 → ∀ i,
      partialMass js (fun x => u x i) ≤ A / (D*r) / s^js.length) :
    (∀ i j, partialMass [] (compactRows D hr u i j) ≤ (r/16 + b) / r * A) ∧
    (∀ l i j, partialMass [l] (compactRows D hr u i j) ≤
      inverseCost * (1 + s/r) * A / s) ∧
    (∀ l m i j, partialMass [l,m] (compactRows D hr u i j) ≤
      inverseCost * (1 + s/r)^2 * A / s^2) := by
  have ha (i : Axis) : partialMass [] (fun x => u x i) ≤ A / (D*r) := by
    simpa only [List.length_nil, pow_zero, div_one] using hU [] (by simp) i
  have ha₁ (l i : Axis) : partialMass [l] (fun x => u x i) ≤ A / (D*r) / s := by
    simpa only [List.length_singleton, pow_one] using hU [l] (by simp) i
  have ha₂ (l m i : Axis) : partialMass [l,m] (fun x => u x i) ≤ A / (D*r) / s^2 :=
    hU [l,m] (by simp) i
  refine ⟨fun i j => (compactRows_zero hD hr h₀ hb hu hs ha i j).trans_eq ?_,
    fun l i j => (compactRows_first hD hr h₀ hb hbr hu hs ha ha₁ l i j).trans_eq ?_,
    fun l m i j => (compactRows_second hD hr h₀ hb hbr hu hs ha ha₁ ha₂ l m i j).trans_eq ?_⟩
  · field_simp
  · field_simp
  · field_simp
    ring

theorem compactCorrection_cost (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (hp : 0 < s) (hsr : s ≤ r)
    (ha : ∀ i j, partialMass [] (compactRows D hr u i j) ≤ B₀ * A)
    (ha₁ : ∀ l i j, partialMass [l] (compactRows D hr u i j) ≤ B₁ * A / s)
    (ha₂ : ∀ l m i j, partialMass [l,m] (compactRows D hr u i j) ≤ B₂ * A / s^2) :
    tensorMass (boxVolume D⁻¹) (compactCorrection D hr u) +
      (D*s) * tensorGradientMass D (compactCorrection D hr u) ≤
        correctionCost B₀ B₁ B₂ (s/r) (1 + Real.log (r/s)) * (D^3 * A) := by
  have hQ := compactCorrection_smooth D hr h₀ hb hu hs
  have hA := tensorMass_of_entries hD hQ
    (compactCorrection_zero D hr h₀ hb hbr hu hs hp hsr ha ha₁)
  have hB := tensorGradientMass_of_entries hD hQ
    (compactCorrection_first D hr h₀ hb hbr hu hs hp hsr ha ha₁ ha₂)
  refine (add_le_add hA (mul_le_mul_of_nonneg_left hB (mul_pos hD hp).le)).trans_eq ?_
  unfold correctionCost
  field_simp

theorem compactCorrection_scale (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (hp : 0 < s) (hsr : s ≤ r)
    (hU : ∀ js : List Axis, js.length ≤ 2 → ∀ i,
      partialMass js (fun x => u x i) ≤ A / (D*r) / s^js.length) :
    tensorMass (boxVolume D⁻¹) (compactCorrection D hr u) +
      (D*s) * tensorGradientMass D (compactCorrection D hr u) ≤
        correctionCost ((r/16 + b)/r) (inverseCost * (1 + s/r)) (inverseCost * (1 + s/r)^2)
          (s/r) (1 + Real.log (r/s)) * (D^3 * A) := by
  obtain ⟨ha, ha₁, ha₂⟩ := compactRows_scaled hD hr h₀ hb hbr hu hs hp hU
  exact compactCorrection_cost hD hr h₀ hb hbr hu hs hp hsr ha ha₁ ha₂

theorem correctionCost_log {z L : ℝ} (ha : 0 ≤ B₀) (hb : 0 ≤ B₁) (hc : 0 ≤ B₂)
    (hz : 0 ≤ z) (hl : 1 ≤ L) :
    correctionCost B₀ B₁ B₂ z L ≤ correctionCost B₀ B₁ B₂ z 1 * L := by
  have hi := inverseCost_pos
  have h : 0 ≤ 9 * (B₀ + 5 * inverseCost * B₁) +
      27 * (B₁ + 5 * inverseCost * (B₂ + z * B₁)) := by positivity
  unfold correctionCost
  linarith only [mul_nonneg h (sub_nonneg.mpr hl)]

def compactConstant : ℝ :=
  correctionCost (17/16) (inverseCost * 2) (inverseCost * 2^2) 1 1

theorem compactConstant_pos : 0 < compactConstant := by
  have hi := inverseCost_pos
  unfold compactConstant correctionCost
  positivity

theorem correctionCost_uniform (hr : 0 < r) (h₀ : r/16 ≤ b) (hbr : b ≤ r)
    (hp : 0 < s) (hsr : s ≤ r) :
    correctionCost ((r/16 + b)/r) (inverseCost * (1 + s/r)) (inverseCost * (1 + s/r)^2)
      (s/r) (1 + Real.log (r/s)) ≤ compactConstant * (1 + Real.log (r/s)) := by
  have hi := inverseCost_pos
  have hpos : 0 ≤ b := by linarith
  have ha : (r/16 + b)/r ≤ 17/16 := (div_le_iff₀ hr).mpr (by linarith)
  have ht : s/r ≤ 1 := (div_le_one hr).mpr hsr
  have hz : 1 + s/r ≤ 2 := by linarith
  have hl := Real.log_nonneg ((one_le_div hp).mpr hsr)
  refine (correctionCost_log (by positivity) (by positivity) (by positivity)
    (by positivity) (by linarith)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold compactConstant correctionCost
  gcongr

variable {R S : ℝ}

theorem unit_mass_of_physical (hD : 0 < D) (hR : 0 < R) (hS : 0 < S) (hu : SmoothSlice u)
    (js : List Axis) (h : physicalL1 D (Damped.physicalPartial D js u) ≤ A / R / S^js.length)
    (i : Axis) :
    partialMass js (fun x => u x i) ≤ A / D^3 / (D * (R/D)) / (S/D)^js.length := by
  rw [Damped.physicalPartial, physicalL1_smul,
    abs_of_pos (inv_pos.mpr (pow_pos hD _))] at h
  refine (partialMass_component hu js i).trans
    (((le_div_iff₀' (by positivity : 0 < D^3 * (D^js.length)⁻¹)).mpr h).trans_eq ?_)
  rw [div_pow _ _ js.length]
  field_simp

theorem compactCorrection_physical (hD : 0 < D) (hR : 0 < R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ R/D)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (hS : 0 < S) (hsr : S ≤ R) (hA : 0 ≤ A)
    (hU : ∀ js : List Axis, js.length ≤ 2 →
      physicalL1 D (Damped.physicalPartial D js u) ≤ A / R / S^js.length) :
    tensorMass (boxVolume D⁻¹) (compactCorrection D (div_pos hR hD) u) +
      S * tensorGradientMass D (compactCorrection D (div_pos hR hD) u) ≤
        compactConstant * (1 + Real.log (R/S)) * A := by
  have hr := div_pos hR hD
  have hp := div_pos hS hD
  have ht := div_le_div_of_nonneg_right hsr hD.le
  have h := compactCorrection_scale hD hr h₀ hb hbr hu hs hp ht
    (fun js hj => unit_mass_of_physical hD hR hS hu js (hU js hj))
  rw [mul_div_cancel₀ S hD.ne', mul_div_cancel₀ A (pow_ne_zero _ hD.ne')] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    ((correctionCost_uniform hr h₀ hbr hp ht).trans_eq (by rw [div_div_div_cancel_right₀ hD.ne'])) hA)

/-- 在每带 A = ρ min(d,1) 时，一次性比较两项系数，可省去分别估计产生的因子二。 -/
theorem compactCorrection_band {d ρ : ℝ} (hD : 0 < D) (hR : 1 ≤ R)
    (h₀ : R/D/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ R/D)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (hd : 0 < d) (hρ : 0 ≤ ρ)
    (hU : ∀ js : List Axis, js.length ≤ 2 →
      physicalL1 D (Damped.physicalPartial D js u) ≤ ρ * min d 1 / R / (min d R)^js.length) :
    tensorMass (boxVolume D⁻¹) (compactCorrection D (div_pos (zero_lt_one.trans_le hR) hD) u) +
      tensorGradientMass D (compactCorrection D (div_pos (zero_lt_one.trans_le hR) hD) u) ≤
        compactConstant * (1 + Real.log (R / min d R)) * ρ := by
  have hr := zero_lt_one.trans_le hR
  have h := compactCorrection_physical hD hr h₀ hb hbr hu hs (lt_min hd hr)
    (min_le_right d R) (mul_nonneg hρ (lt_min hd zero_lt_one).le) hU
  apply le_of_mul_le_mul_left _ (lt_min hd zero_lt_one)
  rw [mul_add]
  exact (add_le_add (mul_le_of_le_one_left (tensorMass_nonneg _ _) (min_le_right d 1))
    (mul_le_mul_of_nonneg_right (min_le_min le_rfl hR) (tensorGradientMass_nonneg _ _))).trans
      (h.trans_eq (by ring))

end CriticalNS.Fourier
