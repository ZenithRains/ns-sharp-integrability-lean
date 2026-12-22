module

public import CriticalNS.Correction.PeriodicPulse
public import CriticalNS.Correction.PriorInteraction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
实际脉冲的标量分量。到相互作用所需的分量界为止全程保留坐标误差，
无需先扩大到整个梯度的 Frobenius 范数。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale
open scoped Real

variable {a l r b d A H : ℝ} {K : Hill.Kernel} {ξ : Vec}

def entryValueCost := 6 * 3^3 + greenCost 0
def entryFirstCost := 22 * 3^4 + greenCost 1

theorem entryValueCost_pos : 0 < entryValueCost := by
  have h := greenCost_nonneg 0
  unfold entryValueCost
  positivity

theorem entryFirstCost_pos : 0 < entryFirstCost := by
  have h := greenCost_nonneg 1
  unfold entryFirstCost
  positivity

theorem component_tail (ha : 0 < a) (ha' : a ≤ 1/100) (hK : K.rOut ≤ 1)
    (hξ : ‖ξ‖ = 1) (i : Axis) (x : Torus) :
    |periodVelocity a K ξ x i| ≤ entryValueCost * Chart.tail a 3 (flatDist x 0) := by
  have h := (green_comparison ha ha' hK hξ).component_diff i x
  have hc : |central a K (component ξ i) x| ≤
      6 * (2+K.rOut)^3 * Chart.tail a 3 (flatDist x 0) := by
    rw [central, scaled, component_average, ← rep_norm]
    exact (coord_le _ _).trans (scaled_value_bound ha hξ K _)
  have hk := K.rOut_pos
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)).trans ?_
  rw [entryValueCost, add_mul, add_comm ((6:ℝ)*3^3 * _)]
  refine add_le_add (mul_le_mul_of_nonneg_left (cube_tail_floor ha (small_cube_scale ha') x 3)
    (greenCost_nonneg 0)) (hc.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 2+K.rOut ≤ 3) 3) (by norm_num))
    (tail_nonneg ha _ (flatDist_nonneg _ _))

theorem component_first_tail (ha : 0 < a) (ha' : a ≤ 1/100) (hK : K.rOut ≤ 1)
    (hξ : ‖ξ‖ = 1) (j i : Axis) (x : Torus) :
    |partialX j (fun y => periodVelocity a K ξ y i) x| ≤
      entryFirstCost * Chart.tail a 4 (flatDist x 0) := by
  have h := (green_comparison ha ha' hK hξ).first i j (rep_mem x)
  have hi := (component_continuous ξ i).locallyIntegrable (μ := volume)
  rw [wrap_rep, scaled_deriv ((average_smooth K hi).differentiable (by simp)),
    smul_eq_mul, average_weak_partial K hi (g := partialV ξ j i) (j := j)
      (fun _ => V_weak_partial hξ i j), Real.norm_eq_abs] at h
  have hc : |a⁻¹ * average K (partialV ξ j i) (a⁻¹ • rep x)| ≤
      22 * (2+K.rOut)^4 * Chart.tail a 4 (flatDist x 0) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr ha), ← Real.norm_eq_abs]
    have hb : ∀ y, ‖partialV ξ j i y‖ ≤ 22 / R y^4 := fun y => by
      rw [partialV, Real.norm_eq_abs]
      exact (coord_le _ _).trans (dV_decay hξ _ (axis_norm j))
    refine (mul_le_mul_of_nonneg_left (average_decay_one_add (by norm_num : (0:ℝ) ≤ 22)
      (partial_integrable hξ j i).locallyIntegrable hb K _) (inv_pos.mpr ha).le).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹), Chart.tail, rep_norm,
      show 1 + a⁻¹ * flatDist x 0 = (a+flatDist x 0)/a by field_simp]
    field_simp
  have hk := K.rOut_pos
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)).trans ?_
  rw [entryFirstCost, add_mul, add_comm ((22:ℝ)*3^4 * _)]
  refine add_le_add (mul_le_mul_of_nonneg_left (cube_tail_floor ha (small_cube_scale ha') x 4)
    (greenCost_nonneg 1)) (hc.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 2+K.rOut ≤ 3) 4) (by norm_num))
    (tail_nonneg ha _ (flatDist_nonneg _ _))

def entry (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (y : Torus) (A : ℝ) (i : Axis) (x : Torus) :=
  A * profile l r K ξ y x i

theorem smooth_entry (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (y : Torus) (A : ℝ) (i : Axis) :
    SmoothScalar (entry l r K ξ y A i) :=
  (smooth_profile hl hr hk ξ y).smul A i

theorem entry_tail (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) (i : Axis) (x : Torus) :
    |entry l r K ξ y A i x| ≤ |A| * (entryValueCost * r^3 / (r + flatDist x y/l)^3) := by
  rw [entry, abs_mul]
  refine mul_le_mul_of_nonneg_left ((component_tail (mul_pos hl hr) hr' hK hξ i
    (x-y)).trans_eq ?_) (abs_nonneg _)
  have he := tail_scale hl r (flatDist x y) 3
  rw [div_self (pow_pos hl _).ne', one_mul] at he
  rw [centered_dist, ← he, Chart.tail, ← mul_div_assoc]

theorem entry_first_tail (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) (j i : Axis) (x : Torus) :
    |spatialD l j (entry l r K ξ y A i) x| ≤
      |A| * (entryFirstCost * r^3 / (r + flatDist x y/l)^4) := by
  have ha := mul_pos hl hr
  have hs := smooth_profile hl hr (by nlinarith : l*r*K.rOut < 1/2) ξ y i
  have he : partialX j (fun z => profile l r K ξ y z i) x =
      partialX j (fun z => periodVelocity (l*r) K ξ z i) (x-y) :=
    congrArg (fun f : Slice => f x i) (partialSlice_center _ _ j)
  change |l * partialX j (fun t => A * profile l r K ξ y t i) x| ≤ _
  simp only [partialX_const_mul hs]
  rw [he, mul_left_comm, abs_mul, abs_mul, abs_of_pos hl]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (component_first_tail ha hr' hK hξ j i (x-y)) hl.le).trans_eq ?_) (abs_nonneg _)
  have hsc := tail_scale hl r (flatDist x y) 4
  rw [show l^4 / l^3 = l by field_simp] at hsc
  rw [centered_dist, mul_left_comm, ← hsc, Chart.tail, ← mul_div_assoc]

def entryMassCost := 4 * π * entryValueCost
def entrySlopeCost := 4 * π/3 * entryFirstCost
def farValueCost := 2^3 * entryValueCost
def farFirstCost := 2^4 * entryFirstCost

theorem entryMassCost_pos : 0 < entryMassCost :=
  mul_pos (by positivity) entryValueCost_pos

theorem entrySlopeCost_pos : 0 < entrySlopeCost :=
  mul_pos (by positivity) entryFirstCost_pos

theorem farValueCost_pos : 0 < farValueCost :=
  mul_pos (by positivity) entryValueCost_pos

theorem farFirstCost_pos : 0 < farFirstCost :=
  mul_pos (by positivity) entryFirstCost_pos

theorem entry_mass_exact (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) (i : Axis) :
    mass (boxVolume l) (entry l r K ξ y A i) ≤
      entryMassCost * (|A| * r^3) * profileLog (l*r) := by
  have ha := mul_pos hl hr
  have hs := smooth_entry hl hr (by nlinarith : l*r*K.rOut < 1/2) ξ y A i
  refine (scaled_mass hl hr (abs_nonneg A) entryValueCost_pos.le hs.continuous
    (entry_tail hl hr hr' hK hξ y A i)).trans_eq ?_
  unfold entryMassCost profileLog
  ring

theorem entry_derivative_mass_exact (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y : Torus) (A : ℝ) (j i : Axis) :
    mass (boxVolume l) (spatialD l j (entry l r K ξ y A i)) ≤
      entrySlopeCost * (|A| * r^2) * (1/(l*r+1))^3 := by
  have ha := mul_pos hl hr
  have hs := smooth_entry hl hr (by nlinarith : l*r*K.rOut < 1/2) ξ y A i
  refine (scaled_gradient hl hr (abs_nonneg A) entryFirstCost_pos.le
    (spatialD_continuous hs l j) (entry_first_tail hl hr hr' hK hξ y A j i)).trans_eq ?_
  unfold entrySlopeCost
  ring

theorem entry_mass {L : ℝ} (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hA : |A| * r^3 ≤ H)
    (hL : 0 ≤ L) (hlog : profileLog (l*r) ≤ L) (y : Torus) (i : Axis) :
    mass (boxVolume l) (entry l r K ξ y A i) ≤ entryMassCost * L * H := by
  have hc := entryMassCost_pos
  refine (entry_mass_exact hl hr hr' hK hξ y A i).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hlog hc.le) hA (by positivity) (by positivity)

theorem entry_derivative_mass (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hA : |A| * r^2 ≤ H) (y : Torus) (j i : Axis) :
    mass (boxVolume l) (spatialD l j (entry l r K ξ y A i)) ≤ entrySlopeCost * H := by
  have hc := entrySlopeCost_pos
  refine (entry_derivative_mass_exact hl hr hr' hK hξ y A j i).trans
    ((mul_le_of_le_one_right (by positivity) ?_).trans (mul_le_mul_of_nonneg_left hA hc.le))
  exact pow_le_one₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr
    (by linarith [mul_pos hl hr]))

theorem entry_far (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hd : 0 < d) (hA : |A| * r^3 ≤ H)
    (y : Torus) (i : Axis) :
    FarBound (entry l r K ξ y A i) y l d (farValueCost * H / d^3) :=
  farBound_of_decay hd hr (abs_nonneg _) entryValueCost_pos.le hA
    (entry_tail hl hr hr' hK hξ y A i)

theorem entry_far_derivative (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hd : 0 < d) (hA : |A| * r^3 ≤ H)
    (y : Torus) (j i : Axis) :
    FarBound (spatialD l j (entry l r K ξ y A i)) y l d (farFirstCost * H / d^4) :=
  farBound_of_decay hd hr (abs_nonneg _) entryFirstCost_pos.le hA
    (entry_first_tail hl hr hr' hK hξ y A j i)

/-- 同时调用相互作用所需的两项远场和两项质量。H₃、H₂ 可来自不同半径尺度。 -/
theorem entry_bounds {H₃ H₂ L : ℝ} (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (hd : 0 < d)
    (h₃ : |A| * r^3 ≤ H₃) (h₂ : |A| * r^2 ≤ H₂)
    (hL : 0 ≤ L) (hlog : profileLog (l*r) ≤ L) (y : Torus) (j i : Axis) :
    let f := entry l r K ξ y A i
    SmoothScalar f ∧
    FarBound f y l d (farValueCost * H₃ / d^3) ∧
    FarBound (spatialD l j f) y l d (farFirstCost * H₃ / d^4) ∧
    mass (boxVolume l) f ≤ entryMassCost * L * H₃ ∧
    mass (boxVolume l) (spatialD l j f) ≤ entrySlopeCost * H₂ := by
  have ha := mul_pos hl hr
  exact ⟨smooth_entry hl hr (by nlinarith) ξ y A i, entry_far hl hr hr' hK hξ hd h₃ y i,
    entry_far_derivative hl hr hr' hK hξ hd h₃ y j i,
    entry_mass hl hr hr' hK hξ h₃ hL hlog y i,
    entry_derivative_mass hl hr hr' hK hξ h₂ y j i⟩

end CriticalNS.Pulse
