module

public import CriticalNS.Correction.PeriodicLemma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
实际脉冲取单位环面上的中心 y 和物理半径 r，长度单位为 l。
在补偿窗口的核内直接保留 Green 余量小于 1/4 的条件。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse
open MeasureTheory Chart CriticalNS.Fourier Hill Scale Energy
open scoped Real

variable {l r b A C : ℝ} {K : Hill.Kernel} {ξ : Vec} {x y : Torus}

def profile (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (y x : Torus) : Vec :=
  periodVelocity (l*r) K ξ (x-y)

theorem smooth_profile (hl : 0 < l) (hr : 0 < r) (hk : l*r*K.rOut < 1/2)
    (ξ : Vec) (y : Torus) : SmoothSlice (profile l r K ξ y) := by
  intro i
  simpa only [profile, sub_eq_add_neg] using
    smooth_translate (smooth_periodVelocity (mul_pos hl hr) hk ξ i) (-y)

theorem centered_dist (x y : Torus) : flatDist (x-y) 0 = flatDist x y := by
  simpa only [sub_self] using flatDist_sub x y y

theorem profile_core (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1/4) (hξ : ‖ξ‖ = 1) (hfine : √3 * greenCost 0 * (l*r)^3 ≤ 1/4)
    (hx : flatDist x y ≤ l*r/4) : 3/2 ≤ ‖profile l r K ξ y x‖ := by
  have ha := mul_pos hl hr
  have h := green_comparison ha hr' (by linarith : K.rOut ≤ 1) hξ
  have he := h.vector [] (rep_mem (x-y))
  simp only [partialsSlice_nil, wrap_rep, List.length_nil, pow_zero, inv_one, one_smul,
    List.map_nil, Bogovskii.dirs_nil, ← mul_assoc] at he
  refine core_stable hξ hK ?_ (he.trans hfine)
  rw [norm_smul, rep_norm, centered_dist, Real.norm_of_nonneg (inv_pos.mpr ha).le,
    inv_mul_le_iff₀ ha]
  linarith

theorem value_cost_pos : 0 < valueTailCost greenCost := by
  have h := greenCost_nonneg 0
  unfold valueTailCost
  positivity

theorem gradient_cost_pos : 0 < gradientTailCost greenCost := by
  have h := greenCost_nonneg 1
  unfold gradientTailCost
  positivity

theorem profile_tail (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y x : Torus) :
    ‖profile l r K ξ y x‖ ≤ valueTailCost greenCost * r^3 / (r + flatDist x y/l)^3 := by
  have ha := mul_pos hl hr
  have h := (green_comparison ha hr' hK hξ).value_tail ha hr' hK hξ (x-y)
  rw [centered_dist] at h
  refine h.trans_eq ?_
  have he := tail_scale hl r (flatDist x y) 3
  rw [div_self (pow_pos hl _).ne', one_mul] at he
  rw [← he, Chart.tail, ← mul_div_assoc]

theorem profile_top (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y x : Torus) :
    ‖profile l r K ξ y x‖ ≤ valueTailCost greenCost := by
  refine (profile_tail hl hr hr' hK hξ y x).trans ?_
  have hs := div_nonneg (flatDist_nonneg x y) hl.le
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (le_add_of_nonneg_right hs) _)
    value_cost_pos.le

theorem partialSlice_center (u : Slice) (y : Torus) (j : Axis) :
    partialSlice j (fun x => u (x-y)) = fun x => partialSlice j u (x-y) := by
  ext x i
  simp only [partialSlice_apply, sub_eq_add_neg]
  exact congrFun (partialX_translate (fun t => u t i) (-y) j) x

theorem partialsSlice_center (u : Slice) (y : Torus) (js : List Axis) :
    partialsSlice js (fun x => u (x-y)) = fun x => partialsSlice js u (x-y) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [partialsSlice_cons, ih, partialSlice_center, partialsSlice_cons]

theorem profile_gradient_eq (l r : ℝ) (K : Hill.Kernel) (ξ : Vec) (y x : Torus) :
    spatialGradient l⁻¹ (profile l r K ξ y) x =
      l • spatialGradient 1 (periodVelocity (l*r) K ξ) (x-y) := by
  rw [spatialGradient, spatialGradient, inv_inv, inv_one, one_smul]
  congr 1
  ext j : 1
  exact congrFun (partialSlice_center _ _ j) x

theorem profile_gradient_tail (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y x : Torus) :
    ‖spatialGradient l⁻¹ (profile l r K ξ y) x‖ ≤
      gradientTailCost greenCost * r^3 / (r + flatDist x y/l)^4 := by
  have ha := mul_pos hl hr
  have h := (green_comparison ha hr' hK hξ).gradient_tail ha hr' hK hξ (x-y)
  rw [centered_dist] at h
  rw [profile_gradient_eq, norm_smul, Real.norm_of_nonneg hl.le]
  refine (mul_le_mul_of_nonneg_left h hl.le).trans_eq ?_
  have he := tail_scale hl r (flatDist x y) 4
  rw [show l^4 / l^3 = l by field_simp] at he
  rw [mul_left_comm, ← he, Chart.tail, ← mul_div_assoc]

theorem profile_gradient_top (hl : 0 < l) (hr : 0 < r) (hr' : l*r ≤ 1/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (y x : Torus) :
    ‖spatialGradient l⁻¹ (profile l r K ξ y) x‖ ≤ gradientTailCost greenCost / r := by
  refine (profile_gradient_tail hl hr hr' hK hξ y x).trans ?_
  have hs := div_nonneg (flatDist_nonneg x y) hl.le
  have hc := gradient_cost_pos
  exact (div_le_div_of_nonneg_left (by positivity) (pow_pos hr 4)
    (pow_le_pow_left₀ hr.le (le_add_of_nonneg_right hs) _)).trans_eq (by field_simp)

variable {ι : Type*} {I : Finset ι} {amps rad : ι → ℝ} {center : ι → Torus}
  {dirs : ι → Vec} {z : Slice}

theorem profile_packet_upper (hb : 1 ≤ b) (hl : 0 < l) (hK : K.rOut ≤ 1)
    (hc : valueTailCost greenCost ≤ C) (hcount : I.card ≤ 96)
    (hr : ∀ j ∈ I, 0 < rad j ∧ l * rad j ≤ 1/100)
    (hξ : ∀ j ∈ I, ‖dirs j‖ = 1)
    (hamp : ∀ j ∈ I, 0 ≤ amps j ∧ amps j ≤ C * (τ b)⁻¹)
    (hz : ‖z x‖ ≤ C) :
    ‖packet b l I amps (fun j => profile l (rad j) K (dirs j) (center j)) z x‖ ≤
      (96*C^2+C) * (b^2/l) := by
  refine packet_upper hb hl (value_cost_pos.le.trans hc) hcount hamp ?_ hz
  exact fun j hj => (profile_top hl (hr j hj).1 (hr j hj).2 hK (hξ j hj) (center j) x).trans hc

theorem profile_compensation_core [DecidableEq ι] {s e d η p : ℝ} {J : Finset ℤ}
    (hb : 1 ≤ b) (hl : 0 < l) (hK : K.rOut ≤ 1/4)
    (hc : valueTailCost greenCost ≤ C) (hsize : 2*loss C/coreFactor ≤ b)
    (hfine : √3 * greenCost 0 * (l/b)^3 ≤ 1/4)
    (hη : 0 < η) (hs : η ≤ 1/16) (he : 1 ≤ e) (hd : min e 1 ≤ d)
    (hp : p ≤ 1/16) (hg : adjacent s ⊆ J) (hcount : I.card ≤ 96)
    (hr : ∀ j ∈ I, l * rad j ≤ 1/100) (hξ : ∀ j ∈ I, ‖dirs j‖ = 1)
    (hamp : ∀ j ∈ I, 0 ≤ amps j ∧ 0 < rad j ∧ amps j * rad j ^ 3 ≤ C * τ b)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → l * separation b ≤ flatDist (center i) (center j))
    (hz : ∀ x, ‖z x‖ ≤ C)
    (hcomp : ∀ j ∈ J, let u := compAmp orbitCount CV (τ b) (fill η e d p) window s j
      0 < u → ∃ i ∈ I, amps i = u ∧ rad i = b⁻¹) :
    ∃ y : Torus, ∀ x, flatDist x y ≤ l/b/4 →
      coreFactor * (b^2/l) ≤
      ‖packet b l I amps (fun j => profile l (rad j) K (dirs j) (center j)) z x‖ := by
  refine compensation_core hb hl (value_cost_pos.le.trans hc) hsize hη hs he hd hp hg hcount
    hamp hsep ?_ hz ?_
  · intro x j hj
    have hrad := (hamp j hj).2.1
    refine (profile_tail hl hrad (hr j hj) (by linarith : K.rOut ≤ 1)
      (hξ j hj) (center j) x).trans ?_
    have hs₀ := div_nonneg (flatDist_nonneg x (center j)) hl.le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
  · intro j hj u hu
    obtain ⟨i, hi, ha, heq⟩ := hcomp j hj hu
    refine ⟨i, hi, ha, fun x hx => profile_core hl (hamp i hi).2.1 (hr i hi)
      hK (hξ i hi) ?_ ?_⟩
    · rwa [heq, ← div_eq_mul_inv]
    · rwa [heq, ← div_eq_mul_inv]

end CriticalNS.Pulse
