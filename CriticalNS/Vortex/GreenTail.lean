module

public import CriticalNS.Vortex.GreenComparison
public import CriticalNS.Vortex.BogovskiiCurlAdj
public import CriticalNS.Transport.TorusTail
public import CriticalNS.Transport.ResidualNorms
import CriticalNS.Vortex.DampedOrders
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
中心副本与周期投影的比较。方向偏导逐阶缩放。
在卷积支撑上一次比较 1+‖x‖ 和 max(1,‖x-y‖)，保留核外半径。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill
open MeasureTheory Chart Bogovskii CriticalNS.Fourier
open scoped Real ContDiff

variable {a : ℝ} {K : Kernel} {ξ : Vec} {H : ℕ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Vec → E}

theorem scaled_dirs (hf : ContDiff ℝ ∞ f) (a : ℝ) (l : List Vec) :
    dirs l (scaled a f) = (a^l.length)⁻¹ • scaled a (dirs l f) := by
  induction l with
  | nil => simp only [dirs_nil, List.length_nil, pow_zero, inv_one, one_smul]
  | cons v l ih =>
    rw [dirs_cons, ih, dirs_cons, List.length_cons, pow_succ, mul_inv]
    have hd := (contDiff_dirs hf l).differentiable (by simp)
    have hs : Differentiable ℝ (scaled a (dirs l f)) :=
      hd.comp (differentiable_id.const_smul a⁻¹)
    funext x
    rw [dir, ((hs x).hasFDerivAt.const_smul _).fderiv,
      smul_apply, scaled_deriv hd, Pi.smul_apply, ← mul_smul]
    rfl

theorem GreenComparison.nonneg (h : GreenComparison a K ξ H) (ha : 0 < a) (k : ℕ) :
    0 ≤ H k := by
  have hx := (norm_nonneg _).trans (h (List.replicate k 0) 0 (rep 0) (rep_mem 0))
  rw [List.length_replicate] at hx
  exact nonneg_of_mul_nonneg_left hx (pow_pos ha _)

/-- 只在 Green 误差上使用标量转向量的 √3，中心主项保留 Euclidean 范数。 -/
theorem GreenComparison.vector (h : GreenComparison a K ξ H)
    (js : List Axis) {x : Vec} (hx : x ∈ cube) :
    ‖partialsSlice js (periodVelocity a K ξ) (wrap x) -
      (a^js.length)⁻¹ • dirs (js.map axis) (average K (V ξ)) (a⁻¹ • x)‖ ≤
        Real.sqrt 3 * (H js.length * a^3) := by
  have hp := (norm_nonneg _).trans (h js 0 x hx)
  refine Damped.norm_le_sqrt_three hp fun i => ?_
  have hc := h js i x hx
  have he : average K (component ξ i) = fun y => average K (V ξ) y i :=
    funext (component_average K ξ i)
  have hs : ContDiff ℝ ∞ (fun y => average K (V ξ) y i) :=
    (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).contDiff.comp (smooth_V K ξ)
  rw [he, scaled_dirs hs,
    dirs_coord (smooth_V K ξ), List.length_map, Pi.smul_apply, scaled, Real.norm_eq_abs] at hc
  rw [PiLp.sub_apply, PiLp.smul_apply, partialsSlice_apply]
  exact hc

theorem average_decay_one_add {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hf : LocallyIntegrable f) (hdec : ∀ x, ‖f x‖ ≤ C / R x ^ n) (K : Kernel) (x : Vec) :
    ‖average K f x‖ ≤ C * (2+K.rOut)^n / (1+‖x‖)^n := by
  refine average_bound hf fun y hy => (hdec _).trans ?_
  have h : 1 + ‖x‖ ≤ (2+K.rOut) * R (x-y) := by
    have hk := le_mul_of_one_le_right K.rOut_pos.le (R_one (x-y))
    linarith [R_one (x-y), norm_le_R (x-y), norm_le_norm_sub_add x y]
  rw [div_le_div_iff₀ (pow_pos (R_pos _) _) (by positivity), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h n) hC

theorem average_V_one_add (hξ : ‖ξ‖ = 1) (K : Kernel) (x : Vec) :
    ‖average K (V ξ) x‖ ≤ 6 * (2+K.rOut)^3 / (1+‖x‖)^3 :=
  average_decay_one_add (by norm_num) (V_continuous ξ).locallyIntegrable (V_decay hξ) K x

theorem average_dV_one_add (hξ : ‖ξ‖ = 1) (K : Kernel) (x : Vec) (j : Axis) :
    ‖dir (axis j) (average K (V ξ)) x‖ ≤ 22 * (2+K.rOut)^4 / (1+‖x‖)^4 := by
  rw [dir, average_V_deriv hξ]
  exact average_decay_one_add (by norm_num) (dV_integrable hξ (axis_norm j)).locallyIntegrable
    (fun y => dV_decay hξ y (axis_norm j)) K x

theorem scaled_value_bound (ha : 0 < a) (hξ : ‖ξ‖ = 1) (K : Kernel) (x : Vec) :
    ‖average K (V ξ) (a⁻¹ • x)‖ ≤ 6 * (2+K.rOut)^3 * Chart.tail a 3 ‖x‖ := by
  refine (average_V_one_add hξ K _).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹), Chart.tail,
    show 1 + a⁻¹ * ‖x‖ = (a+‖x‖)/a by field_simp]
  field_simp

theorem scaled_first_bound (ha : 0 < a) (hξ : ‖ξ‖ = 1) (K : Kernel) (x : Vec) (j : Axis) :
    ‖a⁻¹ • dir (axis j) (average K (V ξ)) (a⁻¹ • x)‖ ≤
      22 * (2+K.rOut)^4 * Chart.tail a 4 ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹)]
  refine (mul_le_mul_of_nonneg_left (average_dV_one_add hξ K _ j)
    (by positivity : 0 ≤ a⁻¹)).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹), Chart.tail,
    show 1 + a⁻¹ * ‖x‖ = (a+‖x‖)/a by field_simp]
  field_simp

theorem GreenComparison.value_le (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hξ : ‖ξ‖ = 1) (x : Torus) :
    ‖periodVelocity a K ξ x‖ ≤ 6 * (2+K.rOut)^3 * Chart.tail a 3 (flatDist x 0) +
      √3 * (H 0 * a^3) := by
  have h₀ := h.vector [] (rep_mem x)
  simp only [partialsSlice_nil, wrap_rep, List.length_nil, pow_zero, inv_one, one_smul,
    List.map_nil, dirs_nil] at h₀
  have hb := scaled_value_bound ha hξ K (rep x)
  rw [rep_norm] at hb
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h₀ hb)

theorem GreenComparison.first_le (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hξ : ‖ξ‖ = 1) (j : Axis) (x : Torus) :
    ‖partialSlice j (periodVelocity a K ξ) x‖ ≤
      22 * (2+K.rOut)^4 * Chart.tail a 4 (flatDist x 0) + √3 * (H 1 * a^3) := by
  have h₀ := h.vector [j] (rep_mem x)
  simp only [partialsSlice_cons, partialsSlice_nil, wrap_rep, List.length_singleton, pow_one,
    List.map_cons, List.map_nil, dirs_cons, dirs_nil] at h₀
  have hb := scaled_first_bound ha hξ K (rep x) j
  rw [rep_norm] at hb
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h₀ hb)

theorem norm_columns_le {F : Type*} [NormedAddCommGroup F]
    (z : PiLp 2 (fun _ : Axis => F)) {B : ℝ} (h : ∀ i, ‖z i‖ ≤ B) :
    ‖z‖ ≤ √3 * B := by
  have hB := (norm_nonneg _).trans (h 0)
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i) 2)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  norm_num

theorem GreenComparison.gradient_le (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hξ : ‖ξ‖ = 1) (x : Torus) :
    ‖spatialGradient 1 (periodVelocity a K ξ) x‖ ≤
      √3 * (22 * (2+K.rOut)^4 * Chart.tail a 4 (flatDist x 0) + √3 * (H 1 * a^3)) := by
  rw [spatialGradient, inv_one, one_smul]
  exact norm_columns_le _ (fun j => h.first_le ha hξ j x)

/-- 吸收常数模只需半径和立方体半对角线之和至多一。 -/
theorem cube_tail_floor (ha : 0 < a) (hs : a + √3 / 2 ≤ 1) (x : Torus) (k : ℕ) :
    a^3 ≤ Chart.tail a k (flatDist x 0) := by
  have hx := Damped.norm_le_sqrt_three (by norm_num : (0:ℝ) ≤ 1/2) (cube_coord (rep_mem x))
  rw [rep_norm] at hx
  have hd := add_pos_of_pos_of_nonneg ha (flatDist_nonneg x 0)
  rw [Chart.tail, le_div_iff₀ (pow_pos hd k)]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hd.le (by linarith))

theorem small_cube_scale (ha' : a ≤ 1/100) : a + √3 / 2 ≤ 1 := by
  have h : √3 ≤ (7:ℝ)/4 := by rw [Real.sqrt_le_iff]; norm_num
  linarith

def valueTailCost (H : ℕ → ℝ) : ℝ := 6 * 3^3 + √3 * H 0
def gradientTailCost (H : ℕ → ℝ) : ℝ := √3 * (22 * 3^4 + √3 * H 1)

theorem GreenComparison.value_tail (h : GreenComparison a K ξ H)
    (ha : 0 < a) (ha' : a ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (x : Torus) :
    ‖periodVelocity a K ξ x‖ ≤ valueTailCost H * Chart.tail a 3 (flatDist x 0) := by
  have hk := K.rOut_pos
  have h₀ := h.nonneg ha 0
  refine (h.value_le ha hξ x).trans ?_
  rw [valueTailCost, add_mul, mul_assoc √3]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith : 2+K.rOut ≤ 3) 3)
      (by norm_num)) (tail_nonneg ha _ (flatDist_nonneg _ _)))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (cube_tail_floor ha (small_cube_scale ha') x 3) h₀) (by positivity))

theorem GreenComparison.gradient_tail (h : GreenComparison a K ξ H)
    (ha : 0 < a) (ha' : a ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (x : Torus) :
    ‖spatialGradient 1 (periodVelocity a K ξ) x‖ ≤ gradientTailCost H *
      Chart.tail a 4 (flatDist x 0) := by
  have hk := K.rOut_pos
  have h₁ := h.nonneg ha 1
  refine (h.gradient_le ha hξ x).trans ?_
  rw [gradientTailCost, mul_assoc √3, add_mul, mul_assoc √3 (H 1)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith : 2+K.rOut ≤ 3) 4)
      (by norm_num)) (tail_nonneg ha _ (flatDist_nonneg _ _)))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (cube_tail_floor ha (small_cube_scale ha') x 4) h₁) (by positivity))

theorem GreenComparison.tail (h : GreenComparison a K ξ H)
    (ha : 0 < a) (ha' : a ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (x : Torus) :
    ‖periodVelocity a K ξ x‖ + (a + flatDist x 0) *
      ‖spatialGradient 1 (periodVelocity a K ξ) x‖ ≤
      (valueTailCost H + gradientTailCost H) * Chart.tail a 3 (flatDist x 0) := by
  rw [add_mul (valueTailCost H)]
  have hs := add_pos_of_pos_of_nonneg ha (flatDist_nonneg x 0)
  refine add_le_add (h.value_tail ha ha' hK hξ x)
    ((mul_le_mul_of_nonneg_left (h.gradient_tail ha ha' hK hξ x) hs.le).trans_eq ?_)
  unfold Chart.tail
  field_simp

theorem gradient_unit_scale {D : ℝ} (hD : 0 < D) (u : Slice) (x : Torus) :
    ‖spatialGradient D u x‖ = D⁻¹ * ‖spatialGradient 1 u x‖ := by
  rw [spatialGradient, spatialGradient, inv_one, one_smul, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ D⁻¹)]

theorem GreenComparison.tail_physical {r D : ℝ} (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) (hK : K.rOut ≤ 1)
    (hξ : ‖ξ‖ = 1) (x : Torus) :
    ‖periodVelocity (r/D) K ξ x‖ + (r + D * flatDist x 0) *
      ‖spatialGradient D (periodVelocity (r/D) K ξ) x‖ ≤
      (valueTailCost H + gradientTailCost H) * (1 + D * flatDist x 0 / r)⁻¹ ^ 3 := by
  have ha' : r/D ≤ 1/100 := (div_le_iff₀ hD).mpr (by linarith)
  rw [gradient_unit_scale hD, ← mul_assoc, show (r+D * flatDist x 0) * D⁻¹ =
    r/D + flatDist x 0 by field_simp]
  refine (h.tail (div_pos hr hD) ha' hK hξ x).trans_eq ?_
  congr 1
  rw [Chart.tail, ← div_pow]
  congr 1
  rw [show 1 + D * flatDist x 0 / r = (r/D + flatDist x 0)/(r/D) by field_simp,
    inv_div]

end CriticalNS.Hill
