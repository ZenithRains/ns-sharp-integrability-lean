module

public import CriticalNS.Transport.HillAveraging
public import CriticalNS.Transport.ResidualRiesz
public import CriticalNS.Vortex.CompactInverse
public import CriticalNS.Vortex.DirectionEnvelope
public import CriticalNS.Vortex.OrbitGeometry
public import CriticalNS.Vortex.PrimaryWindows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CriticalNS.Foundation.TestSpace
import CriticalNS.Vortex.BandStress
import CriticalNS.Vortex.ResidualRotation

/-!
# Higher Bogovskii Coordinates, Biot-Savart Green Tails, and Periodic Error Costs

Monograph chapter `CriticalNS.Vortex.GreenTails` consolidating 7 topological layer sections.
-/

public section
noncomputable section

section Shard_BogovskiiCoords

/-!
Transfers segment estimates back to the unit torus. Input mass bounds require only
ordered coordinate partial derivatives without decomposing arbitrary unit vectors
along coordinate axes, retaining the exact differentiation scale and density
constant of each term.
-/

namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii Set Metric
open scoped ContDiff Real

variable {f : Torus → ℝ} {r b s : ℝ} {w : ℝ → ℝ}

theorem axes_norm_le (v : Vec) (hv : v ∈ Set.range Hill.axis) : ‖v‖ ≤ 1 := by
  rcases hv with ⟨i,rfl⟩
  exact (Hill.axis_norm i).le

theorem map_axes_mem (js : List Axis) : ∀ v ∈ js.map Hill.axis, v ∈ Set.range Hill.axis := by
  intro v hv
  obtain ⟨i,_,e⟩ := List.mem_map.mp hv
  exact ⟨i,e⟩

theorem list_axes_map (l : List Vec) (hl : ∀ v ∈ l, v ∈ Set.range Hill.axis) :
    ∃ js : List Axis, js.map Hill.axis = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons v l ih =>
    obtain ⟨i,rfl⟩ := hl v (by simp)
    obtain ⟨js,rfl⟩ := ih (fun v hv => hl v (by simp [hv]))
    exact ⟨i::js,rfl⟩

private theorem mass_dirs_compactLift_le (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) {n : ℕ} (N : ℕ → ℝ)
    (hN : ∀ js : List Axis, js.length ≤ n → partialMass js f ≤ N js.length)
    (l : List Vec) (hl : l.length ≤ n) (he : ∀ v ∈ l, v ∈ Set.range Hill.axis) :
    mass (dirs l (compactLift f)) ≤ N l.length := by
  obtain ⟨js,rfl⟩ := list_axes_map l he
  rw [List.length_map] at hl
  rw [← coordDerivs_eq_dirs, mass, compactLift_deriv_mass hb hf hs, List.length_map]
  exact hN js hl

private theorem localSegment_higher (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ r)
    (hw : ContDiff ℝ ∞ w) (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0)
    (js : List Axis) (N : ℕ → ℝ)
    (hN : ∀ ks : List Axis, ks.length ≤ js.length → partialMass ks f ≤ N ks.length) :
    (∫ x, ‖partialsSlice js (localSegment hr w f) x‖ ∂dx) ≤
      leibnizSum js.length (fun a c =>
        (∫ t in (0:ℝ)..1, ‖w t‖) * (17/16) * r * ((r^a)⁻¹ * densityMass a * N c)) := by
  have h := mass_higher_on axes_norm_le hr (compactLift_smooth hb hf hs)
    ((compactLift_support hs).trans (closedBall_subset_closedBall hbr)) hw
    (d := []) (by simp) (map_axes_mem js) N
    (by rw [List.length_map]; exact mass_dirs_compactLift_le hb hf hs N hN)
  rw [localSegment_deriv_mass hr h₀ hb hw hf hs, coordDerivs_eq_dirs]
  simpa only [mass, scaledDensity_nil, List.length_nil, List.length_map, Nat.add_zero] using h

private theorem localSegment_higher_input_log (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) (hp : 0 < s) (hsr : s ≤ r)
    (js : List Axis) (i : Axis) (N : ℕ → ℝ)
    (hN : ∀ ks : List Axis, ks.length ≤ js.length+1 → partialMass ks f ≤ N ks.length) :
    (∫ x, ‖partialsSlice js (localSegment hr w (partialX i f)) x‖ ∂dx) ≤
      leibnizSum js.length (fun a c =>
        (1+17/16) * ((r^a)⁻¹ * derivativeCost a) * (Real.log (r/s) * N c + s * N (c+1))) := by
  have h := mass_higher_input_log_on axes_norm_le hr (compactLift_smooth hb hf hs)
    ((compactLift_support hs).trans (closedBall_subset_closedBall hbr)) hw hw₁
    (d := []) (by simp) (map_axes_mem js) (v := Hill.axis i) ⟨i,rfl⟩ hp hsr N
    (by rw [List.length_map]; exact mass_dirs_compactLift_le hb hf hs N hN)
  rw [localSegment_deriv_mass hr h₀ hb hw (hf.partialX i)
    (fun _ hx => partialX_outside hs hx i), coordDerivs_eq_dirs, ← dir_compactLift hb hf hs]
  simpa only [mass, scaledDensity_nil, List.length_nil, List.length_map, Nat.add_zero] using h

/-! The weight w(t) = t integrates to 1/2, and the sum of the density and input radii is at most 17r/16. -/
@[expose] def rawSegmentCost (z : ℝ) (N : ℕ → ℝ) (n : ℕ) : ℝ :=
  leibnizSum n (fun a c => z^a * (17/32 * densityMass a * N c))

/-- First-order derivatives remaining on the input are handled via integration by parts in displacement, leaving a logarithm only in the N c term. -/
@[expose] def logSegmentCost (z L : ℝ) (N : ℕ → ℝ) (n : ℕ) : ℝ :=
  leibnizSum n (fun a c => z^a * (33/16 * derivativeCost a * (L * N c + N (c+1))))

theorem localSegment_id_scaled (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ r)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) (hp : 0 < s)
    (js : List Axis) (N : ℕ → ℝ) (t : ℝ)
    (hN : ∀ ks : List Axis, ks.length ≤ js.length →
      partialMass ks f ≤ N ks.length * (t / s^ks.length)) :
    (∫ x, ‖partialsSlice js (localSegment hr id f) x‖ ∂dx) ≤
      rawSegmentCost (s/r) N js.length * (r*t / s^js.length) := by
  refine (localSegment_higher hr h₀ hb hbr contDiff_id hf hs js
    (fun n => N n * (t/s^n)) hN).trans_eq ?_
  rw [rawSegmentCost, ← leibnizSum_scale hp hr js.length (fun a c => 17/32 * densityMass a * N c)]
  refine leibnizSum_congr fun a c _ => ?_
  rw [integral_weight_id]
  ring

theorem localSegment_id_input_scaled (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0)
    (hp : 0 < s) (hsr : s ≤ r) (js : List Axis) (i : Axis) (N : ℕ → ℝ) (t : ℝ)
    (hN : ∀ ks : List Axis, ks.length ≤ js.length+1 →
      partialMass ks f ≤ N ks.length * (t / s^ks.length)) :
    (∫ x, ‖partialsSlice js (localSegment hr id (partialX i f)) x‖ ∂dx) ≤
      logSegmentCost (s/r) (Real.log (r/s)) N js.length * (t / s^js.length) := by
  have hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖id t‖ ≤ 1 :=
    fun t ht => (Real.norm_of_nonneg ht.1).trans_le ht.2
  refine (localSegment_higher_input_log hr h₀ hb hbr contDiff_id hw₁ hf hs hp hsr js i
    (fun n => N n * (t/s^n)) hN).trans_eq ?_
  rw [logSegmentCost, ← leibnizSum_scale hp hr js.length
    (fun a c => 33/16 * derivativeCost a * (Real.log (r/s) * N c + N (c+1)))]
  refine leibnizSum_congr fun a c _ => ?_
  rw [pow_succ]
  field_simp
  ring

end CriticalNS.Fourier

end Shard_BogovskiiCoords

section Shard_GreenComparison

/-! Central-copy error of Lemma 2.4 with a = r/D; coordinate derivatives are taken on the unit torus, with physical space incurring D⁻¹ per order. -/

namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff


open Chart Bogovskii

@[expose] def GreenComparison (a : ℝ) (K : Kernel) (ξ : Vec) (H : ℕ → ℝ) : Prop :=
  ∀ (js : List Axis) (i : Axis) (x : Vec), x ∈ cube →
    ‖partials js (fun z => periodVelocity a K ξ z i) (wrap x) -
      dirs (js.map axis) (scaled a (average K (component ξ i))) x‖ ≤ H js.length * a^3

theorem GreenComparison.value {a : ℝ} {K : Kernel} {ξ : Vec} {H : ℕ → ℝ}
    (h : GreenComparison a K ξ H) (i : Axis) {x : Vec} (hx : x ∈ cube) :
    ‖periodVelocity a K ξ (wrap x) i - average K (component ξ i) (a⁻¹ • x)‖ ≤ H 0 * a^3 :=
  h [] i x hx

theorem GreenComparison.first {a : ℝ} {K : Kernel} {ξ : Vec} {H : ℕ → ℝ}
    (h : GreenComparison a K ξ H) (i j : Axis) {x : Vec} (hx : x ∈ cube) :
    ‖partialX j (fun z => periodVelocity a K ξ z i) (wrap x) -
      fderiv ℝ (scaled a (average K (component ξ i))) x (axis j)‖ ≤ H 1 * a^3 :=
  h [j] i x hx


end CriticalNS.Hill

end Shard_GreenComparison

section Shard_GreenTail

/-!
Comparison between the central copy and the periodic projection, rescaling
directional derivatives order by order. On the convolution support, 1 + ‖x‖ and
max(1, ‖x − y‖) are compared in one step, retaining the outer kernel radius.
-/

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

/-! The scalar-to-vector factor √3 is applied only to the Green error, while the central main term retains the Euclidean norm. -/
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

private theorem average_V_one_add (hξ : ‖ξ‖ = 1) (K : Kernel) (x : Vec) :
    ‖average K (V ξ) x‖ ≤ 6 * (2+K.rOut)^3 / (1+‖x‖)^3 :=
  average_decay_one_add (by norm_num) (V_continuous ξ).locallyIntegrable (V_decay hξ) K x

private theorem average_dV_one_add (hξ : ‖ξ‖ = 1) (K : Kernel) (x : Vec) (j : Axis) :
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

private theorem scaled_first_bound (ha : 0 < a) (hξ : ‖ξ‖ = 1) (K : Kernel) (x : Vec) (j : Axis) :
    ‖a⁻¹ • dir (axis j) (average K (V ξ)) (a⁻¹ • x)‖ ≤
      22 * (2+K.rOut)^4 * Chart.tail a 4 ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹)]
  refine (mul_le_mul_of_nonneg_left (average_dV_one_add hξ K _ j)
    (by positivity : 0 ≤ a⁻¹)).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹), Chart.tail,
    show 1 + a⁻¹ * ‖x‖ = (a+‖x‖)/a by field_simp]
  field_simp

private theorem GreenComparison.value_le (h : GreenComparison a K ξ H) (ha : 0 < a)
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

private theorem GreenComparison.first_le (h : GreenComparison a K ξ H) (ha : 0 < a)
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

private theorem GreenComparison.gradient_le (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hξ : ‖ξ‖ = 1) (x : Torus) :
    ‖spatialGradient 1 (periodVelocity a K ξ) x‖ ≤
      √3 * (22 * (2+K.rOut)^4 * Chart.tail a 4 (flatDist x 0) + √3 * (H 1 * a^3)) := by
  rw [spatialGradient, inv_one, one_smul]
  exact norm_columns_le _ (fun j => h.first_le ha hξ j x)

/-- Absorbing the constant mode requires only that the sum of the radius and the half-diagonal of the cube be at most 1. -/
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

@[expose] def valueTailCost (H : ℕ → ℝ) : ℝ := 6 * 3^3 + √3 * H 0
@[expose] def gradientTailCost (H : ℕ → ℝ) : ℝ := √3 * (22 * 3^4 + √3 * H 1)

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

private theorem gradient_unit_scale {D : ℝ} (hD : 0 < D) (u : Slice) (x : Torus) :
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

end Shard_GreenTail

section Shard_GreenMass

/-!
Mass and gradient mass of the periodic velocity in Section 2.4, integrating the
central copy and Green error separately while retaining the spherical-integral
remainder.
-/

namespace CriticalNS.Hill
open MeasureTheory Chart Bogovskii CriticalNS.Fourier
open scoped Real ContDiff

variable {a r D : ℝ} {K : Kernel} {ξ : Vec} {H : ℕ → ℝ}

@[expose] def profileLog (a : ℝ) : ℝ :=
  Real.log ((a+1)/a) - 1/(a+1) - (1/(a+1))^2/2

theorem profileLog_le (ha : 0 < a) (ha' : a ≤ 1) :
    profileLog a ≤ 1 + Real.log (1/a) := by
  unfold profileLog
  rw [Real.log_div (by positivity) ha.ne', Real.log_div one_ne_zero ha.ne', Real.log_one]
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < a+1), sq_nonneg (1/(a+1)),
    show 0 < 1/(a+1) by positivity]

private theorem tail_integrable (ha : 0 < a) (k : ℕ) :
    Integrable (fun x => Chart.tail a k (flatDist x 0)) dx := by
  have hc : Continuous (fun x => Chart.tail a k (flatDist x 0)) :=
    (tail_continuous ha k).comp_continuous (continuous_flatDist 0)
      (fun x => flatDist_nonneg x 0)
  exact hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

private theorem integral_le_tail {f : Torus → ℝ} {k : ℕ} {A B I : ℝ}
    (ha : 0 < a) (hA : 0 ≤ A) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x, f x ≤ A * Chart.tail a k (flatDist x 0) + B)
    (ht : (∫ x, Chart.tail a k (flatDist x 0) ∂dx) ≤ I) :
    (∫ x, f x ∂dx) ≤ A * I + B := by
  have hi := (tail_integrable ha k).const_mul A
  refine (integral_mono_of_nonneg (ae_of_all _ hf) (hi.add (integrable_const B))
    (ae_of_all _ h)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi (integrable_const B), integral_const_mul, integral_const,
    volume_one, one_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left ht hA) le_rfl

private theorem GreenComparison.value_integral (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖periodVelocity a K ξ x‖ ∂dx) ≤
      6 * (2+K.rOut)^3 * (4*π * (a^3 * profileLog a)) + √3 * (H 0 * a^3) := by
  have hk := K.rOut_pos
  exact integral_le_tail ha (by positivity) (fun x => norm_nonneg _) (h.value_le ha hξ)
    (torus_mass ha 0)

private theorem GreenComparison.gradient_integral (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖spatialGradient 1 (periodVelocity a K ξ) x‖ ∂dx) ≤
      √3 * (22 * (2+K.rOut)^4 * (4*π * (a^2/3 * (1/(a+1))^3)) + √3 * (H 1 * a^3)) := by
  have hk := K.rOut_pos
  rw [mul_add, ← mul_assoc √3 (22 * _)]
  refine integral_le_tail ha (by positivity) (fun x => norm_nonneg _) ?_ (torus_gradient ha 0)
  intro x
  rw [mul_assoc, ← mul_add]
  exact h.gradient_le ha hξ x

private theorem GreenComparison.moment_integral (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hξ : ‖ξ‖ = 1) :
    (∫ x, flatDist x 0 * ‖spatialGradient 1 (periodVelocity a K ξ) x‖ ∂dx) ≤
      √3 * (22 * (2+K.rOut)^4 * (4*π * (a^3 * profileLog a)) +
      √3 / 2 * (√3 * (H 1 * a^3))) := by
  have hk := K.rOut_pos
  have h₁ := h.nonneg ha 1
  rw [mul_add, ← mul_assoc √3 (22 * _)]
  refine integral_le_tail ha (by positivity)
    (fun x => mul_nonneg (flatDist_nonneg x 0) (norm_nonneg _)) ?_ (torus_mass ha 0)
  intro x
  have hx := Damped.norm_le_sqrt_three (by norm_num : (0:ℝ) ≤ 1/2) (cube_coord (rep_mem x))
  rw [rep_norm] at hx
  refine (mul_le_mul_of_nonneg_left (h.gradient_le ha hξ x) (flatDist_nonneg x 0)).trans ?_
  rw [mul_left_comm, mul_assoc √3 (22 * _), ← mul_add, mul_add (flatDist x 0),
    mul_left_comm (flatDist x 0) (22 * _)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (tail_moment ha (flatDist_nonneg x 0)) (by positivity))
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) (by positivity)

private theorem GreenComparison.value_cost_nonneg (h : GreenComparison a K ξ H) (ha : 0 < a) :
    0 ≤ valueTailCost H := by
  have h₀ := h.nonneg ha 0
  unfold valueTailCost
  positivity

theorem GreenComparison.gradient_cost_nonneg (h : GreenComparison a K ξ H) (ha : 0 < a) :
    0 ≤ gradientTailCost H := by
  have h₁ := h.nonneg ha 1
  unfold gradientTailCost
  positivity

theorem GreenComparison.massw_unit (h : GreenComparison a K ξ H)
    (ha : 0 < a) (ha' : a ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖periodVelocity a K ξ x‖ ∂dx) +
      (∫ x, flatDist x 0 * ‖spatialGradient 1 (periodVelocity a K ξ) x‖ ∂dx) ≤
      (valueTailCost H + gradientTailCost H) * (4*π * (a^3 * profileLog a)) := by
  have hs := smooth_periodVelocity ha (by nlinarith : a*K.rOut < 1/2) ξ
  have hi := hs.continuous.norm.integrable_of_hasCompactSupport (μ := dx)
    (isClosed_tsupport _).isCompact
  have hj : Integrable (fun x => flatDist x 0 * ‖spatialGradient 1 (periodVelocity a K ξ) x‖) dx :=
    ((continuous_flatDist 0).mul
    (continuous_spatialGradient 1 hs).norm).integrable_of_hasCompactSupport (μ := dx)
      (isClosed_tsupport _).isCompact
  rw [← integral_add hi hj]
  have hc := add_nonneg (h.value_cost_nonneg ha) (h.gradient_cost_nonneg ha)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (torus_mass ha 0) hc)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x =>
    add_nonneg (norm_nonneg _) (mul_nonneg (flatDist_nonneg x 0) (norm_nonneg _)))
    ((tail_integrable ha 3).const_mul _) (ae_of_all _ fun x => ?_)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le)
    (norm_nonneg _))).trans (h.tail ha ha' hK hξ x)

theorem GreenComparison.gradient_mass_unit (h : GreenComparison a K ξ H)
    (ha : 0 < a) (ha' : a ≤ 1/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖spatialGradient 1 (periodVelocity a K ξ) x‖ ∂dx) ≤
      gradientTailCost H * (4*π * (a^2/3 * (1/(a+1))^3)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (torus_gradient ha 0)
    (h.gradient_cost_nonneg ha))
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((tail_integrable ha 4).const_mul _) (ae_of_all _ (h.gradient_tail ha ha' hK hξ))

theorem GreenComparison.massw (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖periodVelocity (r/D) K ξ x‖ ∂boxVolume D⁻¹) +
      (∫ x, D * flatDist x 0 * ‖spatialGradient D (periodVelocity (r/D) K ξ) x‖
        ∂boxVolume D⁻¹) ≤
      4*π * (valueTailCost H + gradientTailCost H) * r^3 * (1 + Real.log (D/r)) := by
  have ha := div_pos hr hD
  have ha' : r/D ≤ 1/100 := (div_le_iff₀ hD).mpr (by linarith)
  have he (x : Torus) : D * flatDist x 0 * ‖spatialGradient D (periodVelocity (r/D) K ξ) x‖ =
      flatDist x 0 * ‖spatialGradient 1 (periodVelocity (r/D) K ξ) x‖ := by
    rw [gradient_unit_scale hD]
    field_simp
  simp_rw [he]
  rw [integral_boxVolume (inv_pos.mpr hD), integral_boxVolume (inv_pos.mpr hD),
    inv_pow, inv_inv, ← mul_add]
  refine (mul_le_mul_of_nonneg_left (h.massw_unit ha ha' hK hξ) (by positivity)).trans ?_
  have hl := profileLog_le ha (by linarith)
  rw [one_div, inv_div] at hl
  have hc := add_nonneg (h.value_cost_nonneg ha) (h.gradient_cost_nonneg ha)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 4*π * (valueTailCost H + gradientTailCost H) * r^3))
  field_simp

theorem GreenComparison.gradient_mass (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    (∫ x, ‖spatialGradient D (periodVelocity (r/D) K ξ) x‖ ∂boxVolume D⁻¹) ≤
      4*π/3 * gradientTailCost H * r^2 * (1/(r/D+1))^3 := by
  have ha := div_pos hr hD
  have ha' : r/D ≤ 1/100 := (div_le_iff₀ hD).mpr (by linarith)
  simp_rw [gradient_unit_scale hD]
  rw [integral_boxVolume (inv_pos.mpr hD), inv_pow, inv_inv, integral_const_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (h.gradient_mass_unit ha ha' hK hξ)
    (by positivity)).trans_eq ?_
  field_simp

end CriticalNS.Hill

end Shard_GreenMass

section Shard_GreenProducts

/-!
Quadratic difference of the central copy in Section 2.4, estimated separately at
order zero and radius-weighted order one. The central copy is differentiated only
on the half-open cube, avoiding treating seam jumps as periodic derivatives.
-/

namespace CriticalNS.Hill
open MeasureTheory Chart CriticalNS.Fourier
open scoped Real ContDiff

variable {a : ℝ} {K : Kernel} {ξ : Vec} {H : ℕ → ℝ}

/-! Smooths and rescales on Euclidean space before selecting the central copy. -/
@[expose] def central (a : ℝ) (K : Kernel) (f : Vec → ℝ) (x : Torus) :=
  scaled a (average K f) (rep x)

private theorem central_integrable {f : Vec → ℝ} (hf : LocallyIntegrable f) (a : ℝ) (K : Kernel) :
    Integrable (central a K f) dx := by
  have hc : Continuous (scaled a (average K f)) :=
    (average_smooth K hf).continuous.comp (continuous_id.const_smul a⁻¹)
  apply integrable_rep.mpr
  refine (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0:Vec) 1)).mono_set ?_
  exact fun x hx => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact cube_norm_le hx)

@[expose] def centerValueCost (a : ℝ) (K : Kernel) :=
  6 * (2+K.rOut)^3 * (4*π * profileLog a)

@[expose] def centerFirstCost (a : ℝ) (K : Kernel) :=
  22 * (2+K.rOut)^4 * (4*π/3 * (1/(a+1))^3)

private theorem central_component_mass (ha : 0 < a) (hξ : ‖ξ‖ = 1) (K : Kernel) (i : Axis) :
    (∫ x, |central a K (component ξ i) x| ∂dx) ≤ a^3 * centerValueCost a K := by
  have hk := K.rOut_pos
  have he : a^3 * centerValueCost a K =
      6 * (2+K.rOut)^3 * (4*π * (a^3 * profileLog a)) + 0 := by
    unfold centerValueCost
    ring
  rw [he]
  refine integral_le_tail ha (by positivity) (fun _ => abs_nonneg _) ?_ (torus_mass ha 0)
  intro x
  rw [central, scaled, component_average, add_zero, ← rep_norm]
  exact (coord_le _ _).trans (scaled_value_bound ha hξ K _)

private theorem central_partial_mass (ha : 0 < a) (hξ : ‖ξ‖ = 1) (K : Kernel) (l i : Axis) :
    (∫ x, |central a K (partialV ξ l i) x| ∂dx) ≤ a^3 * centerFirstCost a K := by
  have hk := K.rOut_pos
  have he : a^3 * centerFirstCost a K =
      (a * (22 * (2+K.rOut)^4)) * (4*π * (a^2/3 * (1/(a+1))^3)) + 0 := by
    unfold centerFirstCost
    ring
  rw [he]
  refine integral_le_tail ha (by positivity) (fun _ => abs_nonneg _) ?_ (torus_gradient ha 0)
  intro x
  rw [central, scaled, add_zero, ← rep_norm, ← Real.norm_eq_abs]
  have hb : ∀ y, ‖partialV ξ l i y‖ ≤ 22 / R y^4 := fun y => by
    rw [partialV, Real.norm_eq_abs]
    exact (coord_le _ _).trans (dV_decay hξ _ (axis_norm l))
  refine (average_decay_one_add (by norm_num : (0:ℝ) ≤ 22)
    (partial_integrable hξ l i).locallyIntegrable hb K _).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹), Chart.tail,
    show 1 + a⁻¹ * ‖rep x‖ = (a+‖rep x‖)/a by field_simp]
  field_simp

theorem GreenComparison.component_diff (h : GreenComparison a K ξ H) (i : Axis) (x : Torus) :
    |periodVelocity a K ξ x i - central a K (component ξ i) x| ≤ H 0 * a^3 := by
  have he := h.value i (rep_mem x)
  rw [wrap_rep, Real.norm_eq_abs] at he
  exact he

private theorem GreenComparison.partial_diff (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hξ : ‖ξ‖ = 1) (l i : Axis) (x : Torus) :
    |a * partialX l (fun y => periodVelocity a K ξ y i) x -
      central a K (partialV ξ l i) x| ≤ H 1 * a^4 := by
  have he := h.first i l (rep_mem x)
  have hi := (component_continuous ξ i).locallyIntegrable (μ := volume)
  rw [wrap_rep, scaled_deriv ((average_smooth K hi).differentiable (by simp)),
    smul_eq_mul, average_weak_partial K hi (g := partialV ξ l i) (j := l)
      (fun _ => V_weak_partial hξ i l), Real.norm_eq_abs] at he
  have hb := mul_le_mul_of_nonneg_left he ha.le
  rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha, mul_sub, mul_inv_cancel_left₀ ha.ne',
    show a * (H 1 * a^3) = H 1 * a^4 by ring] at hb
  exact hb

@[expose] def squareGap (a : ℝ) (K : Kernel) (H : ℕ → ℝ) : ℝ :=
  H 0 * (2 * centerValueCost a K + H 0)

@[expose] def squareFirstGap (a : ℝ) (K : Kernel) (H : ℕ → ℝ) : ℝ :=
  2 * (a * H 1 * (centerValueCost a K + H 0) + H 0 * centerFirstCost a K)

private theorem GreenComparison.component_mass (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hξ : ‖ξ‖ = 1) (i : Axis) :
    (∫ x, |periodVelocity a K ξ x i| ∂dx) ≤ a^3 * (centerValueCost a K + H 0) := by
  have hi := (central_integrable (component_continuous ξ i).locallyIntegrable a K).abs
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (hi.add (integrable_const (H 0 * a^3))) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Pi.add_apply, add_comm]
    exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (h.component_diff i x))
  simp only [Pi.add_apply]
  rw [integral_add hi (integrable_const _), integral_const, volume_one, one_smul, mul_add,
    mul_comm (H 0)]
  exact add_le_add (central_component_mass ha hξ K i) le_rfl

private theorem GreenComparison.square_value (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hk : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) (i j : Axis) :
    let f := fun x => squareTensor (periodVelocity a K ξ) i j x -
      central a K (component ξ i) x * central a K (component ξ j) x
    Integrable f dx ∧ (∫ x, |f x| ∂dx) ≤ a^6 * squareGap a K H := by
  have hw := smooth_periodVelocity ha hk ξ
  have hc (j : Axis) := central_integrable (component_continuous ξ j).locallyIntegrable a K
  have hv := ((hw j).memLp 1).integrable le_rfl
  have he := product_perturbation (hw i).continuous.aestronglyMeasurable
    (hc j).aestronglyMeasurable hv (hc i) (ae_of_all _ (h.component_diff i))
    (ae_of_all _ (h.component_diff j))
  have h₀ := h.nonneg ha 0
  refine ⟨he.1, he.2.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (h.component_mass ha hξ j) (by positivity))
    (mul_le_mul_of_nonneg_left (central_component_mass ha hξ K i) (by positivity))).trans_eq ?_)⟩
  unfold squareGap
  ring

@[expose] def squarePart (a : ℝ) (K : Kernel) (ξ : Vec) (l i j : Axis) (x : Torus) :=
  a * partialX l (fun y => periodVelocity a K ξ y i) x * periodVelocity a K ξ x j -
    central a K (partialV ξ l i) x * central a K (component ξ j) x

private theorem GreenComparison.square_part (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hk : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) (l i j : Axis) :
    Integrable (squarePart a K ξ l i j) dx ∧
      (∫ x, |squarePart a K ξ l i j x| ∂dx) ≤ a^6 * (squareFirstGap a K H / 2) := by
  have hw := smooth_periodVelocity ha hk ξ
  have hu : Continuous (fun x => a * partialX l (fun y => periodVelocity a K ξ y i) x) :=
    continuous_const.mul ((hw i).partialX l).continuous
  have hf := central_integrable (partial_integrable hξ l i).locallyIntegrable a K
  have hg := central_integrable (component_continuous ξ j).locallyIntegrable a K
  have hv := ((hw j).memLp 1).integrable le_rfl
  have he := product_perturbation hu.aestronglyMeasurable hg.aestronglyMeasurable hv hf
    (ae_of_all _ (h.partial_diff ha hξ l i)) (ae_of_all _ (h.component_diff j))
  have h₀ := h.nonneg ha 0
  have h₁ := h.nonneg ha 1
  refine ⟨he.1, he.2.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (h.component_mass ha hξ j) (by positivity))
    (mul_le_mul_of_nonneg_left (central_partial_mass ha hξ K l i) (by positivity))).trans_eq ?_)⟩
  unfold squareFirstGap
  ring

private theorem GreenComparison.square_first (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hk : a*K.rOut < 1/2) (hξ : ‖ξ‖ = 1) (l i j : Axis) :
    let f := fun x => a * partialX l (squareTensor (periodVelocity a K ξ) i j) x -
      (central a K (component ξ i) x * central a K (partialV ξ l j) x +
       central a K (component ξ j) x * central a K (partialV ξ l i) x)
    Integrable f dx ∧ (∫ x, |f x| ∂dx) ≤ a^6 * squareFirstGap a K H := by
  intro f
  have hw := smooth_periodVelocity ha hk ξ
  have he : f = squarePart a K ξ l i j + squarePart a K ξ l j i := by
    funext x
    unfold f squareTensor
    rw [partialX_mul (hw i) (hw j), Pi.add_apply, squarePart, squarePart]
    ring
  rw [he]
  obtain ⟨hi, h₁⟩ := h.square_part ha hk hξ l i j
  obtain ⟨hj, h₂⟩ := h.square_part ha hk hξ l j i
  refine ⟨hi.add hj, (integral_mono (hi.add hj).abs (hi.abs.add hj.abs)
    fun x => abs_add_le _ _).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi.abs hj.abs]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end CriticalNS.Hill

end Shard_GreenProducts

section Shard_PeriodicErrorEntries

/-!
Decomposes the periodic error into the central quadratic difference, the central
convolution commutator, and the remaining copies, retaining distinct copy
exponents at order zero and radius-weighted order one.
-/

namespace CriticalNS.Hill
open MeasureTheory Chart CriticalNS.Fourier
open scoped Real ContDiff

variable {a : ℝ} {K : Kernel} {ξ : Vec} {H : ℕ → ℝ}

private theorem integral_three_term {F P C Z : Torus → ℝ} {A B J : ℝ}
    (hF : Integrable F dx) (hp : Integrable P dx) (hc : Integrable C dx)
    (he : ∀ x, F x = P x + C x - Z x)
    (ha : (∫ x, |P x| ∂dx) ≤ A) (hb : (∫ x, ‖C x‖ ∂dx) ≤ B)
    (hz : (∫ x, ‖Z x‖ ∂dx) ≤ J) :
    (∫ x, |F x| ∂dx) ≤ A+B+J := by
  have hZ : Integrable Z dx := by
    rw [show Z = P + C - F by ext x; rw [Pi.sub_apply, Pi.add_apply, he x]; ring]
    exact (hp.add hc).sub hF
  refine (integral_mono hF.abs ((hp.abs.add hc.norm).add hZ.norm) fun x => ?_).trans ?_
  · rw [he, Pi.add_apply, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  simp only [Pi.add_apply]
  rw [integral_add (f := fun x => |P x| + ‖C x‖) (hp.abs.add hc.norm) hZ.norm,
    integral_add hp.abs hc.norm]
  exact add_le_add (add_le_add ha hb) hz

private theorem scaled_center_integral {f : Vec → ℝ} {B : ℝ} (ha : 0 < a)
    (hf : Integrable f) (hb : (∫ x, ‖f x‖) ≤ B) :
    Integrable (fun x => scaled a f (rep x)) dx ∧
      (∫ x, ‖scaled a f (rep x)‖ ∂dx) ≤ a^3 * B := by
  have hi : Integrable (scaled a f) := hf.comp_smul (inv_ne_zero ha.ne')
  refine ⟨integrable_rep.mpr hi.integrableOn, ?_⟩
  rw [integral_rep (fun x => ‖scaled a f x‖)]
  refine (setIntegral_le_integral hi.norm (Filter.Eventually.of_forall fun _ =>
    norm_nonneg _)).trans ?_
  exact (integral_scaled ha (fun x => ‖f x‖)).trans_le
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ a^3))

private theorem central_covariance_first (hξ : ‖ξ‖ = 1) (a : ℝ) (K : Kernel) (i j l : Axis) (x : Torus) :
    scaled a (fun y => fderiv ℝ (covariance K (component ξ i) (component ξ j)) y
      (axis l)) (rep x) =
      central a K (component ξ i) x * central a K (partialV ξ l j) x +
      central a K (component ξ j) x * central a K (partialV ξ l i) x -
      central a K (tensorPartial ξ i j l) x := by
  have h1 : LocallyIntegrable (fun y => component ξ i y * partialV ξ l j y) :=
    ((partial_integrable hξ l j).mul_of_top_right (component_top hξ i)).locallyIntegrable
  have h2 : LocallyIntegrable (fun y => component ξ j y * partialV ξ l i y) :=
    ((partial_integrable hξ l i).mul_of_top_right (component_top hξ j)).locallyIntegrable
  simp only [central, scaled, covariance_deriv hξ, covariance]
  unfold tensorPartial
  rw [average_add K h1 h2]
  ring

@[expose] def errorValueScale (a : ℝ) (K : Kernel) (H : ℕ → ℝ) :=
  a^6 * squareGap a K H + a^3 * (covarianceValueCost * K.rOut^2) + 24576 * π * a^6

@[expose] def errorFirstScale (a : ℝ) (K : Kernel) (H : ℕ → ℝ) :=
  a^6 * squareFirstGap a K H + a^3 * (covarianceFirstCost * K.rOut^2) + 540672 * π * a^7

theorem GreenComparison.error_value (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hk : a*K.rOut < 1/2) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (i j : Axis) :
    (∫ x, |periodError a K ξ i j x| ∂dx) ≤ errorValueScale a K H := by
  have hf := ((smooth_periodError ha hk hξ i j).memLp 1).integrable le_rfl
  have hp := h.square_value ha hk hξ i j
  have hC := covariance_V_quadratic hξ K i j
  have hc := scaled_center_integral ha hC.1 hC.2
  let Z := fun x => periodTensor a K ξ i j x - central a K (tensorUnit ξ i j) x
  have hz : (∫ x, ‖Z x‖ ∂dx) ≤ 24576 * π * a^6 := by
    rw [integral_wrap]
    refine (integral_congr_ae ((ae_restrict_mem cube_measurable).mono fun x hx => ?_)).trans_le
      (tensor_copies ha hk hK hξ i j 0).1
    simp only [Z, central, rep_wrap hx]
  refine integral_three_term hf hp.1 hc.1 ?_ hp.2 hc.2 hz
  intro x
  simp only [periodError, Pi.sub_apply, Z, central, scaled, covariance]
  unfold tensorUnit
  ring

theorem GreenComparison.error_first (h : GreenComparison a K ξ H) (ha : 0 < a)
    (hk : a*K.rOut < 1/2) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (i j l : Axis) :
    (∫ x, |a * partialX l (periodError a K ξ i j) x| ∂dx) ≤ errorFirstScale a K H := by
  have hf := ((((smooth_periodError ha hk hξ i j).partialX l).memLp 1).integrable le_rfl).const_mul a
  have hp := h.square_first ha hk hξ l i j
  have hC := covariance_deriv_quadratic hξ hK i j l
  have hc := scaled_center_integral ha hC.1 hC.2
  let Z := fun x => a * partialX l (periodTensor a K ξ i j) x -
    central a K (tensorPartial ξ i j l) x
  have hz : (∫ x, ‖Z x‖ ∂dx) ≤ 540672 * π * a^7 := by
    rw [integral_wrap]
    refine (integral_congr_ae ((ae_restrict_mem cube_measurable).mono fun x hx => ?_)).trans_le
      (tensor_copies ha hk hK hξ i j l).2
    simp only [Z, central, rep_wrap hx]
  refine integral_three_term hf hp.1 hc.1 ?_ hp.2 hc.2 hz
  intro x
  have hs := smooth_squareTensor (smooth_periodVelocity ha hk ξ) i j
  have hm := smooth_periodTensor ha hk hξ i j
  have he : partialX l (periodError a K ξ i j) =
      fun x => partialX l (squareTensor (periodVelocity a K ξ) i j) x -
        partialX l (periodTensor a K ξ i j) x := partialX_sub hs hm l
  rw [he, central_covariance_first hξ]
  unfold Z
  ring

end CriticalNS.Hill

end Shard_PeriodicErrorEntries

section Shard_PeriodicCost

/-!
Combines the central and outer-copy estimates into a unified function of the
radius. Taking L = 1 + log(D/r), the upper bound still lists the smoothing and
periodization coefficients separately.
-/

namespace CriticalNS.Hill
open MeasureTheory Chart CriticalNS.Fourier
open scoped Real

variable {a r D L : ℝ} {K : Kernel} {ξ : Vec} {H : ℕ → ℝ}

@[expose] def periodValueCost (H : ℕ → ℝ) : ℝ :=
  H 0 * (2 * (6 * 3^3 * (4*π)) + H 0) + 24576 * π

@[expose] def periodFirstCost (H : ℕ → ℝ) : ℝ :=
  2 * ((1/100) * H 1 * (6 * 3^3 * (4*π) + H 0) + H 0 * (22 * 3^4 * (4*π/3))) +
    540672 * π / 100

private theorem physical_profile_log (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) :
    1 ≤ 1 + Real.log (D/r) ∧ profileLog (r/D) ≤ 1 + Real.log (D/r) := by
  have h := profileLog_le (div_pos hr hD) ((div_le_iff₀ hD).mpr (by linarith))
  rw [one_div, inv_div] at h
  exact ⟨le_add_of_nonneg_right (Real.log_nonneg ((le_div_iff₀ hr).mpr (by linarith))), h⟩

private theorem centerValueCost_le (hK : K.rOut ≤ 1) (hL : 1 ≤ L) (hl : profileLog a ≤ L) :
    centerValueCost a K ≤ 6 * 3^3 * (4*π) * L := by
  have hk := K.rOut_pos
  unfold centerValueCost
  rw [mul_assoc _ (4*π) L]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 4*π)) (by positivity : 0 ≤ 6 * (2+K.rOut)^3)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 2 + K.rOut ≤ 3) 3) (by norm_num))
    (mul_nonneg (by positivity) (by linarith))

private theorem centerFirstCost_le (ha : 0 < a) (hK : K.rOut ≤ 1) :
    centerFirstCost a K ≤ 22 * 3^4 * (4*π/3) := by
  have hk := K.rOut_pos
  unfold centerFirstCost
  refine mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 2 + K.rOut ≤ 3) 4) (by norm_num))
    (mul_le_of_le_one_right (by positivity) ?_) (by positivity) (by positivity)
  exact pow_le_one₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))

theorem GreenComparison.value_scale_le (h : GreenComparison a K ξ H)
    (ha : 0 < a) (hK : K.rOut ≤ 1) (hL : 1 ≤ L) (hl : profileLog a ≤ L) :
    errorValueScale a K H ≤
      a^3 * (covarianceValueCost * K.rOut^2 + periodValueCost H * a^3 * L) := by
  have h₀ := h.nonneg ha 0
  have he := centerValueCost_le hK hL hl
  have hh := le_mul_of_one_le_right h₀ hL
  have hs : squareGap a K H ≤ H 0 * (2 * (6 * 3^3 * (4*π) * L) + H 0 * L) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left he
      (by norm_num : (0:ℝ) ≤ 2)) hh) h₀
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ a^6)) (le_refl (a^3 * (covarianceValueCost * K.rOut^2))))
    (le_mul_of_one_le_right (by positivity : 0 ≤ 24576 * π * a^6) hL)).trans_eq ?_
  unfold periodValueCost
  ring

theorem GreenComparison.first_scale_le (h : GreenComparison a K ξ H)
    (ha : 0 < a) (ha' : a ≤ 1/100) (hK : K.rOut ≤ 1)
    (hL : 1 ≤ L) (hl : profileLog a ≤ L) :
    errorFirstScale a K H ≤
      a^3 * (covarianceFirstCost * K.rOut^2 + periodFirstCost H * a^3 * L) := by
  have h₀ := h.nonneg ha 0
  have h₁ := h.nonneg ha 1
  have hLp : 0 < L := by linarith
  have he := centerValueCost_le hK hL hl
  have hh := le_mul_of_one_le_right h₀ hL
  have hs : squareFirstGap a K H ≤
      2 * ((1/100) * H 1 * (6 * 3^3 * (4*π) * L + H 0 * L) +
        H 0 * (22 * 3^4 * (4*π/3) * L)) := by
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
    · refine (mul_le_mul_of_nonneg_left (add_le_add he hh)
        (by positivity : 0 ≤ a * H 1)).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha' h₁) (by positivity)
    · exact mul_le_mul_of_nonneg_left
        ((centerFirstCost_le ha hK).trans (le_mul_of_one_le_right (by positivity) hL)) h₀
  have hz : 540672 * π * a^7 ≤ 540672 * π * a^6 * (1/100) * L := by
    rw [pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ 540672 * π * a^6)).trans
      (le_mul_of_one_le_right (by positivity) hL)
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ a^6)) (le_refl (a^3 * (covarianceFirstCost * K.rOut^2))))
    hz).trans_eq ?_
  unfold periodFirstCost
  ring

private theorem GreenComparison.period_value_nonneg (h : GreenComparison a K ξ H) (ha : 0 < a) :
    0 ≤ periodValueCost H := by
  have h₀ := h.nonneg ha 0
  unfold periodValueCost
  positivity

private theorem GreenComparison.period_first_nonneg (h : GreenComparison a K ξ H) (ha : 0 < a) :
    0 ≤ periodFirstCost H := by
  have h₀ := h.nonneg ha 0
  have h₁ := h.nonneg ha 1
  unfold periodFirstCost
  positivity

private theorem GreenComparison.error_tensor (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hk : (r/D)*K.rOut < 1/2) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    tensorMass (boxVolume D⁻¹) (periodError (r/D) K ξ) ≤
      9 * D^3 * errorValueScale (r/D) K H := by
  have ha := div_pos hr hD
  refine tensorMass_of_entries hD (smooth_periodError ha hk hξ) fun i j => ?_
  simpa only [partialMass, partials_nil, Real.norm_eq_abs] using h.error_value ha hk hK hξ i j

private theorem GreenComparison.error_tensor_gradient (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hk : (r/D)*K.rOut < 1/2) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    r * tensorGradientMass D (periodError (r/D) K ξ) ≤
      27 * D^3 * errorFirstScale (r/D) K H := by
  have ha := div_pos hr hD
  have hc (l i j : Axis) :
      partialMass [l] (periodError (r/D) K ξ i j) ≤ errorFirstScale (r/D) K H / (r/D) := by
    have hb := h.error_first ha hk hK hξ i j l
    simp_rw [abs_mul, abs_of_pos ha, integral_const_mul] at hb
    rw [le_div_iff₀ ha, mul_comm]
    simpa only [partialMass, partials_cons, partials_nil, Real.norm_eq_abs] using hb
  refine (mul_le_mul_of_nonneg_left
    (tensorGradientMass_of_entries hD (smooth_periodError ha hk hξ) hc) hr.le).trans_eq ?_
  field_simp

@[expose] def smoothingErrorCost := 9 * covarianceValueCost + 27 * covarianceFirstCost
@[expose] def periodicErrorCost (H : ℕ → ℝ) := 9 * periodValueCost H + 27 * periodFirstCost H

private theorem smoothingErrorCost_pos : 0 < smoothingErrorCost := by
  have h₀ := covarianceValueCost_nonneg
  have h₁ := covarianceFirstCost_pos
  unfold smoothingErrorCost
  positivity

private theorem GreenComparison.periodic_error_nonneg (h : GreenComparison a K ξ H) (ha : 0 < a) :
    0 ≤ periodicErrorCost H := by
  have h₀ := h.period_value_nonneg ha
  have h₁ := h.period_first_nonneg ha
  unfold periodicErrorCost
  positivity

private theorem GreenComparison.errorw_sharp (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hk : (r/D)*K.rOut < 1/2) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    tensorMass (boxVolume D⁻¹) (periodError (r/D) K ξ) +
      r * tensorGradientMass D (periodError (r/D) K ξ) ≤
      D^3 * (9 * errorValueScale (r/D) K H + 27 * errorFirstScale (r/D) K H) :=
  (add_le_add (h.error_tensor hD hr hk hK hξ)
    (h.error_tensor_gradient hD hr hk hK hξ)).trans_eq (by ring)

theorem GreenComparison.errorw (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    tensorMass (boxVolume D⁻¹) (periodError (r/D) K ξ) +
      r * tensorGradientMass D (periodError (r/D) K ξ) ≤
      r^3 * (smoothingErrorCost * K.rOut^2 +
        periodicErrorCost H * (r/D)^3 * (1 + Real.log (D/r))) := by
  have ha := div_pos hr hD
  have ha' : r/D ≤ 1/100 := (div_le_iff₀ hD).mpr (by linarith)
  have hk : (r/D)*K.rOut < 1/2 := by nlinarith
  obtain ⟨hL, hl⟩ := physical_profile_log hD hr hr'
  refine (h.errorw_sharp hD hr hk hK hξ).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (h.value_scale_le ha hK hL hl)
      (by norm_num : (0:ℝ) ≤ 9)) (mul_le_mul_of_nonneg_left
        (h.first_scale_le ha ha' hK hL hl) (by norm_num : (0:ℝ) ≤ 27)))
    (by positivity : 0 ≤ D^3)).trans_eq ?_)
  unfold smoothingErrorCost periodicErrorCost
  field_simp
  ring

private theorem GreenComparison.errorw_linear (h : GreenComparison (r/D) K ξ H)
    (hD : 0 < D) (hr : 0 < r) (hr' : r ≤ D/100) (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) :
    tensorMass (boxVolume D⁻¹) (periodError (r/D) K ξ) +
      r * tensorGradientMass D (periodError (r/D) K ξ) ≤
      r^3 * (smoothingErrorCost * K.rOut +
        periodicErrorCost H * (r/D)^3 * (1 + Real.log (D/r))) :=
  (h.errorw hD hr hr' hK hξ).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (sq_le K.rOut_pos.le hK)
      smoothingErrorCost_pos.le) le_rfl) (by positivity))

end CriticalNS.Hill

end Shard_PeriodicCost
