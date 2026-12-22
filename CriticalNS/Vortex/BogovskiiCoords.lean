module

public import CriticalNS.Vortex.CompactDerivatives
public import CriticalNS.Vortex.BogovskiiHigherLog
public import CriticalNS.Vortex.PartialLeibniz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
把线段估计搬回单位环面。输入的质量界只用到有序坐标偏导，
不需要将任意单位向量分解到坐标轴。保留每项真实微分尺度与密度常数。
-/

@[expose] public section
noncomputable section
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

theorem mass_dirs_compactLift_le (hb : b < 1/2) (hf : SmoothScalar f)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) {n : ℕ} (N : ℕ → ℝ)
    (hN : ∀ js : List Axis, js.length ≤ n → partialMass js f ≤ N js.length)
    (l : List Vec) (hl : l.length ≤ n) (he : ∀ v ∈ l, v ∈ Set.range Hill.axis) :
    mass (dirs l (compactLift f)) ≤ N l.length := by
  obtain ⟨js,rfl⟩ := list_axes_map l he
  rw [List.length_map] at hl
  rw [← coordDerivs_eq_dirs, mass, compactLift_deriv_mass hb hf hs, List.length_map]
  exact hN js hl

theorem localSegment_higher (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ r)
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

theorem localSegment_higher_input_log (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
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

/-- 权 w(t)=t 的积分为 1/2，密度与输入的半径之和至多为 17r/16。 -/
def rawSegmentCost (z : ℝ) (N : ℕ → ℝ) (n : ℕ) : ℝ :=
  leibnizSum n (fun a c => z^a * (17/32 * densityMass a * N c))

/-- 留在输入上的一阶偏导由位移分部积分处理，只有 N c 项带对数。 -/
def logSegmentCost (z L : ℝ) (N : ℕ → ℝ) (n : ℕ) : ℝ :=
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
