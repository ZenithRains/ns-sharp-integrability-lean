module

public import CriticalNS.Vortex.CompactEntries
public import CriticalNS.Vortex.BogovskiiSecond
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
单位环面上的一阶与二阶散度逆估计。第一次逆保留半径增益，
第二次逆用对数估计消去半径与小尺度之比。全部坐标顺序显式记录。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii Set Metric
open scoped Real ContDiff

variable {f : Torus → ℝ} {u : Slice} {r b s D A₀ A₁ A₂ : ℝ} {w : ℝ → ℝ}

theorem coordDerivs_eq_dirs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (js : List Axis) (v : Vec → E) : coordDerivs js v = dirs (js.map Hill.axis) v := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [coordDerivs, List.map_cons, dirs_cons, ih]

theorem localSegment_first_raw (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ r)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) (i : Axis) :
    (∫ x, ‖partialsSlice [i] (localSegment hr w f) x‖ ∂dx) ≤
      inverseCost * (r * partialMass [i] f + partialMass [] f) := by
  rw [localSegment_deriv_mass hr h₀ hb hw hf hs, partialMass, partialMass,
    ← compactLift_deriv_mass hb hf hs [i], ← compactLift_deriv_mass hb hf hs []]
  exact mass_first_raw hr (compactLift_smooth hb hf hs)
    ((compactLift_support hs).trans (closedBall_subset_closedBall hbr)) hw hw₁ (Hill.axis_norm i).le

theorem localSegment_first_log (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ r)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0)
    (hp : 0 < s) (hsr : s ≤ r) (i : Axis) :
    (∫ x, ‖partialsSlice [i] (localSegment hr w f) x‖ ∂dx) ≤
      inverseCost * ((1 + Real.log (r/s)) * partialMass [] f + s * partialMass [i] f) := by
  rw [localSegment_deriv_mass hr h₀ hb hw hf hs, partialMass, partialMass,
    ← compactLift_deriv_mass hb hf hs [], ← compactLift_deriv_mass hb hf hs [i]]
  exact mass_first_log hr (compactLift_smooth hb hf hs)
    ((compactLift_support hs).trans (closedBall_subset_closedBall hbr))
    hw hw₁ (Hill.axis_norm i).le hp hsr

theorem localSegment_second_raw (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ r)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0) (i j : Axis) :
    (∫ x, ‖partialsSlice [i,j] (localSegment hr w f) x‖ ∂dx) ≤
      inverseCost * (r * partialMass [i,j] f + partialMass [j] f + partialMass [i] f +
        r⁻¹ * partialMass [] f) := by
  simp only [localSegment_deriv_mass hr h₀ hb hw hf hs, partialMass,
    ← compactLift_deriv_mass hb hf hs]
  exact mass_second_raw hr (compactLift_smooth hb hf hs)
    ((compactLift_support hs).trans (closedBall_subset_closedBall hbr))
    hw hw₁ (Hill.axis_norm j).le (Hill.axis_norm i).le

theorem localSegment_second_log (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2) (hbr : b ≤ r)
    (hw : ContDiff ℝ ∞ w) (hw₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1)
    (hf : SmoothScalar f) (hs : ∀ x, b < flatDist x 0 → f x = 0)
    (hp : 0 < s) (hsr : s ≤ r) (i j : Axis) :
    (∫ x, ‖partialsSlice [i,j] (localSegment hr w f) x‖ ∂dx) ≤
      inverseCost * ((1 + Real.log (r/s)) * (partialMass [j] f + r⁻¹ * partialMass [] f) +
        s * (partialMass [i,j] f + r⁻¹ * partialMass [i] f)) := by
  simp only [localSegment_deriv_mass hr h₀ hb hw hf hs, partialMass,
    ← compactLift_deriv_mass hb hf hs]
  exact mass_second_log hr (compactLift_smooth hb hf hs)
    ((compactLift_support hs).trans (closedBall_subset_closedBall hbr))
    hw hw₁ (Hill.axis_norm j).le (Hill.axis_norm i).le hp hsr

theorem compactRows_zero (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (ha : ∀ i, partialMass [] (fun x => u x i) ≤ A₀) (i j : Axis) :
    partialMass [] (compactRows D hr u i j) ≤ D * ((r/16+b) * A₀) := by
  refine partialMass_compactRows hD hr h₀ hb hu hs [] ?_ i j
  intro ks hk k
  have he := List.length_eq_zero_iff.mp hk
  subst ks
  exact (segmentInverse_mass hr h₀ hb (hu k) (component_outside hs k)).trans
    (mul_le_mul_of_nonneg_left (ha k) (by linarith))

theorem compactRows_first (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (ha : ∀ i, partialMass [] (fun x => u x i) ≤ A₀)
    (ha₁ : ∀ l i, partialMass [l] (fun x => u x i) ≤ A₁) (l i j : Axis) :
    partialMass [l] (compactRows D hr u i j) ≤ D * (inverseCost * (r*A₁ + A₀)) := by
  refine partialMass_compactRows hD hr h₀ hb hu hs [l] ?_ i j
  intro ks hk k
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hk
  refine (localSegment_first_raw hr h₀ hb hbr (w := fun _ => 1) contDiff_const
    (by simp) (hu k) (component_outside hs k) a).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (ha₁ a k) hr.le) (ha k)) inverseCost_pos.le

theorem compactRows_second (hD : 0 < D) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (ha : ∀ i, partialMass [] (fun x => u x i) ≤ A₀)
    (ha₁ : ∀ l i, partialMass [l] (fun x => u x i) ≤ A₁)
    (ha₂ : ∀ l m i, partialMass [l,m] (fun x => u x i) ≤ A₂) (l m i j : Axis) :
    partialMass [l,m] (compactRows D hr u i j) ≤
      D * (inverseCost * (r*A₂ + A₁ + A₁ + r⁻¹*A₀)) := by
  refine partialMass_compactRows hD hr h₀ hb hu hs [l,m] ?_ i j
  intro ks hk k
  obtain _ | ⟨a,ks⟩ := ks
  · simp at hk
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj hk)
  refine (localSegment_second_raw hr h₀ hb hbr (w := fun _ => 1) contDiff_const
    (by simp) (hu k) (component_outside hs k) a c).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (ha₂ a c k) hr.le) (ha₁ c k)) (ha₁ a k))
    (mul_le_mul_of_nonneg_left (ha k) (inv_pos.mpr hr).le)) inverseCost_pos.le

theorem skewEntryMass_le {M : TensorField} (hM : SmoothTensor M) (js : List Axis)
    (ha : ∀ i j, partialMass js (M i j) ≤ A₀) (i j : Axis) :
    partialMass js (skewEntry M i j) ≤ 2 * A₀ :=
  (partialMass_skewEntry hM i j js).trans ((add_le_add (ha i j) (ha j i)).trans_eq (two_mul _).symm)

theorem compactCorrection_zero (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (hp : 0 < s) (hsr : s ≤ r)
    (ha : ∀ i j, partialMass [] (compactRows D hr u i j) ≤ A₀)
    (ha₁ : ∀ l i j, partialMass [l] (compactRows D hr u i j) ≤ A₁)
    (i j : Axis) :
    partialMass [] (compactCorrection D hr u i j) ≤
      A₀ + 5 * inverseCost * ((1 + Real.log (r/s)) * A₀ + s * A₁) := by
  have hM := compactRows_smooth D hr h₀ hb hu hs
  have hl := Real.log_nonneg ((one_le_div hp).mpr hsr)
  have hc (a c l : Axis) :
      (∫ x, ‖partialsSlice [l] (segmentInverse hr (skewEntry (compactRows D hr u) a c)) x‖ ∂dx) ≤
        inverseCost * ((1 + Real.log (r/s)) * (2*A₀) + s * (2*A₁)) := by
    refine (localSegment_first_log hr h₀ hb hbr (w := fun _ => 1) contDiff_const (by simp)
      (smooth_skewEntry hM a c) (skewEntry_outside (compactRows_outside D hr h₀ hb hs) a c)
      hp hsr l).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (skewEntryMass_le hM [] ha a c) (by positivity))
      (mul_le_mul_of_nonneg_left (skewEntryMass_le hM [l] (ha₁ l) a c) hp.le)) inverseCost_pos.le
  exact (partialMass_compactCorrection D hr h₀ hb hu hs [] ha hc i j).trans_eq (by ring)

theorem compactCorrection_first (D : ℝ) (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hbr : b ≤ r) (hu : SmoothSlice u) (hs : ∀ x, b < flatDist x 0 → u x = 0)
    (hp : 0 < s) (hsr : s ≤ r)
    (ha : ∀ i j, partialMass [] (compactRows D hr u i j) ≤ A₀)
    (ha₁ : ∀ l i j, partialMass [l] (compactRows D hr u i j) ≤ A₁)
    (ha₂ : ∀ l m i j, partialMass [l,m] (compactRows D hr u i j) ≤ A₂)
    (l i j : Axis) :
    partialMass [l] (compactCorrection D hr u i j) ≤
      A₁ + 5 * inverseCost * ((1 + Real.log (r/s)) * (A₁ + r⁻¹*A₀) +
        s * (A₂ + r⁻¹*A₁)) := by
  have hM := compactRows_smooth D hr h₀ hb hu hs
  have hl := Real.log_nonneg ((one_le_div hp).mpr hsr)
  have hc (a c k : Axis) :
      (∫ x, ‖partialsSlice [l,k] (segmentInverse hr (skewEntry (compactRows D hr u) a c)) x‖ ∂dx) ≤
        inverseCost * ((1 + Real.log (r/s)) * (2*A₁ + r⁻¹*(2*A₀)) +
          s * (2*A₂ + r⁻¹*(2*A₁))) := by
    refine (localSegment_second_log hr h₀ hb hbr (w := fun _ => 1) contDiff_const (by simp)
      (smooth_skewEntry hM a c) (skewEntry_outside (compactRows_outside D hr h₀ hb hs) a c)
      hp hsr l k).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add (skewEntryMass_le hM [k] (ha₁ k) a c)
        (mul_le_mul_of_nonneg_left (skewEntryMass_le hM [] ha a c) (inv_pos.mpr hr).le))
        (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add (skewEntryMass_le hM [l,k] (ha₂ l k) a c)
        (mul_le_mul_of_nonneg_left (skewEntryMass_le hM [l] (ha₁ l) a c) (inv_pos.mpr hr).le))
        hp.le)) inverseCost_pos.le
  exact (partialMass_compactCorrection D hr h₀ hb hu hs [l] (ha₁ l) hc i j).trans_eq (by ring)

end CriticalNS.Fourier
