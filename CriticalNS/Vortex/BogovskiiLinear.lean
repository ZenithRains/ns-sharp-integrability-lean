module

public import CriticalNS.Vortex.UnitLocalization
import Mathlib.Tactic.Ring

/-! 仅对球内支撑的光滑输入交换局域线段算子与有限和。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Fourier
open MeasureTheory Chart Bogovskii
open scoped ContDiff

variable {f g χ : Torus → ℝ} {r b : ℝ} {w : ℝ → ℝ} {u v : Slice}

theorem localSegment_add (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hw : ContDiff ℝ ∞ w) (hf : SmoothScalar f) (hg : SmoothScalar g)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (ht : ∀ x, b < flatDist x 0 → g x = 0) :
    localSegment hr w (f+g) = localSegment hr w f + localSegment hr w g := by
  have hst (x : Torus) (hx : b < flatDist x 0) : (f+g) x = 0 := by
    rw [Pi.add_apply, hs x hx, ht x hx, add_zero]
  have hi {q : Torus → ℝ} (hq : SmoothScalar q) (hz : ∀ x, b < flatDist x 0 → q x = 0)
      (t : ℝ) (x : Vec) : Integrable (fiber (density hr) (compactLift q) id t x) :=
    integrable_fiber (density_smooth hr) (compactLift_smooth hb hq hz)
      (density_tsupport hr).subset (compactLift_support hz) contDiff_id t x
  have hi' {q : Torus → ℝ} (hq : SmoothScalar q) (hz : ∀ x, b < flatDist x 0 → q x = 0)
      (x : Vec) :
      IntervalIntegrable (fun t => w t • slab (density hr) (compactLift q) id t x) volume 0 1 :=
    (hw.continuous.smul ((contDiff_slab (density_smooth hr) (compactLift_smooth hb hq hz)
      (density_tsupport hr).subset (compactLift_support hz) contDiff_id).continuous.comp
        (f := fun t : ℝ => (x,t)) (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  have h (t : ℝ) (x : Vec) : slab (density hr) (compactLift (f+g)) id t x =
      slab (density hr) (compactLift f) id t x + slab (density hr) (compactLift g) id t x := by
    unfold slab
    rw [← integral_add (hi hf hs t x) (hi hg ht t x)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [fiber, compactLift]
    split <;> simp [mul_add, add_smul]
  funext x
  rw [Pi.add_apply, localSegment, localSegment, localSegment,
    period_eq_rep hb (segmentLift_support hr h₀ hst w),
    period_eq_rep hb (segmentLift_support hr h₀ hs w),
    period_eq_rep hb (segmentLift_support hr h₀ ht w)]
  simp_rw [weighted, h, smul_add]
  exact intervalIntegral.integral_add (hi' hf hs _) (hi' hg ht _)

theorem localSegment_sub (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hw : ContDiff ℝ ∞ w) (hf : SmoothScalar f) (hg : SmoothScalar g)
    (hs : ∀ x, b < flatDist x 0 → f x = 0) (ht : ∀ x, b < flatDist x 0 → g x = 0) :
    localSegment hr w (f-g) = localSegment hr w f - localSegment hr w g := by
  have ht' (x : Torus) (hx : b < flatDist x 0) : (-g) x = 0 := by
    rw [Pi.neg_apply, ht x hx, neg_zero]
  rw [sub_eq_add_neg, sub_eq_add_neg, localSegment_add (g := -g) hr h₀ hb hw hf hg.neg hs ht',
    localSegment_neg]

theorem localSegment_zero (hr : 0 < r) (w : ℝ → ℝ) : localSegment hr w 0 = 0 := by
  simpa using! localSegment_const_mul hr w 0 0

theorem localSegment_sum {ι : Type*} (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hw : ContDiff ℝ ∞ w) (s : Finset ι) {V : ι → Torus → ℝ}
    (hV : ∀ a ∈ s, SmoothScalar (V a))
    (hs : ∀ a ∈ s, ∀ x, b < flatDist x 0 → V a x = 0) :
    localSegment hr w (fun x => ∑ a ∈ s, V a x) = ∑ a ∈ s, localSegment hr w (V a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact localSegment_zero hr w
  | @insert a s ha ih =>
    have hVs (i) (hi : i ∈ s) := hV i (Finset.mem_insert_of_mem hi)
    have hss (i) (hi : i ∈ s) := hs i (Finset.mem_insert_of_mem hi)
    have hq : SmoothScalar (fun x => ∑ i ∈ s, V i x) := ContDiff.sum (fun i hi => hVs i hi)
    have ht (x : Torus) (hx : b < flatDist x 0) :
        (fun y => ∑ i ∈ s, V i y) x = 0 := Finset.sum_eq_zero fun i hi => hss i hi x hx
    simp only [Finset.sum_insert ha]
    exact (localSegment_add hr h₀ hb hw (hV a (by simp)) hq (hs a (by simp)) ht).trans
      (congrArg (_ + ·) (ih hVs hss))

theorem unitCurlAdj_add (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hu : SmoothSlice u) (hv : SmoothSlice v)
    (hs : ∀ x, b < flatDist x 0 → u x = 0) (ht : ∀ x, b < flatDist x 0 → v x = 0) :
    unitCurlAdj hr (u+v) = unitCurlAdj hr u + unitCurlAdj hr v := by
  have he (j : Axis) : localSegment hr id (fun x => (u+v) x j) =
      localSegment hr id (fun x => u x j) + localSegment hr id (fun x => v x j) :=
    localSegment_add hr h₀ hb contDiff_id (hu j) (hv j)
      (component_outside hs j) (component_outside ht j)
  ext x i
  rw [unitCurlAdj_apply, he, he, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    PiLp.add_apply, PiLp.add_apply, PiLp.add_apply, unitCurlAdj_apply, unitCurlAdj_apply]
  ring

theorem cutoffCross_add (χ : Torus → ℝ) (u v : Slice) :
    cutoffCross χ (u+v) = cutoffCross χ u + cutoffCross χ v := by
  ext x i
  simp only [Pi.add_apply, PiLp.add_apply, cutoffCross_apply]
  ring

theorem unitLocal_add (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (hu : SmoothSlice u) (hv : SmoothSlice v) :
    unitLocal hr χ (u+v) = unitLocal hr χ u + unitLocal hr χ v := by
  funext x
  simp only [unitLocal, Pi.add_apply, smul_add, cutoffCross_add,
    unitCurlAdj_add hr h₀ hb (cutoffCross_smooth hχ hu) (cutoffCross_smooth hχ hv)
      (cutoffCross_outside hc u) (cutoffCross_outside hc v)]
  exact add_add_add_comm _ _ _ _

theorem unitLocal_zero (hr : 0 < r) (χ : Torus → ℝ) : unitLocal hr χ 0 = 0 := by
  simpa using unitLocal_smul hr χ 0 0

theorem unitLocal_sum {ι : Type*} (hr : 0 < r) (h₀ : r/16 ≤ b) (hb : b < 1/2)
    (hχ : SmoothScalar χ) (hc : ∀ x, b < flatDist x 0 → χ x = 0)
    (s : Finset ι) {V : ι → Slice} (hV : ∀ a ∈ s, SmoothSlice (V a)) :
    unitLocal hr χ (∑ a ∈ s, V a) = ∑ a ∈ s, unitLocal hr χ (V a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, unitLocal_zero]
  | @insert a s ha ih =>
    have hVs (i) (hi : i ∈ s) := hV i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, unitLocal_add hr h₀ hb hχ hc
      (hV a (by simp)) (smoothSlice_sum _ hVs), ih hVs]

end CriticalNS.Fourier
