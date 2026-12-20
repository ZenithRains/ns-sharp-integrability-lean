module

public import Hexagon.DampedColumn
public import Hexagon.DyadicSampling
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 环面逐轴的加权二进差分

以更新后的坐标值乘函数，左端面自动为零。沿一轴的两周期积分
先换成 Haar 平移平均，再对整个环面积分，精确给出因子 2。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open Hexagon.Fourier Hexagon.DyadicIntervals Set MeasureTheory
open scoped ContDiff

variable {n : ℕ} {f g : Torus → ℝ} {i j : Axis} {t : ℝ}

def axisSet (j : Axis) (x : Torus) (t : ℝ) : Torus :=
  Function.update x j (t : UnitAddCircle)

def axisDiff (j : Axis) (n : ℕ) (z : Index) (f : Torus → ℝ) (x : Torus) : ℝ :=
  rampDiff n z (fun t => f (axisSet j x t))

theorem axisSet_project (j : Axis) (x : Axis → ℝ) (t : ℝ) :
    axisSet j (project x) t = project (Function.update x j t) := by
  funext i
  by_cases h : i = j
  · subst i; simp [axisSet, project]
  · simp [axisSet, project, Function.update_of_ne h]

theorem smooth_axisSet (hf : SmoothScalar f) (j : Axis) (t : ℝ) :
    SmoothScalar (fun x => f (axisSet j x t)) := by
  have hs : ContDiff ℝ ∞ (fun x : Axis → ℝ => Function.update x j t) := by
    apply contDiff_pi.mpr
    intro i
    by_cases h : i = j
    · subst i; simp only [Function.update_self]; exact contDiff_const
    · simp only [Function.update_of_ne h]; exact contDiff_apply ℝ _ _
  unfold SmoothScalar at hf ⊢
  simp_rw [axisSet_project]
  exact hf.comp hs

theorem smooth_axisDiff (hf : SmoothScalar f) (j : Axis) (n : ℕ) (z : Index) :
    SmoothScalar (axisDiff j n z f) :=
  (contDiff_const.mul (smooth_axisSet hf j (hi 2 n z))).sub
    (contDiff_const.mul (smooth_axisSet hf j (lo 2 n z)))

theorem axisSet_eq (j : Axis) (x : Torus) (t : ℝ) :
    axisSet j x t = axisSet j x 0 + project (Pi.single j t) := by
  funext i
  by_cases h : i = j
  · subst i; simp [axisSet, project]
  · simp [axisSet, project, Function.update_of_ne h, Pi.single_eq_of_ne h]

theorem hasDerivAt_axisSet (hf : SmoothScalar f) (j : Axis) (x : Torus) (t : ℝ) :
    HasDerivAt (fun s => f (axisSet j x s)) (partialX j f (axisSet j x t)) t := by
  simpa only [← axisSet_eq] using hasDerivAt_shift hf j (axisSet j x 0) t

theorem axisSet_shift (hij : i ≠ j) (x : Torus) (t r : ℝ) :
    axisSet j (x + project (Pi.single i r)) t =
      axisSet j x t + project (Pi.single i r) := by
  funext k
  by_cases h : k = j
  · subst k; simp [axisSet, project, Pi.single_eq_of_ne hij.symm]
  · simp [axisSet, Function.update_of_ne h]

theorem partialX_axisDiff (hf : SmoothScalar f) (hij : i ≠ j) (n : ℕ) (z : Index) :
    partialX i (axisDiff j n z f) = axisDiff j n z (partialX i f) := by
  funext x
  have hd (t : ℝ) : HasDerivAt (fun r => f (axisSet j (x + project (Pi.single i r)) t))
      (partialX i f (axisSet j x t)) 0 := by
    simp_rw [axisSet_shift hij]
    simpa [show project 0 = 0 by ext j; simp [project]] using hasDerivAt_shift hf i (axisSet j x t) 0
  exact (((hd (hi 2 n z)).const_mul _).sub ((hd (lo 2 n z)).const_mul _)).deriv

theorem integral_two_circle {F : UnitAddCircle → ℝ} (hF : Continuous F) :
    (∫ t in (0:ℝ)..2, F (t : UnitAddCircle)) = 2 * ∫ y, F y := by
  have hf : Continuous (fun t : ℝ => F (t : UnitAddCircle)) :=
    hF.comp (AddCircle.continuous_mk' 1)
  have ha := UnitAddCircle.intervalIntegral_preimage 0 F
  have hb := UnitAddCircle.intervalIntegral_preimage 1 F
  rw [zero_add] at ha
  rw [one_add_one_eq_two] at hb
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 1) (hf.intervalIntegrable _ 2), ha, hb, two_mul]

theorem axisSet_circle (j : Axis) (x : Torus) (y : UnitAddCircle) :
    Function.update x j (x j + y) = x + Pi.single j y := by
  funext k
  by_cases h : k = j
  · subst k; simp
  · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]

theorem integral_two_axis (hf : Continuous f) (j : Axis) (x : Torus) :
    (∫ t in (0:ℝ)..2, f (axisSet j x t)) =
      2 * ∫ y : UnitAddCircle, f (x + Pi.single j y) := by
  let F (y : UnitAddCircle) := f (Function.update x j y)
  have hc : Continuous F := hf.comp (continuous_const.update j continuous_id)
  rw [show (∫ t in (0:ℝ)..2, f (axisSet j x t)) = 2 * ∫ y, F y from
      integral_two_circle hc, ← integral_add_left_eq_self F (x j)]
  simp only [F, axisSet_circle]

theorem integral_axis_average (hf : Continuous f) (j : Axis) :
    (∫ x, (∫ y : UnitAddCircle, f (x + Pi.single j y)) ∂dx) = ∫ x, f x ∂dx := by
  let _ : Measure.IsAddHaarMeasure dx := by unfold dx; infer_instance
  have hc : Continuous (fun p : Torus × UnitAddCircle => f (p.1 + Pi.single j p.2)) :=
    hf.comp (continuous_fst.add ((continuous_single j).comp continuous_snd))
  have h := hc.integrable_of_hasCompactSupport (μ := dx.prod volume) (.of_compactSpace _)
  rw [integral_integral_swap h]
  simp_rw [integral_add_right_eq_self f]
  simp [integral_const, Measure.real_def]

theorem integrable_axis_average (hf : Continuous f) (j : Axis) :
    Integrable (fun x => ∫ y : UnitAddCircle, f (x + Pi.single j y)) dx := by
  have hc : Continuous (fun p : Torus × UnitAddCircle => f (p.1 + Pi.single j p.2)) :=
    hf.comp (continuous_fst.add ((continuous_single j).comp continuous_snd))
  exact (hc.integrable_of_hasCompactSupport (μ := dx.prod volume)
    (.of_compactSpace _)).integral_prod_left

def mass (f : Torus → ℝ) : ℝ := ∫ x, |f x| ∂dx

theorem mass_nonneg (f : Torus → ℝ) : 0 ≤ mass f :=
  integral_nonneg fun _ => abs_nonneg _

theorem sum_axisDiff_mass (hf : SmoothScalar f) (j : Axis) (n : ℕ) :
    (∑ z ∈ indices n, mass (axisDiff j n z f)) ≤
      ((n+1 : ℝ)*2) * (mass f + 2 * mass (partialX j f)) := by
  let H (x : Torus) := |f x| + 2 * |partialX j f x|
  have hc : Continuous H := hf.continuous.abs.add (continuous_const.mul
    (hf.partialX j).continuous.abs)
  have he (x : Torus) : (∑ z ∈ indices n, |axisDiff j n z f x|) ≤
      ((n+1 : ℝ)*2) * ∫ y : UnitAddCircle, H (x + Pi.single j y) := by
    rw [mul_assoc, ← integral_two_axis hc]
    exact sum_rampDiff_le n (hasDerivAt_axisSet hf j x)
      ((hf.partialX j).continuous.comp (continuous_const.update j (AddCircle.continuous_mk' 1)))
  have hi (z : Index) (_ : z ∈ indices n) :
      Integrable (fun x => |axisDiff j n z f x|) dx :=
    (smooth_axisDiff hf j n z).continuous.abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb := integral_mono (integrable_finsetSum _ hi)
    ((integrable_axis_average hc j).const_mul ((n+1 : ℝ)*2)) he
  rw [integral_finsetSum _ hi, integral_const_mul, integral_axis_average hc j] at hb
  refine hb.trans_eq ?_
  unfold H mass
  rw [integral_add (hf.continuous.abs.integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hf.partialX j).continuous.abs.integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul 2), integral_const_mul]

def axisDiffLinear (j : Axis) (n : ℕ) (z : Index) : (Torus → ℝ) →ₗ[ℝ] (Torus → ℝ) where
  toFun := axisDiff j n z
  map_add' f g := by
    funext x
    simp only [axisDiff, rampDiff, difference, Pi.add_apply]; ring
  map_smul' c f := by
    funext x
    simp only [axisDiff, rampDiff, difference, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem axisDiff_sum {ι : Type*} (j : Axis) (n : ℕ) (z : Index) (S : Finset ι)
    (F : ι → Torus → ℝ) :
    axisDiff j n z (∑ a ∈ S, F a) = ∑ a ∈ S, axisDiff j n z (F a) :=
  map_sum (axisDiffLinear j n z) _ _

theorem axisDiff_smul (j : Axis) (n : ℕ) (z : Index) (c : ℝ) (f : Torus → ℝ) :
    axisDiff j n z (c • f) = c • axisDiff j n z f :=
  (axisDiffLinear j n z).map_smul c f

theorem axisSet_comm (hij : i ≠ j) (x : Torus) (s t : ℝ) :
    axisSet i (axisSet j x s) t = axisSet j (axisSet i x t) s :=
  Function.update_comm hij.symm _ _ _

theorem axisSet_idem (i : Axis) (x : Torus) (s t : ℝ) :
    axisSet i (axisSet i x s) t = axisSet i x t :=
  Function.update_idem _ _ _

theorem axisDiff_ignore (i : Axis) (n : ℕ) (z : Index) (f : Torus → ℝ) (x : Torus) (t : ℝ) :
    axisDiff i n z f (axisSet i x t) = axisDiff i n z f x := by
  simp only [axisDiff, rampDiff, difference, axisSet_idem]

theorem axisDiff_ignore_of_ignore (hij : i ≠ j)
    (hf : ∀ x t, f (axisSet i x t) = f x) (n : ℕ) (z : Index) (x : Torus) (t : ℝ) :
    axisDiff j n z f (axisSet i x t) = axisDiff j n z f x := by
  simp only [axisDiff, rampDiff, difference, axisSet_comm hij.symm, hf]

end Hexagon.Damped
