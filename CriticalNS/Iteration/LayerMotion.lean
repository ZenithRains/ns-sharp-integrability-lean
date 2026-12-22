module

public import CriticalNS.Iteration.LayerPath
public import CriticalNS.Correction.LayerDual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 时变截断的有序偏导界。第 k 阶偏导的时间变化分成开关和径向运动，
后者恰使用 k+1 阶的静态估计。 -/

@[expose] public section
noncomputable section
variable [CriticalNS.Scale.Exponents]
namespace CriticalNS.Radial

open MeasureTheory Set Filter Metric
open scoped Real Topology ContDiff


open Chart Bogovskii CriticalNS.Fourier
variable {D r i j : ℝ} {R G : ℝ → ℝ} {t : ℝ}

def layerMotionCost (n : ℕ) (i j : ℝ) (k : ℕ) :=
  layerRatio n j * layerCutCost n i j (k+1) + k * layerCutCost n i j k

theorem layerMotionCost_nonneg (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (k : ℕ) :
    0 ≤ layerMotionCost n i j k :=
  add_nonneg (mul_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans
    (layerRatio_mem n (hi.trans hij.le) hj).1) (layerCutCost_nonneg n hij _))
    (mul_nonneg (Nat.cast_nonneg _) (layerCutCost_nonneg n hij _))

theorem layerProfile_motion_bound (n : ℕ) (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20)
    (l : List Axis) (x : Vec) :
    ‖dirs (l.map Hill.axis) (motion (layerProfile n i j)) x‖ ≤ layerMotionCost n i j l.length := by
  have hm : ∀ v ∈ l.map Hill.axis, ‖v‖ ≤ 1 := by
    intro v hv
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv
    exact (Hill.axis_norm k).le
  obtain ⟨h₁,h₂,_⟩ := layerProfile_data n hi hij hj
  refine (motion_shell_bound h₁ h₂ hm x).trans_eq ?_
  rw [List.length_map,show beta n + i*zeta n + (j-i)*zeta n = layerRatio n j from
    by unfold layerRatio;ring]
  simp only [layerMotionCost,layerCutCost,layerFactor,inv_pow,div_eq_mul_inv]

theorem placed_layerMotion (n : ℕ) (hr : 0 < r) (hr' : r < 1/2)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (l : List Axis) (x : Torus) :
    |partials l (placed (motion (layerProfile n i j)) r) x| ≤
      layerMotionCost n i j l.length / r^l.length := by
  have hf := layerProfile_smooth n hi hij hj
  have hs := (tsupport_motion _).trans (layerProfile_support n hi hij hj)
  rw [placed_partials (smooth_motion hf) hs hr hr',dirs_resize (smooth_motion hf),
    List.length_map, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity : 0 < r⁻¹^l.length),
    resize, ← Real.norm_eq_abs, inv_pow, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (layerProfile_motion_bound n hi hij hj l _) (by positivity)

theorem layerCut_all (n : ℕ) (hr : 0 < r) (hd : r ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (l : List Axis) (x : Torus) :
    |partials l (layerCut n D r i j) x| ≤ layerCutCost n i j l.length / (r/D)^l.length := by
  refine (layerCut_partials n hr hd hi hij hj l x).trans_eq ?_
  have hD : 0 < D := by linarith
  have hw := mul_pos (sub_pos.mpr hij) (zeta_pos n)
  rw [layerCutCost,layerFactor,div_pow,mul_pow,inv_pow,div_pow]
  field_simp

theorem layerMotion_partials (n : ℕ) (hr : 0 < R t) (hd : R t ≤ D/40)
    (hi : 0 ≤ i) (hij : i < j) (hj : j ≤ 20) (hR : DifferentiableAt ℝ R t)
    (G : ℝ → ℝ) (l : List Axis) (x : Torus) :
    |partials l (layerMotion n D i j R G t) x| ≤
      (|deriv G t| * layerCutCost n i j l.length +
       |G t| * (|deriv R t| / R t) * layerMotionCost n i j l.length) / (R t / D)^l.length := by
  have hD : 0 < D := by linarith
  have hp : 0 < relativeRadius D R t := div_pos hr hD
  have hp' : relativeRadius D R t < 1/2 := (div_lt_iff₀ hD).mpr (by linarith)
  have hf := layerProfile_smooth n hi hij hj
  have hs := layerProfile_support n hi hij hj
  rw [layerMotion, gatedSlope_partials hf hs hp hp', relativeRadius_rate hR hD, relativeRadius,
    placed_layerProfile n hr hd hi hij hj]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_div,abs_of_pos hr, add_div, mul_div_assoc,
    mul_div_assoc (|G t| * _)]
  exact add_le_add (mul_le_mul_of_nonneg_left (layerCut_all n hr hd hi hij hj l x) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (placed_layerMotion n hp hp' hi hij hj l x) (by positivity))


end CriticalNS.Radial
