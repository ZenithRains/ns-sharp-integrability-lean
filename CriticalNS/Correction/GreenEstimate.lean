module

public import CriticalNS.Correction.GreenExterior
public import CriticalNS.Correction.HarmonicAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 引理 2.4 的周期比较。借助固定环带上的欧氏调和均值，把无源区的界传入核心。常数只随导数阶数变化。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Hill

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal ContDiff

open Chart Bogovskii CriticalNS.Fourier HarmonicMean

variable {a : ℝ} {K : Kernel} {ξ x : Vec}

theorem defect_uniform (ha : 0 < a) (ha' : a ≤ 1/100) (hK : K.rOut ≤ 1)
    (hξ : ‖ξ‖ = 1) (hx : inside x) (i : Axis) : ‖defect a K ξ i x‖ ≤ exteriorCost * a^3 := by
  rcases le_or_gt (1/32) ‖x‖ with h | h
  · exact defect_exterior ha ha' hK hξ hx h i
  have hh (y : Vec) (hy : ‖y‖ < 1/4) : inside (x+y) :=
    inside_of_small ((norm_add_le x y).trans (by linarith))
  refine euclidean_annulus (t := 1/4) (defect_smooth ha (by nlinarith) ξ i) (by norm_num)
    (by norm_num) (fun y hy => defect_harmonic ha (by nlinarith) hξ (hh y hy) i) ?_
  intro y hy hy'
  refine defect_exterior ha ha' hK hξ (hh y hy') ?_ i
  have hlow := norm_sub_norm_le y (-x)
  rw [norm_neg,sub_neg_eq_add,add_comm] at hlow
  linarith

def greenCost (j : ℕ) : ℝ := jetMass j * exteriorCost / (1/8:ℝ)^j

theorem greenCost_nonneg (j : ℕ) : 0 ≤ greenCost j :=
  div_nonneg (mul_nonneg (jetMass_nonneg j) exteriorCost_nonneg) (by positivity)

theorem green_comparison (ha : 0 < a) (ha' : a ≤ 1/100) (hK : K.rOut ≤ 1)
    (hξ : ‖ξ‖ = 1) : GreenComparison a K ξ greenCost := by
  intro js i x hx
  have hk : a*K.rOut < 1/2 := by nlinarith
  have hh := euclidean_jets (defect_smooth ha hk ξ i) (show (0:ℝ) < 1/8 by norm_num)
    (by norm_num) (x := x) (fun y hy =>
      defect_harmonic ha (by nlinarith) hξ (inside_cube_add hx hy.le) i)
    (fun y hy => defect_uniform ha ha' hK hξ (inside_cube_add hx hy) i) js
  rw [defect_dirs ha hk ξ i js x] at hh
  rw [greenCost,div_mul_eq_mul_div,le_div_iff₀' (by positivity),mul_assoc]
  exact hh

theorem green_physical {r D : ℝ} (hr : 0 < r) (hD : 0 < D) (hr' : r ≤ D/100)
    (hK : K.rOut ≤ 1) (hξ : ‖ξ‖ = 1) (js : List Axis) (i : Axis) (hx : x ∈ cube) :
    ‖D⁻¹^js.length * (partials js (fun z => periodVelocity (r/D) K ξ z i) (wrap x) -
      dirs (js.map axis) (scaled (r/D) (average K (component ξ i))) x)‖ ≤
      greenCost js.length * r^3 / D^(3+js.length) := by
  have h := green_comparison (div_pos hr hD) ((div_le_iff₀ hD).mpr (by linarith)) hK hξ js i x hx
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ D⁻¹^js.length)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [pow_add,div_pow,inv_pow]
  field_simp


end CriticalNS.Hill
