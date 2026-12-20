module

public import Hexagon.RadialShell
public import Hexagon.SegmentDirections
public import Hexagon.ListPartials
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 物理半径 a、宽度 b 的环面截断。逐阶分开单位环面导数与物理导数。 -/

@[expose] public section
noncomputable section
namespace Hexagon.Radial

open MeasureTheory Set Filter Metric
open scoped Real Topology ContDiff


open Segment Chart Rotations
variable {D a b : ℝ}

theorem partials_period {f : Vec → ℝ} {r : ℝ}
    (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r) (hf : ContDiff ℝ ∞ f)
    (js : List Axis) : partials js (period f) = period (dirs (js.map Hill.axis) f) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [partials_cons,ih,List.map_cons]
    ext x
    rw [partialX_local_period hr ((tsupport_dirs f _).trans hs) (contDiff_dirs hf _),
      period_eq_rep hr ((tsupport_dirs f _).trans hs)]
    rfl

def cutoff (D a b : ℝ) (x : Torus) := profile ((D * flatDist x 0 - a) / b)

theorem cutoff_mem (D a b : ℝ) (x : Torus) : cutoff D a b x ∈ Icc (0:ℝ) 1 :=
  profile_mem _

theorem cutoff_abs (D a b : ℝ) (x : Torus) : |cutoff D a b x| ≤ 1 := by
  rw [abs_of_nonneg (cutoff_mem D a b x).1]
  exact (cutoff_mem D a b x).2

theorem cutoff_one (hb : 0 < b) {x : Torus} (hx : D * flatDist x 0 ≤ a) :
    cutoff D a b x = 1 := by
  simp [cutoff,profile, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hb.le)]

theorem cutoff_zero (hb : 0 < b) {x : Torus} (hx : a + b ≤ D * flatDist x 0) :
    cutoff D a b x = 0 := by
  simp [cutoff,profile,Real.smoothTransition.one_of_one_le
    ((one_le_div hb).mpr (by linarith : b ≤ D * flatDist x 0 - a))]

theorem cutoff_outside (hD : 0 < D) (hb : 0 < b) (x : Torus) (hx : (a+b)/D < flatDist x 0) :
    cutoff D a b x = 0 :=
  cutoff_zero hb ((div_lt_iff₀' hD).mp hx).le

theorem cutoff_act (D a b : ℝ) (g : Gamma) (x : Torus) :
    cutoff D a b (act g x) = cutoff D a b x := by
  have h := flatDist_act g x 0
  rw [act_zero] at h
  rw [cutoff,cutoff,h]

theorem cutoff_period (hD : 0 < D) (hb : 0 < b) (hr : (a+b)/D < 1/2) :
    cutoff D a b = period (shell (a/D) (b/D)) := by
  ext x
  rw [period_eq_rep (show a/D+b/D < 1/2 by rw [← add_div]; exact hr)
    (shell_support (div_pos hb hD)),shell,rep_norm,cutoff]
  congr 1
  field_simp

theorem cutoff_smooth (hD : 0 < D) (ha : 0 < a) (hb : 0 < b) (hr : (a+b)/D < 1/2) :
    SmoothScalar (cutoff D a b) := by
  rw [cutoff_period hD hb hr]
  rw [add_div] at hr
  exact contDiff_local_period hr (shell_support (div_pos hb hD))
    (shell_smooth (div_pos ha hD) (div_pos hb hD))

theorem cutoff_partials (hD : 0 < D) (hb : 0 < b) (hba : b ≤ a) (hr : (a+b)/D < 1/2)
    (js : List Axis) (x : Torus) :
    |partials js (cutoff D a b) x| ≤ cost js.length * (D/b)^js.length := by
  have h := div_pos hb hD
  have hf := shell_smooth (div_pos (hb.trans_le hba) hD) h
  have hs := shell_support (a := a/D) h
  rw [cutoff_period hD hb hr]
  rw [add_div] at hr
  rw [partials_period hr hs hf,period_eq_rep hr ((tsupport_dirs _ _).trans hs),← Real.norm_eq_abs]
  have hm : ∀ v ∈ js.map Hill.axis, ‖v‖ ≤ 1 := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact (Hill.axis_norm i).le
  refine (norm_dirs_unit hf hm (rep x)).trans ?_
  rw [List.length_map]
  refine (shell_bound h (div_le_div_of_nonneg_right hba hD.le) _ _).trans_eq ?_
  rw [div_eq_mul_inv _ ((b/D)^js.length),← inv_pow,inv_div]

theorem cutoff_physical (hD : 0 < D) (hb : 0 < b) (hba : b ≤ a) (hr : (a+b)/D < 1/2)
    (js : List Axis) (x : Torus) :
    |(D^js.length)⁻¹ * partials js (cutoff D a b) x| ≤ cost js.length / b^js.length := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < (D^js.length)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (cutoff_partials hD hb hba hr js x) (by positivity :
    0 ≤ (D^js.length)⁻¹)).trans_eq ?_
  rw [div_pow]
  field_simp


end Hexagon.Radial
