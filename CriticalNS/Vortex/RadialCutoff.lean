module

public import CriticalNS.Vortex.RadialShell
public import CriticalNS.Vortex.BogovskiiDirections
public import CriticalNS.Foundation.ListPartials
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! 物理半径 a、宽度 b 的环面截断。逐阶分开单位环面导数与物理导数。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Radial

open MeasureTheory Set Filter Metric
open scoped Real Topology ContDiff


open Bogovskii Chart Rotations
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

theorem cutoff_partials_scaled {s : ℝ} (hD : 0 < D) (hs₀ : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b)
    (hr : (a+b)/D < 1/2)
    (js : List Axis) (hj : js.length ≠ 0) (x : Torus) :
    |partials js (cutoff D a b) x| ≤ s/b * (cost js.length * (D/s)^js.length) := by
  have hb := hs₀.trans_le hsb
  have h := div_pos hb hD
  have hf := shell_smooth (div_pos (hs₀.trans_le hsa) hD) h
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
  refine (shell_bound_scaled (div_pos hs₀ hD) (div_le_div_of_nonneg_right hsa hD.le)
    (div_le_div_of_nonneg_right hsb hD.le) _ hj).trans_eq ?_
  rw [div_eq_mul_inv _ ((s/D)^js.length),← inv_pow,inv_div,
    show s/D / (b/D) = s/b by field_simp]

theorem cutoff_partials_of_le {s : ℝ} (hD : 0 < D) (hs₀ : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b)
    (hr : (a+b)/D < 1/2) (js : List Axis) (x : Torus) :
    |partials js (cutoff D a b) x| ≤ cost js.length * (D/s)^js.length := by
  by_cases hj : js.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp hj
    rw [List.length_nil,pow_zero,mul_one,cost,Nat.factorial_zero,Nat.cast_one,one_mul,
      pow_zero,mul_one]
    exact (cutoff_abs D a b x).trans (jetCost_ge _)
  exact (cutoff_partials_scaled hD hs₀ hsa hsb hr js hj x).trans
    (mul_le_of_le_one_left (mul_nonneg (cost_nonneg _) (by positivity))
      ((div_le_one (hs₀.trans_le hsb)).mpr hsb))

theorem cutoff_partials (hD : 0 < D) (hb : 0 < b) (hba : b ≤ a) (hr : (a+b)/D < 1/2)
    (js : List Axis) (x : Torus) :
    |partials js (cutoff D a b) x| ≤ cost js.length * (D/b)^js.length :=
  cutoff_partials_of_le hD hb hba le_rfl hr js x

theorem cutoff_physical_scaled {s : ℝ} (hD : 0 < D) (hs₀ : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b)
    (hr : (a+b)/D < 1/2) (js : List Axis) (hj : js.length ≠ 0) (x : Torus) :
    |(D^js.length)⁻¹ * partials js (cutoff D a b) x| ≤
      s/b * (cost js.length / s^js.length) := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < (D^js.length)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (cutoff_partials_scaled hD hs₀ hsa hsb hr js hj x)
    (by positivity : 0 ≤ (D^js.length)⁻¹)).trans_eq ?_
  rw [div_pow]
  field_simp

theorem cutoff_physical_of_le {s : ℝ} (hD : 0 < D) (hs₀ : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b)
    (hr : (a+b)/D < 1/2)
    (js : List Axis) (x : Torus) :
    |(D^js.length)⁻¹ * partials js (cutoff D a b) x| ≤ cost js.length / s^js.length := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < (D^js.length)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (cutoff_partials_of_le hD hs₀ hsa hsb hr js x) (by positivity :
    0 ≤ (D^js.length)⁻¹)).trans_eq ?_
  rw [div_pow]
  field_simp

theorem cutoff_physical (hD : 0 < D) (hb : 0 < b) (hba : b ≤ a) (hr : (a+b)/D < 1/2)
    (js : List Axis) (x : Torus) :
    |(D^js.length)⁻¹ * partials js (cutoff D a b) x| ≤ cost js.length / b^js.length :=
  cutoff_physical_of_le hD hb hba le_rfl hr js x

/-- 在整段允许的半径范围内，最坏情形 b/a = 17/10。 -/
theorem min_width_ge {R : ℝ} (hb : 0 ≤ b) (ha : R/3 ≤ a) (hout : a+b ≤ 9*R/10) :
    (10/17)*b ≤ min a b := by
  exact le_min (by linarith) (by linarith)

theorem cutoff_physical_wide {R : ℝ} (hD : 0 < D) (hb : 0 < b)
    (ha : R/3 ≤ a) (hout : a+b ≤ 9*R/10) (hr : (a+b)/D < 1/2)
    (js : List Axis) (x : Torus) :
    |(D^js.length)⁻¹ * partials js (cutoff D a b) x| ≤
      (17/10 : ℝ)^(js.length-1) * (cost js.length / b^js.length) := by
  have h := le_min_iff.mp (min_width_ge hb.le ha hout)
  by_cases hj : js.length = 0
  · simpa only [hj,Nat.zero_sub,pow_zero,div_one,one_mul] using
      cutoff_physical_of_le hD (by positivity : 0 < (10/17)*b) h.1 h.2 hr js x
  refine (cutoff_physical_scaled hD (by positivity : 0 < (10/17)*b) h.1 h.2 hr js hj x).trans_eq ?_
  rw [mul_div_cancel_right₀ _ hb.ne',mul_pow,div_mul_eq_div_div,
    div_eq_mul_inv _ ((10/17)^js.length),← inv_pow,inv_div]
  generalize hn : js.length = n at *
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Nat.add_sub_cancel,pow_succ]
    ring
end CriticalNS.Radial
