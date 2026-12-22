module

public import CriticalNS.Vortex.RadialCutoff
public import CriticalNS.Correction.UnitDualBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 周期化的径向截断。梯度从对偶范数读出，Hessian 只在各行合并时引入 √3。 -/
@[expose] public section
noncomputable section
namespace CriticalNS.Radial
open Set Metric MeasureTheory Chart Bogovskii Hill CriticalNS.Fourier
open scoped RealInnerProductSpace ContDiff

variable {r a b s D : ℝ} {f : Vec → ℝ}

theorem gradientX_period_dual (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
    (hf : ContDiff ℝ ∞ f) (x : Torus) :
    innerSL ℝ (gradientX (period f) x) = fderiv ℝ f (rep x) := by
  ext1 v
  have h := congrArg (fderiv ℝ f (rep x)) (axis_decomposition v)
  rw [map_sum] at h
  rw [← h,innerSL_apply_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.inner_apply,map_smul,mul_comm]
  change v j * partialX j (period f) x = v j * _
  rw [partialX_local_period hr hs hf]

theorem norm_gradientX_period (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
    (hf : ContDiff ℝ ∞ f) (x : Torus) :
    ‖gradientX (period f) x‖ = ‖iteratedFDeriv ℝ 1 f (rep x)‖ := by
  rw [← innerSL_apply_norm ℝ,gradientX_period_dual hr hs hf,norm_iteratedFDeriv_one]

theorem norm_gradientX_period_partial (hr : r < 1/2) (hs : tsupport f ⊆ closedBall 0 r)
    (hf : ContDiff ℝ ∞ f) (j : Axis) (x : Torus) :
    ‖partialSlice j (gradientX (period f)) x‖ ≤ ‖iteratedFDeriv ℝ 2 f (rep x)‖ := by
  have h : partialX j (period f) = period (dir (axis j) f) :=
    partials_period hr hs hf [j]
  rw [← gradientX_partialX (contDiff_local_period hr hs hf),h,
    norm_gradientX_period hr ((tsupport_dir _ _).trans hs) (contDiff_dir _ hf)]
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,axis_norm,
    one_mul,List.length_singleton,dirs_cons,dirs_nil] using norm_iterated_dirs hf [axis j] 1 (rep x)

theorem cutoff_gradient (hD : 0 < D) (ha : 0 < a) (hb : 0 < b)
    (hr : (a+b)/D < 1/2) (x : Torus) :
    ‖D⁻¹ • gradientX (cutoff D a b) x‖ ≤ cost 1 / b := by
  let s := min a b
  have hs : 0 < s := lt_min ha hb
  have hsa := div_le_div_of_nonneg_right (min_le_left a b) hD.le
  have hsb := div_le_div_of_nonneg_right (min_le_right a b) hD.le
  rw [cutoff_period hD hb hr,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hD).le]
  rw [add_div] at hr
  rw [norm_gradientX_period hr (shell_support (div_pos hb hD))
    (shell_smooth (div_pos ha hD) (div_pos hb hD))]
  refine (mul_le_mul_of_nonneg_left (shell_bound_scaled (div_pos hs hD) hsa hsb (rep x)
    (show 1 ≠ (0:ℕ) by decide)) (inv_pos.mpr hD).le).trans_eq ?_
  rw [pow_one]
  change D⁻¹ * (s/D / (b/D) * (cost 1 / (s/D))) = _
  field_simp

theorem cutoff_hessian_of_le (hD : 0 < D) (hs : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b)
    (hr : (a+b)/D < 1/2) (x : Torus) :
    ‖D⁻¹ • spatialGradient D (gradientX (cutoff D a b)) x‖ ≤
      Real.sqrt 3 * (cost 2 / (b*s)) := by
  have ha := hs.trans_le hsa
  have hb := hs.trans_le hsb
  rw [cutoff_period hD hb hr]
  rw [add_div] at hr
  refine norm_stress_le_rows_const (div_nonneg (cost_nonneg _) (by positivity)) (fun j => ?_)
  rw [PiLp.smul_apply,spatialGradient_apply,norm_smul,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hD).le]
  have h := (norm_gradientX_period_partial hr (shell_support (div_pos hb hD))
    (shell_smooth (div_pos ha hD) (div_pos hb hD)) j x).trans (shell_bound_scaled
      (div_pos hs hD) (div_le_div_of_nonneg_right hsa hD.le)
      (div_le_div_of_nonneg_right hsb hD.le) _ (by decide))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (inv_pos.mpr hD).le)
    (inv_pos.mpr hD).le).trans_eq ?_
  field_simp

theorem cutoff_hessian (hD : 0 < D) (hb : 0 < b) (hba : b ≤ a)
    (hr : (a+b)/D < 1/2) (x : Torus) :
    ‖D⁻¹ • spatialGradient D (gradientX (cutoff D a b)) x‖ ≤
      Real.sqrt 3 * (cost 2 / b^2) := by
  simpa only [sq] using cutoff_hessian_of_le hD hb hba le_rfl hr x

theorem cutoff_hessian_wide {R : ℝ} (hD : 0 < D) (hb : 0 < b)
    (ha : R/3 ≤ a) (hout : a+b ≤ 9*R/10) (hr : (a+b)/D < 1/2) (x : Torus) :
    ‖D⁻¹ • spatialGradient D (gradientX (cutoff D a b)) x‖ ≤
      Real.sqrt 3 * (17/10) * (cost 2 / b^2) := by
  have h := le_min_iff.mp (min_width_ge hb.le ha hout)
  refine (cutoff_hessian_of_le hD (by positivity : 0 < (10/17)*b) h.1 h.2 hr x).trans_eq ?_
  field_simp
end CriticalNS.Radial
