module

public import CriticalNS.Transport.Window
public import CriticalNS.Vortex.DensityLaw
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 主脉冲的平方质量由互补恒等式精确算出。原函数从负无穷起算。 -/

@[expose] public section
noncomputable section
namespace CriticalNS.Pulse

open Set Filter
open scoped Topology ContDiff

open MeasureTheory

theorem window_mass : (∫ t, window t ^ 2) = 1 := by
  let f (t : ℝ) := window t ^ 2
  have hc : Continuous f := window_smooth.continuous.pow 2
  have hp : (∫ t in (0:ℝ)..1, f t + f (t-1)) = 1 := by
    calc
      _ = ∫ _ in (0:ℝ)..1, (1:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        exact window_pair ht.1 ht.2
      _ = 1 := by simp
  have hc' : Continuous (fun t => f (t-1)) := hc.comp (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_right f, sub_self, zero_sub, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hp
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (f := f) (s := Ioc (-1) 1) ?_).symm.trans hp
  intro t ht
  have h : 5/8 ≤ |t| := by
    by_contra! h
    exact ht ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
  simp [f, window_zero h]

def primarySq (t : ℝ) := primaryWindow t ^ 2

def c₂ := ∫ t, primarySq t

theorem c₂_eq : c₂ = 1/3 := by
  have h := Measure.integral_comp_smul_of_nonneg volume (fun t => window t ^ 2) 3
    (hR := by norm_num)
  rw [window_mass] at h
  simpa [c₂, primarySq, primaryWindow, smul_eq_mul, one_div] using h

theorem c₂_pos : 0 < c₂ := by rw [c₂_eq]; norm_num

theorem primary_int : Integrable primaryWindow :=
  primaryWindow_smooth.continuous.integrable_of_hasCompactSupport primaryWindow_compact

theorem primarySq_int : Integrable primarySq :=
  (show Continuous primarySq from primaryWindow_smooth.continuous.pow 2).integrable_of_hasCompactSupport
    (primaryWindow_compact.comp_left (g := fun x : ℝ => x^2) (by norm_num))

theorem primarySq_measurable : Measurable primarySq :=
  (primaryWindow_smooth.continuous.pow 2).measurable

theorem primarySq_nonneg (t : ℝ) : 0 ≤ primarySq t := sq_nonneg _

def primitive (s : ℝ) := ∫ t in Iic s, primaryWindow t

theorem primitive_deriv (s : ℝ) : HasDerivAt primitive (primaryWindow s) s := by
  have he : primitive = fun t => (∫ x in (0:ℝ)..t, primaryWindow x) + primitive 0 := by
    funext t
    exact sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic
      (primary_int.integrableOn (s := Iic 0)) (primary_int.integrableOn (s := Iic t)))
  rw [he]
  have hc := primaryWindow_smooth.continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

theorem primitive_continuous : Continuous primitive :=
  continuous_iff_continuousAt.mpr fun s => (primitive_deriv s).continuousAt

theorem primitive_bounds (s : ℝ) : primitive s ∈ Icc 0 (5/12) := by
  have hpos : ∀ t, 0 ≤ primaryWindow t := fun _ => window_nonneg _
  refine ⟨integral_nonneg hpos, (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ hpos) primary_int).trans ?_⟩
  have hz : ∀ t ∉ Icc (-(5/24:ℝ)) (5/24), primaryWindow t = 0 := by
    intro t ht
    exact not_ne_iff.mp fun h => ht (primaryWindow_support (subset_tsupport _ h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (setIntegral_mono_on primary_int.integrableOn
    (integrableOn_const (measure_Icc_lt_top (μ := volume) (a := -(5/24:ℝ)) (b := 5/24)).ne)
    measurableSet_Icc (fun t _ => window_le_one (3*t))).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
  ring

theorem primitive_zero {s : ℝ} (hs : s ≤ -(1/4:ℝ)) : primitive s = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero (fun t (ht : t ≤ s) => ?_)
  exact primaryWindow_zero (le_abs.mpr (Or.inr (by linarith)))


end CriticalNS.Pulse
