module

public import Hexagon.DampedWeight
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# 权重导数的变差

按起点顺序，热龄是递减的。把各个热龄区间上的导数积分拼接，
得到只依赖固定截断函数的变差代价。单个原子的绝对值可再取该代价的一半。
-/

@[expose] public section
noncomputable section
namespace Hexagon.Damped

open Set MeasureTheory
open scoped ContDiff

variable {p q : ℤ} {x y t T : ℝ} {u s : ℤ → ℝ} {f : ℝ → ℝ}

theorem abs_sub_le_deriv_integral (hf : ContDiff ℝ 1 f) (hxy : x ≤ y) :
    |f y - f x| ≤ ∫ z in x..y, |deriv f z| := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := y)
    (fun z _ => (hf.differentiable one_ne_zero z).hasDerivAt)
    ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)
  rw [← he]
  exact intervalIntegral.abs_integral_le_integral_abs hxy

theorem abelMass_samples (hf : ContDiff ℝ 1 f) (hi : Integrable (deriv f))
    (hu : AntitoneOn u (↑(Finset.Ico p q) : Set ℤ))
    (ha : ∀ i ∈ Finset.Ico p q, 0 ≤ u i) :
    abelMass p q (fun i => f (u i)) ≤ |f 0| + ∫ z, |deriv f z| := by
  rcases lt_or_ge p q with hpq | hpq
  · let F (y : ℝ) := ∫ z in (0:ℝ)..y, |deriv f z|
    have hc := (hf.continuous_deriv le_rfl).abs
    have hdiff (i : ℤ) (hi : i ∈ Finset.Ico p (q-1)) :
        |f (u (i+1)) - f (u i)| ≤ -F (u (i+1)) - -F (u i) := by
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
      have hle : u (i+1) ≤ u i :=
        hu (Finset.mem_Ico.mpr (by omega)) (Finset.mem_Ico.mpr (by omega)) (by omega)
      have he := intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) 0 (u (i+1)))
        (hc.intervalIntegrable _ (u i))
      rw [abs_sub_comm]
      exact (abs_sub_le_deriv_integral hf hle).trans_eq (by unfold F; linarith)
    have hp := ha p (Finset.mem_Ico.mpr ⟨le_rfl,hpq⟩)
    have hq := ha (q-1) (Finset.mem_Ico.mpr (by omega))
    have hend : |f (u (q-1))| ≤ |f 0| + F (u (q-1)) := by
      have h₁ := abs_sub_le_deriv_integral hf hq
      have h₂ := abs_sub_le (f (u (q-1))) (f 0) 0
      simp only [sub_zero] at h₂
      unfold F
      linarith
    have hstart : F (u p) ≤ ∫ z, |deriv f z| := by
      rw [show F (u p) = ∫ z in Ioc 0 (u p), |deriv f z| from
        intervalIntegral.integral_of_le hp]
      exact setIntegral_le_integral hi.abs (.of_forall fun z => abs_nonneg _)
    refine (abelMass_le_control hpq (F := fun i => -F (u i)) hdiff).trans ?_
    linarith
  · rw [abelMass, Finset.Ico_eq_empty_of_le hpq, Finset.sum_empty]
    exact add_nonneg (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)

theorem abelMass_div (hT : 0 < T) (p q : ℤ) (u : ℤ → ℝ) :
    abelMass p q (fun i => u i / T) = abelMass p q u / T := by
  rw [abelMass, abelMass, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold abelWeight
  split <;> simp only [div_sub_div_same, abs_div, abs_of_pos hT]

def cutoffVariation : ℝ := ∫ z, |deriv (deriv timeCutoff) z|

theorem cutoffVariation_nonneg : 0 ≤ cutoffVariation :=
  integral_nonneg fun _ => abs_nonneg _

theorem contDiff_deriv_timeCutoff : ContDiff ℝ 1 (deriv timeCutoff) :=
  ContDiff.deriv' (smooth_timeCutoff.of_le (by simp))

theorem integrable_deriv_deriv_timeCutoff : Integrable (deriv (deriv timeCutoff)) :=
  (contDiff_deriv_timeCutoff.continuous_deriv le_rfl).integrable_of_hasCompactSupport
    compact_timeCutoff_deriv.deriv

/-- 导数在 0 和 1 都为零。两段积分均支配中间值的绝对值。 -/
theorem deriv_timeCutoff_le (x : ℝ) : |deriv timeCutoff x| ≤ cutoffVariation / 2 := by
  rcases le_or_gt x (1/2) with hl | hl
  · rw [timeCutoff_deriv_left hl, abs_zero]
    exact div_nonneg cutoffVariation_nonneg zero_le_two
  rcases le_or_gt 1 x with hr | hr
  · rw [timeCutoff_deriv_right hr, abs_zero]
    exact div_nonneg cutoffVariation_nonneg zero_le_two
  have h₁ := abs_sub_le_deriv_integral contDiff_deriv_timeCutoff
    (show (0:ℝ) ≤ x by linarith)
  have h₂ := abs_sub_le_deriv_integral contDiff_deriv_timeCutoff hr.le
  rw [timeCutoff_deriv_left (by norm_num : (0:ℝ) ≤ 1/2), sub_zero] at h₁
  rw [timeCutoff_deriv_right le_rfl, zero_sub, abs_neg] at h₂
  have hc := (contDiff_deriv_timeCutoff.continuous_deriv le_rfl).abs
  have h := add_le_add h₁ h₂
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_of_le zero_le_one] at h
  have h' : |deriv timeCutoff x| + |deriv timeCutoff x| ≤ cutoffVariation :=
    h.trans (setIntegral_le_integral integrable_deriv_deriv_timeCutoff.abs
      (.of_forall fun _ => abs_nonneg _))
  linarith

theorem abs_deriv_timeWeight_le {ι : Type} (hT : 0 < T) (s : ι → ℝ) (j : ι) (t : ℝ) :
    |deriv (timeWeight T s j) t| ≤ cutoffVariation / 2 / T := by
  rw [deriv_timeWeight, abs_div, abs_of_pos hT]
  exact div_le_div_of_nonneg_right (deriv_timeCutoff_le _) hT.le

/-- 只使用 s j ≤ t 的格点。端点贡献并入热龄从零开始的积分。 -/
theorem abelMass_deriv_timeWeight (hT : 0 < T)
    (hs : MonotoneOn s (↑(Finset.Ico p q) : Set ℤ))
    (ht : ∀ j ∈ Finset.Ico p q, s j ≤ t) :
    abelMass p q (fun j => deriv (timeWeight T s j) t) ≤ cutoffVariation / T := by
  let u (i : ℤ) := (t - s i) / T
  have hu : AntitoneOn u (↑(Finset.Ico p q) : Set ℤ) :=
    fun _ hi _ hj hij => div_le_div_of_nonneg_right (sub_le_sub_left (hs hi hj hij) t) hT.le
  have hb := abelMass_samples contDiff_deriv_timeCutoff integrable_deriv_deriv_timeCutoff hu
    (fun i hi => div_nonneg (sub_nonneg.mpr (ht i hi)) hT.le)
  rw [timeCutoff_deriv_left (by norm_num : (0:ℝ) ≤ 1/2), abs_zero, zero_add] at hb
  simp_rw [deriv_timeWeight]
  rw [abelMass_div hT]
  exact div_le_div_of_nonneg_right hb hT.le

end Hexagon.Damped
