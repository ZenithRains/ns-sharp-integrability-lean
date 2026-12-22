module

public import CriticalNS.Correction.DampedAbel
public import CriticalNS.Vortex.DampedPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# 时间截断及自由权重

同一误差算子接受任意时间权重。截断版取单调光滑过渡，导数在窗口
两端均为零。无截断版直接用常数一，不引入人为的时间尺度。
-/

@[expose] public section
noncomputable section
namespace CriticalNS.Damped

open Set Filter
open scoped ContDiff Topology

variable {ι : Type} {T t x : ℝ}

def timeCutoff (x : ℝ) : ℝ := Real.smoothTransition (2-2*x)

def timeWeight (T : ℝ) (s : ι → ℝ) (j : ι) (t : ℝ) : ℝ :=
  timeCutoff ((t-s j)/T)

def cutoffError (L r₀ : ℝ) (v : Velocity) (a b : ℝ) (I : Finset ι) (s : ι → ℝ)
    (weightFn : ι → ℝ → ℝ) (Y : ι → ℝ → Slice) (t : ℝ) : Slice :=
  prefixSolution L r₀ v a b I s (fun j => deriv (weightFn j)) Y t t

theorem cutoffError_free (L r₀ : ℝ) (v : Velocity) (a b : ℝ) (I : Finset ι) (s : ι → ℝ)
    (Y : ι → ℝ → Slice) (t : ℝ) :
    cutoffError L r₀ v a b I s (fun _ _ => 1) Y t = 0 := by
  simp [cutoffError, prefixSolution]

theorem smooth_timeCutoff : ContDiff ℝ ∞ timeCutoff := by
  have hc : ContDiff ℝ ∞ (fun x : ℝ => 2-2*x) := contDiff_const.sub (contDiff_const.mul contDiff_id)
  exact Real.smoothTransition.contDiff.comp hc

theorem timeCutoff_nonneg (x : ℝ) : 0 ≤ timeCutoff x := Real.smoothTransition.nonneg _

theorem timeCutoff_le_one (x : ℝ) : timeCutoff x ≤ 1 := Real.smoothTransition.le_one _

theorem timeCutoff_one (hx : x ≤ 1/2) : timeCutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem timeCutoff_zero (hx : 1 ≤ x) : timeCutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem timeCutoff_antitone : Antitone timeCutoff :=
  fun _ _ h => Real.smoothTransition.monotone (by linarith)

theorem timeCutoff_deriv_left (hx : x ≤ 1/2) : deriv timeCutoff x = 0 :=
  IsLocalMax.deriv_eq_zero (f := timeCutoff)
    (.of_forall fun y => (timeCutoff_le_one y).trans_eq (timeCutoff_one hx).symm)

theorem timeCutoff_deriv_right (hx : 1 ≤ x) : deriv timeCutoff x = 0 :=
  IsLocalMin.deriv_eq_zero (f := timeCutoff)
    (.of_forall fun y => (timeCutoff_zero hx).trans_le (timeCutoff_nonneg y))

theorem timeCutoff_deriv_support : Function.support (deriv timeCutoff) ⊆ Ioo (1/2) 1 := by
  intro y hy
  exact ⟨lt_of_not_ge (fun h => hy (timeCutoff_deriv_left h)),
    lt_of_not_ge (fun h => hy (timeCutoff_deriv_right h))⟩

theorem compact_timeCutoff_deriv : HasCompactSupport (deriv timeCutoff) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (timeCutoff_deriv_support.trans Ioo_subset_Icc_self)

theorem smooth_timeWeight (T : ℝ) (s : ι → ℝ) (j : ι) :
    ContDiff ℝ ∞ (timeWeight T s j) :=
  smooth_timeCutoff.comp ((contDiff_id.sub contDiff_const).div_const T)

theorem contDiff_timeWeight (T : ℝ) (s : ι → ℝ) (j : ι) :
    ContDiff ℝ 1 (timeWeight T s j) :=
  (smooth_timeWeight T s j).of_le (by simp)

theorem timeWeight_self (T : ℝ) (s : ι → ℝ) (j : ι) : timeWeight T s j (s j) = 1 :=
  timeCutoff_one (by simp)

theorem abs_timeWeight_le (T : ℝ) (s : ι → ℝ) (j : ι) (t : ℝ) :
    |timeWeight T s j t| ≤ 1 := by
  rw [timeWeight, abs_of_nonneg (timeCutoff_nonneg _)]
  exact timeCutoff_le_one _

theorem timeWeight_one (hT : 0 < T) {s : ι → ℝ} {j : ι} (h : t - s j ≤ T/2) :
    timeWeight T s j t = 1 :=
  timeCutoff_one ((div_le_iff₀ hT).mpr (by linarith))

theorem timeWeight_zero (hT : 0 < T) {s : ι → ℝ} {j : ι} (h : T ≤ t - s j) :
    timeWeight T s j t = 0 :=
  timeCutoff_zero ((le_div_iff₀ hT).mpr (by linarith))

theorem deriv_timeWeight (T : ℝ) (s : ι → ℝ) (j : ι) (t : ℝ) :
    deriv (timeWeight T s j) t = deriv timeCutoff ((t-s j)/T) / T := by
  have h := (smooth_timeCutoff.differentiable (by simp) ((t-s j)/T)).hasDerivAt
  unfold timeWeight
  simpa only [Function.comp_def, mul_one_div] using
    (h.comp t (((hasDerivAt_id' t).sub_const (s j)).div_const T)).deriv

theorem deriv_timeWeight_support (hT : 0 < T) {s : ι → ℝ} {j : ι}
    (h : deriv (timeWeight T s j) t ≠ 0) : T/2 < t-s j ∧ t-s j < T := by
  rw [deriv_timeWeight] at h
  have hh := timeCutoff_deriv_support (show (t-s j)/T ∈ Function.support (deriv timeCutoff)
    from fun he => h (by rw [he, zero_div]))
  exact ⟨by linarith [(lt_div_iff₀ hT).mp hh.1], by linarith [(div_lt_iff₀ hT).mp hh.2]⟩

theorem deriv_timeWeight_self (T : ℝ) (s : ι → ℝ) (j : ι) :
    deriv (timeWeight T s j) (s j) = 0 := by
  rw [deriv_timeWeight, timeCutoff_deriv_left (by simp), zero_div]

variable {p q : ℤ}

theorem abelMass_free (p q : ℤ) : abelMass p q (fun _ => 1) ≤ 1 := by
  rcases lt_or_ge p q with h | h
  · simp [abelMass_eq h]
  · simp [abelMass, Finset.Ico_eq_empty_of_le h]

theorem abelMass_mono_weight (hpq : p < q) {f : ℤ → ℝ}
    (h : MonotoneOn f (↑(Finset.Ico p q) : Set ℤ)) (hpos : 0 ≤ f (q-1)) :
    abelMass p q f = 2 * f (q-1) - f p := by
  rw [abelMass_eq hpq, abs_of_nonneg hpos]
  have he : (∑ i ∈ Finset.Ico p (q-1), |f (i+1) - f i|) = f (q-1) - f p := by
    rw [← neg_sub (f p), ← sum_Ico_diff f (by omega), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
    have hi' : f i ≤ f (i+1) := h (Finset.mem_Ico.mpr (by omega))
      (Finset.mem_Ico.mpr (by omega)) (by omega)
    rw [abs_of_nonneg (sub_nonneg.mpr hi'), neg_sub]
  rw [he]
  ring

theorem abelMass_timeWeight (hT : 0 < T) {s : ℤ → ℝ}
    (hs : MonotoneOn s (↑(Finset.Ico p q) : Set ℤ)) (t : ℝ) :
    abelMass p q (fun j => timeWeight T s j t) ≤ 2 := by
  rcases lt_or_ge p q with hpq | hpq
  · have hm : MonotoneOn (fun j => timeWeight T s j t) (↑(Finset.Ico p q) : Set ℤ) :=
      fun _ hi _ hj hij => timeCutoff_antitone
        (div_le_div_of_nonneg_right (sub_le_sub_left (hs hi hj hij) t) hT.le)
    rw [abelMass_mono_weight hpq hm (timeCutoff_nonneg _)]
    exact (sub_le_self _ (timeCutoff_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left (timeCutoff_le_one _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
        (mul_one _))
  · simp [abelMass, Finset.Ico_eq_empty_of_le hpq]

end CriticalNS.Damped
